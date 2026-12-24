import Common.Hops.Proof.BoxFill
import Common.Hops.Proof.LawVal
import Common.Tools.Mean
import Common.Tools.Prog
import Graupel.Proof.WeightsSpec
open Common.Hop Common.ReprogramMany
noncomputable section
namespace Graupel.Proof.Weights
open Classical Function Common
open Common (Layer)
open Common.Hop (Caller)
open Graupel.Reshare.Range (chance)
open scoped ENNReal

instance : Finite Entries := (List.finite_length_le Dig 128).to_subtype
def cells (d : Dig) (i : ℕ) (u : Dig) : List Cell := (Set.toFinite {x | Holds d i u x}).toFinset.toList
theorem mem_cells {d : Dig} {i : ℕ} {u : Dig} {x : Cell} : x ∈ cells d i u ↔ Holds d i u x := by simp [cells]
def named (d : Dig) (i : ℕ) : PMF (List Cell × Dig) := (unif Dig).map fun u => (cells d i u, u)
theorem mass_eq : ENNReal.ofReal mass = (Fintype.card Dig : ℝ≥0∞)⁻¹ := by
  rw [card_Dig, mass, one_div, ENNReal.ofReal_inv_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]
  simp
theorem room (d : Dig) (i : ℕ) (x : Cell) : ((named d i).map fun z => x ∈ z.1) True ≤ .ofReal mass := by
  rw [← mean_ind_true, named, mean_map, mean_map, mass_eq]
  refine (mean_mono _ (g' := fun u => ind (u = (x.2.1[i]?).getD 0)) fun u _ => ind_mono fun h => ?_).trans (le_of_eq ?_)
  · rw [(mem_cells.1 h).2]; rfl
  · rw [mean, tsum_eq_single ((x.2.1[i]?).getD 0) fun c hc => by simp [ind, hc]]
    simp [ind]

variable (S : Setup)
abbrev FReply : ReprogramMany.Call Cell Dig → Type := ReprogramMany.Call.Reply S.Value
def asking : (c : Call S) → State S → Prog (ReprogramMany.Call Cell Dig ⊕ S.O) (Two (FReply S) S.VO) (c.Reply × State S)
  | .ora (.inl z), s => .ask (.inr z) fun v => .ret (v, s)
  | .ora (.inr x), s => .ask (.inl (.ask x)) fun y => .ret (y, s)
  | .moment d i bad, s => if s.Opens d bad then
      .ask (.inl (.set (named d i))) fun z => .ret (some z.2, s.after d i bad z.2) else .ret (none, s)
  | .test x, s => .ask (.inl (.ask x)) fun y => .ret (y, s.tested x y)
def layer : Layer Unit (Call.Reply S) Bool Unit (FReply S) Bool :=
  ⟨State S, S.O, S.VO, S.νO, fun _ => .ret ((), .start S), asking S, fun b s => .ret (b && s.won)⟩
variable {S}
def player : Prog (Call S) (Call.Reply S) Bool → State S → Tab S.VO → Player Cell Dig S.Value Bool
  | .ret b, s, _ => .ret (b && s.won)
  | .draw q k, s, T => .draw q fun b => player (k b) s T
  | .ask (.ora (.inl z)) k, s, T => match T z with
    | some v => player (k v) s T
    | none => .draw (S.νO z) fun v => player (k v) s (update T z (some v))
  | .ask (.ora (.inr x)) k, s, T => .ask (.ask x) fun y => player (k y) s T
  | .ask (.moment d i bad) k, s, T => if s.Opens d bad then
      .ask (.set (named d i)) fun z => player (k (some z.2)) (s.after d i bad z.2) T else player (k none) s T
  | .ask (.test x) k, s, T => .ask (.ask x) fun y => player (k y) (s.tested x y) T
theorem player_some {z : S.O} {v} (k) (s : State S) {T : Tab S.VO} (h : T z = some v) :
    player (.ask (.ora (.inl z)) k) s T = player (k v) s T := by rw [player]; simp only [h]
theorem player_none {z : S.O} (k) (s : State S) {T : Tab S.VO} (h : T z = none) :
    player (.ask (.ora (.inl z)) k) s T = .draw (S.νO z) fun v => player (k v) s (update T z (some v)) := by
  rw [player]; simp only [h]
theorem run_layer (B : Caller (Call.Reply S)) : (layer S).run B () = player (B ()) (.start S) fun _ => none := by
  have all : ∀ (p : Prog _ (Call.Reply S) Bool) s T, Prod.fst <$> down S.νO
      ((p.serve (asking S) s).bind fun r => .ret (r.1 && r.2.won)) T = player p s T := by
    intro p
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw q k ih => exact fun c T => congrArg _ (funext fun b => ih b c T)
    | ask x k ih =>
      intro s T
      rcases x with (z | x) | ⟨d, i, bad⟩ | x
      · cases h : T z with
        | some v => rw [player_some k s h, ← ih]; exact congrArg _ (down_some _ _ h)
        | none =>
          rw [player_none k s h]
          exact (congrArg _ (down_none _ _ h)).trans (congrArg _ (funext fun v => ih v s _))
      · exact congrArg _ (funext fun r => ih r s T)
      · rw [player, Prog.serve, asking]
        split_ifs
        · exact congrArg _ (funext fun z => ih _ _ T)
        · exact ih _ _ T
      · exact congrArg _ (funext fun r => ih r _ T)
  unfold Layer.run aside
  rw [serve_keeps]; exact all _ _ _
theorem sets_player (p : Prog (Call S) (Call.Reply S) Bool) (s : State S) (T : Tab S.VO) :
    ReprogramMany.Sets (.ofReal mass) (player p s T) (S.cap - s.used.length) := by
  induction p generalizing s T with
  | ret a => trivial
  | draw q k ih => exact fun b _ => ih b s T
  | ask x k ih =>
    rcases x with (z | x) | ⟨d, i, bad⟩ | x
    · cases h : T z with
      | some v => rw [player_some k s h]; exact ih ..
      | none => rw [player_none k s h]; exact fun v _ => ih ..
    · exact fun y => ih y s T
    · rw [player]; split_ifs with h
      · exact ⟨Nat.sub_pos_of_lt h.2.1, room d i, fun z _ => ih _ (s.after d i bad z.2) T⟩
      · exact ih ..
    · exact fun y => ih y (s.tested x y) T
theorem put_same {Z : Type} {V : Z → Type} {i : DecidableEq Z} (T : Tab V) (z : Z) (v) : @update _ _ i T z v z = v :=
  update_self ..
theorem put_other {Z : Type} {V : Z → Type} {i : DecidableEq Z} (T : Tab V) {z w : Z} (h : w ≠ z) (v) :
    @update _ _ i T z v w = T w := update_of_ne h ..
def both (T : Tab S.VO) (G : Cell → Option S.Value) : Tab (Ora.Ans S) | .inl z => T z | .inr x => G x
theorem both_left {i j} (T : Tab S.VO) (G : Cell → Option S.Value) (z v) :
    both (@update _ _ i T z v) G = @update _ _ j (both T G) (.inl z) v := by
  funext w
  rcases w with w | w
  · by_cases c : w = z
    · subst c; rw [put_same]; exact put_same ..
    · rw [put_other _ (by simpa using c)]; exact put_other _ c _
  · rw [put_other _ (by simp)]; rfl
theorem both_right {i j} (T : Tab S.VO) (G : Cell → Option S.Value) (x v) :
    both T (@update _ _ i G x v) = @update _ _ j (both T G) (.inr x) v := by
  funext w
  rcases w with w | w
  · rw [put_other _ (by simp)]; rfl
  · by_cases c : w = x
    · subst c; rw [put_same]; exact put_same (V := fun _ => S.Value) ..
    · rw [put_other _ (by simpa using c)]; exact put_other (V := fun _ => S.Value) _ c _
def rest (p : Prog (Call S) (Call.Reply S) Bool) (s : State S) : X S Bool :=
  (p.serve (serve S) s).bind fun r => .ret (r.1 && r.2.won)
theorem rest_ora (z k) (s : State S) : rest (.ask (.ora z) k) s = .ask z fun v => rest (k v) s := rfl
theorem rest_test (x k) (s : State S) : rest (.ask (.test x) k) s = .ask (.inr x) fun y => rest (k y) (s.tested x y) := rfl
theorem rest_moment (d i bad k) (s : State S) : rest (.ask (.moment d i bad) k) s = if s.Opens d bad then
    .draw (unif Dig) fun u => rest (k (some u)) (s.after d i bad u) else rest (k none) s := by
  rw [rest, Prog.serve, serve]; split_ifs <;> rfl
theorem law_unset (p : Prog (Call S) (Call.Reply S) Bool) (s : State S) (T : Tab S.VO) (G : Cell → Option S.Value) :
    ReprogramMany.law false (player p s T) G = lazy (Ora.law S) (rest p s) (both T G) := by
  have cell (x : Cell) {T : Tab S.VO} {G} {K : S.Value → Player Cell Dig S.Value Bool} {K' : S.Value → X S Bool}
      (e : ∀ y G, ReprogramMany.law false (K y) G = lazy (Ora.law S) (K' y) (both T G)) :
      ReprogramMany.law false (.ask (.ask x) K) G = lazy (Ora.law S) (.ask (.inr x) K') (both T G) := by
    cases h : G x with
    | some y => rw [Rule.law_some false K h, e]; exact (lazy_ask_some (z := Sum.inr x) (T := both T G) K' h).symm
    | none =>
      rw [Rule.law_none false K h, lazy_ask_none (V := Ora.Ans S) (z := Sum.inr x) (T := both T G) K' h]
      exact congrArg _ (funext fun y => (e ..).trans (congrArg _ (both_right ..)))
  induction p generalizing s T G with
  | ret a => rfl
  | draw q k ih => exact congrArg q.bind (funext fun b => ih b s T G)
  | ask x k ih =>
    rcases x with (z | x) | ⟨d, i, bad⟩ | x
    · rw [rest_ora]
      cases h : T z with
      | some v => rw [player_some k s h, ih, lazy_ask_some (V := Ora.Ans S) (z := Sum.inl z) (T := both T G) _ h]
      | none =>
        rw [player_none k s h, lazy_ask_none (V := Ora.Ans S) (z := Sum.inl z) (T := both T G) _ h]
        exact congrArg (S.νO z).bind (funext fun v => (ih v s _ G).trans (congrArg _ (both_left ..)))
    · exact cell x fun y G => ih y s T G
    · rw [player, rest_moment]; split_ifs
      · rw [Rule.law_set, named, PMF.bind_map]
        exact congrArg (unif Dig).bind (funext fun u => ih ..)
      · exact ih ..
    · exact cell x fun y G => ih y _ T G
theorem chance_game (B : Caller (Call.Reply S)) :
    (game S).chance B = (lazy (Ora.law S) (rest (B ()) (.start S)) (fun _ => none) true).toReal := by
  rw [game, Hop.box, chance_on]
  simp only [Bool.decide_eq_true]
  rfl
theorem unset (B : Caller (Call.Reply S)) : (game S).chance B = ReprogramMany.chance false ((layer S).run B ()) := by
  rw [chance_game, run_layer, ReprogramMany.chance, law_unset]
  congr 3
  funext z; cases z <;> rfl
end Graupel.Proof.Weights
