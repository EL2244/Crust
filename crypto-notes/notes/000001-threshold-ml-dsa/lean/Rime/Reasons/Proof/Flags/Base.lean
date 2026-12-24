import Common.Hops.Proof.On
import Rime.Proof.Adaptive.LiftTree
import Rime.Proof.Flags.Tie
import Rime.Proof.Game.Face
import Rime.Reasons.Proof.Base
open Common.Hop Rime.Model
noncomputable section
namespace Rime.Reasons.Aside
open Classical Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {I Q Z Z' R σ D α β : Type} {V : Z → Type} {V' : Z' → Type}

theorem fixed_tell (g : (z : Z) → V z) {t : (z : Z') → Prog Z V (V' z)} (ht : ∀ z, NoDraw (t z)) (a : Prog Z' V' (R × σ))
    (no : R → Bool) {tell : Prog Z' V' D} (h : NoDraw tell) (quiet : D) :
    fixed g ((a >>= fun r => (fun d => ((r.1, d), r.2)) <$> if no r.1 then tell else pure quiet).via t) =
      (fixed g (a.via t)).map fun r => ((r.1, if no r.1 then Hop.eval g (tell.via t) else quiet), r.2) := by
  rw [Hop.via_bind, fixed_bind, PMF.map]
  congr 1; funext r
  rw [Hop.via_map, fixed_map, comp_apply]
  split
  · rw [fixed_eval g (noDraw_via h ht), PMF.pure_map]
  · exact PMF.pure_map ..
theorem fixed_drop (g : (z : Z) → V z) {t : (z : Z') → Prog Z V (V' z)} (ht : ∀ z, NoDraw (t z)) (a : Prog Z' V' (R × σ))
    (no : R → Bool) {tell : Prog Z' V' D} (h : NoDraw tell) (quiet : D) :
    fixed g ((fun r => (r.1.1, r.2)) <$> (a >>= fun r => (fun d => ((r.1, d), r.2)) <$> if no r.1 then tell else pure quiet).via t) =
      fixed g (a.via t) := by
  rw [fixed_map, fixed_tell g ht a no h, PMF.map_comp]
  exact PMF.map_id _
theorem lazy_same [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Bool}
    (h : ∀ g, fixed g p true = fixed g p' true) : lazy ν p (fun _ => none) true = lazy ν p' (fun _ => none) true := by
  have mono {p p' : Prog Z V Bool} (h : ∀ g, fixed g p true = fixed g p' true) :
      lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
    have z : lazy ν (pure false : Prog Z V Bool) (fun _ => none) true = 0 := PMF.pure_apply_of_ne _ _ nofun
    simpa only [z, one_mul, add_zero] using lazy_le ν p p' (pure false) 1 0 fun g => by
      rw [one_mul, add_zero]; exact (h g).le.trans le_self_add
  exact le_antisymm (mono h) (mono fun g => (h g).symm)

variable {O M : Type} {Rep : O → Type} {Rm : M → Type}
def dropping (D : Type) : (x : O ⊕ M) → Prog (O ⊕ M) (Two Rep fun y => Rm y × D) (Two Rep Rm x)
  | .inl o => call (Sum.inl o)
  | .inr y => Prod.fst <$> call (Sum.inr y)
def first : (x : O ⊕ M) → (Two Rep fun y => Rm y × D) x → Two Rep Rm x | .inl _, r => r | .inr _, r => r.1
theorem forget_eq [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (f : Prog Z V (I × σ))
    {h : (x : O ⊕ M) → σ → Prog Z V (Two Rep Rm x × σ)} {h' : (x : O ⊕ M) → σ → Prog Z V ((Two Rep fun y => Rm y × D) x × σ)}
    (same : ∀ g x s, fixed g ((fun r => (first x r.1, r.2)) <$> h' x s) = fixed g (h x s)) (l : α → σ → Prog Z V Bool)
    (A : I → Prog (O ⊕ M) (Two Rep Rm) α) :
    (Game.on ν f h' l).chance (fun i => (A i).via (dropping D)) = (Game.on ν f h l).chance A := by
  have e : dropping (Rep := Rep) (Rm := Rm) D = fun x => .ask (id x) fun r => .ret (first x r) := funext fun | .inl _ | .inr _ => rfl
  have a : (Game.on ν f h' l).chance (fun i => (A i).via (dropping D)) =
      (Game.on ν f (fun x s => (fun r => (first x r.1, r.2)) <$> h' x s) l).chance A := by
    rw [chance_on, chance_on, e]
    simp only [play, Small.serve_renamed]
    rfl
  rw [a]
  refine le_antisymm (on_le ν (fun _ s t => s = t) ?_ ?_ ?_ A) (on_le ν (fun _ s t => s = t) ?_ ?_ ?_ A)
  · exact fun g F F' k => avg_le_avg fun r _ => k _ _ _ rfl
  · rintro g x s _ F F' rfl k; rw [same]; exact avg_le_avg fun r _ => k _ _ _ rfl
  · rintro g a s _ rfl; exact le_rfl
  · exact fun g F F' k => avg_le_avg fun r _ => k _ _ _ rfl
  · rintro g x s _ F F' rfl k; rw [same]; exact avg_le_avg fun r _ => k _ _ _ rfl
  · rintro g a s _ rfl; exact le_rfl
theorem calls_dropping {c : Bool → Bool} {p : Prog (O ⊕ M) (Two Rep Rm) α} {n} (h : Law.Calls (fun y => c y.isLeft) p n) :
    Law.Calls (fun y => c y.isLeft) (p.via (dropping D)) n := by
  induction p generalizing n with
  | ret a => trivial
  | draw q k ih => exact fun b m => ih b (h b m)
  | ask y k ih => cases y <;> exact ⟨h.1, fun r => ih _ (h.2 _)⟩
theorem tally_dropping (p : Prog (O ⊕ M) (Two Rep Rm) α) (n : ℕ) :
    (p.via (dropping D)).serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) n =
      (p.serve (fun y n => (·, n + y.isLeft.toNat) <$> call y) n).via (dropping D) := by
  induction p generalizing n with
  | ret a => rfl
  | draw p k ih => exact congrArg _ (funext fun b => ih b n)
  | ask y k ih => cases y <;> exact congrArg _ (funext fun r => ih _ _)
open Rime.Model.Hosted in
theorem foe_dropping (D : Type) (A : _root_.Quantum.Attacker I (O ⊕ M) (Two Rep Rm) α) {q d n} (caps : A.Caps Sum.isLeft 1 q d n) :
    ∃ F : _root_.Quantum.Attacker I (O ⊕ M) (Two Rep fun y => Rm y × D) α, F.Caps Sum.isLeft 1 q d n ∧
      (F.shadow = fun i => (A.shadow i).via (dropping D)) ∧
      ∀ N, Sends Sum.isLeft (fun i => (A.tree i).skel) N → Sends Sum.isLeft (fun i => (F.tree i).skel) N := by
  let up (y : O ⊕ M) (s : Unit) := Functor.map (f := Prog _ (Two Rep fun y => Rm y × D)) (·, s) (dropping (Rep := Rep) (Rm := Rm) D y)
  have one : ∀ (x : O ⊕ M) s, Sum.isLeft x → ∃ z, ∃ m : (Two Rep fun y => Rm y × D) z → Two Rep Rm x, Sum.isLeft z ∧
      up x s = .ask z fun r => .ret (m r, s) := by
    rintro (z | y) s c
    exacts [⟨.inl z, id, rfl, rfl⟩, by cases c]
  have msg : ∀ (x : O ⊕ M) s, ¬ Sum.isLeft x → Law.Calls Sum.isLeft (up x s) 0 := by
    rintro (z | y) s c
    exacts [(c rfl).elim, ⟨le_rfl, fun _ => trivial⟩]
  refine ⟨⟨A.S, A.start, fun i => tree up (fun a _ => .ret a) (A.tree i) ()⟩, ⟨caps.1, fun i =>
    tree_caps _ _ one msg (fun _ _ => by trivial) (fun f s k => plain_kept _ one f s 1 k) _ _ _ _ _ (caps.2 _)⟩,
    funext fun i => (tree_shadow ..).trans ?_, fun N hN i => Law.calls_mono (Adaptive.Lifting.under_skel up id (c := (!Sum.isLeft ·))
      (a := 0) (w := 1) ?_ ?_ (fun f s k => (plain_kept (o := Sum.isLeft) (o' := Sum.isLeft) _ one f s 1 k).1) _ _ _ _ _ N (caps.2 _)
      (hN _)) (by omega)⟩
  · rw [serve_unit, map_eq_pure_bind, LawfulMonad.bind_assoc]
    exact bind_pure _
  all_goals rintro (z | y) s c <;> first | exact ⟨le_rfl, fun _ => trivial⟩ | exact absurd rfl c | cases c

variable {ρ : Row} {W : World ρ.n} (x : Tests) {Φ : Face (signer ρ W)} (g : (z : Φ.Z) → Φ.V z)
abbrev told (y : Φ.O ⊕ Move ρ W) (t : Model.State ρ W) := fixed g (host (reasons W) x Φ y t)
def said (p : Y (signer ρ W) Why) : Option Why := Hop.eval g (p.run.via Φ.text)
theorem still_text (st : Φ.Steady) (z) : NoDraw (Φ.text z) := Flags.noDraw_of (st.2.2 z)
theorem val_pass (st : Φ.Steady) (y : Move ρ W) {γ τ : Type} (f : y.Reply → γ × τ) (t : Model.State ρ W) (w : γ → Option Why)
    (hw : ∀ r, w (f r).1 = if refuses y r then said g (why W.C y t) else none)
    (F' : (γ × Option Why) × τ → Model.State ρ W → ℝ≥0∞) :
    val (told x g) F' (.ask (.inr y) fun r : y.Reply × Option Why => .ret (((f r.1).1, r.2), (f r.1).2)) t =
      val (Flags.masked x g) (fun r t => F' ((r.1, w r.1), r.2) t) (.ask (.inr y) fun r => .ret (f r)) t := by
  rw [val_ask, val_ask]
  simp only [val_ret]
  refine (congrArg (avg · _) (fixed_tell g (still_text st) (Model.answer x y t) (refuses y) (still_reasons y t) none)).trans ?_
  rw [avg_map]
  exact congrArg _ (funext fun r => by simp only [comp_apply, hw]; rfl)
end Rime.Reasons.Aside
