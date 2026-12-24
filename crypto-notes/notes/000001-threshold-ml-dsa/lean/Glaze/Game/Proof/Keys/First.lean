import Glaze.Game.Proof.Keys.Write
import Glaze.Game.Proof.Keys.Guess
import Glaze.Game.Proof.Keys.Counts
/-! # From the real game to the game after the write, under keys that are drawn apart -/
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.OnKeys
open Common hiding Vec
open Common.Channels Function Classical
open Finset hiding image
open Moulin.Engine (Setup Face After Crs Piece Top)
open OnWire (limits desk)
open MoulinUnaided (EngineWire.Move EngineWire.Small EngineWire.Whole)
open MoulinUnaided.EngineWire (Suite Wider Handle Input PadInput Pad lines constants strings matrix lawWith_constants)
open MoulinUnaided.EngineWire.Join (mark weight)
open MoulinUnaided.Joined (serve_calls via_calls Cnt)
open scoped ENNReal
variable {G : Setup} {α β : Type} {F : Face G} {Φ : Suite G} [Fintype F.W] [Nonempty F.W] {Ψ : Wider Φ} (Ξ : Widest Ψ)
  (A : Caller F Φ α) (ρ : Moulin.Engine.Rules G) (K : After F α) (pk : F.I → PK) (T : F.I → Table F Φ)
  (pair : K.σ → Fin G.n → Fin G.n → B32) (known : F.I → Fin G.n → Fin G.n → B32)

theorem mapM_congr {Q ι : Type} {R : Q → Type} {f g : ι → Prog Q R β} : ∀ l : List ι, (∀ i ∈ l, f i = g i) → l.mapM f = l.mapM g
  | [], _ => rfl
  | i :: l, h => by rw [List.mapM_cons, List.mapM_cons, h i (by simp), mapM_congr l fun j m => h j (by simp [m])]
theorem layer_congr {p p' : Fin G.n → Fin G.n → B32} (e : ∀ j, ∀ c ∈ G.C, p j c = p' j c) : layer (F := F) Ξ p = layer Ξ p' := by
  have v (i d) : veil (F := F) Ξ p i d = veil Ξ p' i d := by
    unfold veil; congr 2; funext j
    by_cases c : j ∈ G.C
    · dsimp only; rw [if_pos c, if_pos c, e i j c]
    · simp only [if_neg c]
  funext x b
  rcases x with (x | x) | x
  · cases x with
    | start j t =>
      simp only [layer]
      split
      · rw [mapM_congr _ fun c m => by rw [e j c ((mem_sort _).1 m)]]
      · rfl
    | reply => simp only [layer, v]
    | _ => rfl
  all_goals rfl
/-- The game after the write, which names the strings at which the table holds a channel key. -/
def guesser (i : F.I) : Prog (Top F) (Top.Reply F) (Set B32) := do
  let s ← constants; let T ← sample (write pk T i s)
  (fun r => asked r.1.2) <$> (((layered Ξ (known i) A (i, s)).serve (openNet ρ Ψ s) (.init, desk s, (EngineWire.Whole.init (Γ := Φ)).2.2)).serve
    (keeps Ora₆.law) T).serve (underKeys (H := Peers G) Ξ.F) fun _ => none
theorem cnt_parties {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) (s) (x : MoulinUnaided.EngineWire.Op F) (z) :
    Cnt e (MoulinUnaided.EngineWire.parties ρ s x z) (mark (Γ := Φ) (fun y => e (.base y)) false (.inl x)).toNat := by
  cases x with
  | base x => exact Cnt.map _ (.ite (.map _ (.call le_rfl)) trivial)
  | _ => exact MoulinUnaided.JoinedWhole.cnt_parties (Γ := Φ) ρ s hd he _ z
theorem calls_lines {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) (s) (y) (w) :
    Law.Calls (Sum.elim e fun _ => false) (lines Ψ ρ limits s y w) (match y with | .inl (.base x) => e (.base x) | _ => false).toNat := by
  let o : EngineWire.Move F Φ ⊕ EngineWire.Small Φ → Bool | .inl (.base x) => e (.base x) | _ => false
  have := (MoulinUnaided.EngineWire.calls_paddingParts Ψ (o := o) (fun _ _ _ _ _ _ => rfl) y w.1).law
  rw [one_mul] at this
  have none {Q γ : Type} {R : Q → Type} {g : (x : Q) → Prog _ (Two (Top.Reply F) fun _ : Handle G × (Input G Piece Piece ⊕ PadInput G) =>
      (Φ.Tag × Moulin.Engine.Dealt) × Pad) (R x)} (hg : ∀ x, Law.Calls (Sum.elim e fun _ => false) (g x) 0) (p : Prog Q R γ) :
      Law.Calls (Sum.elim e fun _ => false) (p.via g) 0 := via_calls (c := fun _ => false) hg (Prog.Calls.none _ 0).law
  refine Law.calls_map.2 (serve_calls (fun x z => ?_) this _)
  rcases x with x | x
  swap; · exact ⟨le_rfl, fun _ => trivial⟩
  refine Law.calls_map.2 (serve_calls (fun x h => ?_)
    ((MoulinUnaided.JoinedWhole.calls_wiring limits (b := fun y => e (.base y)) (t := false) s.W x z.1).mono ?_).law _)
  · rcases x with (x | x) | x
    · rw [MoulinUnaided.EngineWire.ground]
      exact Law.calls_map.2 (via_calls (c := e) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (cnt_parties ρ hd he s x h.1))
    · refine Law.calls_mono ?_ (Nat.zero_le _)
      cases x with
      | toss x => exact Law.calls_map.2 (serve_calls (c := fun _ => false) (fun _ _ => by exact fun _ _ => trivial) (Prog.Calls.none _ 0).law _)
      | _ => exact Law.calls_map.2 (none (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) _)
    · exact fun _ _ => trivial
  · rcases x with (_ | _ | _ | _ | _ | _ | _) | _ <;> exact le_rfl
attribute [local irreducible] Moulin.Engine.crs matrix each in
theorem cnt_constants {Q : Type} {R : Q → Type} (e : Q → Bool) : Law.Calls e (constants (G := G) : Prog Q R _) 0 := by
  unfold constants Moulin.Engine.draws
  exact Hop.calls_le (n := 0) (m := 0) (via_calls (c := fun _ => false) (fun | .hash _ => trivial | .gauss .. | .pick _ => fun _ _ => trivial)
    (Prog.Calls.none _ 0).law) (fun _ _ _ => trivial) le_rfl
attribute [local irreducible] constants write in
theorem calls_guesser {e : Top F → Bool} (hd : ∀ x l, e (.draw x l) = false) (he : ∀ v x, e (.enter v x) = false) {k}
    (hA : ∀ x, Law.Calls (Sum.elim (fun | .inl (.base x) => e (.base x) | _ => false) fun _ => false) (A x) k) (i) :
    Law.Calls e (guesser Ξ A ρ pk T known i) k := by
  refine Hop.calls_le (n := 0) (m := k) (cnt_constants e) (fun s T _ => ?_) (by omega)
  refine Law.calls_map.2 (serve_calls (c := Sum.elim e fun _ => false) (fun x U => ?_) (serve_calls
    (fun y t => (one_mul (Bool.toNat _) ▸ calls_keeps _ _ y t).law) (serve_calls (fun x w => ?_) (Law.calls_map.2 (serve_calls
      (fun y b => (one_mul (Bool.toNat _) ▸ calls_layer Ξ ⟨fun _ _ _ _ => rfl, fun _ _ _ _ _ _ => rfl, fun _ _ _ _ => rfl⟩ (known i) y b).law) (hA _) _)) _) _) _)
  · rcases x with x | x <;> refine Law.calls_map.2 ?_
    · exact ⟨le_rfl, fun _ => trivial⟩
    · unfold Suite.lookup
      cases U x.1
      exacts [fun _ _ => trivial, trivial]
  · rcases x with x | z | y
    · exact via_calls (by rintro (_ | _) <;> exact ⟨le_rfl, fun _ => trivial⟩) (calls_lines ρ hd he s x w)
    all_goals exact ⟨le_rfl, fun _ => trivial⟩
/-- A pair of honest parties whose key is named, or is the key of another such pair. -/
def Shown (p : Fin G.n → Fin G.n → B32) (h : ℕ) (S : Set B32) : Prop :=
  ∃ i ∉ G.C, ∃ j ∉ G.C, i < j ∧ (S.encard ≤ h ∧ p i j ∈ S ∨ ∃ i' ∉ G.C, ∃ j' ∉ G.C, i' < j' ∧ (i, j) ≠ (i', j') ∧ p i j = p i' j')
theorem asked_written (T : Table F Φ) (pk g sd W) : asked (written T pk g sd W) = asked T := rfl
theorem written_tied (p) (T : Table F Φ) (e : Tab K.V) : Tied K p (T, e) (T, fun _ => none, e) ∨ Met p T := by
  by_cases m : Met p T
  · exact .inr m
  · exact .inl ⟨fun _ _ => rfl, fun h f => not_not.1 fun c => m ⟨h, f, c⟩, rfl⟩
/-- After the write, on one deal. -/
theorem after_le (hon : HonestPairs) {h : ℕ} (calls : ∀ x, (A x).Calls Sum.isRight h) (s : Crs G) (y : F.I × K.σ) (e : Tab K.V)
    (even : ∀ j, ∀ c ∈ G.C, pair y.2 j c = known y.1 j c) (T : Table F Φ) (few : (asked T).encard ≤ h) :
    mean (lawWith (fromTable Ξ K (pair y.2)) (play Ξ (pair y.2) A ρ K s y) (T, e)) (fun r => ind r.1) ≤
      mean (lawWith (apart Ξ K) (play Ξ (known y.1) A ρ K s y) (T, fun _ => none, e)) (fun r => ind r.1) +
      mean (lawWith (under (high Ξ K) (openNet ρ Ψ s)) (layered Ξ (known y.1) A (y.1, s))
        ((.init, desk s, (EngineWire.Whole.init (Γ := Φ)).2.2), T, fun _ => none, y.2, e))
        fun r => ind (Shown (pair y.2) (2 * h + G.n ^ 2) (asked r.2.2.1)) := by
  have eq : play Ξ (pair y.2) A ρ K s y = play Ξ (known y.1) A ρ K s y := by simp only [play, layered, layer_congr Ξ even]
  by_cases inj : ∀ h h' : Peers G, Paired h → Paired h' → pair y.2 h.1 h.2 = pair y.2 h'.1 h'.2 → h = h'
  swap
  · push Not at inj
    obtain ⟨a, b, fa, fb, c, n⟩ := inj
    exact (mean_ind_le_one _ _).trans (le_add_left (le_mean _ fun r _ =>
      (ind_pos ⟨a.1, fa.1, a.2, fa.2.1, fa.2.2, .inr ⟨b.1, fb.1, b.2, fb.2.1, fb.2.2, n, c⟩⟩).ge))
  rw [eq]
  refine (keys_le Ξ K _ inj _ (hon G α F Φ Ψ Ξ _ A ρ K s y) _ _ (written_tied K _ T e)).trans ((mean_ind_or_le ..).trans (add_le_add_right ?_ _))
  rw [play, mean_lawWith_seq]
  refine le_of_eq_of_le (b := mean _ fun r => ind (Met (pair y.2) r.2.1)) (mean_congr _ fun ⟨⟨a, t⟩, T, U, e⟩ _ => ?_) ?_
  · dsimp only; rw [mean_lawWith_map, apart_left, mean_map]; exact mean_const _ (ind (Met (pair y.2) T))
  rw [mean_over Ξ ρ K s _ _ _ _ _ _ fun T => ind (Met (pair y.2) T)]
  refine mean_mono _ fun r hr => ind_mono fun ⟨a, f, m⟩ => ⟨a.1, f.1, a.2, f.2.1, f.2.2, .inl ⟨?_, m⟩⟩
  exact (asked_few Ξ _ A ρ K s (calls _) _ _ _ _ _ few r hr).trans_eq (by rw [two_mul])
theorem keys_left {O H X Y κ σ : Type} {RO : O → Type} [Fintype κ] [Nonempty κ] (E : (z : O) → σ → PMF (RO z × σ)) (f : κ → X → Y) (p : Prog O RO β)
    (U : H → Option κ) (e : σ) : lawWith (under E (underKeys f)) (p.via fun y => .ask (.inl y) .ret) (U, e) =
      (lawWith E p e).map fun r => (r.1, U, r.2) := by
  rw [lawWith_via, ← lawWith_abs (h := E) (fun e => (U, e)) fun x e => ?_]
  refine .symm ((lawWith_call _ (Sum.inl x) _).trans ?_)
  simp only [under, underKeys, lawWith_map, lawWith_call, PMF.map_comp]; rfl
attribute [local irreducible] constants matrix strings play layered in
/-- **The write and the channel keys.** -/
theorem first_le (hon : HonestPairs) (hG : G.Ok) (inj : Injective G.point) {h : ℕ} (calls : ∀ x, (A x).Calls Sum.isRight h)
    (few : ∀ i, {z | T i z ≠ none}.encard ≤ h) (even : Leaves (fun y => ∀ j, ∀ c ∈ G.C, pair y.2 j c = known y.1 j c) K.init) :
    (Env.random K.ν).Pr (real Ξ A ρ K pk T pair) ≤
      (Env.random K.ν).Pr (Prod.fst <$> (openGame Ξ A ρ K pk T known).serve (underKeys Ξ.F) fun _ => none) +
      ((Env.random K.ν).Pr ((fun y => T y.1 (.group (pk y.1)) ≠ none) <$> K.init) + 2 * h / 2 ^ 512) + (Env.random K.ν).Pr (do
        let y ← K.init; let S ← (guesser Ξ A ρ pk T known y.1).serve K.around y.2
        pure (Shown (pair y.2) (2 * h + G.n ^ 2) S.1)) := by
  have p (x : Prog K.Z K.V Prop) : (Env.random K.ν).Pr x = (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1).toReal := by
    rw [Env.pr_eq_mean]; exact congrArg _ (mean_pure ..)
  have fin (x : Prog K.Z K.V Prop) : (mean (lawWith (ro K.ν) x fun _ => none) fun r => ind r.1) ≠ ⊤ := mean_ind_ne_top _ _
  have f2 : (2 * h / 2 ^ 512 : ℝ≥0∞) ≠ ⊤ := ENNReal.div_ne_top (by finiteness) (by positivity)
  have e2 : (2 * h / 2 ^ 512 : ℝ) = (2 * h / 2 ^ 512 : ℝ≥0∞).toReal := by
    simp only [ENNReal.toReal_div, ENNReal.toReal_mul, ENNReal.toReal_pow, ENNReal.toReal_natCast, ENNReal.toReal_ofNat]
  rw [p, p, p, p, e2, ← ENNReal.toReal_add (fin _) f2, ← ENNReal.toReal_add (fin _) (ENNReal.add_ne_top.2 ⟨fin _, f2⟩)]
  refine toReal_le_add (ENNReal.add_ne_top.2 ⟨fin _, ENNReal.add_ne_top.2 ⟨fin _, f2⟩⟩) (fin _) ?_
  let I := lawWith (ro K.ν) K.init fun _ => none
  let win (y : (F.I × K.σ) × Tab K.V) (s : Crs G) := mean (write pk T y.1.1 s) fun T =>
    mean (lawWith (apart Ξ K) (play Ξ (known y.1.1) A ρ K s y.1) (T, fun _ => none, y.2)) fun r => ind r.1
  let bad (y : (F.I × K.σ) × Tab K.V) (s : Crs G) := mean (write pk T y.1.1 s) fun T =>
    mean (lawWith (under (high Ξ K) (openNet ρ Ψ s)) (layered Ξ (known y.1.1) A (y.1.1, s))
      ((.init, desk s, (EngineWire.Whole.init (Γ := Φ)).2.2), T, fun _ => none, y.1.2, y.2))
      fun r => ind (Shown (pair y.1.2) (2 * h + G.n ^ 2) (asked r.2.2.1))
  have e₁ : mean (lawWith (ro K.ν) (Prod.fst <$> (openGame Ξ A ρ K pk T known).serve (underKeys Ξ.F) fun _ => none) fun _ => none) (fun r => ind r.1) =
      mean I fun y => mean strings (win y) := by
    rw [mean_comm, mean_lawWith_map, mean_lawWith_serve, openGame, mean_lawWith_seq, lawWith_constants, mean_map]
    refine mean_congr _ fun s _ => ?_
    rw [mean_lawWith_seq, keys_left, mean_map]
    refine mean_congr _ fun y _ => ?_
    rw [mean_lawWith_sample_seq]
    refine mean_congr _ fun T _ => ?_
    rw [mean_lawWith_map]
    exact (mean_lawWith_serve (ro K.ν) (underKeys Ξ.F) _ _ _ fun r => ind r.1.1.1).symm.trans (mean_apart Ξ K ..)
  have e₂ : mean (lawWith (ro K.ν) (K.init >>= fun y => (guesser Ξ A ρ pk T known y.1).serve K.around y.2 >>= fun S =>
      pure (Shown (pair y.2) (2 * h + G.n ^ 2) S.1)) fun _ => none) (fun r => ind r.1) = mean I fun y => mean strings (bad y) := by
    rw [mean_lawWith_seq]
    refine mean_congr _ fun y _ => ?_
    rw [mean_lawWith_seq, mean_lawWith_serve, guesser, mean_lawWith_seq, lawWith_constants, mean_map]
    refine mean_congr _ fun s _ => ?_
    rw [mean_lawWith_sample_seq]
    refine mean_congr _ fun T _ => ?_
    rw [mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, mean_lawWith_serve]
    exact mean_congr _ fun r _ => mean_pure ..
  have sum (a b d : (F.I × K.σ) × Tab K.V → ℝ≥0∞) (c) : mean I a + (mean I b + c) + mean I d = mean I fun y => a y + (b y + c) + d y := by
    rw [mean_add, mean_add, mean_add_const]
  rw [e₁, e₂, mean_lawWith_map, sum, real, mean_lawWith_seq, lawWith_constants, mean_map]
  simp only [mean_lawWith_seq]
  rw [mean_comm]
  refine mean_mono _ fun y hy => ?_
  by_cases new : T y.1.1 (.group (pk y.1.1)) = none
  swap
  · exact (mean_le_one _ fun _ => mean_ind_le_one _ _).trans (le_add_right (le_add_left (le_add_right (ind_pos new).ge)))
  rw [add_right_comm, ← mean_add, ← strings_again inj hG fun s => win y s + bad y s]
  refine le_trans ?_ (add_le_add_right le_add_self _)
  rw [← mean_add_const]
  refine mean_mono _ fun s _ => ?_
  rw [mean_lawWith_map, mean_lawWith_serve]
  refine (write_le _ _ _ _ (few _) new _ _ fun _ => ind_le_one _).trans (add_le_add_left (mean_mono _ fun W _ => ?_) _)
  simp only [win, bad, write, ← mean_add, mean_bind', mean_pure']
  refine mean_mono _ fun g _ => mean_mono _ fun sd _ => ?_
  refine (mean_fromTable Ξ K _ _ _ _ ind).trans_le (after_le Ξ A ρ K pair known hon calls _ _ _ (lawWith_leaves even _ y hy) _ ?_)
  exact (Set.encard_le_encard_of_injOn (f := Ora₆.pair) (fun _ m => m) fun _ _ _ _ => Ora₆.pair.inj).trans (few _)

end Glaze.Game.OnKeys
