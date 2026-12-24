import Graupel.Adaptive.Quantum.Proof.Tools
/-! # Openers are drawn late, for a caller with gains -/
noncomputable section
namespace Graupel.Falls.Wide.Steady
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open Common (onBelow)
variable {Q Z σ : Type} {R : Q → Type} {V : Z → Type} {E : Evaluator} (F : Primitives E) (n N : ℕ) (rel : Bool)

namespace SealHop
theorem weigh_gate {o : Q → Bool} {k c : ℕ} {cell : Gate.Cell → Prog (Q ⊕ Z) (Two R V) Opener} (h : ∀ z, Weigh o k (cell z) c)
    (s : Gate.State) (d i κ a) : Weigh o k (s.ask cell d i κ a) c :=
  weigh_ite (weigh_elim (h _) fun _ => trivial) (h _)
theorem weigh_shown {o : Q → Bool} {k c : ℕ} {pad : Edge → Prog (Q ⊕ Table') (Two R Table'.Ans) Pads} (h : ∀ z, Weigh o k (pad z) c)
    (l : 1 ≤ c) (v κ x) : Weigh o k (shownBy pad v κ x) c := by
  cases x; exacts [weigh_map _ (h _), trivial, weigh_cell l]
theorem goes_pure {Q' σ' : Type} {R' : Q' → Type} {j : Judge R R'} {Rel : ℕ → View → σ → σ' → j.W → Prop} {v} :
    Goes j Rel v 0 pure pure := fun _ _ _ _ r => j.ret r
/-- An oracle call costs one call of the box's oracles or one private call. -/
theorem committed_profile {o : Commit.Call (seals caps engine) → Bool} (h : ∀ z, o (.ora z)) :
    (committed F n N rel).Profile Call.isOra o (max · 1) :=
  vault_profile F n N rel fun P m s v z _ => weigh_oracle P m (fun _ => weigh_below (h _) (le_max_left ..))
    (fun _ _ => weigh_below (h _) (le_max_left ..)) (fun _ => weigh_cell (le_max_right ..))
    (weigh_gate (cell := fun z => table (.gate z)) (fun _ => weigh_cell (le_max_right ..)) s) (fun _ _ => weigh_cell (le_max_right ..))
    (weigh_shown (pad := fun z => table (.pad z)) (fun _ => weigh_cell (le_max_right ..)) (le_max_right ..) v) z
theorem committed_own (a t : ℕ) {c : Commit.Call (seals caps engine) → Bool} (le : ∀ x, (c x).toNat ≤ sealRate a t x) {B : Caller E} {m : ℕ}
    (h : Sends Call.isOra B m) : (committed F n N rel).Own Call.isOra (onBelow c) B (11 * a + (128 * t + 38 * a) * m) := by
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have le' : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have gate (x s) := Still.late le' (fun z => side_free (R := Sealed) (V := Table'.Ans) (sealRate a t) (Table'.gate z)) x s
  refine vault_own F n N rel (w := Whole.sided (sealRate a t) 0) (by rintro (x | z); exacts [le x, le_rfl]) ⟨a, a, 0, t, 6 * a, 0, 0⟩ _
    (sealing_follows a t ⟨F, n, N, .above κ.table⟩ (κ, 0)).up (sealing_follows a t) (fun _ _ _ e => ?_)
    (a := 0) (b := 0) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (by dsimp only; omega) (fun _ => le_rfl) h
  exacts [count_moves fun s => gate (.edge e) s, goes_pure, goes_pure]
end SealHop
open SealHop in
set_option exponentiation.threshold 600 in
theorem seals' : Seals := fun _ F n N rel B _ _ _ v m pos gains sends x e parts signs => by
  intro t
  have r : Commit.eSeed (seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (committed F n N rel).σ := ((κ, 0), .start, .start, 0)
  have profile := committed_profile F n N rel (o := Commit.Call.isOra) fun _ => rfl
  have own : (committed F n N rel).Own Call.isOra (onBelow Commit.Call.isOra) B (128 * m + 512) :=
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B m sends).2.2 _ _ (by omega)
      (committed_own F n N rel 1 0 (fun y => by cases y <;> simp [sealRate, Commit.Call.isOra]) sends)
  have tests : Law.Calls Commit.Call.tests ((committed F n N rel).run B ()) (128 * m) := by
    have := Pass.sends_layer (committed_profile F n N rel (o := (!Commit.Call.tests ·)) fun _ => rfl)
      (committed_own F n N rel 0 1 (fun y => by cases y <;> simp [sealRate, Commit.Call.tests]) sends) ()
    simpa only [Bool.not_not, mul_zero, mul_one, add_zero, zero_add] using this
  have sum : 128 * m + 1 * (128 * m + 512) = t := by simp only [t]; omega
  have near := Commit.bound _ _ _ _ _ _ tests (Pass.bounds_layer s₀ profile own gains)
    ((Commit.parted _ _ _ _ _).2.2 _ _ _ _ _ _ _ _ _ _ _ ⟨s₀⟩ profile own parts) (pos _ _ 0 _ (by rw [r]; positivity)).2.2.2
    (signs _ _).1 (signs _ _).2
  simp only [Gains.under, max_self, sum] at near
  rw [r, r', Commit.twoSeeds, Commit.twoSeals, c] at near
  refine near.mono le_rfl ?_
  have m0 : (0 : ℝ) ≤ m := m.cast_nonneg
  have : (t : ℝ) = 2 ^ 8 * (m + 2) := by simp only [t]; push_cast; ring
  rw [this]; push_cast
  linarith
end Graupel.Falls.Wide.Steady
