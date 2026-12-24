import Graupel.Adaptive.Quantum.Proof.After.Tools
/-! # After influenced keys: openers are drawn late, for a caller with gains -/
noncomputable section
namespace Graupel.Adaptive.After.Steady
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Common (onBelow)
open Graupel.Falls.Wide (Table' Sealed Dealt sealRate sealing_follows count_moves side_free)
open Graupel.Falls.Wide.Steady (weigh_oracle weigh_cell)
open Graupel.Falls.Wide.Steady.SealHop (weigh_gate weigh_shown goes_pure)
variable {E : Evaluator} (S : Source) (F : Primitives E) (n N : ℕ) (rel : Bool)

/-- An oracle call costs one call of the box's oracles or one private call. -/
theorem committed_profile {o : Commit.Call (Up.seals caps engine) → Bool} (h : ∀ z, o (.ora z)) :
    (committed S F n N rel).Profile (isOra S) o (max · 1) :=
  loaded_profile S F n N rel fun P m s v z _ => weigh_oracle P m (fun _ => Wide.Steady.weigh_below (h _) (le_max_left ..))
    (fun _ _ => Wide.Steady.weigh_below (h _) (le_max_left ..)) (fun _ => weigh_cell (le_max_right ..))
    (weigh_gate (cell := fun z => Wide.table (.gate z)) (fun _ => weigh_cell (le_max_right ..)) s) (fun _ _ => weigh_cell (le_max_right ..))
    (weigh_shown (pad := fun z => Wide.table (.pad z)) (fun _ => weigh_cell (le_max_right ..)) (le_max_right ..) v) z
theorem committed_own (n1 : 1 ≤ n) (a t : ℕ) {c : Commit.Call (Up.seals caps engine) → Bool} (le : ∀ x, (c x).toNat ≤ sealRate a t x)
    {B : Asker S E} {m : ℕ} (h : Sends (isOra S) B m) :
    (committed S F n N rel).Own (isOra S) (onBelow c) B (11 * a + (128 * t + 38 * a) * m) := by
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have le' : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have gate (x s) := Still.late le' (fun z => side_free (R := Sealed) (V := Table'.Ans) (sealRate a t) (Table'.gate z)) x s
  refine loaded_own S F n N rel (w := sealRate a t) le a _ n1 (fun k _ _ _ n => k ≤ n) (fun _ _ _ _ _ _ => le_trans)
    (fun _ _ _ _ _ _ l r => r.trans l) (sealing_follows a t ⟨F, n, N, .above κ.table⟩ (κ, 0)).up
    (fun P κ i k s s' w r => (sealing_follows a t P κ).mark (fun _ => none, []) i k s s' w (le_trans (by dsimp only; omega) r))
    (fun P κ => message_spent (sealing_follows a t P κ) (fun _ e => count_moves fun s => gate (.edge e) s) (a := 0) (b := 0)
      (fun _ _ => goes_pure) (fun _ _ => goes_pure) (by dsimp only; omega)) (fun _ => le_rfl)
    (fun _ _ _ _ s' _ r => ?_) h
  exact ⟨s', (Nat.le_add_right ..).trans r⟩
set_option exponentiation.threshold 600 in
theorem seals_le : Seals := fun S _ F n N rel B n1 _ _ v m pos gains sends x e parts signs => by
  intro t
  have r : Commit.eSeed (Up.seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (Up.seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (Up.seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (committed S F n N rel).σ := .inl (false, (κ, 0), .start, .start)
  have profile := committed_profile S F n N rel (o := Commit.Call.isOra) fun _ => rfl
  have own : (committed S F n N rel).Own (isOra S) (onBelow Commit.Call.isOra) B (128 * m + 512) :=
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B m sends).2.2 _ _ (by omega)
      (committed_own S F n N rel n1 1 0 (fun y => by cases y <;> simp [sealRate, Commit.Call.isOra]) sends)
  have tests : Law.Calls Commit.Call.tests ((committed S F n N rel).run B ()) (128 * m) := by
    have := Pass.sends_layer (committed_profile S F n N rel (o := (!Commit.Call.tests ·)) fun _ => rfl)
      (committed_own S F n N rel n1 0 1 (fun y => by cases y <;> simp [sealRate, Commit.Call.tests]) sends) ()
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
end Graupel.Adaptive.After.Steady
