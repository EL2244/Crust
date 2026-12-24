import Graupel.Adaptive.Quantum.Proof.Strong.KeysTools
/-! # Openers are drawn late, for any verdict -/
noncomputable section
namespace Graupel.Falls.Wide.Steady.Ended
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Judge
open Common (onBelow)
open Graupel.Adaptive.Strong (Verdict Asker)
open SealHop (goes_pure)
variable {α : Type} {E : Evaluator} (F : Primitives E) (n N : ℕ) (fin : Verdict E α) (B : Asker E α)
theorem committed_own (a t : ℕ) {c : Commit.Call (seals caps engine) → Bool} (le : ∀ x, (c x).toNat ≤ sealRate a t x) 
    (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) {m : ℕ}
    (h : Sends Call.isOra B m) : (Strong.committed F n N fin).Own Call.isOra (onBelow c) B (11 * a + (128 * t + 38 * a) * m) := by
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have le' : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have gate (x s) := Still.late le' (fun z => side_free (R := Sealed) (V := Table'.Ans) (sealRate a t) (Table'.gate z)) x s
  refine vault_own F n N fin (w := Whole.sided (sealRate a t) 0) (by rintro (x | z); exacts [le x, le_rfl]) ⟨a, a, 0, t, 6 * a, 0, 0⟩ _
    (sealing_follows a t ⟨F, n, N, .above κ.table⟩ (κ, 0)).up (sealing_follows a t) (fun _ _ _ e => ?_)
    (a := 0) (b := 0) (fun _ _ _ => ?_) (fun _ _ _ => ?_) (by dsimp only; omega) (fun _ => le_rfl) plain h
  exacts [count_moves fun s => gate (.edge e) s, goes_pure, goes_pure]
end Graupel.Falls.Wide.Steady.Ended
namespace Graupel.Adaptive.Strong
open Common Common.Hop Graupel.Falls Graupel.Falls.Wide Graupel.Proof
set_option exponentiation.threshold 600 in
theorem seals : Seals := fun _ F n N _ fin B _ _ _ plain v m pos gains sends x e parts signs => by
  intro t
  have r : Commit.eSeed (Up.seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (Up.seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (Up.seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (committed F n N fin).σ := ((κ, 0), .start, .start, 0)
  have profile : (committed F n N fin).Profile Wide.Call.isOra Commit.Call.isOra (max · 1) := Wide.Steady.SealHop.committed_profile F n N true (o := Commit.Call.isOra) fun _ => rfl
  have own : (committed F n N fin).Own Wide.Call.isOra (onBelow Commit.Call.isOra) B (128 * m + 512) :=
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B m sends).2.2 _ _ (by omega)
      (Wide.Steady.Ended.committed_own F n N fin B 1 0 (fun y => by cases y <;> simp [sealRate, Commit.Call.isOra]) plain sends)
  have tests : Law.Calls Commit.Call.tests ((committed F n N fin).run B ()) (128 * m) := by
    have := Pass.sends_layer (L := committed F n N fin) (Wide.Steady.SealHop.committed_profile F n N true (o := (!Commit.Call.tests ·)) fun _ => rfl)
      (Wide.Steady.Ended.committed_own F n N fin B 0 1 (fun y => by cases y <;> simp [sealRate, Commit.Call.tests]) plain sends) ()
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
end Graupel.Adaptive.Strong
