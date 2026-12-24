import Graupel.Adaptive.Quantum.Proof.StrongAfter.KeysTools
/-! # After influenced keys: openers are drawn late, for any verdict -/
noncomputable section
namespace Graupel.Adaptive.After.Strong
open Classical Finset Function Common Common.Hop Graupel.Falls Graupel.Proof Judge
open Common (onBelow)
open Graupel.Adaptive.After.Steady (message_spent)
open Graupel.Adaptive.Strong (Verdict)
open Graupel.Falls.Wide (Table' Sealed sealRate sealing_follows count_moves side_free)
open Graupel.Falls.Wide.Steady.SealHop (goes_pure)
variable {α : Type} {E : Evaluator} (S : Source) (F : Primitives E) (n N : ℕ) (fin : Verdict E α)
namespace Upper
theorem committed_own (n1 : 1 ≤ n) (a t : ℕ) {c : Commit.Call (Up.seals caps engine) → Bool} (le : ∀ x, (c x).toNat ≤ sealRate a t x)
    (plain : ∀ P κ m o, Law.Plain (fun _ => true) (fin P κ m o) 8) {B : Asking S E α} {m : ℕ} (h : Sends (isOra S) B m) :
    (committed S F n N fin).Own (isOra S) (onBelow c) B (11 * a + (128 * t + 38 * a) * m) := by
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have le' : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have gate (x s) := Still.late le' (fun z => side_free (R := Sealed) (V := Table'.Ans) (sealRate a t) (Table'.gate z)) x s
  unfold committed Steady.committed
  rw [loaded_eq]
  refine laden_own S F n N fin (w := sealRate a t) le a _ n1 (fun k _ _ _ n => k ≤ n) (fun _ _ _ _ _ _ => le_trans)
    (fun _ _ _ _ _ _ l r => r.trans l) (sealing_follows a t ⟨F, n, N, .above κ.table⟩ (κ, 0)).up
    (fun P κ i k s s' w r => (sealing_follows a t P κ).mark (fun _ => none, []) i k s s' w (le_trans (by dsimp only; omega) r))
    (fun P κ => message_spent (sealing_follows a t P κ) (fun _ e => count_moves fun s => gate (.edge e) s) (a := 0) (b := 0)
      (fun _ _ => goes_pure) (fun _ _ => goes_pure) (by dsimp only; omega)) (fun _ => le_rfl)
    (fun _ _ _ _ s' _ r => ?_) plain h
  exact ⟨s', (Nat.le_add_right ..).trans r⟩
end Upper
set_option exponentiation.threshold 600 in
theorem seals : Seals := fun S _ F n N _ fin B n1 _ _ plain v m pos gains sends x e parts signs => by
  intro t
  have r : Commit.eSeed (Up.seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (Up.seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (Up.seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  let κ := (lazy (Sign.Top.dist engine) (Two.Up.start engine) fun _ => none).support_nonempty.some
  have s₀ : (committed S F n N fin).σ := .inl (false, (κ, 0), .start, .start)
  have profile : (committed S F n N fin).Profile (isOra S) Commit.Call.isOra (max · 1) :=
    Steady.committed_profile S F n N true (o := Commit.Call.isOra) fun _ => rfl
  have own : (committed S F n N fin).Own (isOra S) (onBelow Commit.Call.isOra) B (128 * m + 512) :=
    (Pass.owns _ _ _ _ _ _ _ _ _ _ _ B m sends).2.2 _ _ (by omega)
      (Upper.committed_own S F n N fin n1 1 0 (fun y => by cases y <;> simp [sealRate, Commit.Call.isOra]) plain sends)
  have tests : Law.Calls Commit.Call.tests ((committed S F n N fin).run B ()) (128 * m) := by
    have := Pass.sends_layer (L := committed S F n N fin) (Steady.committed_profile S F n N true (o := (!Commit.Call.tests ·)) fun _ => rfl)
      (Upper.committed_own S F n N fin n1 0 1 (fun y => by cases y <;> simp [sealRate, Commit.Call.tests]) plain sends) ()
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
end Graupel.Adaptive.After.Strong
