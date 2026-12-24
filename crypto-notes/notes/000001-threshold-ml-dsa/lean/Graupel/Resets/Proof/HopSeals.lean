import Graupel.Adaptive.Whole.Proof.HopSeals
import Graupel.Resets.Proof.HopTools
/-! # Graupel under copies: openers are drawn late -/
noncomputable section
namespace Graupel.Resets.Wide
open Graupel.Falls.Wide (Table' Table'.Ans Table'.law side_free count_still sealRate seal_terms)
open Classical Finset Function Common Common.Hop Graupel.Adaptive Graupel.Proof Graupel.Falls Judge
variable {E : Evaluator}

attribute [local irreducible] Gate.State.send in
theorem sealing_follows (a t : ℕ) (P : Setting E) (κ : Dealt) : Follows (countJudge (Whole.sided (sealRate a t) 0)) (sealing P κ) (sealing P κ)
    (fun k _ _ _ n => k ≤ n) ⟨a, a, 0, t, 6 * a, 0, 0, 0⟩ := by
  have le : ∀ k k' n : ℕ, k ≤ k' → k' ≤ n → k ≤ n := fun _ _ _ => le_trans
  have below (x) : (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) (sealRate a t x) (box x) (box x) :=
    fun k n r => Spent.mono (still_count (φ := 0) (Whole.costs_call (R := Two Sealed Table'.Ans) (w := Whole.sided (sealRate a t) 0)
      (Sum.inl x) le_rfl) k n ((Nat.zero_add _).trans_le r)) fun _ _ ⟨b, e⟩ => ⟨b, e.1, (Nat.zero_add _).symm.trans_le e.2⟩
  have cell (z : Table') := side_free (R := Sealed) (V := Table'.Ans) (sealRate a t) z
  have gate (x s) := still_late le (fun z => cell (.gate z)) x s
  have place (z) := cell (.place z)
  have pad (z) := cell (.pad z)
  have more {α : Type} {p : Prog _ (Two Sealed Table'.Ans) α} {c} (h : (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) 0 p p) :
      (countJudge (Whole.sided (sealRate a t) 0)).Still (· ≤ ·) c p p := h.mono le (Nat.zero_le _)
  exact {
    less := fun _ _ _ _ _ _ => le_trans, low := le_rfl, low' := Nat.zero_le _, low'' := Nat.zero_le _
    up := fun _ _ _ z => below (.ora (.inl z))
    commit := fun _ _ _ st o => below (.ora (.inr (st, o))), coin := fun _ _ _ _ => count_moves fun _ => (cell _).map _
    gate := fun _ _ _ _ _ _ _ => count_still ((gate _ _).map _)
    lot := fun _ h _ _ => count_moves fun _ => more ((below (.lot h _ _)).map _)
    fix := fun _ h _ => count_moves fun _ => more ((still_veiled le P κ place pad _).bind (c' := 0) fun _ => (below (.lot h _ _)).map _)
    bare := fun _ h _ _ => count_moves fun _ => more ((below (.opens h)).map _)
    «unseal» := fun _ h _ => count_moves fun _ => more ((below (.opens h)).map _)
    test := fun _ st d o => count_moves fun _ => (below (.test st d o)).map _
    settle := fun _ _ _ => count_goes fun _ => .pure le _, free := fun _ _ _ _ _ => count_goes fun _ => (gate _ _).map _
    emit := fun _ i _ W => count_moves fun s => more (gate (sending P i W 0) s)
    tell := fun _ _ => count_moves fun _ => more ((still_telling le P κ place pad _).map _)
    close := fun _ _ _ _ => count_moves fun _ => (still_closing le P κ place pad (fun z => below (.ora (.inl z))) _ _ _).map _
    grow := fun _ _ _ _ _ _ r => r, frees := rfl }
variable (F : Primitives E) (n N : ℕ) (C : Finset Party) (rel : Bool) {B : Caller E} {q m : ℕ}
  (h : ∀ i, Law.Calls Call.isOra (B i) q) (h' : Sends Call.isOra B m)
include h h' in
theorem seal_costs (a t : ℕ) : Whole.Costs (sealRate a t) ((committed F n N C rel).run B ()) (11 * a + (a * q + (128 * t + 38 * a) * m)) :=
  vault_costs F n N C rel _ _ (sealing_follows a t (setting F n N C .some) .some).up
    (sealing_follows a t) (fun _ => le_rfl) fun i => (costs_of_two (h i) (h' i)).weaken (fun x => by
      unfold Rates.of; split_ifs <;> dsimp only <;> omega) le_rfl
set_option exponentiation.threshold 600 in
theorem seals' : Seals := fun _ F n N C rel B _ _ _ q m h h' => by
  have r : Commit.eSeed (seals caps engine) = 2 ^ 64 / 2 ^ 384 := by simp [Commit.eSeed, caps]; norm_num
  have r' : Commit.eSeal (seals caps engine) = 2 ^ 64 / 2 ^ 512 := by simp [Commit.eSeal, caps]; norm_num
  have c : (Fintype.card (Commit.Handle (seals caps engine)) : ℝ) = 2 ^ 67 := by
    rw [Fintype.card_prod, Fintype.card_fin, Fintype.card_option, Fintype.card_fin]; norm_num [caps]
  obtain ⟨a, b, e, l⟩ := seal_terms q m
  have ora : Law.Calls Commit.Call.isOra ((committed F n N C rel).run B ()) (q + 38 * m + 11) :=
    Law.calls_mono ((seal_costs F n N C rel h h' 1 0).calls fun x => by cases x <;> simp [sealRate, Commit.Call.isOra]) (by omega)
  have tests : Law.Calls Commit.Call.tests ((committed F n N C rel).run B ()) (128 * m) :=
    Law.calls_mono ((seal_costs F n N C rel h h' 0 1).calls fun x => by cases x <;> simp [sealRate, Commit.Call.tests]) (by omega)
  have gains := (Pass.meets _ _ _ _ _).1 ((committed F n N C rel).run B) _ fun _ => ora
  have near := Commit.bound _ _ _ _ _ _ tests gains ((Commit.parted _ _ _ _ _).1 _ _ gains) (r ▸ a) le_rfl b
  rw [r, r', Commit.twoSeeds, Commit.twoSeals, c, add_zero] at near
  exact (near_zero near (add_nonneg (chance_nonneg ..) e)).trans (add_le_add le_rfl l)
end Graupel.Resets.Wide
