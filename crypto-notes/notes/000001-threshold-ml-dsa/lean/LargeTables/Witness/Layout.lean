import LargeTables.Witness.Plan

/-! # Each program has a layout of its check -/
noncomputable section
namespace LargeTables.Witness
open Common Finset Function Classical SeedEngine LargeTables.Setting

theorem smul_one_eq_zero {R Λ ι : Type} [CommRing R] [CommRing Λ] [Nontrivial Λ] [Algebra R Λ] (b : Module.Basis ι R Λ) {a : R} (h : a • (1 : Λ) = 0) :
    a = 0 := by
  obtain ⟨i⟩ := b.index_nonempty
  have : a • b i = 0 := by rw [← one_mul (b i), ← smul_mul_assoc, h, zero_mul]
  simpa using congrArg (b.repr · i) this

variable {G : Setting} (P Q : G.Program)
theorem row_relaid {ρ : G.Rg} (y : G.Pts) (z : G.Row ρ) : ((relaid P Q).row y z).length ≤ (P.row y z).length := by
  cases z with
  | guard x i => cases x <;> first | exact le_rfl | simp [Program.row, Program.held]
  | _ => exact le_rfl

/-- The layout: a pair of weights for each row and wire, and an entry for each product. -/
def laid (K L : ℕ) (e : (ρ : G.Rg) → G.Row ρ → G.A) (e' : (ρ : G.Rg) → G.Held ρ × Bool → G.A) : G.Program := { P with
  pair ρ z := (e ρ z, none), scale _ _ := 1, formPair ρ x := (e' ρ x, none), formScale _ _ := 1, blocks _ := List.replicate L 8
  entry ρ z i := 2 + ((Fintype.equivFin (G.Row ρ) z).val * K + i)
  lead ρ n := if h : 2 ≤ n ∧ (n - 2) / K < Fintype.card (G.Row ρ) then some ((Fintype.equivFin (G.Row ρ)).symm ⟨_, h.2⟩, (n - 2) % K) else none
  atX _ := 0, atY _ := 1 }

/-- **Each program has a layout** of its check. The proof takes levels of eight blocks. -/
theorem layoutExists : LayoutExists := by
  intro G P K L h1 hL hc hK
  have e (ρ) : Nonempty (G.Row ρ ↪ G.A) := Embedding.nonempty_of_card_le (hc ρ).1
  have e' (ρ) : Nonempty (G.Held ρ × Bool ↪ G.A) := Embedding.nonempty_of_card_le (by
    rw [Fintype.card_prod, Fintype.card_bool, mul_comm]; exact (hc ρ).2.1)
  let Q := laid P K L (fun ρ => (e ρ).some) fun ρ => (e' ρ).some
  refine ⟨Q, fun ρ => ?_⟩
  have hb : (relaid P Q).blocks ρ = List.replicate L 8 := rfl
  have room := (hc ρ).2.2
  refine ⟨by rw [hb]; simp; omega, by rw [hb]; simpa, by rw [hb]; simp, ?_, fun a w h _ z hz => ?_, fun a w h x hx hz => ?_⟩
  · simp only [Program.Laid, hb, List.prod_replicate]
    refine ⟨show 0 < _ by omega, show 1 < _ by omega, zero_ne_one, by simp [relaid, Q, laid], by simp [relaid, Q, laid],
      fun y z i t ht => ?_⟩
    have hi : i < K := ((List.getElem?_eq_some_iff.1 ht).1.trans_le (row_relaid P Q y z)).trans_le (hK ρ y z)
    have hz := (Fintype.equivFin (G.Row ρ) z).2
    have le : ((Fintype.equivFin (G.Row ρ) z).val + 1) * K ≤ Fintype.card (G.Row ρ) * K := Nat.mul_le_mul_right _ hz
    rw [add_mul, one_mul] at le
    have en : (relaid P Q).entry ρ z i = 2 + ((Fintype.equivFin (G.Row ρ) z).val * K + i) := rfl
    have d : (2 + ((Fintype.equivFin (G.Row ρ) z).val * K + i) - 2) / K = (Fintype.equivFin (G.Row ρ) z).val := by
      rw [Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_div (by omega), Nat.div_eq_of_lt hi, add_zero]
    have m : (2 + ((Fintype.equivFin (G.Row ρ) z).val * K + i) - 2) % K = i := by
      rw [Nat.add_sub_cancel_left, mul_comm, Nat.mul_add_mod, Nat.mod_eq_of_lt hi]
    have l : (relaid P Q).lead ρ ((relaid P Q).entry ρ z i) = some (z, i) := by
      rw [en]
      refine (dif_pos ⟨by omega, by rw [d]; exact hz⟩).trans ?_
      simp only [d, m, Fin.eta, Equiv.symm_apply_apply]
    exact ⟨by rw [en]; omega, by rw [en]; show _ ≠ 0; omega, by rw [en]; show _ ≠ 1; omega, t, by rw [l]; exact ht, rfl⟩
  · have : (univ.filter fun z' => (relaid P Q).pair ρ z' = a) = {z} := eq_singleton_iff_unique_mem.2
      ⟨by simpa, fun z' h' => (e ρ).some.injective (congrArg Prod.fst ((mem_filter.1 h').2.trans hz.symm))⟩
    rw [this, sum_singleton] at h
    exact smul_one_eq_zero (G.kind ρ).coords h
  · have : (univ.filter fun x' => (relaid P Q).Tested x' ∧ (relaid P Q).formPair ρ x' = a) = {x} := eq_singleton_iff_unique_mem.2
      ⟨by simp [hx, hz], fun z' h' => (e' ρ).some.injective (congrArg Prod.fst ((mem_filter.1 h').2.2.trans hz.symm))⟩
    rw [this, sum_singleton] at h
    exact smul_one_eq_zero (G.kind ρ).whole h

end LargeTables.Witness
