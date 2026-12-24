import Rime.Mldsa87.Proof.Figures.Bridge
import Rime.Mldsa87.Proof.Lemmas.Part3HintFresh
import Rime.Mldsa87.Proof.Lemmas.Spec
open Rime.Lemmas.GaussianHints Rime.Mldsa87 Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Lemmas.OneRound.Lat
open Classical Finset Rime.Mldsa87
open Common (Vec Fq modq q)
open Rime.Lemmas.GaussianHints (Y80 actA FreshA)
open Rime.Lemmas.GadgetBinding.Fresh (nq nq_sub mem_ternary)

theorem near_of_high (x x' : Fq) (t : ZMod (2 ^ 16))
    (h : (((((x.val * 2 ^ 16 + q / 2) / q : ℕ) + t).val / 4096 : ℕ) : ZMod 16) =
      (((((x'.val * 2 ^ 16 + q / 2) / q : ℕ) + t).val / 4096 : ℕ) : ZMod 16)) : nq (x - x') ≤ 2 * 261888 + 512 := by
  rw [ZMod.natCast_eq_natCast_iff', ZMod.val_add, ZMod.val_add, ZMod.val_natCast, ZMod.val_natCast] at h
  have hx : x.val < 8380417 := x.val_lt
  have hx' : x'.val < 8380417 := x'.val_lt
  rw [nq_sub]
  generalize x.val = a at *
  generalize x'.val = a' at *
  generalize t.val = s at *
  simp only [q] at h
  obtain ⟨f, hf⟩ : ∃ f, f = (a * 2 ^ 16 + 8380417 / 2) / 8380417 := ⟨_, rfl⟩
  obtain ⟨f', hf'⟩ : ∃ f', f' = (a' * 2 ^ 16 + 8380417 / 2) / 8380417 := ⟨_, rfl⟩
  rw [← hf, ← hf'] at h
  have b : f ≤ 65536 ∧ f' ≤ 65536 := by omega
  have d : (f ≤ f' + 4095 ∧ f' ≤ f + 4095) ∨ f' + 61441 ≤ f ∨ f + 61441 ≤ f' := by omega
  have e : (a ≤ a' + 524288 ∧ a' ≤ a + 524288) ∨ a' + 7856129 ≤ a ∨ a + 7856129 ≤ a' := by omega
  clear h hf hf' b d
  have m : ((a : ℤ) - a') % 8380417 = if a' ≤ a then (a : ℤ) - a' else (a : ℤ) - a' + 8380417 := by
    split_ifs
    · exact Int.emod_eq_of_lt (by omega) (by omega)
    · rw [← Int.add_emod_right]; exact Int.emod_eq_of_lt (by omega) (by omega)
  simp only [Mldsa.normq, Mldsa.modpm, Mldsa.q, m]
  rw [abs_le]
  split_ifs <;> omega

attribute [local irreducible] GadgetBinding.Fresh.ternary in
theorem mem_Y80 {z : Fin 7 × Fin 256 → ℤ} : z ∈ Y80 ↔ (∀ i, z i = -1 ∨ z i = 0 ∨ z i = 1) ∧ #{i | z i ≠ 0} = 80 := by
  unfold Y80; exact mem_ternary
attribute [local irreducible] Y80
def flat (y : Offsets) : Fin 7 × Fin 256 → ℤ := fun p => y.vec (finProdFinEquiv p)
theorem flat_mem (y : Offsets) : flat y ∈ Y80 := by
  refine mem_Y80.2 ⟨fun p => ?_, Eq.trans ?_ y.2⟩
  · unfold flat Offsets.vec; cases y.1 (finProdFinEquiv p) <;> simp
  · refine card_equiv finProdFinEquiv fun p => ?_
    rw [mem_filter, mem_filter]
    simp only [mem_univ, true_and, flat, Offsets.vec]
    cases y.1 (finProdFinEquiv p) <;> simp
theorem flat_inj {y y' : Offsets} (h : flat y = flat y') : y = y' := by
  refine Subtype.ext (funext fun i => ?_)
  have := congrFun h (finProdFinEquiv.symm i)
  simp only [flat, Offsets.vec, Equiv.apply_symm_apply] at this
  revert this
  cases y.1 i <;> cases y'.1 i <;> simp
theorem flat_onto {z : Fin 7 × Fin 256 → ℤ} (hz : z ∈ Y80) : ∃ y, flat y = z := by
  obtain ⟨h1, h2⟩ := mem_Y80.1 hz
  refine ⟨⟨fun i => SignType.sign (z (finProdFinEquiv.symm i)), Eq.trans ?_ h2⟩, funext fun p => ?_⟩
  · exact card_equiv finProdFinEquiv.symm fun i => by simp
  · simp only [flat, Offsets.vec, Equiv.symm_apply_apply]
    rcases h1 p with h | h | h <;> simp [h]
theorem act_flat (A : Mat) (y : Offsets) : actA A (flat y) = vq (A.app (modq y.vec)) := by
  have h := vq_image A (y.vec, 0)
  have z : modq (0 : Vec 8 ℤ) = 0 := funext fun _ => Int.cast_zero
  unfold Mldsa87.image at h
  rw [abar, Ring.Abar_apply, z, add_zero] at h
  rw [h]
  funext p
  simp [actA, flat]
theorem card_le_of_onto {α β : Type} [Fintype α] (s : Finset β) (f : α → β) (h : ∀ z ∈ s, ∃ y, f y = z) :
    #s ≤ Fintype.card α :=
  (card_le_card fun z hz => let ⟨y, hy⟩ := h z hz; mem_image.2 ⟨y, mem_univ _, hy⟩).trans (card_image_le (s := univ))
theorem filter_le {α κ : Type} [Fintype α] [Fintype κ] (P : α → Prop) [DecidablePred P] (f : α → κ)
    (h : ∀ y y', P y → P y' → f y = f y' → y = y') : #(univ.filter P) ≤ Fintype.card κ :=
  card_le_card_of_injOn f (fun _ _ => mem_coe.2 (mem_univ _)) fun y hy y' hy' =>
    h y y' (mem_filter.1 (mem_coe.1 hy)).2 (mem_filter.1 (mem_coe.1 hy')).2
theorem card_offsets : 2 ^ 547 < Fintype.card Offsets := by
  have h : 2 ^ 547 < #Y80 := by
    rw [FreshP.card_Y80, Nat.choose_eq_descFactorial_div_factorial]
    decide +kernel
  exact h.trans_le (card_le_of_onto Y80 flat fun _ => flat_onto)
theorem high_eq (A : Mat) (hidden : ℕ) (κ : Fin 4096) (p) : ∃ t : ZMod (2 ^ 16), ∀ W, (Mldsa87.cells A hidden W).shift = κ →
    (Mldsa87.cells A hidden W).w1 p = ((Mldsa87.phase W p + t).val / 4096 : ℕ) := by
  refine ⟨Mldsa87.turn ((Mldsa87.phases A 0).a1[·]) (κ / 512) p + (Mldsa87.phases A 0).b κ p + 2048, fun W h => ?_⟩
  subst h
  simp only [Mldsa87.cells, Mldsa87.Phases.a, Mldsa87.Phases.b, Mldsa87.phases, Fin.getElem_fin, Vector.getElem_ofFn, add_assoc]

theorem fresh : Fresh := by
  refine ⟨card_offsets, fun A hidden v w1 hA => ?_⟩
  refine (filter_le _ (fun y : Offsets => (Mldsa87.cells A hidden (A.app (modq y.vec) + v)).shift)
    fun y y' hy hy' hs => ?_).trans (Fintype.card_fin 4096).le
  have e := hy.trans hy'.symm
  refine flat_inj (hA _ (flat_mem y) _ (flat_mem y') ?_)
  have : {p | ¬ nq (actA A (flat y - flat y') p) ≤ 2 * 261888 + 512} = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun p hp => hp ?_
    obtain ⟨t, ht⟩ := high_eq A hidden _ (finProdFinEquiv p)
    have h := near_of_high _ _ t ((ht _ hs).symm.trans ((congrFun e _).trans (ht _ rfl)))
    rw [FreshP.actA_sub, act_flat, act_flat]
    simp only [Pi.add_apply, add_sub_add_right_eq_sub] at h
    exact h
  show {p | ¬ nq (actA A (flat y - flat y') p) ≤ 2 * 261888 + 512}.ncard ≤ 8
  rw [this, Set.ncard_empty]; norm_num
end Rime.Lemmas.OneRound.Lat
