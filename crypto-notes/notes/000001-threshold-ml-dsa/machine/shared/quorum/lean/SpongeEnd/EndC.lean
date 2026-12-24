import SpongeEnd.Cca
import SpongeKem.Spread
import SpongeKem.ReadsCca
import SpongeProg.Near
import Model.SK.Enc
import Model.AK.CcaD
/-! Both games on ML-KEM over tables rest on IND-CCA. -/
namespace Threshold.Moulin.Perm
open Skel Skel.Dist E2E E2E.RO E2E.AK Classical
open Lang (Oracle)
attribute [local irreducible] tables

theorem lsum_low (n : Nat) {f : Nat → Rat} {c : Rat} (h : ∀ u, -c ≤ f u) : -(n * c) ≤ lsum (List.range n) f := by
  have := lsum_le (u := List.range n) (f := fun _ => -c) fun u _ => h u
  rw [lsum_const, List.length_range] at this
  grind
theorem mean_le {β : Type} {d : Dist β} {X F : β → Rat} {A : Nat → Nat → β → Rat} {bad : β → Bool} {c ε : Rat} (k r : Nat) (hX : ∀ O, X O ≤ 1)
    (hA : ∀ u t O, -1 ≤ A u t O) (hF : ∀ O, 0 ≤ F O) (c0 : 0 ≤ c) (hε : d.Pr bad ≤ ε)
    (h : ∀ O, bad O = false → X O ≤ (lsum (List.range k) fun u => lsum (List.range r) fun t => A u t O) + k * r * (F O + c)) :
    d.E X ≤ (lsum (List.range k) fun u => lsum (List.range r) fun t => d.E (A u t)) + k * r * (d.E F + c) + (k * r + 1) * ε := by
  have z : (0 : Rat) ≤ k * r := Rat.mul_nonneg Rat.natCast_nonneg Rat.natCast_nonneg
  have a : d.E X ≤ d.E fun O => (lsum (List.range k) fun u => lsum (List.range r) fun t => A u t O) + k * r * F O + k * r * c +
      (k * r + 1) * ind (bad O) := E_mono _ fun O => by
    cases e : bad O
    · have := h O e
      rw [ind_false]; grind
    · have := lsum_low k fun u => lsum_low r fun t => hA u t O
      have := hX O; have := Rat.mul_nonneg z (hF O); have := Rat.mul_nonneg z c0
      rw [ind_true]; grind
  simp only [E_add, E_lsum] at a
  rw [E_mul_left, E_mul_left (c := k * r + 1)] at a
  have b : (d.E fun _ => k * r * c) ≤ k * r * c := E_le_const _ (Rat.mul_nonneg z c0) fun _ _ => Rat.le_refl
  have e := Rat.mul_le_mul_of_nonneg_left hε (show (0 : Rat) ≤ k * r + 1 by grind)
  unfold Dist.Pr at e
  grind
theorem pr_le {β : Type} (d : Dist β) (p : β → Bool) : 0 ≤ d.Pr p ∧ d.Pr p ≤ 1 :=
  ⟨E_nonneg _ fun _ => ind_nonneg _, E_le_const _ (by decide) fun _ _ => ind_le_one _⟩
theorem cca_low (K : Kem) (D) : -1 ≤ advCCA K D := by
  have a : 0 ≤ ccaWin K true D := E_nonneg _ fun _ => E_nonneg _ fun _ => E_nonneg _ fun _ => (pr_le ..).1
  have b : ccaWin K false D ≤ 1 :=
    E_le_const _ (by decide) fun _ _ => E_le_const _ (by decide) fun _ _ => E_le_const _ (by decide) fun _ _ => (pr_le ..).2
  unfold advCCA
  grind
/-- The chance of a failure under one KEM. -/
noncomputable def rate (K : Kem) : Rat := K.gen.E fun x => (K.enc x.1).Pr fun r => decide (K.dec x.2 r.1 ≠ r.2)
theorem exact {K : Kem} {γ : Rat} (h : ∃ δ, K.Good δ γ) : K.Good (rate K) γ := h.elim fun _ G => { G with correct := Rat.le_refl }
theorem rate_nn (K : Kem) : 0 ≤ rate K := E_nonneg _ fun _ => (pr_le ..).1
theorem decs {K : Kem} {T : Prog (KemQ K) (E2E.RO.KemA K) Bool} {f : KemQ K → Nat} {c : Nat} (h : T.Budget f c) (l : ∀ p x, f (.dec p x) = 1) :
    T.Budget (KemQ.isDec K) c := by
  induction T generalizing c with
  | ret x => trivial
  | coin d k ih => exact fun b hb => ih b (h b hb)
  | ask q k ih =>
    have e : KemQ.isDec K q ≤ f q := by cases q <;> simp [KemQ.isDec, l]
    exact ⟨Nat.le_trans e h.1, fun a => (ih a (h.2 a)).mono (by omega)⟩
theorem gap_le {a b s t : Rat} (h : a ≤ b + s + t) : a - b ≤ s + t := by grind
theorem gap_one {a b : Rat} (h : a ≤ 1) (k : 0 ≤ b) : a - b ≤ 1 := by grind

noncomputable def reductionC (k r : Nat) (D : KemAt) (u t : Nat) : Cca := fun O => ccaOf (mlkemAt O).toKem k r (D O) u t
noncomputable def reductionCA (k r : Nat) (D : OpenAt) (u t : Nat) : Cca := fun O => ccaA (K := mlkemAt O) k r (D O) u t
/-- **The two ties to one key and one ciphertext.** -/
theorem single : Single reductionC := fun k r c D h =>
  ⟨mean_le (F := fun O => rate (mlkemAt O).toKem) k r (fun _ => gap_one (pr_le ..).2 (pr_le ..).1) (fun _ _ _ => cca_low ..) (fun _ => rate_nn _)
    (Rat.mul_nonneg (Rat.add_nonneg Rat.natCast_nonneg Rat.natCast_nonneg) spread.1) spread.2 fun O g =>
      gap_le (hopKem _ _ _ (exact (Ora.kem_good (of_decide_eq_false g))) k r c (D O) (decs (h O) fun _ _ => rfl)),
    fun u t e x y => ⟨fun O => ccaOf_budget _ k r (D O) (decs (h O) fun _ _ => rfl) u t e x y, fun _ a => Ora.ccaOf_reads a h e x y⟩⟩
theorem singleA : SingleA reductionCA := fun k r c q D h =>
  ⟨mean_le (F := fun O => rate (mlkemAt O).toKem) k r (fun _ => (pr_le ..).2) (fun _ _ _ => cca_low ..) (fun _ => rate_nn _)
    (Rat.add_nonneg (Rat.mul_nonneg (Rat.mul_nonneg (by decide) Rat.natCast_nonneg) spread.1)
      (div_nonneg' Rat.natCast_nonneg (Rat.pow_nonneg (by decide)))) spread.2 fun O g => by
      rw [← Rat.add_assoc]
      exact (hopCcaA _ _ _ (exact (Ora.kem_good (of_decide_eq_false g))) k r c q (D O) (h O).1 (h O).2).1,
    fun _ _ e x y => ⟨fun O => Cca.play_bud y (D O) c {} (h O).1, fun _ a => Ora.ccaA_reads a (fun O => (h O).1) e x y⟩⟩
end Threshold.Moulin.Perm
