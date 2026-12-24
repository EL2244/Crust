import ExactSeeds.Proof.KeptPlan
/-! # The mean of a part of the Fourier sum on the two fresh columns

For a uniform matrix the last two elements of the adjoint image of a frequency are independent and uniform on the elements
that vanish where the frequency vanishes. The frequencies are grouped by their set of slots, and the sets by their size. -/
noncomputable section
namespace ExactSeeds.Proof.Kept
open Classical Finset Common Common.Regularity Common.Regularity.Ring Common.Regularity.Slots Common.Regularity.Windows
open scoped BigOperators
attribute [local irreducible] ideal slots

/-- Over independent parts, the mean of a product on the last parts is a power of the mean on one part. -/
theorem expect_last {X Y : Type} [Fintype X] [Fintype Y] [Nonempty Y] {m n : ℕ} (e : X ≃ (Fin (m + n) → Y)) (Ψ : Y → ℝ) :
    𝔼 x, ∏ j : Fin n, Ψ (e x (Fin.natAdd m j)) = (𝔼 y, Ψ y) ^ n := by
  rw [← expect_parts (Equiv.refl (Fin n → Y)) Ψ]
  refine (Fintype.expect_equiv (e.trans (Fin.appendEquiv m n).symm) _ (fun p => ∏ j, Ψ (p.2 j)) fun _ => rfl).trans ?_
  rw [← univ_product_univ, expect_product]
  exact Fintype.expect_const (𝔼 b : Fin n → Y, ∏ j, Ψ (b j))

theorem elt_freshOf {α : Type} (x : Vec 5 α) (j : Fin 2) : elt (freshOf x) j = elt x (Fin.natAdd 3 j) := by
  funext e
  refine congrArg x (Fin.ext ?_)
  simp only [finProdFinEquiv_apply_val, Fin.val_natAdd]
  omega

theorem expect_fresh (psi : Fq → ℝ) (v : Vec 6 Fq) :
    𝔼 A, ∏ i, psi (freshOf (adj A v) i) = (total psi (slots v) / q ^ #(slots v)) ^ 2 := by
  have h : 𝔼 A, ∏ j : Fin 2, ∏ e, psi (elt (adj A v) (Fin.natAdd 3 j) e) =
      (𝔼 x ∈ ideal (slots v), ∏ e, psi (x e)) ^ 2 := by
    rw [← expect_hom (dot v) _ (range_dot v) fun x => ∏ e, psi (x e),
      ← expect_last (m := 3) cols fun c => ∏ e, psi (dot v c e)]
    exact expect_congr rfl fun A _ => prod_congr rfl fun j _ =>
      congrArg (fun x : Fin 256 → Fq => ∏ e, psi (x e)) (elt_adj A v _)
  simp only [prod_flat psi, elt_freshOf]
  rw [h, expect_eq_sum_div_card, idealCard, Nat.cast_pow, total]

theorem group_le {a b : ℕ} {psiY psiW : Fq → ℝ} {B : ℕ → ℝ} (hW : Shape psiW)
    (hB : ∀ J : Finset (Fin 256), a ≤ #J → #J ≤ b → (total psiY J / q ^ #J) ^ 2 * (total psiW J ^ 6 - 1) ≤ B #J)
    (J : Finset (Fin 256)) (U : Finset (Vec 6 Fq))
    (hU : ∀ v ∈ U, (v ≠ 0 ∧ a ≤ #(slots v) ∧ #(slots v) ≤ b) ∧ slots v = J) :
    ∑ v ∈ U, (∏ k, psiW (v k)) * (total psiY (slots v) / q ^ #(slots v)) ^ 2 ≤
      if a ≤ #J ∧ #J ≤ b then B #J else 0 := by
  split_ifs with h
  · rw [sum_congr rfl fun v hv => by rw [(hU v hv).2], ← sum_mul, mul_comm]
    exact (mul_le_mul_of_nonneg_left (sum_slots_le hW J U fun v hv => ⟨(hU v hv).1.1, (hU v hv).2⟩)
      (sq_nonneg _)).trans (hB J h.1 h.2)
  · exact (sum_eq_zero fun v hv => absurd ((hU v hv).2 ▸ (hU v hv).1.2) h).le

theorem groups_le {a b : ℕ} {psiY psiW : Fq → ℝ} {B : ℕ → ℝ} (hW : Shape psiW)
    (hB : ∀ J : Finset (Fin 256), a ≤ #J → #J ≤ b → (total psiY J / q ^ #J) ^ 2 * (total psiW J ^ 6 - 1) ≤ B #J)
    (U : Finset (Vec 6 Fq)) (hU : ∀ v ∈ U, v ≠ 0 ∧ a ≤ #(slots v) ∧ #(slots v) ≤ b) :
    ∑ v ∈ U, (∏ k, psiW (v k)) * (total psiY (slots v) / q ^ #(slots v)) ^ 2 ≤
      ∑ s ∈ Icc a b, Nat.choose 256 s * B s := by
  rw [← sum_sets, ← sum_fiberwise_of_maps_to (g := slots) fun v _ => mem_powerset.2 (subset_univ (slots v))]
  exact sum_le_sum fun J _ => group_le hW hB J _ fun v hv => ⟨hU v (mem_filter.1 hv).1, (mem_filter.1 hv).2⟩

theorem pairMean : PairMean := by
  intro a b psiY psiW B _ hW hB
  simp only [pair]
  rw [expect_sum_comm]
  simp only [← mul_expect, expect_fresh]
  exact groups_le hW hB _ fun _ => mem_freqs.1

theorem pair_nonneg {a b : ℕ} {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) (A : Mat) :
    0 ≤ pair a b psiY psiW A :=
  sum_nonneg fun _ _ => mul_nonneg (prod_nonneg fun _ _ => (hW.2 _).1) (prod_nonneg fun _ _ => (hY.2 _).1)

/-! ## Bounds for one set of slots -/
attribute [local irreducible] total power

theorem few_le {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {J : Finset (Fin 256)} {s : ℕ} {y T : ℝ}
    (hy : total psiY J ≤ y) (T1 : 1 ≤ T) (hT : total psiW J ≤ T) :
    (total psiY J / q ^ s) ^ 2 * (total psiW J ^ 6 - 1) ≤ (y / q ^ s) ^ 2 * (T ^ 6 - 1) := by
  have y0 := total_nonneg hY J
  have f0 := total_nonneg hW J
  have p : 0 ≤ T ^ 6 - 1 := sub_nonneg.2 (one_le_pow₀ T1)
  generalize total psiY J = a at *
  generalize total psiW J = b at *
  calc (a / q ^ s) ^ 2 * (b ^ 6 - 1) ≤ (a / q ^ s) ^ 2 * (T ^ 6 - 1) := by gcongr
    _ ≤ _ := by gcongr

theorem plain_le {psiY psiW : Fq → ℝ} (hY : Shape psiY) (hW : Shape psiW) {J : Finset (Fin 256)} {m : ℕ} (hm : 0 < m)
    (hms : m * #J ≤ 256) {y w : ℝ} (hy : power psiY m ≤ y) (hw : power psiW m ≤ w) :
    (total psiY J / q ^ #J) ^ 2 * (total psiW J ^ 6 - 1) ≤ (y ^ 2 * w ^ 6 / q ^ 2) ^ #J := by
  have a := total_le hY rfl hm hms hy
  have b := total_le hW rfl hm hms hw
  have y0 := total_nonneg hY J
  have f0 := total_nonneg hW J
  generalize total psiY J = u at *
  generalize total psiW J = v at *
  have y1 := y0.trans a
  calc (u / q ^ #J) ^ 2 * (v ^ 6 - 1) ≤ (u / q ^ #J) ^ 2 * v ^ 6 := by gcongr; linarith
    _ ≤ (y ^ #J / q ^ #J) ^ 2 * (w ^ #J) ^ 6 := by gcongr
    _ = _ := by
      generalize (q : ℝ) = Q
      simp only [div_pow, mul_pow, ← pow_mul, mul_comm #J]
      ring

theorem large_le {psi : Fq → ℝ} (hs : Shape psi) {s r b m : ℕ} (large : Large s r b) (r0 : 0 < r) {c δ w : ℝ}
    (c0 : 0 ≤ c) (c1 : c ≤ 1) (δ0 : 0 ≤ δ) (δ1 : δ ≤ 1) (hδ : ∀ x : Fq, r ≤ x.valMinAbs.natAbs → psi x ≤ δ * c)
    (hm : 0 < m) (hms : m * s ≤ 256) (hw : power psi m ≤ w) {J : Finset (Fin 256)} (hJ : #J = s) :
    total psi J ≤ 1 + δ ^ b * (w + q * c ^ m) ^ s := by
  have p0 := Num.power_nonneg hs m
  refine (Fine.total_le_large hs large r0 c0 c1 δ0 δ1 hδ hm hms hJ).trans ?_
  generalize power psi m = p at *
  gcongr

end ExactSeeds.Proof.Kept
