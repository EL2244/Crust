import ExactSeeds.Proof.LinesHidden
/-! # The rank of the code with four rows among thirteen parties -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Matrix ExactSeeds.Lines

/-- A code hides its rows if an invertible part of it lies off each set. -/
theorem hides_of_minor (m f : ℕ) [Fact m.Prime] {P κ ι : Type} [Fintype κ] [DecidableEq κ] [Fintype ι] (c : Code P κ ι)
    (h : ∀ C : Finset P, #C ≤ f → ∃ S : κ ↪ ι, (∀ i, c.dealer (S i) ∉ C) ∧ ((c.E.submatrix id S).det : ZMod m) ≠ 0) :
    c.Hides m f := by
  refine (hides_iff m f c).2 fun C hC y => ?_
  obtain ⟨S, hS, hu⟩ := h C hC
  have hd : IsUnit ((c.mod m).submatrix id S).det := by
    have := (Int.castRingHom (ZMod m)).map_det (c.E.submatrix id S)
    exact Ne.isUnit fun e => hu (this.trans e)
  refine ⟨Function.extend S (((c.mod m).submatrix id S)⁻¹ *ᵥ y) 0, fun d hd' => ?_, ?_⟩
  · rw [Function.extend_apply' _ _ _ fun ⟨i, e⟩ => hS i (e ▸ hd')]; rfl
  · rw [mulVec_extend, mulVec_mulVec, mul_nonsing_inv _ hd, one_mulVec]
/-- The determinant of four columns. -/
def detFour (a b c d : Fin 4 → ℤ) : ℤ :=
  let two (x y : Fin 4 → ℤ) (i j : Fin 4) := x i * y j - x j * y i
  two a b 0 1 * two c d 2 3 - two a b 0 2 * two c d 1 3 + two a b 0 3 * two c d 1 2 +
    two a b 1 2 * two c d 0 3 - two a b 1 3 * two c d 0 2 + two a b 2 3 * two c d 0 1
theorem det_four (M : Matrix (Fin 4) (Fin 4) ℤ) :
    M.det = detFour (fun i => M i 0) (fun i => M i 1) (fun i => M i 2) fun i => M i 3 := by
  simp [det_succ_row_zero, Fin.sum_univ_succ, detFour, Fin.succAbove]
  ring
/-- Sets of four columns whose determinant divides 60, one of which lies in each set of seven columns. -/
def minors : List (Fin 13 × Fin 13 × Fin 13 × Fin 13) := [(0, 1, 2, 6), (3, 4, 7, 8), (5, 9, 10, 11),
  (0, 3, 5, 12), (1, 4, 9, 12), (2, 7, 10, 12), (6, 8, 11, 12), (0, 1, 7, 11), (2, 3, 6, 9), (0, 4, 8, 10),
  (1, 2, 5, 8), (1, 3, 6, 10), (2, 3, 4, 11), (0, 5, 7, 9), (4, 6, 9, 11), (2, 7, 8, 11), (5, 6, 8, 10),
  (3, 7, 9, 12), (1, 2, 9, 10), (0, 4, 6, 12), (1, 5, 7, 11), (0, 1, 3, 8), (0, 3, 7, 10), (0, 2, 11, 12),
  (1, 5, 6, 12), (1, 8, 10, 12), (3, 4, 10, 12), (0, 5, 6, 11), (0, 6, 9, 10), (1, 2, 4, 7), (2, 5, 8, 12),
  (4, 7, 9, 10), (1, 3, 9, 11), (5, 7, 11, 12), (2, 3, 5, 10), (0, 2, 4, 9), (1, 4, 10, 11), (2, 6, 8, 12),
  (3, 5, 6, 8), (0, 1, 4, 6), (0, 3, 8, 11), (4, 8, 11, 12), (0, 2, 4, 7), (0, 1, 5, 12), (1, 7, 9, 12),
  (2, 4, 6, 12), (1, 3, 9, 10), (7, 8, 10, 11), (1, 3, 6, 11), (1, 4, 6, 9), (2, 3, 8, 10), (4, 6, 10, 11),
  (0, 1, 4, 8), (2, 4, 6, 8), (4, 6, 8, 12)]
theorem minors_unit : minors.all (fun x => decide (x.1 < x.2.1 ∧ x.2.1 < x.2.2.1 ∧ x.2.2.1 < x.2.2.2 ∧
    (detFour (fun i => code13.E i x.1) (fun i => code13.E i x.2.1) (fun i => code13.E i x.2.2.1)
      fun i => code13.E i x.2.2.2) ∣ 60)) = true := by decide +kernel
theorem minors_cover : ∀ b0 b1 b2 b3 b4 b5 b6 b7 b8 b9 b10 b11 b12 : Bool,
    let l := [b0, b1, b2, b3, b4, b5, b6, b7, b8, b9, b10, b11, b12]
    l.count true ≤ 6 → minors.any (fun x => !l.getD x.1 true && !l.getD x.2.1 true && !l.getD x.2.2.1 true &&
      !l.getD x.2.2.2 true) = true := by decide +kernel
theorem code13_hides (m : ℕ) [Fact m.Prime] (h2 : ((60 : ℤ) : ZMod m) ≠ 0) : code13.Hides m 6 := by
  refine hides_of_minor m 6 code13 fun C hC => ?_
  let b (i : Fin 13) : Bool := decide (i ∈ C)
  have hl : ∀ i : Fin 13, [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9, b 10, b 11, b 12].getD i true = b i := by
    intro i; fin_cases i <;> rfl
  have hc : [b 0, b 1, b 2, b 3, b 4, b 5, b 6, b 7, b 8, b 9, b 10, b 11, b 12].count true = #C := by
    have : #C = ∑ i : Fin 13, if b i then 1 else 0 := by simp [b]
    rw [this]
    simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, List.count_cons, List.count_nil, beq_true]
    simp only [Fin.succ_zero_eq_one, Fin.reduceSucc]
    omega
  obtain ⟨x, hx, h⟩ := List.any_eq_true.1 (minors_cover _ _ _ _ _ _ _ _ _ _ _ _ _ (hc.trans_le hC))
  simp only [hl, b, Bool.and_eq_true, Bool.not_eq_true', decide_eq_false_iff_not] at h
  obtain ⟨l1, l2, l3, hd⟩ := of_decide_eq_true (List.all_eq_true.1 minors_unit x hx)
  have inj : Function.Injective ![x.1, x.2.1, x.2.2.1, x.2.2.2] := by
    intro i j e
    fin_cases i <;> fin_cases j <;> simp at e ⊢ <;> omega
  refine ⟨⟨_, inj⟩, fun i => ?_, ?_⟩
  · fin_cases i
    exacts [h.1.1.1, h.1.1.2, h.1.2, h.2]
  · rw [det_four]
    exact fun e => h2 (by obtain ⟨k, hk⟩ := hd; rw [hk, Int.cast_mul]; exact mul_eq_zero_of_left e _)
theorem rank13 : Rank13 :=
  ⟨@code13_hides q ⟨by norm_num [q]⟩ (by decide +kernel), @code13_hides 1021 ⟨by norm_num⟩ (by decide +kernel)⟩
end ExactSeeds.Proof
