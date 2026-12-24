import Glaze.Samples.Witness.Lines
import Glaze.Samples.Proof.Polynomial

/-! # Claims on values at the numbers of proofs/glaze-lasting-samples.md, with controls -/

noncomputable section

namespace Glaze.Samples.Witness

open Finset Polynomial
open Glaze.Lasting (chance chance_mono)
open scoped Classical

/-- The vectors of `G` at which a linear claim passes. -/
def linearPass {V : ℕ} (a : Fin V → Place Q) (θ : Fin V → Column → ℝ) (G : Column → Finset Digit) (γ : Fin V → ZMod Q)
    (ρ y : ZMod Q) : Finset (Column → Digit) :=
  (Fintype.piFinset G).filter fun Δ =>
    ∑ v, γ v * joinQ (fun c => (a v).key (θ v c) (Δ c)) - joinQ (fun c => dig (Δ c)) * ρ = y

/-- On lines, a claim that is true on the slopes passes at all vectors of `G` for one sum. -/
theorem lines_pass {V : ℕ} (a : Fin V → Place Q) (θ : Fin V → Column → ℝ) (G : Column → Finset Digit) (w γ : Fin V → ZMod Q)
    (h : ∀ v c, (a v).Line (θ v c) (w v) (G c)) : ∃ y, linearPass a θ G γ (∑ v, γ v * w v) y = Fintype.piFinset G := by
  obtain ⟨k, hk⟩ := Place.Line.exists_const h
  refine ⟨∑ v, γ v * joinQ (k v), filter_true_of_mem fun Δ hΔ => ?_⟩
  simp only [hk Δ hΔ, joinQ_line, mul_add, sum_add_distrib, ← mul_assoc, ← sum_mul]
  ring

/-- A true linear claim on straight places passes at all vectors of `G`. -/
theorem linear_true {V : ℕ} (a : Fin V → Place Q) (θ : Fin V → Column → ℝ) (G : Column → Finset Digit) (w γ : Fin V → ZMod Q)
    (h : ∀ v, (a v).Straight (θ v) G (w v)) : ∃ y, linearPass a θ G γ (∑ v, γ v * w v) y = Fintype.piFinset G :=
  lines_pass a θ G w γ fun v => (h v).2

/-- The digits of a number. -/
def digitsOf (n x : ℕ) : Fin n → Digit := finFunctionFinEquiv.symm ⟨x % 2048 ^ n, Nat.mod_lt _ (by positivity)⟩

theorem number_digitsOf {n x : ℕ} (h : x < 2048 ^ n) : number (digitsOf n x) = x := by
  rw [number, digitsOf, Equiv.apply_symm_apply]; exact Nat.mod_eq_of_lt h

/-- The false claim `w = 0` on a straight place of value 1 passes at just `2^88 + 1` vectors for one sum. -/
theorem linear_tight : ∃ y, (∀ _v : Fin 1, (⟨1, 0⟩ : Place Q).Straight (fun _ => 0) (fun _ => univ) 1) ∧
    (linearPass (fun _ : Fin 1 => ⟨1, 0⟩) (fun _ _ => 0) (fun _ => univ) (fun _ => 1) 0 y).card = 2 ^ 88 + 1 := by
  have : Fact Q.Prime := ⟨Lasting.Witness.prime_late⟩
  refine ⟨-∑ c : Column, 2 ^ (11 * c.val) * 1024, fun _ => plain_straight _ _, le_antisymm
    (linearClaim 1 _ _ _ (fun _ => 1) _ _ _ (fun _ => plain_straight _ _) (by simp)) ?_⟩
  have lt : ∀ i ∈ range (2 ^ 88 + 1), i * Q < 2048 ^ 20 := fun i hi =>
    (Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (mem_range.1 hi))).trans_lt (by norm_num [Q])
  rw [← card_range (2 ^ 88 + 1)]
  refine card_le_card_of_injOn (fun i => digitsOf 20 (i * Q)) (fun i hi => ?_) fun i hi j hj e => ?_
  · rw [mem_coe, linearPass, mem_filter]
    refine ⟨by simp only [Fintype.mem_piFinset, mem_univ, implies_true], ?_⟩
    simp only [plain_key, mul_one, one_mul, mul_zero, sub_zero, Fin.sum_univ_one]
    rw [joinQ, sum_dig, number_digitsOf (lt i hi), Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_sub]
  · have := congrArg number e
    rw [number_digitsOf (lt i hi), number_digitsOf (lt j hj)] at this
    exact Nat.eq_of_mul_eq_mul_right (by norm_num [Q]) this

/-- Control: a place has the value 0, and a claim that is false on it passes at `2^100` vectors, on sets that are no lines of
slope 0. -/
theorem linear_not_straight : ∃ (a : Place Q) (θ : ℝ) (G : Column → Finset Digit) (ρ y : ZMod Q), a.Value 0 ∧ ρ ≠ 0 ∧
    (linearPass (fun _ : Fin 1 => a) (fun _ _ => θ) G (fun _ => 1) ρ y).card = 2 ^ 100 := by
  have : Fact Q.Prime := ⟨Lasting.Witness.prime_late⟩
  have h65 := cast_ne (p := Q) (by norm_num [Q]) (x := 65) (by norm_num) (by norm_num)
  obtain ⟨y, hy⟩ := lines_pass (fun _ : Fin 1 => (⟨0, 1 / 65⟩ : Place Q)) (fun _ _ => 1024 / 65) (fun _ => ladder 0 65 32)
    (fun _ => ((65 : ℕ) : ZMod Q)⁻¹) (fun _ => 1) fun _ _ =>
      line_ladder 0 1 (by rw [inv_mul_cancel₀ h65, Int.cast_one]) fun i _ => by
        rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  refine ⟨⟨0, 1 / 65⟩, 1024 / 65, fun _ => ladder 0 65 32, _, y, ⟨0, ladder 1024 1 65, line_ladder 0 0 (by simp) fun i hi => ?_,
    by rw [card_ladder (by norm_num) fun i hi => by omega]; norm_num⟩, ?_, (congrArg card hy).trans ?_⟩
  · have : (i : ℝ) ≤ 64 := by exact_mod_cast (by omega : i ≤ 64)
    have : (0 : ℝ) ≤ i := Nat.cast_nonneg i
    rw [Int.floor_eq_iff]; push_cast; constructor <;> linarith
  · rw [Fin.sum_univ_one, one_mul]; exact inv_ne_zero h65
  · rw [Fintype.card_piFinset, prod_const, card_ladder (by norm_num) fun i hi => by omega, card_univ, Fintype.card_fin]
    norm_num

/-- The vectors of `G` at which the check passes, if the prover has `E` coefficients. The check of proofs/glaze-lasting-samples.md has `E = D`. -/
def checkPass {V L : ℕ} (D : ℕ) {E : ℕ} (a : Fin V → Place P) (f : Fin L → MvPolynomial (Fin V) (ZMod P)) (χ : Fin L → K)
    (θ : Fin V → Column → ℝ) (a' : Fin (D - 1) → Fin 5 → Place P) (θ' : Fin (D - 1) → Fin 5 → Column → ℝ)
    (G : Column → Finset Digit) (U : Fin E → K) : Finset (Column → Digit) :=
  (Fintype.piFinset G).filter fun Δ =>
    side D f χ (joinK fun c => dig (Δ c)) (fun v => joinK fun c => (a v).key (θ v c) (Δ c))
      (fun s i => joinK fun c => (a' s i).key (θ' s i c) (Δ c)) = ∑ e, U e * (joinK fun c => dig (Δ c)) ^ e.val

/-- On straight places the verifier's side is a polynomial in the joined digit. -/
theorem side_poly {V L D : ℕ} {a : Fin V → Place P} {f : Fin L → MvPolynomial (Fin V) (ZMod P)} (hf : ∀ l, (f l).totalDegree ≤ D)
    (χ : Fin L → K) {θ : Fin V → Column → ℝ} {a' : Fin (D - 1) → Fin 5 → Place P} {θ' : Fin (D - 1) → Fin 5 → Column → ℝ}
    {G : Column → Finset Digit} {w : Fin V → ZMod P} (hw : ∀ v, (a v).Straight (θ v) G (w v))
    (hμ : ∀ s i, ∃ μ, (a' s i).Straight (θ' s i) G μ) :
    ∃ g : K[X], Top D (∑ l, χ l * algebraMap (ZMod P) K (MvPolynomial.eval w (f l))) g ∧ ∀ E, g.natDegree < E ∨ g = 0 →
      checkPass D a f χ θ a' θ' G (fun e : Fin E => g.coeff e) = Fintype.piFinset G := by
  have := isField.isDomain
  choose μ hμ using hμ
  obtain ⟨k, hk⟩ := Place.Line.exists_const fun v => (hw v).2
  obtain ⟨k', hk'⟩ := Place.Line.exists_const (ι := Fin (D - 1) × Fin 5) (a := fun x => a' x.1 x.2) (θ := fun x => θ' x.1 x.2)
    (w := fun x => μ x.1 x.2) fun x => (hμ x.1 x.2).2
  obtain ⟨g, top, hg⟩ := gap hf χ (fun v => joinK (k v)) w (fun s i => joinK (k' (s, i)))
    (fun s i => algebraMap (ZMod P) K (μ s i)) 0
  refine ⟨g, top, fun E hE => filter_true_of_mem fun Δ m => ?_⟩
  have e' : ∀ s i c, (a' s i).key (θ' s i c) (Δ c) = μ s i * dig (Δ c) + k' (s, i) c := fun s i => hk' Δ m (s, i)
  have e := hg (joinK fun c => dig (Δ c))
  simp only [Pi.zero_apply, zero_mul, sum_const_zero, sub_zero] at e
  simp only [hk Δ m, e', joinK_line, ← e]
  rcases hE with hE | rfl
  · rw [eval_eq_sum_range' hE, Fin.sum_univ_eq_sum_range fun e => g.coeff e * _ ^ e]
  · simp

/-- If all polynomials are true on the values, some coefficients `U₀, …, U_(D-1)` pass at all vectors of `G`. -/
theorem check_true {V L D : ℕ} {a : Fin V → Place P} {f : Fin L → MvPolynomial (Fin V) (ZMod P)} (hf : ∀ l, (f l).totalDegree ≤ D)
    (χ : Fin L → K) {θ : Fin V → Column → ℝ} {a' : Fin (D - 1) → Fin 5 → Place P} {θ' : Fin (D - 1) → Fin 5 → Column → ℝ}
    {G : Column → Finset Digit} {w : Fin V → ZMod P} (hw : ∀ v, (a v).Straight (θ v) G (w v))
    (hμ : ∀ s i, ∃ μ, (a' s i).Straight (θ' s i) G μ) (h : ∑ l, χ l * algebraMap (ZMod P) K (MvPolynomial.eval w (f l)) = 0) :
    ∃ U : Fin D → K, checkPass D a f χ θ a' θ' G U = Fintype.piFinset G := by
  obtain ⟨g, top, hg⟩ := side_poly hf χ hw hμ
  refine ⟨_, hg D (top.1.lt_or_eq.imp_right fun e => ?_)⟩
  rw [← leadingCoeff_eq_zero, leadingCoeff, e, top.2, h]

/-- Control: with one coefficient more, each claim on straight places passes at all vectors of `G` under all weights. -/
theorem check_one_more {V L D : ℕ} {a : Fin V → Place P} {f : Fin L → MvPolynomial (Fin V) (ZMod P)}
    (hf : ∀ l, (f l).totalDegree ≤ D) (χ : Fin L → K) {θ : Fin V → Column → ℝ} {a' : Fin (D - 1) → Fin 5 → Place P}
    {θ' : Fin (D - 1) → Fin 5 → Column → ℝ} {G : Column → Finset Digit} {w : Fin V → ZMod P}
    (hw : ∀ v, (a v).Straight (θ v) G (w v)) (hμ : ∀ s i, ∃ μ, (a' s i).Straight (θ' s i) G μ) :
    ∃ U : Fin (D + 1) → K, checkPass D a f χ θ a' θ' G U = Fintype.piFinset G := by
  obtain ⟨g, top, hg⟩ := side_poly hf χ hw hμ
  exact ⟨_, hg (D + 1) (.inl (Nat.lt_succ_of_le top.1))⟩

/-- For each degree from 2 to 32, the false claim that 2 is a bit meets the event of `PolynomialClaim` with chance at least
`P^-5`. -/
theorem check_errs (D : ℕ) (h2 : 2 ≤ D) (h32 : D ≤ 32) :
    let a : Fin 1 → Place P := fun _ => ⟨2, 0⟩
    let f : Fin 1 → MvPolynomial (Fin 1) (ZMod P) := fun _ => MvPolynomial.X 0 ^ 2 - MvPolynomial.X 0
    (∀ l, (f l).totalDegree ≤ D) ∧ 1 / (P : ℝ) ^ 5 ≤ chance fun χ : Fin 1 → Fin 5 → ZMod P =>
      ∃ (θ : Fin 1 → Column → ℝ) (a' : Fin (D - 1) → Fin 5 → Place P) (θ' : Fin (D - 1) → Fin 5 → Column → ℝ)
        (G : Column → Finset Digit) (U : Fin D → K) (w : Fin 1 → ZMod P),
        (∀ v, (a v).Straight (θ v) G (w v)) ∧ (∀ s i, ∃ μ, (a' s i).Straight (θ' s i) G μ) ∧
        (∃ l, MvPolynomial.eval w (f l) ≠ 0) ∧ 32 * D < (checkPass D a f (fun l => pack (χ l)) θ a' θ' G U).card := by
  intro a f
  have hf : ∀ l, (f l).totalDegree ≤ D := fun _ => (MvPolynomial.totalDegree_sub _ _).trans (max_le
    ((MvPolynomial.totalDegree_pow _ _).trans (by rw [MvPolynomial.totalDegree_X]; omega))
    (by rw [MvPolynomial.totalDegree_X]; omega))
  refine ⟨hf, le_trans (le_of_eq ?_) (chance_mono (E := fun χ => χ = 0) ?_)⟩
  · rw [chance_single]; simp
  · rintro _ rfl
    have hw : ∀ v, (a v).Straight (fun _ => 0) (fun _ => univ) 2 := fun _ => plain_straight _ _
    have hμ : ∀ (_ : Fin (D - 1)) (_ : Fin 5), ∃ μ, (⟨0, 0⟩ : Place P).Straight (fun _ => 0) (fun _ => univ) μ :=
      fun _ _ => ⟨0, plain_straight _ _⟩
    obtain ⟨U, hU⟩ := check_true hf (fun l => pack ((0 : Fin 1 → Fin 5 → ZMod P) l)) (w := fun _ => 2) hw hμ (by simp [pack])
    refine ⟨_, _, _, _, U, _, hw, hμ, ⟨0, ?_⟩, ?_⟩
    · simp only [f, map_sub, map_pow, MvPolynomial.eval_X]
      decide
    · rw [hU, Fintype.card_piFinset, prod_const, card_univ, card_univ, Fintype.card_fin, Fintype.card_fin]
      exact lt_of_le_of_lt (by omega : 32 * D ≤ 1024) (by norm_num)

/-- One value of the joined digit comes from 32 vectors of digits, so the factor 32 is reached. -/
theorem fibre_met : ∃ (T : Finset (Column → Digit)) (z : K), T.card = 32 ∧ ∀ Δ ∈ T, joinK (fun c => dig (Δ c)) = z := by
  let g : (Fin 5 → Fin 2) → Column → Digit := fun b c =>
    digitsOf 4 (b (finProdFinEquiv.symm c : Fin 5 × Fin 4).1 * P) (finProdFinEquiv.symm c : Fin 5 × Fin 4).2
  have hg : ∀ b i, number (fun j : Fin 4 => g b (finProdFinEquiv (i, j))) = b i * P := fun b i => by
    simp only [g, Equiv.symm_apply_apply]
    exact number_digitsOf ((Nat.mul_le_mul_right _ (Nat.lt_succ_iff.1 (b i).2)).trans_lt (by norm_num [P]))
  refine ⟨univ.image g, pack fun _ => -∑ j : Fin 4, 2 ^ (11 * j.val) * 1024, ?_, fun Δ hΔ => ?_⟩
  · rw [card_image_of_injective _ fun b b' e => funext fun i => Fin.ext (Nat.eq_of_mul_eq_mul_right prime_P.pos
      (by rw [← hg, ← hg, e]))]
    simp
  · obtain ⟨b, -, rfl⟩ := mem_image.1 hΔ
    rw [joinK_eq]
    refine congrArg pack (funext fun i => ?_)
    rw [sum_dig fun j : Fin 4 => g b (finProdFinEquiv (i, j)), hg, Nat.cast_mul, ZMod.natCast_self, mul_zero, zero_sub]

end Glaze.Samples.Witness

end
