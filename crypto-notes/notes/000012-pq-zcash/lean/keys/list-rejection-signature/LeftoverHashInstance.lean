import LeftoverHash

/-! The leftover hash lemma instantiated: public offset e, worst of N' keys, most parameters, sharp mass term, and the link to the public-offset terms. -/
set_option linter.unusedSectionVars false
open Finset Function Matrix
namespace ListRejectionSig.ListSignerMasking

/-- Markov through conditioning -/
theorem most {V : Type*} [Fintype V] (w F : V → ℝ) (hw : ∀ v, 0 ≤ w v) {φ β : ℝ} (hφ : 0 < φ)
    (h : ∀ θ : V → ℝ, (∀ v, 0 ≤ θ v) → (∀ v, θ v ≤ 1 / φ) → ∑ v, w v * θ v = 1 → ∑ v, w v * θ v * F v ≤ β) :
    ∑ v, (if β < F v then w v else 0) ≤ φ := by
  by_contra hc
  set π := ∑ v, (if β < F v then w v else 0) with hπ
  have h1 : φ < π := not_le.mp hc
  have h0 : 0 < π := hφ.trans h1
  have e : ∀ v, w v * (if β < F v then 1 / π else 0) = (if β < F v then w v else 0) / π := fun v => by
    split_ifs <;> simp [div_eq_mul_inv]
  have := h (fun v => if β < F v then 1 / π else 0) (fun v => by split_ifs <;> positivity)
    (fun v => by
      split_ifs
      · exact one_div_le_one_div_of_le hφ h1.le
      · positivity) (by simp only [e, ← sum_div]; exact div_self h0.ne')
  simp only [e, div_mul_eq_mul_div, ← sum_div] at this
  rw [div_le_iff₀ h0, hπ, mul_sum] at this
  obtain ⟨v, -, hv⟩ := exists_ne_zero_of_sum_ne_zero h0.ne'
  refine absurd this (not_le.mpr (sum_lt_sum (fun v _ => ?_) ⟨v, mem_univ _, ?_⟩))
  · split_ifs with hh
    · nlinarith [hw v]
    · simp
  · split_ifs at hv ⊢ with hh
    · have := (hw v).lt_of_ne' hv; nlinarith
    · exact absurd rfl hv

/-- the norm retry keeps r: weight p(r) ok(r) D(Z|r) okB(Z) / p_B(r) is ≤ om / pmin, with r-marginal p ok -/
theorem retry_weight {X S : Type*} [Fintype S] (p ok : X → ℝ) (D : X → S → ℝ) (okB : S → ℝ) {pmin : ℝ}
    (hp : ∀ x, 0 ≤ p x) (hok : ∀ x, ok x = 0 ∨ ok x = 1) (hD : ∀ x y, 0 ≤ D x y)
    (hB : ∀ y, 0 ≤ okB y ∧ okB y ≤ 1) (hm : 0 < pmin) (hpm : ∀ x, ok x = 1 → pmin ≤ ∑ y, D x y * okB y) (x : X) :
    (∀ y, p x * ok x * (D x y * okB y / ∑ y, D x y * okB y) ≤ p x * D x y / pmin) ∧
    ∑ y, p x * ok x * (D x y * okB y / ∑ y, D x y * okB y) = p x * ok x := by
  rcases hok x with h | h
  · refine ⟨fun y => ?_, by simp [h]⟩
    have := hp x; have := hD x y
    rw [h, mul_zero, zero_mul]; positivity
  · refine ⟨fun y => ?_, ?_⟩
    · rw [h, mul_one, mul_div_assoc (p x)]
      exact mul_le_mul_of_nonneg_left (div_le_div₀ (hD x y) (mul_le_of_le_one_right (hD x y) (hB y).2) hm
        (hpm x h)) (hp x)
    · rw [← mul_sum, ← sum_div, div_self (hm.trans_le (hpm x h)).ne', mul_one]

section Off
variable {K I X S Y : Type*} [Fintype K] [Fintype I] [Nonempty I] [Fintype X] [Fintype S] [Fintype Y]
  [DecidableEq Y] [AddCommGroup Y]

/-- distance between (rk, side) with (r, side) ~ P conditioned on rk = g r ∈ T, and the key-free law -/
noncomputable def dU (T : Finset Y) (g : X → Y) (P : X × S → ℝ) : ℝ :=
  dpos (fun v => unifOn T v.1 * (marg P v.2 / ∑ z, P z))
    (push (fun z : X × S => (g z.1, z.2)) (condT (fun _ => g) T P))

theorem tv_le_dU {T : Finset Y} (hT : T.Nonempty) (g : X → Y) (P : X × S → ℝ) (hP : 0 < ∑ z, P z) :
    tv (push (fun z : X × S => (g z.1, z.2)) (condT (fun _ => g) T P))
      (fun v => unifOn T v.1 * (marg P v.2 / ∑ z, P z)) ≤ dU T g P := by
  refine tv_le_dpos _ _ ?_
  have : ∑ v : Y × S, unifOn T v.1 * (marg P v.2 / ∑ z, P z) = 1 := by
    rw [Fintype.sum_prod_type_right]
    simp only [← sum_mul, (unifOn_isLaw hT).sum, one_mul, ← sum_div, marg]
    rw [← Fintype.sum_prod_type_right (f := P)]; exact div_self hP.ne'
  rw [this, ← nrm_wR g hT]
  unfold nrm; rw [← sum_div]; exact div_self_le_one _

theorem unifOn_shift (T : Finset Y) (b u : Y) : unifOn (shiftT b T) u = unifOn T (u - b) := by
  simp [unifOn, shiftT, mem_map_equiv, neg_add_eq_sub]

theorem off_h1 {T : Finset Y} (hT : T.Nonempty) (θ : Y → ℝ) {κ : ℝ} (hθ : ∀ b, θ b ≤ κ) (u : Y) :
    ∑ b, unif Y b * θ b * unifOn (shiftT b T) u ≤ κ * unif Y u := by
  have : ∑ b, unifOn T (u - b) = 1 := by
    rw [← (unifOn_isLaw hT).sum]; exact Equiv.sum_comp (Equiv.subLeft u) (unifOn T)
  calc _ ≤ ∑ b, κ * unif Y u * unifOn T (u - b) := sum_le_sum fun b _ => by
        rw [unifOn_shift, mul_comm κ]
        exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (hθ b) (unif_isLaw.nonneg b))
          ((unifOn_isLaw hT).nonneg _)
    _ = _ := by rw [← mul_sum, this, mul_one]

variable {s pmin Xb κ Q : ℝ} {om P : X × S → ℝ} {m : S → ℝ} {μ : K → ℝ} {Box : Set X} {T : Finset Y}

/-- the leftover hash with offset, under any reweighting theta ≤ kappa -/
theorem leftover_theta (h : Ord s pmin Xb om P m Box) (hμ : ∀ k, 0 ≤ μ k) (hκ : 0 < κ) (hQ : 0 < Q)
    (hT : T.Nonempty) (θ : K → Y → ℝ) (h0 : ∀ k b, 0 ≤ θ k b) (h1 : ∀ k b, θ k b ≤ κ)
    (h2 : ∑ k, μ k * ∑ b, unif Y b * θ k b ≤ 1) (g : I → K → X → Y) (hg : ∀ i, Mom μ (g i) Box Q) :
    ∑ k, μ k * ∑ b, unif Y b * θ k b * ⨆ i, dU (shiftT b T) (g i k) P
      ≤ (3 / 2) * (bal s Xb (Fintype.card I * κ * Q) / pmin
          + Real.sqrt (Fintype.card I * κ * Q * colR P)) / ∑ z, P z := by
  choose sel hsel using fun k b => exists_eq_ciSup_of_finite (f := fun i => dU (shiftT b T) (g i k) P)
  have hT' : ∀ b, (shiftT b T).Nonempty := fun _ => hT.map
  have := lhl_closed h hμ hκ hQ (fun k b => unif Y b * θ k b)
    (fun k b => mul_nonneg (unif_isLaw.nonneg b) (h0 k b)) h2 (fun _ b => unifOn (shiftT b T))
    (fun _ b => unifOn_isLaw (hT' b)) (fun k u => off_h1 hT _ (h1 k) u) g hg sel
  simp only [nrm_wR _ (hT' _), nrm_wI (hT' _)] at this
  simp only [← hsel]
  exact this

/-- fluctuation of the pass mass -/
noncomputable def mdev (T : Finset Y) (g : X → Y) (P : X × S → ℝ) : ℝ :=
  ∑ z, P z * (Fintype.card Y * unifOn T (g z.1) - 1)

/-- the same with the mass term given by its own variance V -/
theorem leftover_theta' (h : Ord s pmin Xb om P m Box) (hμ : ∀ k, 0 ≤ μ k) (hκ : 0 < κ) (hQ : 0 < Q)
    (hT : T.Nonempty) (θ : K → Y → ℝ) (h0 : ∀ k b, 0 ≤ θ k b) (h1 : ∀ k b, θ k b ≤ κ)
    (h2 : ∑ k, μ k * ∑ b, unif Y b * θ k b ≤ 1) (g : I → K → X → Y) (hg : ∀ i, Mom μ (g i) Box Q) {V : ℝ}
    (hV : ∀ i, ∀ P' : X × S → ℝ, (∀ z, 0 ≤ P' z) → (∀ z, P' z ≤ P z) →
      ∑ k, μ k * ∑ b, unif Y b * mdev (shiftT b T) (g i k) P' ^ 2 ≤ V) :
    ∑ k, μ k * ∑ b, unif Y b * θ k b * ⨆ i, dU (shiftT b T) (g i k) P
      ≤ (3 / 2) * (bal s Xb (Fintype.card I * κ * Q) / pmin
          + Real.sqrt (Fintype.card I * κ * V)) / ∑ z, P z := by
  choose sel hsel using fun k b => exists_eq_ciSup_of_finite (f := fun i => dU (shiftT b T) (g i k) P)
  have hT' : ∀ b, (shiftT b T).Nonempty := fun _ => hT.map
  have hY : IsLaw (unif Y) := unif_isLaw
  have md : ∀ (T : Finset Y) (_ : T.Nonempty) (g : X → Y) (P : X × S → ℝ),
      ∑ v, wR (fun u _ => unifOn T u) g P v - ∑ v, wI (fun u _ => unifOn T u) P v = mdev T g P := by
    intro T hT g P
    simp only [mdev, wR, wI, Fintype.sum_prod_type_right, ← sum_mul, (unifOn_isLaw hT).sum, one_mul, mul_sub,
      sum_sub_distrib, mul_one]
    congr 1
    refine sum_congr rfl fun y _ => ?_
    simp only [hit, mul_sum]
    rw [sum_comm]
    refine sum_congr rfl fun x _ => ?_
    simp [ind]; ring
  have := lhl_grid h hμ hκ hQ (fun k b => unif Y b * θ k b)
    (fun k b => mul_nonneg (hY.nonneg b) (h0 k b)) (fun _ b u _ => unifOn (shiftT b T) u)
    (fun _ b u _ => (unifOn_isLaw (hT' b)).nonneg u) (fun k u _ => off_h1 hT _ (h1 k) u)
    (fun _ => by simpa only [← mul_sum, (unifOn_isLaw (hT' _)).sum, mul_one] using h2) g hg sel
    (e0 := Real.sqrt (Fintype.card I * κ * V)) (e1 := 0) (fun P' p0 p1 => by
      simp only [md _ (hT' _)]
      have c := wcs (fun v : K × Y => μ v.1 * (unif Y v.2 * θ v.1 v.2))
        (fun v => mdev (shiftT v.2 T) (g (sel v.1 v.2) v.1) P')
        (fun v => mul_nonneg (hμ _) (mul_nonneg (hY.nonneg _) (h0 _ _)))
        (by simpa only [Fintype.sum_prod_type, ← mul_sum] using h2)
      simp only [Fintype.sum_prod_type, mul_assoc (μ _), ← mul_sum] at c
      refine c.trans (Real.sqrt_le_sqrt ?_)
      calc _ ≤ ∑ k, μ k * ∑ b, unif Y b * κ * ∑ i, mdev (shiftT b T) (g i k) P' ^ 2 :=
            sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul
              (mul_le_mul_of_nonneg_left (h1 k b) (hY.nonneg b))
              (single_le_sum (f := fun i => mdev (shiftT b T) (g i k) P' ^ 2) (fun _ _ => sq_nonneg _)
                (mem_univ _)) (sq_nonneg _) (mul_nonneg (hY.nonneg b) hκ.le)) (hμ k)
        _ = ∑ i, κ * ∑ k, μ k * ∑ b, unif Y b * mdev (shiftT b T) (g i k) P' ^ 2 := by
            simp only [mul_sum]
            conv_rhs => rw [sum_comm]
            refine sum_congr rfl fun k _ => ?_
            conv_rhs => rw [sum_comm]
            exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by ring
        _ ≤ ∑ _i : I, κ * V := sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hV i P' p0 p1) hκ.le
        _ = _ := by simp [mul_assoc])
    (by simp [wI, Fintype.sum_prod_type_right, ← sum_mul, (unifOn_isLaw (hT' _)).sum])
  simp only [nrm_wR _ (hT' _), nrm_wI (hT' _)] at this
  simp only [← hsel]
  exact this.trans (le_of_eq (by ring))

/-- variance of a sum of centred terms, pairwise independent off the bad pairs -/
theorem pair_var (hμ : IsLaw μ) (t : K → Y) (hh : K → X → Y) (bad : X → X → ℝ) (hb0 : ∀ x x', 0 ≤ bad x x')
    (hb : ∀ x x', 1 ≤ bad x x' ∨ ∀ u, ∑ k, μ k * ind (hh k x' - hh k x) u = 1 / Fintype.card Y)
    (ψ : X → Y → ℝ) (hψ : ∀ x, ∑ w, ψ x w = 0) (c : X → ℝ) (hc : ∀ x w, |ψ x w| ≤ c x) :
    ∑ k, μ k * ∑ b, unif Y b * (∑ x, ψ x (t k + hh k x - b)) ^ 2 ≤ ∑ x, ∑ x', c x * c x' * bad x x' := by
  have hY : IsLaw (unif Y) := unif_isLaw
  have c0 : ∀ x, 0 ≤ c x := fun x => (abs_nonneg _).trans (hc x 0)
  have e : ∑ k, μ k * ∑ b, unif Y b * (∑ x, ψ x (t k + hh k x - b)) ^ 2
      = ∑ v : X × X, ∑ k, μ k * ∑ b, unif Y b * (ψ v.1 (t k + hh k v.1 - b) * ψ v.2 (t k + hh k v.2 - b)) := by
    rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_comm]
    simp only [sq, sum_mul_sum, Fintype.sum_prod_type]
    simp only [mul_sum]
  rw [e, Fintype.sum_prod_type]
  refine sum_le_sum fun x _ => sum_le_sum fun x' _ => ?_
  rcases hb x x' with h | h
  · calc _ ≤ ∑ k, μ k * ∑ b, unif Y b * (c x * c x') :=
          sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
            ((le_abs_self _).trans (by rw [abs_mul]; exact mul_le_mul (hc _ _) (hc _ _) (abs_nonneg _) (c0 _)))
            (hY.nonneg b)) (hμ.nonneg k)
      _ = c x * c x' := by simp only [← sum_mul, hY.sum, hμ.sum, one_mul]
      _ ≤ _ := le_mul_of_one_le_right (mul_nonneg (c0 _) (c0 _)) h
  · refine le_trans (le_of_eq ?_) (mul_nonneg (mul_nonneg (c0 _) (c0 _)) (hb0 _ _))
    set F : Y → ℝ := fun u => ∑ w, unif Y w * (ψ x w * ψ x' (w + u)) with hF
    have e1 : ∀ k, ∑ b, unif Y b * (ψ x (t k + hh k x - b) * ψ x' (t k + hh k x' - b))
        = ∑ u, ind (hh k x' - hh k x) u * F u := fun k => by
      have : ∑ u, ind (hh k x' - hh k x) u * F u = F (hh k x' - hh k x) := by simp [ind]
      rw [this, hF]
      dsimp only
      rw [← Equiv.sum_comp (Equiv.subLeft (t k + hh k x))]
      refine sum_congr rfl fun b _ => ?_
      simp only [Equiv.subLeft_apply, unif]
      congr 3 <;> abel
    have e2 : ∑ u, F u = 0 := by
      rw [hF, sum_comm]
      refine sum_eq_zero fun w _ => ?_
      have : ∑ u, ψ x' (w + u) = 0 := (Equiv.sum_comp (Equiv.addLeft w) (ψ x')).trans (hψ x')
      rw [← mul_sum, ← mul_sum, this]; simp
    simp only [e1, mul_sum]
    rw [sum_comm]
    simp only [← mul_assoc, ← sum_mul, h, ← mul_sum, e2, mul_zero]

/-- fibres of size ≤ n inside Box: Col(pi r) ≤ n sum p^2 -/
theorem colp_fibre {Z : Type*} [DecidableEq Z] (π : X → Z) (Bx : Finset X) (n : ℝ)
    (hn : ∀ x ∈ Bx, ((Bx.filter fun x' => π x' = π x).card : ℝ) ≤ n) (p : X → ℝ)
    (hp : ∀ x, x ∉ Bx → p x = 0) : colp π p ≤ n * ∑ x, p x ^ 2 := by
  classical
  set J : X → X → ℝ := fun x x' => if x' ∈ Bx ∧ π x' = π x then p x ^ 2 else 0 with hJ
  have a : ∑ x, ∑ x', J x x' ≤ n * ∑ x, p x ^ 2 := by
    rw [mul_sum]
    refine sum_le_sum fun x _ => ?_
    by_cases hx : x ∈ Bx
    · have : (univ.filter fun x' => x' ∈ Bx ∧ π x' = π x) = Bx.filter fun x' => π x' = π x := by
        ext; simp
      rw [hJ, ← sum_filter, this, sum_const, nsmul_eq_mul]
      exact mul_le_mul_of_nonneg_right (hn x hx) (sq_nonneg _)
    · simp [hJ, hp x hx]
  have b : colp π p ≤ ∑ x, ∑ x', (J x x' + J x' x) / 2 := by
    refine sum_le_sum fun x _ => sum_le_sum fun x' _ => ?_
    have j0 : ∀ x x', 0 ≤ J x x' := fun x x' => by simp only [hJ]; split_ifs <;> positivity
    have := j0 x x'; have := j0 x' x
    by_cases hx : x ∈ Bx
    · by_cases hx' : x' ∈ Bx
      · by_cases e : π x = π x'
        · simp only [hJ, ind, hx, hx', e, and_self, ite_true]; nlinarith [sq_nonneg (p x - p x')]
        · simp only [ind, e, ite_false, mul_zero]; positivity
      · rw [hp x' hx', mul_zero, zero_mul]; positivity
    · rw [hp x hx, zero_mul, zero_mul]; positivity
  simp only [← sum_div, sum_add_distrib] at b
  rw [sum_comm (f := fun x x' => J x' x)] at b
  linarith

theorem Mom.prod {Ω : Type*} [Fintype Ω] {ω : Ω → ℝ} (hω : IsLaw ω) (g : K × Ω → X → Y)
    (h : ∀ o, Mom μ (fun k => g (k, o)) Box Q) : Mom (fun v : K × Ω => μ v.1 * ω v.2) g Box Q := by
  intro p p0 pB
  calc _ = ∑ o, ω o * mom2 μ (unif Y) (fun k => g (k, o)) p := by
        simp only [mom2, Fintype.sum_prod_type_right, mul_sum (s := (univ : Finset K))]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
    _ ≤ ∑ o, ω o * (Q * ∑ x, p x ^ 2) :=
        sum_le_sum fun o _ => mul_le_mul_of_nonneg_left (h o p p0 pB) (hω.nonneg o)
    _ = _ := by rw [← sum_mul, hω.sum, one_mul]
end Off
end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.most
#print axioms ListRejectionSig.ListSignerMasking.retry_weight
#print axioms ListRejectionSig.ListSignerMasking.tv_le_dU
#print axioms ListRejectionSig.ListSignerMasking.leftover_theta
#print axioms ListRejectionSig.ListSignerMasking.leftover_theta'
#print axioms ListRejectionSig.ListSignerMasking.pair_var
#print axioms ListRejectionSig.ListSignerMasking.colp_fibre
#print axioms ListRejectionSig.ListSignerMasking.Mom.prod
