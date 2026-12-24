import Mathlib
import Rows
import SparseMatrix
/-! Rejection with any forward/reverse kernel. Any additive group M (countable or not),
masses in ENNReal, so al = x/0 = infinity. One pass is modelled as a PMF. -/
open scoped ENNReal
set_option linter.deprecated false
namespace ExactRejection
open Classical
lemma key (A B : ℝ≥0∞) (hA : A ≠ ⊤) (hB : B ≠ ⊤) : A * min 1 (B / A) = B * min 1 (B / A)⁻¹ := by
  by_cases h0 : B = 0
  · simp [h0]
  by_cases h1 : A = 0
  · simp [h1, ENNReal.div_zero h0]
  rw [ENNReal.inv_div (Or.inl hA) (Or.inl h1), mul_min, mul_min, ENNReal.mul_div_cancel h1 hA,
    ENNReal.mul_div_cancel h0 hB, mul_one, mul_one, min_comm]

/-- M = R^(1+n+rows); F = challenge group; π z = phi(z0); sh c = rep(c)S; Λ = gRS; Y = ker π -/
structure Setup (M F : Type*) [AddCommGroup M] [AddCommGroup F] where
  π : M →+ F
  sh : F → M
  hsh : ∀ c, π (sh c) = c
  Λ : Set M
  hΛ : ∀ l ∈ Λ, π l = 0
  Kf : M → PMF M
  Kr : M → PMF M
  hf : ∀ x z, Kf x z ≠ 0 → z - x ∈ Λ
  hr : ∀ x z, Kr x z ≠ 0 → z - x ∈ Λ
  ρ : M → ℝ≥0∞
  hρ : ∑' x, ρ x ≠ ⊤
  h0 : ρ 0 ≠ 0
  Mr : ℝ≥0∞
  hM0 : Mr ≠ 0
  hM1 : Mr ≠ ⊤

variable {M F : Type*} [AddCommGroup M] [AddCommGroup F] [Fintype F] (S : Setup M F)
namespace Setup
noncomputable def ρY (y : M) : ℝ≥0∞ := if S.π y = 0 then S.ρ y else 0
omit [Fintype F] in
lemma ρY0 : ∑' y, S.ρY y ≠ 0 := fun h => S.h0 (by simpa [ρY] using ENNReal.tsum_eq_zero.1 h 0)
omit [Fintype F] in
lemma ρY1 : ∑' y, S.ρY y ≠ ⊤ :=
  ne_top_of_le_ne_top S.hρ (ENNReal.tsum_le_tsum fun y => by unfold ρY; split_ifs <;> simp)
omit [Fintype F] in
lemma ρ0 : ∑' y, S.ρ y ≠ 0 := fun h => S.h0 (ENNReal.tsum_eq_zero.1 h 0)
/-- y ~ rho on Y -/
noncomputable def DY : PMF M := PMF.normalize S.ρY S.ρY0 S.ρY1
/-- D* = rho normalised on M -/
noncomputable def Ds : PMF M := PMF.normalize S.ρ S.ρ0 S.hρ
noncomputable def al (c : F) (y z : M) : ℝ≥0∞ :=
  S.ρ z * S.Kr (z - S.sh c) y / (S.Mr * S.ρ y * S.Kf (y + S.sh c) z)
/-- output z with probability p, nothing otherwise -/
noncomputable def coin (p : ℝ≥0∞) (z : M) : PMF (Option M) :=
  (PMF.ofFintype (fun b : Bool => if b then min 1 p else 1 - min 1 p)
    (by simp [add_tsub_cancel_of_le])).map fun b => if b then some z else none
omit [AddCommGroup M] in
lemma coin_some (p) (z w : M) : coin p z (some w) = if w = z then min 1 p else 0 := by
  simp [coin, PMF.map_apply, tsum_fintype]
/-- one pass of Prove with uniform c -/
noncomputable def pass : PMF (Option M) :=
  S.DY.bind fun y => (PMF.uniformOfFintype F).bind fun c =>
    (S.Kf (y + S.sh c)).bind fun z => coin (S.al c y z) z
noncomputable def C : ℝ≥0∞ := (∑' x, S.ρ x) / (S.Mr * Fintype.card F * ∑' y, S.ρY y)
noncomputable def a (z : M) : ℝ≥0∞ := ∑' y, S.Kr (z - S.sh (S.π z)) y * min 1 (S.al (S.π z) y z)⁻¹
noncomputable def x (z : M) : ℝ≥0∞ := 1 - S.a z
/-- kap = Pr[al>1 : z<-D*, y<-Kr(.|z-rep(c)S)], c = phi(z0) -/
noncomputable def kap : ℝ≥0∞ :=
  (S.Ds.bind fun z => (S.Kr (z - S.sh (S.π z))).map fun y => decide (1 < S.al (S.π z) y z)) true

omit [Fintype F] in
lemma a_le (z) : S.a z ≤ 1 := by
  rw [← (S.Kr (z - S.sh (S.π z))).tsum_coe]
  exact ENNReal.tsum_le_tsum fun y => mul_le_of_le_one_right' (min_le_left _ _)

lemma term (y z : M) : S.DY y * ∑' c, (Fintype.card F : ℝ≥0∞)⁻¹ * (S.Kf (y + S.sh c) z * min 1 (S.al c y z))
    = S.C * S.Ds z * (S.Kr (z - S.sh (S.π z)) y * min 1 (S.al (S.π z) y z)⁻¹) := by
  have hρ : ∀ w, S.ρ w ≠ ⊤ := ENNReal.ne_top_of_tsum_ne_top S.hρ
  have hN0 : (Fintype.card F : ℝ≥0∞) ≠ 0 := by simp
  have hC : S.C * S.Ds z = S.ρ z * (S.Mr⁻¹ * (Fintype.card F : ℝ≥0∞)⁻¹ * (∑' y, S.ρY y)⁻¹) := by
    rw [C, Ds, PMF.normalize_apply, div_eq_mul_inv,
      ENNReal.mul_inv (Or.inr S.ρY1) (Or.inr S.ρY0), ENNReal.mul_inv (Or.inl S.hM0) (Or.inl S.hM1)]
    have := ENNReal.mul_inv_cancel S.ρ0 S.hρ
    calc _ = ((∑' x, S.ρ x) * (∑' x, S.ρ x)⁻¹) * (S.ρ z * (S.Mr⁻¹ * (Fintype.card F : ℝ≥0∞)⁻¹ * (∑' y, S.ρY y)⁻¹)) := by ring
      _ = _ := by rw [this, one_mul]
  rw [hC, DY, PMF.normalize_apply]
  by_cases hy : S.π y = 0
  · rw [tsum_eq_single (S.π z)]
    · have hk := key (S.Mr * S.ρ y * S.Kf (y + S.sh (S.π z)) z) (S.ρ z * S.Kr (z - S.sh (S.π z)) y)
        (ENNReal.mul_ne_top (ENNReal.mul_ne_top S.hM1 (hρ _)) (PMF.apply_ne_top _ _))
        (ENNReal.mul_ne_top (hρ _) (PMF.apply_ne_top _ _))
      have hm := ENNReal.inv_mul_cancel S.hM0 S.hM1
      rw [show S.ρY y = S.ρ y from if_pos hy]
      unfold al
      set t := S.ρ z * S.Kr (z - S.sh (S.π z)) y / (S.Mr * S.ρ y * S.Kf (y + S.sh (S.π z)) z)
      calc _ = (S.Mr⁻¹ * S.Mr) * ((Fintype.card F : ℝ≥0∞)⁻¹ * (∑' y, S.ρY y)⁻¹ * (S.ρ y * S.Kf (y + S.sh (S.π z)) z * min 1 t)) := by
            rw [hm]; ring
        _ = (S.Mr⁻¹ * (Fintype.card F : ℝ≥0∞)⁻¹ * (∑' y, S.ρY y)⁻¹) * (S.Mr * S.ρ y * S.Kf (y + S.sh (S.π z)) z * min 1 t) := by ring
        _ = _ := by rw [hk]; ring
    · intro c hc
      have : S.Kf (y + S.sh c) z = 0 := by
        by_contra h
        have := S.hΛ _ (S.hf _ _ h)
        rw [map_sub, map_add, hy, S.hsh, zero_add, sub_eq_zero] at this
        exact hc this.symm
      simp [this]
  · have : S.Kr (z - S.sh (S.π z)) y = 0 := by
      by_contra h
      have := S.hΛ _ (S.hr _ _ h)
      rw [map_sub, map_sub, S.hsh, sub_self, sub_zero] at this
      exact hy this
    rw [show S.ρY y = 0 from if_neg hy, this]; simp

/-- exact law of one pass -/
theorem law (z : M) : S.pass (some z) = S.C * S.Ds z * (1 - S.x z) := by
  rw [x, ENNReal.sub_sub_cancel ENNReal.one_ne_top (S.a_le z), a, ← ENNReal.tsum_mul_left, pass, PMF.bind_apply]
  refine tsum_congr fun y => ?_
  rw [← S.term, PMF.bind_apply]
  congr 1
  refine tsum_congr fun c => ?_
  rw [PMF.uniformOfFintype_apply, PMF.bind_apply, tsum_eq_single z, coin_some, if_pos rfl]
  intro w hw
  rw [coin_some, if_neg (Ne.symm hw), mul_zero]

omit [Fintype F] in
/-- E x <= kap -/
theorem Ex_le : ∑' z, S.Ds z * S.x z ≤ S.kap := by
  rw [kap, PMF.bind_apply]
  refine ENNReal.tsum_le_tsum fun z => mul_le_mul_right ?_ _
  rw [x, tsub_le_iff_right, PMF.map_apply, a, ← ENNReal.tsum_add]
  conv_lhs => rw [← (S.Kr (z - S.sh (S.π z))).tsum_coe]
  refine ENNReal.tsum_le_tsum fun y => ?_
  by_cases h : 1 < S.al (S.π z) y z
  · simp [h]
  · rw [min_eq_left (ENNReal.one_le_inv.2 (not_lt.1 h)), mul_one]; exact le_add_self

omit [Fintype F] in
/-- kap is 0 exactly when no reverse move that can occur has a ratio above 1 -/
theorem kap_eq_zero : S.kap = 0 ↔
    ∀ z y, S.ρ z ≠ 0 → S.Kr (z - S.sh (S.π z)) y ≠ 0 → S.al (S.π z) y z ≤ 1 := by
  simp only [kap, Ds, PMF.bind_apply, PMF.map_apply, PMF.normalize_apply, ENNReal.tsum_eq_zero, mul_eq_zero,
    ENNReal.inv_eq_zero, S.hρ, or_false, ite_eq_right_iff, true_eq_decide_iff, ← not_lt]
  exact forall_congr' fun z => ⟨fun h y a b c => b (h.resolve_left a y c), fun h => or_iff_not_imp_left.2
    fun a y c => by_contra fun b => h y a b c⟩

/-- Lemma A1(a) for the cosets of Y, and with it C ≤ 1/M̄. The hypothesis on ρ is the parallelogram law of a
Gaussian weight, with σ the weight of twice the variance. -/
theorem C_le (tf : ∀ a : M, a + a = 0 → a = 0) (σ : M → ℝ≥0∞) (h : ∀ a b, S.ρ a * S.ρ b = σ (a + b) * σ (a - b)) :
    S.C ≤ S.Mr⁻¹ := by
  let L := S.π.ker
  let f : M → ℝ≥0∞ := fun x => ∑' a : L, S.ρ (a + x)
  have per : ∀ x, f x = f (S.sh (S.π x)) := fun x => by
    have m : x - S.sh (S.π x) ∈ L := by simp [L, S.hsh]
    exact .trans (tsum_congr fun a => by simp [add_assoc])
      ((Equiv.addRight (⟨_, m⟩ : L)).tsum_eq fun a : L => S.ρ (a + S.sh (S.π x)))
  let T : AddSubgroup L := (AddMonoidHom.id L + AddMonoidHom.id L).range
  let e : ((L ⧸ T) × L × L) ≃ L × L := Equiv.ofBijective (fun p => (p.1.out + p.2.1 + p.2.2, p.2.1 - p.2.2)) <| by
    constructor
    · rintro ⟨c, u, v⟩ ⟨c', u', v'⟩ e
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      obtain rfl : c = c' := by
        rw [← c.out_eq', ← c'.out_eq', QuotientAddGroup.eq]
        exact ⟨u - u', by change (u - u') + (u - u') = _; linear_combination (norm := abel1) e1 + e2⟩
      have : u - u' = 0 := Subtype.ext (tf _ (congrArg Subtype.val
        (show (u - u') + (u - u') = 0 by linear_combination (norm := abel1) e1 + e2)))
      obtain rfl := sub_eq_zero.1 this
      rw [show v = v' from sub_right_injective e2]
    · rintro ⟨a, b⟩
      obtain ⟨u, hu⟩ : -((a + b : L) : L ⧸ T).out + (a + b) ∈ T := QuotientAddGroup.eq.1 (QuotientAddGroup.out_eq' _)
      change u + u = _ at hu
      exact ⟨(((a + b : L) : L ⧸ T), u, u - b), Prod.ext
        (by simp only; linear_combination (norm := abel1) hu) (sub_sub_cancel _ _)⟩
  let g : (L ⧸ T) → M → ℝ≥0∞ := fun c z => ∑' u : L, σ (c.out + u + u + z)
  have prod : ∀ x y, f x * f y = ∑' c, g c (x + y) * g c (x - y) := fun x y => by
    simp only [f, g, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_mul_right]
    rw [← ENNReal.tsum_prod, ← (e.trans (Equiv.prodComm _ _)).tsum_eq, ENNReal.tsum_prod']
    refine tsum_congr fun c => ?_
    rw [ENNReal.tsum_prod', ENNReal.tsum_comm]
    refine tsum_congr fun v => tsum_congr fun u => ?_
    change S.ρ ((c.out + u + v : L) + x) * S.ρ ((u - v : L) + y) = _
    rw [h]
    push_cast; congr 2 <;> abel
  have am : ∀ a b : ℝ≥0∞, 2 * (a * b) ≤ a * a + b * b := fun a b => by
    rcases eq_or_ne a ⊤ with rfl | ha
    · simp
    rcases eq_or_ne b ⊤ with rfl | hb
    · simp
    lift a to NNReal using ha; lift b to NNReal using hb
    have : 2 * ((a : ℝ) * b) ≤ a * a + b * b := by nlinarith [sq_nonneg ((a : ℝ) - b)]
    exact_mod_cast this
  have step : ∀ x, 2 * (f x * f x) ≤ f (x + x) * f 0 + f 0 * f 0 := fun x => by
    rw [prod, prod, prod, ← ENNReal.tsum_mul_left, ← ENNReal.tsum_add]
    exact ENNReal.tsum_le_tsum fun c => by simpa using am (g c (x + x)) (g c 0)
  obtain ⟨c, -, hc⟩ := Finset.exists_max_image Finset.univ (fun c => f (S.sh c)) ⟨0, Finset.mem_univ _⟩
  have fin : ∀ x, f x ≠ ⊤ := fun x => ne_top_of_le_ne_top S.hρ
    (ENNReal.tsum_comp_le_tsum_of_injective (f := fun a : L => a + x)
      (fun _ _ e => Subtype.ext (add_right_cancel e)) S.ρ)
  have top : f (S.sh c) ≤ f 0 := by
    have h1 := (step (S.sh c)).trans (add_le_add_left (mul_le_mul_left ((per _).trans_le (hc _ (Finset.mem_univ _))) _) _)
    have h2 := fin (S.sh c); have h3 := fin 0
    generalize f (S.sh c) = a at *; generalize f 0 = b at *
    lift a to NNReal using h2; lift b to NNReal using h3
    have h4 : 2 * ((a : ℝ) * a) ≤ a * b + b * b := by exact_mod_cast h1
    have : (a : ℝ) ≤ b := by nlinarith [a.2, b.2]
    exact_mod_cast this
  have y0 : ∑' y, S.ρY y = f 0 := by
    simp only [f, add_zero]
    exact .trans (tsum_congr fun y => by simp [ρY, Set.indicator, L]) (tsum_subtype (L : Set M) S.ρ).symm
  have all : ∑' x, S.ρ x ≤ Fintype.card F * f 0 := by
    calc ∑' x, S.ρ x ≤ ∑' p : F × L, S.ρ (p.2 + S.sh p.1) :=
          ENNReal.tsum_le_tsum_comp_of_surjective (f := fun p : F × L => p.2 + S.sh p.1)
            (fun x => ⟨(S.π x, ⟨x - S.sh (S.π x), by simp [L, S.hsh]⟩), by simp⟩) S.ρ
      _ ≤ _ := by
          rw [ENNReal.tsum_prod', tsum_fintype]
          simpa using Finset.sum_le_card_nsmul _ _ _ fun c' h' => (hc c' h').trans top
  rw [C, y0]
  refine ENNReal.div_le_of_le_mul ?_
  rwa [← mul_assoc, ← mul_assoc, ENNReal.inv_mul_cancel S.hM0 S.hM1, one_mul]
end Setup
end ExactRejection

namespace FieldChallenge
open OneWordPerRow RingModQ ExactRejection Finset
variable {d : ℕ} [NeZero d] {K : Type*} [CommRing K] [Algebra ℝ K] {P : Neg d K} {F : Type*} [Field F] [Fintype F]
  {pp : Params P F} {ρ : Type*} [Fintype ρ]

/-- ‖x‖², for the widths s₀, s_z and s_y -/
noncomputable def normSq (s0 : ℝ) (sy : Fin pp.M ⊕ ρ → ℝ) (x : Point pp ρ) : ℝ :=
  P.nrm x.1 ^ 2 / s0 ^ 2 + ∑ k, P.nrm (x.2.1 k) ^ 2 / pp.sz ^ 2 + ∑ r, P.nrm (x.2.2 r) ^ 2 / sy r ^ 2

theorem gauss_finite {ι : Type*} [Fintype ι] (w : ι → ℝ) (hw : ∀ i, 0 < w i) :
    Summable fun x : ι → ℤ => Real.exp (-(∑ i, (x i : ℝ) ^ 2 / w i ^ 2) / 2) := by
  classical
  let g : ι → ℤ → ℝ := fun i j => Real.exp (-(1 / (2 * w i ^ 2)) * j ^ 2)
  refine summable_of_sum_le (c := ∏ i, ∑' j, g i j) (fun _ => (Real.exp_pos _).le) fun S => ?_
  calc _ = ∑ x ∈ S, ∏ i, g i (x i) := sum_congr rfl fun x _ => by
        rw [← Real.exp_sum, ← sum_neg_distrib, sum_div]; congr 2; ext i; ring
    _ ≤ ∑ x ∈ Fintype.piFinset fun i => S.image (· i), ∏ i, g i (x i) :=
        sum_le_sum_of_subset_of_nonneg (fun x hx => Fintype.mem_piFinset.2 fun i => mem_image_of_mem _ hx)
          fun _ _ _ => by positivity
    _ ≤ _ := by
        rw [← prod_univ_sum]
        refine prod_le_prod₀ (fun _ _ => by positivity) fun i _ => ?_
        have := hw i
        exact (summable_gauss (by positivity)).sum_le_tsum _ fun _ _ => by positivity

variable (hv : pp.Valid) (s0 : ℝ) (sy : Fin pp.M ⊕ ρ → ℝ) (h0 : 0 < s0) (hy : ∀ r, 0 < sy r)
  (s : Fin pp.n → P.R) (ε : Fin pp.M ⊕ ρ → P.R) (rep : F → P.R) (hrep : ∀ c, pp.φ (rep c) = c)
  (Kn : Point pp ρ → PMF (Point pp ρ)) (hK : ∀ x z, Kn x z ≠ 0 → ∃ k, z - x = (pp.g * k) • (1, s, ε))
  (Mbar : ℝ≥0∞) (m0 : Mbar ≠ 0) (m1 : Mbar ≠ ⊤)

/-- steps 1 and 2 of Prove: witness S = (1, s, ε), masks on gR × R^(n + rows), Gaussian weight, and any kernel Kn
on the cosets x + gRS -/
noncomputable def prover : Setup (Point pp ρ) F where
  π := pp.φ.toAddMonoidHom.comp (AddMonoidHom.fst _ _)
  sh c := rep c • (1, s, ε)
  hsh c := by simp [hrep]
  Λ := {l | ∃ k, l = (pp.g * k) • (1, s, ε)}
  hΛ := by rintro l ⟨k, rfl⟩; simp [(hv.quot.ker _).2 dvd_rfl]
  Kf := Kn
  Kr := Kn
  hf := hK
  hr := hK
  ρ x := ENNReal.ofReal (Real.exp (-normSq s0 sy x / 2))
  hρ := by
    let κ : Point pp ρ → Option (Fin pp.n ⊕ Fin pp.M ⊕ ρ) × Fin d → ℤ := fun x i =>
      (bZ P).repr (i.1.elim x.1 (Sum.elim x.2.1 x.2.2)) i.2
    have inj : Function.Injective κ := fun x y e => Prod.ext
      ((bZ P).repr.injective (Finsupp.ext fun i => congrFun e (none, i))) (Prod.ext
      (funext fun k => (bZ P).repr.injective (Finsupp.ext fun i => congrFun e (some (.inl k), i)))
      (funext fun k => (bZ P).repr.injective (Finsupp.ext fun i => congrFun e (some (.inr k), i))))
    have := (gauss_finite (fun i : Option (Fin pp.n ⊕ Fin pp.M ⊕ ρ) × Fin d =>
      i.1.elim s0 (Sum.elim (fun _ => pp.sz) sy)) (by
        rintro ⟨_ | _ | _, _⟩
        exacts [h0, hv.sz_pos, hy _])).comp_injective inj
    refine (Summable.tsum_ofReal_ne_top (this.congr fun x => ?_))
    simp only [Function.comp, κ, normSq, Neg.nrm, Real.sq_sqrt (sum_nonneg fun _ _ => sq_nonneg _), sum_div, bZ_cast,
      Fintype.sum_prod_type, Fintype.sum_option, Fintype.sum_sum_type (α₁ := Fin pp.n), Option.elim, Sum.elim_inl,
      Sum.elim_inr, add_assoc]
  h0 := by simp [Real.exp_pos]
  Mr := Mbar
  hM0 := m0
  hM1 := m1

/-- Lemma B2. One pass keeps z with probability C D*(z)(1 - χ(z)), where the mean of χ is at most δ_clip and
C ≤ 1/M̄. -/
theorem exact_rejection : let S := prover hv s0 sy h0 hy s ε rep hrep Kn hK Mbar m0 m1
    (∀ z, S.pass (some z) = S.C * S.Ds z * (1 - S.x z)) ∧ ∑' z, S.Ds z * S.x z ≤ S.kap ∧ S.C ≤ Mbar⁻¹ := by
  intro S
  refine ⟨S.law, S.Ex_le, S.C_le (fun a h => ?_)
    (fun x => ENNReal.ofReal (Real.exp (-normSq s0 sy x / 4))) fun a b => ?_⟩
  · have z : ∀ x : P.R, x + x = 0 → x = 0 := fun x h => (bZ P).repr.injective (Finsupp.ext fun i => by
      simpa using congrArg (fun t => (bZ P).repr t i) h)
    exact Prod.ext (z _ (congrArg (·.1) h)) (Prod.ext (funext fun k => z _ (congrArg (·.2.1 k) h))
      (funext fun k => z _ (congrArg (·.2.2 k) h)))
  · have par : ∀ x y : P.R, P.nrm (x + y : P.R) ^ 2 = 2 * P.nrm x ^ 2 + 2 * P.nrm y ^ 2 - P.nrm (x - y : P.R) ^ 2 :=
      fun x y => by
        simp only [← SlopeRowCount.co_norm, AddMemClass.coe_add, AddSubgroupClass.coe_sub, map_add, map_sub]
        linear_combination parallelogram_law_with_norm ℝ (SlopeRowCount.co P x) (SlopeRowCount.co P y)
    simp only [S, prover]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add,
      ← Real.exp_add]
    congr 2
    simp only [normSq, Prod.fst_add, Prod.snd_add, Prod.fst_sub, Prod.snd_sub, Pi.add_apply, Pi.sub_apply, par,
      sub_div, add_div, mul_div_assoc, sum_sub_distrib, sum_add_distrib, ← mul_sum]
    ring

open Classical in
/-- C = ρ_{s₀}(R)/(M̄ N ρ_{s₀}(gR)), whatever the witness and the kernel -/
theorem rejection_const : (prover hv s0 sy h0 hy s ε rep hrep Kn hK Mbar m0 m1).C =
    (∑' x : P.R, ENNReal.ofReal (Real.exp (-(P.nrm x ^ 2 / s0 ^ 2) / 2))) / (Mbar * Fintype.card F *
      ∑' x : P.R, if pp.g ∣ x then ENNReal.ofReal (Real.exp (-(P.nrm x ^ 2 / s0 ^ 2) / 2)) else 0) := by
  set S := prover hv s0 sy h0 hy s ε rep hrep Kn hK Mbar m0 m1
  let r0 : P.R → ℝ≥0∞ := fun x => ENNReal.ofReal (Real.exp (-(P.nrm x ^ 2 / s0 ^ 2) / 2))
  let r1 : (Fin pp.n → P.R) × (Fin pp.M ⊕ ρ → P.R) → ℝ≥0∞ := fun y => ENNReal.ofReal
    (Real.exp (-(∑ k, P.nrm (y.1 k) ^ 2 / pp.sz ^ 2 + ∑ r, P.nrm (y.2 r) ^ 2 / sy r ^ 2) / 2))
  have e : ∀ x, S.ρ x = r0 x.1 * r1 x.2 := fun x => by
    simp only [S, prover, r0, r1]
    rw [← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, normSq]; congr 2; ring
  have tp : ∀ u : P.R → ℝ≥0∞, ∑' p : Point pp ρ, u p.1 * r1 p.2 = (∑' x, u x) * ∑' y, r1 y := fun u => by
    rw [ENNReal.tsum_prod']; simp only [ENNReal.tsum_mul_left, ENNReal.tsum_mul_right]
  have eY : ∀ x, S.ρY x = (if pp.g ∣ x.1 then r0 x.1 else 0) * r1 x.2 := fun x => by
    rw [Setup.ρY, e, ← hv.quot.ker, ite_mul, zero_mul]; rfl
  have t := S.hρ
  have t0 := S.ρ0
  simp only [e] at t t0
  rw [tp] at t t0
  unfold Setup.C
  simp only [e, eY]
  rw [tp r0, tp fun x => if pp.g ∣ x then r0 x else 0, ← mul_assoc, ENNReal.mul_div_mul_right _ _
    (right_ne_zero_of_mul t0) fun h => t (by rw [h, ENNReal.mul_top (left_ne_zero_of_mul t0)])]
  rfl

#print axioms ExactRejection.Setup.kap_eq_zero
#print axioms ExactRejection.Setup.C_le
#print axioms exact_rejection
#print axioms rejection_const
end FieldChallenge
