import Moulin.Proof.Renyi.AdSpec
import Moulin.Proof.Renyi.AdTameUpd

open MeasureTheory ProbabilityTheory Matrix Finset
open scoped ENNReal Nat

set_option linter.unusedSectionVars false

namespace Moulin.Proof.Renyi.Ad

variable {ι : Type} [Fintype ι] [DecidableEq ι]
variable {J : Type} [Fintype J] [DecidableEq J] {V : Type} {Y : Layout ι J}

namespace PrimP

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd

lemma pow_le_fact_exp (t : ℝ) (n : ℕ) : |t| ^ n ≤ (n ! : ℝ) * Real.exp |t| := by
  have h := Real.pow_div_factorial_le_exp (x := |t|) (abs_nonneg t) n
  have hf : (0 : ℝ) < n ! := by exact_mod_cast Nat.factorial_pos n
  rw [div_le_iff₀ hf] at h; linarith

lemma abs_le_l1 (x : ι → ℝ) (i : ι) : |x i| ≤ l1 x :=
  single_le_sum (f := fun i => |x i|) (fun _ _ => abs_nonneg _) (mem_univ i)

lemma tame_poly_coord (P : Polynomial ℝ) (i : ι) : Tame fun x : ι → ℝ => P.eval (x i) := by
  refine Tame.mk ((P.continuous.comp (continuous_apply i)).measurable)
    (∑ n ∈ range (P.natDegree + 1), |P.coeff n| * (n ! : ℝ)) 1 fun x => ?_
  rw [Polynomial.eval_eq_sum_range]
  calc |∑ n ∈ range (P.natDegree + 1), P.coeff n * x i ^ n|
      ≤ ∑ n ∈ range (P.natDegree + 1), |P.coeff n * x i ^ n| := abs_sum_le_sum_abs _ _
    _ = ∑ n ∈ range (P.natDegree + 1), |P.coeff n| * |x i| ^ n := by simp [abs_mul, abs_pow]
    _ ≤ ∑ n ∈ range (P.natDegree + 1), |P.coeff n| * ((n ! : ℝ) * Real.exp |x i|) :=
        sum_le_sum fun n _ => mul_le_mul_of_nonneg_left (pow_le_fact_exp _ n) (abs_nonneg _)
    _ = (∑ n ∈ range (P.natDegree + 1), |P.coeff n| * (n ! : ℝ)) * Real.exp |x i| := by
        rw [sum_mul]; exact sum_congr rfl fun n _ => by ring
    _ ≤ (∑ n ∈ range (P.natDegree + 1), |P.coeff n| * (n ! : ℝ)) * Real.exp (1 * l1 x) := by
        refine mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_)
          (sum_nonneg fun n _ => mul_nonneg (abs_nonneg _) (by positivity))
        rw [one_mul]; exact abs_le_l1 x i

lemma He_eq (k : ℕ) (t : ℝ) : He k t = ((Polynomial.hermite k).map (Int.castRingHom ℝ)).eval t := by
  rw [He, Polynomial.aeval_def, algebraMap_int_eq, Polynomial.eval_map]

lemma tame_He (k : ℕ) (i : ι) : Tame fun x : ι → ℝ => He k (x i) := by
  simp only [He_eq]; exact tame_poly_coord _ i

lemma tame_wick (p : MP ι) : Tame (wick p) := by
  unfold wick
  exact Tame.sum _ fun m _ => (Tame.prod univ fun i _ => tame_He (m i) i).const_mul _

lemma tame_h (k : ℕ) (i : ι) : Tame fun x : ι → ℝ => h k (x i) := by
  unfold h; exact (tame_He k i).div_const _

lemma tame_chaos (S : Finset ι) (K : ℕ) (a : (ι → ℕ) → ℝ) : Tame (chaos S K a) := by
  unfold chaos Hm
  exact Tame.sum _ fun m _ => (Tame.prod univ fun i _ => tame_h (m i) i).const_mul _

lemma l1_mulVec_le (M : Matrix ι ι ℝ) (y : ι → ℝ) :
    l1 (M *ᵥ y) ≤ (∑ i, ∑ j, |M i j|) * l1 y := by
  unfold l1
  rw [sum_mul]
  refine sum_le_sum fun i _ => ?_
  simp only [mulVec, dotProduct]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  rw [sum_mul]
  refine sum_le_sum fun j _ => ?_
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (abs_le_l1 y j) (abs_nonneg _)

lemma measurable_mulVec (M : Matrix ι ι ℝ) : Measurable fun y : ι → ℝ => M *ᵥ y := by
  refine Measurable.of_eval fun i => ?_
  simp only [mulVec, dotProduct]
  exact Finset.measurable_sum _ fun j _ => measurable_const.mul (measurable_pi_apply j)

end PrimP

open Moulin.Proof.Renyi.Ad.PrimP Moulin.Proof.Renyi.Ad.TameP in
lemma Tame.comp_mulVec {G : (ι → ℝ) → ℝ} (hG : Tame G) (M : Matrix ι ι ℝ) :
    Tame fun y => G (M *ᵥ y) := by
  obtain ⟨C, K, hC, hK, b⟩ := hG.bound
  refine Tame.mk (hG.meas.comp (measurable_mulVec M)) C (K * ∑ i, ∑ j, |M i j|) fun y => ?_
  refine (b _).trans (mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 ?_) hC)
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (l1_mulVec_le M y) hK

lemma PrimP.l1_flip (ε : ι → Bool) (y : ι → ℝ) : TameP.l1 (flip ε y) = TameP.l1 y := by
  unfold TameP.l1 flip
  refine sum_congr rfl fun a _ => ?_
  rw [abs_mul]; unfold sgn; split <;> simp

open Moulin.Proof.Renyi.Ad.PrimP Moulin.Proof.Renyi.Ad.TameP in
lemma Tame.comp_flip {G : (ι → ℝ) → ℝ} (hG : Tame G) (ε : ι → Bool) : Tame fun y => G (flip ε y) := by
  obtain ⟨C, K, hC, hK, b⟩ := hG.bound
  have hm : Measurable (flip (ι := ι) ε) :=
    Measurable.of_eval fun a => measurable_const.mul (measurable_pi_apply a)
  exact Tame.mk (hG.meas.comp hm) C K fun y => by rw [← l1_flip ε y]; exact b _

lemma Tame.Pi {G : (ι → ℝ) → ℝ} (hG : Tame G) : Tame (Renyi.Pi G) := by
  unfold Renyi.Pi avg
  exact (Tame.sum univ fun ε _ => hG.comp_flip ε).div_const _

lemma Tame.rot {G : (ι → ℝ) → ℝ} (hG : Tame G) (U : Matrix ι ι ℝ) : Tame (Renyi.rot U G) := by
  unfold Renyi.rot; exact hG.comp_mulVec Uᵀ

namespace PrimP

open Moulin.Proof.Renyi.Ad.TameP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd

lemma tame_FrK (d : ℕ → ℝ) (U : Matrix ι ι ℝ) (r K : ℕ) : Tame (FrK d U r K) := by
  unfold FrK
  exact ((Tame.sum _ fun S _ => tame_chaos S K (dS d S)).rot U).Pi

lemma Nd_ratio (ph : ℝ) (x u : ι → ℝ) :
    Nd ph (u - x) / Nd 1 u = ((√(2 * Real.pi * ph))⁻¹ ^ Fintype.card ι / (√(2 * Real.pi * 1))⁻¹ ^
      Fintype.card ι) * Real.exp (-sq (u - x) / (2 * ph) + sq u / 2) := by
  rw [Nd_eq, Nd_eq, mul_div_mul_comm, ← Real.exp_sub]
  congr 2; ring

lemma exponent_le {ph : ℝ} (h0 : 0 < ph) (h1 : ph ≤ 1) (x u : ι → ℝ) :
    -sq (u - x) / (2 * ph) + sq u / 2 ≤ l1 x / ph * l1 u := by
  unfold sq
  have e : -(∑ a, (u - x) a ^ 2) / (2 * ph) + (∑ a, u a ^ 2) / 2 =
      ∑ a, (-(u a - x a) ^ 2 / (2 * ph) + u a ^ 2 / 2) := by
    rw [sum_add_distrib, ← sum_div, ← sum_div, sum_neg_distrib]; simp
  rw [e]
  have e2 : l1 x / ph * l1 u = ∑ a, l1 x / ph * |u a| := by unfold l1; rw [mul_sum]
  rw [e2]
  refine sum_le_sum fun a _ => ?_
  have k1 : -(u a - x a) ^ 2 / (2 * ph) + u a ^ 2 / 2 ≤ u a * x a / ph := by
    have h3 : u a * x a / ph - (-(u a - x a) ^ 2 / (2 * ph) + u a ^ 2 / 2) =
        (u a ^ 2 * (1 - ph) + x a ^ 2) / (2 * ph) := by field_simp; ring
    have h4 : 0 ≤ (u a ^ 2 * (1 - ph) + x a ^ 2) / (2 * ph) := by
      apply div_nonneg _ (by positivity); nlinarith [sq_nonneg (u a), sq_nonneg (x a)]
    linarith
  have k2 : u a * x a / ph ≤ l1 x / ph * |u a| := by
    rw [div_mul_eq_mul_div, div_le_div_iff_of_pos_right h0]
    calc u a * x a ≤ |u a| * |x a| := by rw [← abs_mul]; exact le_abs_self _
      _ ≤ |u a| * l1 x := mul_le_mul_of_nonneg_left (abs_le_l1 x a) (abs_nonneg _)
      _ = l1 x * |u a| := by ring
  linarith

lemma tame_term {ph : ℝ} (h0 : 0 < ph) (h1 : ph ≤ 1) (x : ι → ℝ) :
    Tame fun u => Real.exp (-sq (u - x) / (2 * ph) + sq u / 2) := by
  have hc : Continuous fun u : ι → ℝ => Real.exp (-sq (u - x) / (2 * ph) + sq u / 2) := by
    unfold sq; fun_prop
  refine Tame.mk hc.measurable 1 (l1 x / ph) fun u => ?_
  rw [abs_of_pos (Real.exp_pos _), one_mul]
  exact Real.exp_le_exp.2 (exponent_le h0 h1 x u)

lemma tame_srcF {Ξ : Type} [Fintype Ξ] (S : Src Ξ ι) {ρ : ℝ} (h0 : 0 ≤ ρ) (h1 : ρ < 1) :
    Tame (S.F ρ) := by
  have hph0 : 0 < 1 - ρ ^ 2 := by nlinarith
  have hph1 : 1 - ρ ^ 2 ≤ 1 := by nlinarith
  have e : S.F ρ = fun u => ∑ ξ, S.w ξ * (((√(2 * Real.pi * (1 - ρ ^ 2)))⁻¹ ^ Fintype.card ι /
      (√(2 * Real.pi * 1))⁻¹ ^ Fintype.card ι) *
      Real.exp (-sq (u - S.x ξ) / (2 * (1 - ρ ^ 2)) + sq u / 2)) := by
    funext u
    unfold Src.F Src.Ex
    rw [sum_div]
    refine sum_congr rfl fun ξ _ => ?_
    rw [mul_div_assoc, Nd_ratio]
  rw [e]
  exact Tame.sum _ fun ξ _ => ((tame_term hph0 hph1 _).const_mul _).const_mul _

lemma cs {f g : (ι → ℝ) → ℝ} (hf : Tame f) (hg : Tame g) :
    (∫ y, f y * g y ∂(γ ι)) ^ 2 ≤ (∫ y, f y ^ 2 ∂(γ ι)) * ∫ y, g y ^ 2 ∂(γ ι) := by
  have iff := (hf.pow 2).integrable
  have igg := (hg.pow 2).integrable
  have ifg := (hf.mul hg).integrable
  have key : ∀ x : ℝ, 0 ≤ (∫ y, f y ^ 2 ∂(γ ι)) * (x * x) + (-2 * ∫ y, f y * g y ∂(γ ι)) * x +
      ∫ y, g y ^ 2 ∂(γ ι) := by
    intro x
    have h0 : 0 ≤ ∫ y, (x * f y - g y) ^ 2 ∂(γ ι) := integral_nonneg fun y => sq_nonneg _
    have e : ∫ y, (x * f y - g y) ^ 2 ∂(γ ι) = (∫ y, f y ^ 2 ∂(γ ι)) * (x * x) +
        (-2 * ∫ y, f y * g y ∂(γ ι)) * x + ∫ y, g y ^ 2 ∂(γ ι) := by
      have e1 : (fun y => (x * f y - g y) ^ 2) =
          fun y => (x * x) * f y ^ 2 + (-2 * x) * (f y * g y) + g y ^ 2 := by
        funext y; ring
      have i1 : Integrable (fun y => x * x * f y ^ 2 + -2 * x * (f y * g y)) (γ ι) :=
        (iff.const_mul _).add (ifg.const_mul _)
      rw [e1, integral_add i1 igg, integral_add (iff.const_mul _) (ifg.const_mul _),
        integral_const_mul, integral_const_mul]
      ring
    rw [← e]; exact h0
  have hd := discrim_le_zero key
  unfold discrim at hd
  nlinarith

lemma jensen_even {f : (ι → ℝ) → ℝ} (hf : Tame f) {n : ℕ} (hn : Even n) :
    (∫ y, f y ∂(γ ι)) ^ n ≤ ∫ y, f y ^ n ∂(γ ι) :=
  (hn.convexOn_pow (𝕜 := ℝ)).map_integral_le (continuous_pow n).continuousOn isClosed_univ
    (Filter.Eventually.of_forall fun _ => Set.mem_univ _) hf.integrable (hf.pow n).integrable

lemma jensen_nonneg {f : (ι → ℝ) → ℝ} (hf : Tame f) (hf0 : ∀ y, 0 ≤ f y) (n : ℕ) :
    (∫ y, f y ∂(γ ι)) ^ n ≤ ∫ y, f y ^ n ∂(γ ι) :=
  (convexOn_pow n).map_integral_le (continuous_pow n).continuousOn isClosed_Ici
    (Filter.Eventually.of_forall fun y => Set.mem_Ici.2 (hf0 y)) hf.integrable (hf.pow n).integrable

lemma cs_pow {W g : (ι → ℝ) → ℝ} (hW : Tame W) (hg : Tame g) (q : ℕ) :
    (∫ y, W y * g y ∂(γ ι)) ^ (2 * q) ≤ (∫ y, W y ^ 2 ∂(γ ι)) ^ q * ∫ y, g y ^ (2 * q) ∂(γ ι) := by
  have h1 := cs hW hg
  have h2 := jensen_nonneg (hg.pow 2) (fun y => sq_nonneg (g y)) q
  have h3 : (fun y => (g y ^ 2) ^ q) = fun y => g y ^ (2 * q) := by funext y; rw [← pow_mul]
  rw [h3] at h2
  have hW0 : 0 ≤ ∫ y, W y ^ 2 ∂(γ ι) := integral_nonneg fun y => sq_nonneg _
  have hg0 : 0 ≤ ∫ y, g y ^ 2 ∂(γ ι) := integral_nonneg fun y => sq_nonneg _
  calc (∫ y, W y * g y ∂(γ ι)) ^ (2 * q) = ((∫ y, W y * g y ∂(γ ι)) ^ 2) ^ q := by rw [pow_mul]
    _ ≤ ((∫ y, W y ^ 2 ∂(γ ι)) * ∫ y, g y ^ 2 ∂(γ ι)) ^ q :=
        pow_le_pow_left₀ (sq_nonneg _) h1 q
    _ = (∫ y, W y ^ 2 ∂(γ ι)) ^ q * (∫ y, g y ^ 2 ∂(γ ι)) ^ q := mul_pow _ _ _
    _ ≤ (∫ y, W y ^ 2 ∂(γ ι)) ^ q * ∫ y, g y ^ (2 * q) ∂(γ ι) :=
        mul_le_mul_of_nonneg_left h2 (pow_nonneg hW0 q)

lemma TP_one_add (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) {P : Type} (T : Finset P)
    (G : P → (ι → ℝ) → ℝ) (hG : ∀ π ∈ T, Tame (G π)) (w : ι → ℝ) :
    TP ρ Smax gb A d (fun y => 1 + ∑ π ∈ T, G π y) w =
      EWd ρ Smax gb A d + ∑ π ∈ T, TP ρ Smax gb A d (G π) w := by
  unfold TP
  have hWD := tame_WD ρ Smax gb A d
  have e : (fun z => WD ρ Smax gb A d z * (1 + ∑ π ∈ T, G π (z - uD ρ A d))) =
      fun z => WD ρ Smax gb A d z + ∑ π ∈ T, WD ρ Smax gb A d z * G π (z - uD ρ A d) := by
    funext z; rw [mul_add, mul_one, mul_sum]
  rw [e, mg_add hWD (Tame.sum _ fun π hπ => hWD.mul ((hG π hπ).comp_sub _)),
    mg_sum _ (fun π hπ => hWD.mul ((hG π hπ).comp_sub _))]
  congr 1
  rw [mg_of_dep (dep_WD ρ Smax gb A d)]; rfl

lemma TQ_one_add (d : Dst J V) {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ)
    (hG : ∀ π ∈ T, Tame (G π)) (w : ι → ℝ) :
    TQ Y d (fun y => 1 + ∑ π ∈ T, G π y) w = 1 + ∑ π ∈ T, TQ Y d (G π) w := by
  unfold TQ
  rw [mg_add (Tame.const 1) (Tame.sum _ hG), mg_sum _ hG, mg_const]

lemma PP_one_add (ρ Smax gb : ℝ) (A : Acts Y V) {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ)
    (hG : ∀ π ∈ T, Tame (G π)) (s : St ι J V) :
    PP ρ Smax gb A (fun y => 1 + ∑ π ∈ T, G π y) s =
      EWd ρ Smax gb A s.1 + ∑ π ∈ T, PP ρ Smax gb A (G π) s := by
  unfold PP
  have e : TP ρ Smax gb A s.1 (fun y => 1 + ∑ π ∈ T, G π y) =
      fun w => EWd ρ Smax gb A s.1 + ∑ π ∈ T, TP ρ Smax gb A s.1 (G π) w := by
    funext w; exact TP_one_add ρ Smax gb A s.1 T G hG w
  rw [e, mg_add (Tame.const _) (Tame.sum _ fun π hπ => tame_TP ρ Smax gb A s.1 (hG π hπ)),
    mg_sum _ (fun π hπ => tame_TP ρ Smax gb A s.1 (hG π hπ)), mg_const]

lemma QQ_one_add {P : Type} (T : Finset P) (G : P → (ι → ℝ) → ℝ) (hG : ∀ π ∈ T, Tame (G π))
    (s : St ι J V) :
    QQ Y (fun y => 1 + ∑ π ∈ T, G π y) s = 1 + ∑ π ∈ T, QQ Y (G π) s := by
  unfold QQ
  have e : TQ Y s.1 (fun y => 1 + ∑ π ∈ T, G π y) = fun w => 1 + ∑ π ∈ T, TQ Y s.1 (G π) w := by
    funext w; exact TQ_one_add s.1 T G hG w
  rw [e, mg_add (Tame.const _) (Tame.sum _ fun π hπ => tame_TQ s.1 (hG π hπ)),
    mg_sum _ (fun π hπ => tame_TQ s.1 (hG π hπ)), mg_const]

lemma PP_one (ρ Smax gb : ℝ) (A : Acts Y V) (s : St ι J V) :
    PP ρ Smax gb A (fun _ => 1) s = EWd ρ Smax gb A s.1 := by
  have := PP_one_add ρ Smax gb A (∅ : Finset Unit) (fun _ _ => 0) (by simp) s
  simpa using this

lemma QQ_one (s : St ι J V) : QQ Y (fun _ => 1) s = 1 := by
  have := QQ_one_add (Y := Y) (∅ : Finset Unit) (fun _ _ => 0) (by simp) s
  simpa using this

lemma integral_wl (u : ι → ℝ) : ∫ y, wl u y ∂(γ ι) = 1 := by
  have h := integral_wl_shift u 0 1
  simp only [zero_add, one_smul, one_pow, one_mul] at h
  rw [h]; simp [dotProduct]

lemma integral_W1_ge (ρ Smax gb : ℝ) (A : Acts Y V) (hB : Base ρ Smax gb A) (j : J) (b : V) :
    1 ≤ ∫ y, W1 ρ Smax gb A j b y ∂(γ ι) := by
  have hg0 := hB.g_pos j b
  have hg1 : A.g j b < 1 := (hB.g_le j b).trans_lt hB.gb_lt
  have hgb : 0 ≤ gb := hg0.le.trans (hB.g_le j b)
  unfold W1 ut1
  rw [integral_div, integral_add ((Tame.const 1).sub ((tame_wl _).const_mul _)).integrable
    ((tame_psi1 Smax _).const_mul _).integrable,
    integral_sub (integrable_const _) ((tame_wl _).const_mul _).integrable, integral_const_mul,
    integral_const_mul, integral_wl]
  rw [le_div_iff₀ (by linarith)]
  have : 0 ≤ ∫ y, psi1 Smax (A.vt ρ j b) y ∂(γ ι) := integral_nonneg fun y => le_max_right _ _
  simp; nlinarith

lemma EWd_eq (ρ Smax gb : ℝ) (A : Acts Y V) (d : Dst J V) :
    EWd ρ Smax gb A d = ∏ j, ∫ y, wf ρ Smax gb A y (d j) j ∂(γ ι) := by
  unfold EWd
  have hm : ∀ j, Measurable fun y => wf ρ Smax gb A y (d j) j := fun j => by
    rcases h : d j with _ | ⟨b, _ | _⟩ <;> simp only [wf]
    · exact measurable_const
    · exact (tame_W1 ρ Smax gb A j b).meas
    · exact measurable_const
  have hd : ∀ j, Dep (Y.I j) fun y => wf ρ Smax gb A y (d j) j := fun j => by
    rcases h : d j with _ | ⟨b, _ | _⟩ <;> simp only [wf]
    · exact fun _ _ _ => rfl
    · exact dep_W1 ρ Smax gb A j b
    · exact fun _ _ _ => rfl
  have hi : ∀ j, Integrable (fun y => wf ρ Smax gb A y (d j) j) (γ ι) := fun j => by
    rcases h : d j with _ | ⟨b, _ | _⟩ <;> simp only [wf]
    · exact integrable_const _
    · exact (tame_W1 ρ Smax gb A j b).integrable
    · exact integrable_const _
  exact (indep_prod Y.disj hm hd hi univ).2

lemma EWd_bounds (ρ Smax gb : ℝ) (A : Acts Y V) (hB : Base ρ Smax gb A) (μ1 : ℝ) (hμ : 0 ≤ μ1)
    (hW : ∀ j b, ∫ y, W1 ρ Smax gb A j b y ∂(γ ι) ≤ 1 + μ1) (d : Dst J V) :
    1 ≤ EWd ρ Smax gb A d ∧ EWd ρ Smax gb A d ≤ (1 + μ1) ^ Fintype.card J := by
  rw [EWd_eq]
  have hf : ∀ j, 1 ≤ ∫ y, wf ρ Smax gb A y (d j) j ∂(γ ι) ∧
      ∫ y, wf ρ Smax gb A y (d j) j ∂(γ ι) ≤ 1 + μ1 := fun j => by
    rcases h : d j with _ | ⟨b, _ | _⟩ <;> simp only [wf]
    · simp; linarith
    · exact ⟨integral_W1_ge ρ Smax gb A hB j b, hW j b⟩
    · simp; linarith
  refine ⟨?_, ?_⟩
  · calc (1 : ℝ) = ∏ _j : J, (1 : ℝ) := by simp
      _ ≤ ∏ j, ∫ y, wf ρ Smax gb A y (d j) j ∂(γ ι) :=
        prod_le_prod₀ (fun _ _ => zero_le_one) fun j _ => (hf j).1
  calc ∏ j, ∫ y, wf ρ Smax gb A y (d j) j ∂(γ ι) ≤ ∏ _j : J, (1 + μ1) :=
        prod_le_prod₀ (fun j _ => by linarith [(hf j).1]) fun j _ => (hf j).2
    _ = (1 + μ1) ^ Fintype.card J := by simp

end PrimP

open Moulin.Proof.Renyi.Ad.PrimP in
theorem specTame (Ξ ι J V : Type) [Fintype Ξ] [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    SpecTame Ξ ι J V := by
  refine ⟨tame_wick, fun d U r K _ => tame_FrK d U r K, fun S ρ h0 h1 => tame_srcF S h0 h1, ?_⟩
  intro Y ρ Smax gb A hB
  refine ⟨fun s => PP_one ρ Smax gb A s, fun s => QQ_one s,
    fun T G hG s => ⟨PP_one_add ρ Smax gb A T G hG s, QQ_one_add T G hG s⟩,
    fun G hG d => ⟨(tame_PP ρ Smax gb A d hG).meas, (tame_QQ d hG).meas⟩,
    fun d => (tame_ell ρ A d).meas, fun μ1 hμ hW d => EWd_bounds ρ Smax gb A hB μ1 hμ hW d⟩

open Moulin.Proof.Renyi.Ad.PrimP Moulin.Proof.Renyi.Ad.MgP Moulin.Proof.Renyi.Ad.Upd in
theorem specPair (ι J V : Type) [Fintype ι] [DecidableEq ι] [Fintype J] [DecidableEq J] :
    SpecPair ι J V := by
  intro Y ρ Smax gb A hB P T G hG s j Φ hs hΦ hΦd
  have hTP : ∀ π ∈ T, Tame (TP ρ Smax gb A s.1 (G π)) := fun π hπ => tame_TP ρ Smax gb A s.1 (hG π hπ)
  have e : (fun z => Φ z * TP ρ Smax gb A s.1 (fun y => 1 + ∑ π ∈ T, G π y) z) =
      fun z => EWd ρ Smax gb A s.1 * Φ z + ∑ π ∈ T, Φ z * TP ρ Smax gb A s.1 (G π) z := by
    funext z; rw [TP_one_add ρ Smax gb A s.1 T G hG z, mul_add, mul_sum]; ring
  rw [e, mg_add (hΦ.const_mul _) (Tame.sum _ fun π hπ => hΦ.mul (hTP π hπ)),
    mg_sum _ (fun π hπ => hΦ.mul (hTP π hπ)), mg_const_mul,
    mg_of_dep (dep_mono (I_sub_unt hs) hΦd)]

end Moulin.Proof.Renyi.Ad
