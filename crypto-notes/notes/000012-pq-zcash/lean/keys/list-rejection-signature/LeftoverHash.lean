import PublicOffset
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Base

/-! Order-o leftover hash (cut and balance), N' keys, finite form. -/
set_option linter.unusedSectionVars false
open Finset Function
namespace ListRejectionSig.ListSignerMasking

section Pt
variable {V : Type*} [Fintype V]

/-- one-sided distance sum (q - p)_+ : TV for two laws, and 1 when q is a law and p = 0
(a sampler that never stops is charged distance 1) -/
noncomputable def dpos (q p : V → ℝ) : ℝ := ∑ v, max (q v - p v) 0

theorem max0 (x : ℝ) : max x 0 = (|x| + x) / 2 := by
  rcases le_total x 0 with h | h
  · rw [max_eq_right h, abs_of_nonpos h]; ring
  · rw [max_eq_left h, abs_of_nonneg h]; ring

theorem dpos_eq (q p : V → ℝ) : dpos q p = tv p q + (∑ v, q v - ∑ v, p v) / 2 := by
  simp only [dpos, tv, max0, ← sum_div, sum_add_distrib, sum_sub_distrib, abs_sub_comm (q _)]; ring

theorem tv_le_dpos (q p : V → ℝ) (h : ∑ v, p v ≤ ∑ v, q v) : tv p q ≤ dpos q p := by
  rw [dpos_eq]; linarith

/-- the cut-and-balance inequality, with the factor 1/2 on the cut l1 term -/
theorem core_pt (a a' b b' : V → ℝ) (p : ℝ) (ha : ∀ v, 0 ≤ a v) (hb : ∀ v, 0 ≤ b v) (haa : ∀ v, a' v ≤ a v)
    (hbb : ∀ v, b' v ≤ b v) (hp : 0 < p) :
    dpos (fun v => b v / ∑ v, b v) (fun v => a v / ∑ v, a v)
      ≤ (∑ v, (b v - b' v) + (1 / 2) * ∑ v, |a' v - b' v| + (1 / 2) * |∑ v, a' v - ∑ v, b' v|
        + |∑ v, a v - ∑ v, b v| + 2 * |∑ v, b v - p|) / p := by
  have h1 := tv_rescale a p ha hp
  have h2 := tv_rescale b p hb hp
  have h3 : dpos b' a' ≤ (1 / 2) * ∑ v, |a' v - b' v| + (1 / 2) * |∑ v, a' v - ∑ v, b' v| := by
    rw [dpos_eq, tv]; linarith [neg_abs_le (∑ v, a' v - ∑ v, b' v)]
  have h4 : dpos (fun v => b v / ∑ v, b v) (fun v => a v / ∑ v, a v)
      ≤ ∑ v, (|b v / (∑ v, b v) - b v / p| + ((b v - b' v) + max (b' v - a' v) 0) / p
        + |a v / (∑ v, a v) - a v / p|) := by
    refine sum_le_sum fun v _ => ?_
    have e1 : b v / p - a v / p ≤ ((b v - b' v) + max (b' v - a' v) 0) / p := by
      rw [← sub_div]; gcongr; linarith [le_max_left (b' v - a' v) 0, haa v]
    have e2 : 0 ≤ ((b v - b' v) + max (b' v - a' v) 0) / p :=
      div_nonneg (by linarith [le_max_right (b' v - a' v) 0, hbb v]) hp.le
    refine max_le ?_ (by positivity)
    linarith [le_abs_self (b v / (∑ v, b v) - b v / p), neg_abs_le (a v / (∑ v, a v) - a v / p)]
  rw [sum_add_distrib, sum_add_distrib, ← sum_div, sum_add_distrib] at h4
  have h5 : |∑ v, a v - p| / p ≤ (|∑ v, a v - ∑ v, b v| + |∑ v, b v - p|) / p := by
    gcongr; exact abs_sub_le _ _ _
  have h6 := div_le_div_of_nonneg_right h3 hp.le
  unfold tv at h1 h2
  unfold dpos at h6
  simp only [add_div, mul_div_assoc] at *
  linarith

theorem wcs (w F : V → ℝ) (hw : ∀ v, 0 ≤ w v) (h1 : ∑ v, w v ≤ 1) :
    ∑ v, w v * |F v| ≤ Real.sqrt (∑ v, w v * F v ^ 2) := by
  have := Real.sum_sqrt_mul_sqrt_le (univ : Finset V) (f := w) (g := fun v => w v * F v ^ 2) hw
    (fun v => mul_nonneg (hw v) (sq_nonneg _))
  refine le_trans (le_of_eq (sum_congr rfl fun v _ => ?_)) (this.trans
    (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr h1)))
  rw [Real.sqrt_mul (hw v), ← mul_assoc, Real.mul_self_sqrt (hw v), Real.sqrt_sq_eq_abs]
end Pt

section Order
variable {X S : Type*} [Fintype X] [Fintype S]

/-- X = sum om^o mu^(-s), o = 1 + s -/
noncomputable def Xo (s : ℝ) (om : X × S → ℝ) (m : S → ℝ) : ℝ := ∑ z, om z ^ (1 + s) * m z.2 ^ (-s)

/-- P with the terms om > gam mu(Z) removed -/
noncomputable def cutW (γ : ℝ) (om : X × S → ℝ) (m : S → ℝ) (P : X × S → ℝ) (z : X × S) : ℝ :=
  if om z ≤ γ * m z.2 then P z else 0

variable {s γ pmin : ℝ} {om P : X × S → ℝ} {m : S → ℝ}

theorem cutW_bd (hP : ∀ z, 0 ≤ P z) (z) : 0 ≤ cutW γ om m P z ∧ cutW γ om m P z ≤ P z := by
  unfold cutW; split_ifs; exacts [⟨hP z, le_rfl⟩, ⟨le_rfl, hP z⟩]

/-- cut mass ≤ gam^(-s) X / pmin -/
theorem cut_mass (hs : 0 < s) (hγ : 0 < γ) (hpm : 0 < pmin) (ho : ∀ z, 0 ≤ om z) (hm : ∀ y, 0 < m y)
    (hPo : ∀ z, P z ≤ om z / pmin) :
    ∑ z, (P z - cutW γ om m P z) ≤ γ ^ (-s) * Xo s om m / pmin := by
  rw [Xo, mul_sum, sum_div]
  refine sum_le_sum fun z _ => ?_
  have := ho z; have := hm z.2
  unfold cutW; split_ifs with h
  · rw [sub_self]; positivity
  · rw [sub_zero]
    refine (hPo z).trans (div_le_div_of_nonneg_right ?_ hpm.le)
    have h' : γ * m z.2 < om z := not_le.mp h
    have h0 : 0 < om z := lt_trans (by positivity) h'
    have : om z ^ (-s) ≤ (γ * m z.2) ^ (-s) := Real.rpow_le_rpow_of_nonpos (by positivity) h'.le (by linarith)
    calc om z = om z ^ (1 + s) * om z ^ (-s) := by rw [← Real.rpow_add h0]; simp
      _ ≤ om z ^ (1 + s) * (γ * m z.2) ^ (-s) := by gcongr
      _ = _ := by rw [Real.mul_rpow hγ.le (hm _).le]; ring

/-- diagonal: sum_Z sqrt(A sum_r P'^2) ≤ sqrt(A gam^(1-s) X) / pmin -/
theorem cut_diag (_hs : 0 < s) (hs1 : s ≤ 1) (hγ : 0 < γ) (hpm : 0 < pmin) (ho : ∀ z, 0 ≤ om z)
    (hm : ∀ y, 0 < m y) (hm1 : ∑ y, m y ≤ 1) (hP : ∀ z, 0 ≤ P z) (hPo : ∀ z, P z ≤ om z / pmin)
    {A : ℝ} (hA : 0 ≤ A) :
    ∑ y, Real.sqrt (A * ∑ x, cutW γ om m P (x, y) ^ 2) ≤ Real.sqrt (A * (γ ^ (1 - s) * Xo s om m)) / pmin := by
  have pt : ∀ z, cutW γ om m P z ^ 2 ≤ m z.2 * (γ ^ (1 - s) * (om z ^ (1 + s) * m z.2 ^ (-s)) / pmin ^ 2) := by
    intro z
    have := ho z; have := hm z.2
    unfold cutW; split_ifs with h
    · have e1 : om z ^ 2 = om z ^ (1 + s) * om z ^ (1 - s) := by
        rw [← Real.rpow_add' (ho z) (by norm_num), ← Real.rpow_natCast]; congr 1; push_cast; ring
      have e2 : om z ^ (1 - s) ≤ (γ * m z.2) ^ (1 - s) := Real.rpow_le_rpow (ho z) h (by linarith)
      have e3 : m z.2 ^ (1 - s) = m z.2 * m z.2 ^ (-s) := by
        rw [sub_eq_add_neg, Real.rpow_add (hm _), Real.rpow_one]
      calc P z ^ 2 ≤ (om z / pmin) ^ 2 := by gcongr; exacts [hP z, hPo z]
        _ = om z ^ (1 + s) * om z ^ (1 - s) / pmin ^ 2 := by rw [div_pow, e1]
        _ ≤ om z ^ (1 + s) * (γ * m z.2) ^ (1 - s) / pmin ^ 2 := by gcongr
        _ = _ := by rw [Real.mul_rpow hγ.le (hm _).le, e3]; ring
    · rw [zero_pow two_ne_zero]; positivity
  set g : S → ℝ := fun y => A * ∑ x, γ ^ (1 - s) * (om (x, y) ^ (1 + s) * m y ^ (-s)) / pmin ^ 2 with hg
  have g0 : ∀ y, 0 ≤ g y := fun y => mul_nonneg hA (sum_nonneg fun x _ => by
    have := ho (x, y); have := hm y; positivity)
  have cs := Real.sum_sqrt_mul_sqrt_le (univ : Finset S) (f := m) (g := g) (fun y => (hm y).le) g0
  calc _ ≤ ∑ y, Real.sqrt (m y) * Real.sqrt (g y) := sum_le_sum fun y _ => by
        rw [← Real.sqrt_mul (hm y).le]
        refine Real.sqrt_le_sqrt ?_
        rw [hg, mul_left_comm, mul_sum univ _ (m y)]
        exact mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => pt (x, y)) hA
    _ ≤ Real.sqrt (∑ y, g y) := cs.trans
        (mul_le_of_le_one_left (Real.sqrt_nonneg _) (Real.sqrt_le_one.mpr hm1))
    _ = _ := by
        have : ∑ y, g y = A * (γ ^ (1 - s) * Xo s om m) / pmin ^ 2 := by
          simp only [hg, Xo, Fintype.sum_prod_type_right, ← mul_sum, ← sum_div]; ring
        rw [this, Real.sqrt_div' _ (sq_nonneg _), Real.sqrt_sq hpm.le]

/-- the balanced value X^(1/o) A^(s/o) -/
noncomputable def bal (s Xb A : ℝ) : ℝ := Xb ^ (1 / (1 + s)) * A ^ (s / (1 + s))

theorem balance {Xb A : ℝ} (hs : 0 < s) (hX : 0 < Xb) (hA : 0 < A) :
    ((Xb / A) ^ (1 / (1 + s))) ^ (-s) * Xb = bal s Xb A ∧
    Real.sqrt (A * (((Xb / A) ^ (1 / (1 + s))) ^ (1 - s) * Xb)) = bal s Xb A := by
  have h : (1 + s) ≠ 0 := by positivity
  obtain ⟨x, rfl⟩ : ∃ x, Xb = Real.exp x := ⟨_, (Real.exp_log hX).symm⟩
  obtain ⟨a, rfl⟩ : ∃ a, A = Real.exp a := ⟨_, (Real.exp_log hA).symm⟩
  simp only [bal, ← Real.exp_sub, ← Real.exp_mul, ← Real.exp_add, ← Real.exp_half, Real.exp_eq_exp]
  constructor <;> field_simp <;> ring

/-- closed form of bal at X = 2^(-s H) -/
theorem bal_pow2 {H N Q : ℝ} (hs : 0 < s) (hN : 0 < N) (hQ : 0 < Q) :
    bal s ((2 : ℝ) ^ (-s * H)) (N * Q) = (2 : ℝ) ^ (-s * ((H - Real.logb 2 Q) - Real.logb 2 N) / (1 + s)) := by
  have h : (1 + s) ≠ 0 := by positivity
  have e : N * Q = (2 : ℝ) ^ (Real.logb 2 N + Real.logb 2 Q) := by
    rw [Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) hN, Real.rpow_logb two_pos (by norm_num) hQ]
  rw [bal, e, ← Real.rpow_mul zero_le_two, ← Real.rpow_mul zero_le_two, ← Real.rpow_add two_pos]
  congr 1; field_simp; ring

/-- cut and balance: some 0 ≤ P' ≤ P has both the cut mass and the diagonal ≤ bal / pmin -/
theorem cut_balance {Xb A : ℝ} (hs : 0 < s) (hs1 : s ≤ 1) (hpm : 0 < pmin) (ho : ∀ z, 0 ≤ om z)
    (hm : ∀ y, 0 < m y) (hm1 : ∑ y, m y ≤ 1) (hP : ∀ z, 0 ≤ P z) (hPo : ∀ z, P z ≤ om z / pmin)
    (hX : 0 < Xb) (hXb : Xo s om m ≤ Xb) (hA : 0 < A) :
    ∃ P' : X × S → ℝ, (∀ z, 0 ≤ P' z) ∧ (∀ z, P' z ≤ P z) ∧ ∑ z, (P z - P' z) ≤ bal s Xb A / pmin ∧
      ∑ y, Real.sqrt (A * ∑ x, P' (x, y) ^ 2) ≤ bal s Xb A / pmin := by
  have hγ : 0 < (Xb / A) ^ (1 / (1 + s)) := by positivity
  obtain ⟨b1, b2⟩ := balance hs hX hA
  refine ⟨cutW ((Xb / A) ^ (1 / (1 + s))) om m P, fun z => (cutW_bd hP z).1, fun z => (cutW_bd hP z).2,
    (cut_mass hs hγ hpm ho hm hPo).trans ?_, (cut_diag hs hs1 hγ hpm ho hm hm1 hP hPo hA.le).trans ?_⟩
  · rw [← b1]; gcongr
  · rw [← b2]; gcongr

/-- X for the joint side (c, Z) with c drawn from pi is the pi-mean of the per-c values -/
theorem Xo_avg {C : Type*} [Fintype C] (π : C → ℝ) (hπ : ∀ c, 0 < π c) (o : C → X × S → ℝ) (μ : C → S → ℝ)
    (ho : ∀ c z, 0 ≤ o c z) (hμ : ∀ c y, 0 ≤ μ c y) :
    Xo s (fun z : X × (C × S) => π z.2.1 * o z.2.1 (z.1, z.2.2)) (fun v => π v.1 * μ v.1 v.2)
      = ∑ c, π c * Xo s (o c) (μ c) := by
  simp only [Xo, Fintype.sum_prod_type, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun c _ => sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [Real.mul_rpow (hπ c).le (ho _ _), Real.mul_rpow (hπ c).le (hμ _ _), mul_mul_mul_comm,
    ← Real.rpow_add (hπ c)]
  simp
end Order

section Main
variable {K B I X S Y : Type*} [Fintype K] [Fintype B] [Fintype I] [Fintype X] [Fintype S] [Fintype Y]
  [DecidableEq Y] [Nonempty Y]

/-- second-moment hypothesis on the family (one key), for weights supported on Box -/
def Mom (μ : K → ℝ) (g : K → X → Y) (Box : Set X) (Q : ℝ) : Prop :=
  ∀ p : X → ℝ, (∀ x, 0 ≤ p x) → (∀ x, x ∉ Box → p x = 0) → mom2 μ (unif Y) g p ≤ Q * ∑ x, p x ^ 2

/-- E max_i |dev_i| ≤ sqrt(kappa sum_i E dev_i^2), under any law l of (k,b,u) with density ≤ kappa on (k,u) -/
theorem dev_sel {μ : K → ℝ} (hμ : ∀ k, 0 ≤ μ k) (l : K → B → Y → ℝ) (hl : ∀ k b u, 0 ≤ l k b u) {κ Q : ℝ}
    (hκ : 0 ≤ κ) (h1 : ∀ k u, ∑ b, l k b u ≤ κ * unif Y u) (h2 : ∑ k, μ k * ∑ b, ∑ u, l k b u ≤ 1)
    (g : I → K → X → Y) {Box : Set X} (hg : ∀ i, Mom μ (g i) Box Q) (sel : K → B → I)
    (p : X → ℝ) (hp : ∀ x, 0 ≤ p x) (hpB : ∀ x, x ∉ Box → p x = 0) :
    ∑ k, μ k * ∑ b, ∑ u, l k b u * |Fintype.card Y * hit (g (sel k b) k) p u - ∑ x, p x|
      ≤ Real.sqrt (Fintype.card I * κ * Q * ∑ x, p x ^ 2) := by
  set d : I → K → Y → ℝ := fun i k u => Fintype.card Y * hit (g i k) p u - ∑ x, p x with hd
  have := wcs (fun v : K × B × Y => μ v.1 * l v.1 v.2.1 v.2.2) (fun v => d (sel v.1 v.2.1) v.1 v.2.2)
    (fun v => mul_nonneg (hμ _) (hl _ _ _)) (by simpa only [Fintype.sum_prod_type, ← mul_sum] using h2)
  simp only [Fintype.sum_prod_type, mul_assoc, ← mul_sum] at this
  refine this.trans (Real.sqrt_le_sqrt ?_)
  calc _ ≤ ∑ k, μ k * ∑ u, κ * unif Y u * ∑ i, d i k u ^ 2 := by
        refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left ?_ (hμ k)
        rw [sum_comm]
        refine sum_le_sum fun u _ => le_trans ?_ (mul_le_mul_of_nonneg_right (h1 k u)
          (sum_nonneg fun i _ => sq_nonneg _))
        rw [sum_mul]
        exact sum_le_sum fun b _ => mul_le_mul_of_nonneg_left
          (single_le_sum (f := fun i => d i k u ^ 2) (fun _ _ => sq_nonneg _) (mem_univ _)) (hl _ _ _)
    _ = ∑ i, κ * mom2 μ (unif Y) (g i) p := by
        simp only [mom2, mul_sum (s := (univ : Finset K)), mul_sum (s := (univ : Finset Y)),
          mul_sum (s := (univ : Finset I))]
        conv_rhs => rw [sum_comm]
        refine sum_congr rfl fun k _ => ?_
        conv_rhs => rw [sum_comm]
        exact sum_congr rfl fun u _ => sum_congr rfl fun i _ => by simp only [hd]; ring
    _ ≤ ∑ _i : I, κ * (Q * ∑ x, p x ^ 2) :=
        sum_le_sum fun i _ => mul_le_mul_of_nonneg_left (hg i p hp hpB) hκ
    _ = _ := by simp [mul_assoc]

/-- un-normalised real weight of (rk, side): lam(rk, side) |Y| sum_r P(r, side) [g r = rk] -/
noncomputable def wR (lam : Y → S → ℝ) (g : X → Y) (P : X × S → ℝ) (v : Y × S) : ℝ :=
  lam v.1 v.2 * (Fintype.card Y * hit g (fun x => P (x, v.2)) v.1)
/-- un-normalised key-free weight -/
noncomputable def wI (lam : Y → S → ℝ) (P : X × S → ℝ) (v : Y × S) : ℝ := lam v.1 v.2 * ∑ x, P (x, v.2)
noncomputable def nrm {V : Type*} [Fintype V] (a : V → ℝ) (v : V) : ℝ := a v / ∑ v, a v

variable {s pmin Xb κ Q : ℝ} {om P : X × S → ℝ} {m : S → ℝ} {μ : K → ℝ} {Box : Set X}

/-- the order-o data: 0 ≤ P ≤ om / pmin, supported on Box, X ≤ Xb -/
structure Ord (s pmin Xb : ℝ) (om P : X × S → ℝ) (m : S → ℝ) (Box : Set X) : Prop where
  s0 : 0 < s
  s1 : s ≤ 1
  pm : 0 < pmin
  om0 : ∀ z, 0 ≤ om z
  m0 : ∀ y, 0 < m y
  m1 : ∑ y, m y ≤ 1
  P0 : ∀ z, 0 ≤ P z
  Pom : ∀ z, P z ≤ om z / pmin
  PB : ∀ z, z.1 ∉ Box → P z = 0
  P1 : 0 < ∑ z, P z
  X0 : 0 < Xb
  X1 : Xo s om m ≤ Xb

/-- **Leftover hash, with a key-free acceptance weight lam (grid for rk and grid condition on V).**
b = (e, e') has weight W k b; lam k b rk side has mean ≤ kappa/|Y| over b; sel picks the worst key.
e0, e1 bound the fluctuation of the total masses (hypotheses here). -/
theorem lhl_grid [Nonempty I] (h : Ord s pmin Xb om P m Box) (hμ : ∀ k, 0 ≤ μ k) (hκ : 0 < κ) (hQ : 0 < Q)
    (W : K → B → ℝ) (hW : ∀ k b, 0 ≤ W k b) (lam : K → B → Y → S → ℝ) (hl : ∀ k b u y, 0 ≤ lam k b u y)
    (h1 : ∀ k u y, ∑ b, W k b * lam k b u y ≤ κ * unif Y u)
    (h2 : ∀ y, ∑ k, μ k * ∑ b, ∑ u, W k b * lam k b u y ≤ 1)
    (g : I → K → X → Y) (hg : ∀ i, Mom μ (g i) Box Q) (sel : K → B → I) {e0 e1 : ℝ}
    (he0 : ∀ P' : X × S → ℝ, (∀ z, 0 ≤ P' z) → (∀ z, P' z ≤ P z) → ∑ k, μ k * ∑ b, W k b *
      |∑ v, wR (lam k b) (g (sel k b) k) P' v - ∑ v, wI (lam k b) P' v| ≤ e0)
    (he1 : ∑ k, μ k * ∑ b, W k b * |∑ v, wI (lam k b) P v - ∑ z, P z| ≤ e1) :
    ∑ k, μ k * ∑ b, W k b * dpos (nrm (wI (lam k b) P)) (nrm (wR (lam k b) (g (sel k b) k) P))
      ≤ ((3 / 2) * bal s Xb (Fintype.card I * κ * Q) / pmin + (3 / 2) * e0 + 2 * e1) / ∑ z, P z := by
  obtain ⟨P', p0, p1, c1, c2⟩ := cut_balance (A := Fintype.card I * κ * Q) h.s0 h.s1 h.pm h.om0 h.m0 h.m1
    h.P0 h.Pom h.X0 h.X1 (by positivity)
  have hN : (0 : ℝ) < Fintype.card Y := by positivity
  have pt := fun k b => core_pt (wR (lam k b) (g (sel k b) k) P) (wR (lam k b) (g (sel k b) k) P')
    (wI (lam k b) P) (wI (lam k b) P') (∑ z, P z)
    (fun v => mul_nonneg (hl _ _ _ _) (mul_nonneg hN.le
      (sum_nonneg fun x _ => mul_nonneg (h.P0 _) (ind_nonneg _ _))))
    (fun v => mul_nonneg (hl _ _ _ _) (sum_nonneg fun x _ => h.P0 _))
    (fun v => mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (sum_le_sum fun x _ => mul_le_mul_of_nonneg_right (p1 _) (ind_nonneg _ _)) hN.le) (hl _ _ _ _))
    (fun v => mul_le_mul_of_nonneg_left (sum_le_sum fun x _ => p1 _) (hl _ _ _ _)) h.P1
  have sw : ∀ F : K → B → Y × S → ℝ, ∑ k, μ k * ∑ b, W k b * ∑ v, F k b v
      = ∑ y, ∑ k, μ k * ∑ b, ∑ u, W k b * F k b (u, y) := fun F => by
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_sum, sum_comm]
    simp only [Fintype.sum_prod_type_right, mul_sum]
  have t1 : ∑ k, μ k * ∑ b, W k b * ∑ v, (wI (lam k b) P v - wI (lam k b) P' v)
      ≤ bal s Xb (Fintype.card I * κ * Q) / pmin := by
    refine le_trans ?_ c1
    rw [sw, Fintype.sum_prod_type_right]
    refine sum_le_sum fun y _ => ?_
    simp only [wI, ← mul_sub, ← sum_sub_distrib, ← mul_assoc, ← sum_mul]
    exact mul_le_of_le_one_left (sum_nonneg fun x _ => sub_nonneg.mpr (p1 _)) (h2 y)
  have t2 : ∑ k, μ k * ∑ b, W k b * ∑ v, |wR (lam k b) (g (sel k b) k) P' v - wI (lam k b) P' v|
      ≤ bal s Xb (Fintype.card I * κ * Q) / pmin := by
    refine le_trans ?_ c2
    rw [sw]
    refine sum_le_sum fun y _ => ?_
    have := dev_sel hμ (fun k b u => W k b * lam k b u y) (fun _ _ _ => mul_nonneg (hW _ _) (hl _ _ _ _))
      hκ.le (fun k u => h1 k u y) (h2 y) g hg sel (fun x => P' (x, y)) (fun _ => p0 _)
      (fun x hx => le_antisymm ((p1 _).trans (h.PB (x, y) hx).le) (p0 _))
    simpa only [wR, wI, ← mul_sub, abs_mul, abs_of_nonneg (hl _ _ _ _), mul_assoc] using this
  have t3 := he0 P' p0 p1
  have t4 := he0 P h.P0 fun _ => le_rfl
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ =>
    mul_le_mul_of_nonneg_left (pt k b) (hW k b)) (hμ k)).trans ?_
  simp only [← mul_div_assoc, ← sum_div]
  refine div_le_div_of_nonneg_right ?_ h.P1.le
  have mc : ∀ (c : ℝ) (F : K → B → ℝ), ∑ k, μ k * ∑ b, W k b * (c * F k b) = c * ∑ k, μ k * ∑ b, W k b * F k b :=
    fun c F => by simp only [mul_left_comm _ c, ← mul_sum]
  simp only [mul_add, sum_add_distrib, mc]
  rw [mul_div_assoc]
  linarith

/-- Col of the r-marginal -/
def colR (P : X × S → ℝ) : ℝ := ∑ x, (∑ y, P (x, y)) ^ 2

/-- **Leftover hash, closed form**: lam = a law nu_(k,b) of rk (no condition on the side). -/
theorem lhl_closed [Nonempty I] (h : Ord s pmin Xb om P m Box) (hμ : ∀ k, 0 ≤ μ k) (hκ : 0 < κ) (hQ : 0 < Q)
    (W : K → B → ℝ) (hW : ∀ k b, 0 ≤ W k b) (hW1 : ∑ k, μ k * ∑ b, W k b ≤ 1)
    (ν : K → B → Y → ℝ) (hν : ∀ k b, IsLaw (ν k b)) (h1 : ∀ k u, ∑ b, W k b * ν k b u ≤ κ * unif Y u)
    (g : I → K → X → Y) (hg : ∀ i, Mom μ (g i) Box Q) (sel : K → B → I) :
    ∑ k, μ k * ∑ b, W k b *
        dpos (nrm (wI (fun u _ => ν k b u) P)) (nrm (wR (fun u _ => ν k b u) (g (sel k b) k) P))
      ≤ (3 / 2) * (bal s Xb (Fintype.card I * κ * Q) / pmin
          + Real.sqrt (Fintype.card I * κ * Q * colR P)) / ∑ z, P z := by
  have h2 : ∑ k, μ k * ∑ b, ∑ u, W k b * ν k b u ≤ 1 := by
    simpa only [← mul_sum, (hν _ _).sum, mul_one] using hW1
  have := lhl_grid h hμ hκ hQ W hW (fun k b u _ => ν k b u) (fun k b u _ => (hν k b).nonneg u)
    (fun k u _ => h1 k u) (fun _ => h2) g hg sel
    (e0 := Real.sqrt (Fintype.card I * κ * Q * colR P)) (e1 := 0) (fun P' p0 p1 => by
      have d := dev_sel hμ (fun k b u => W k b * ν k b u) (fun _ _ _ => mul_nonneg (hW _ _) ((hν _ _).nonneg _))
        hκ.le h1 h2 g hg sel (fun x => ∑ y, P' (x, y)) (fun _ => sum_nonneg fun _ _ => p0 _)
        (fun x hx => sum_eq_zero fun y _ => le_antisymm ((p1 _).trans (h.PB (x, y) hx).le) (p0 _))
      refine le_trans ?_ (d.trans (Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_left (sum_le_sum fun x _ =>
        pow_le_pow_left₀ (sum_nonneg fun _ _ => p0 _) (sum_le_sum fun y _ => p1 _) 2) (by positivity))))
      refine sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (sum_le_sum fun b _ => ?_) (hμ k)
      simp only [mul_assoc, ← mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (hW k b)
      rw [← sum_sub_distrib, Fintype.sum_prod_type]
      refine (abs_sum_le_sum_abs _ _).trans (sum_le_sum fun u _ => le_of_eq ?_)
      simp only [wR, wI, ← mul_sub, ← mul_sum, sum_sub_distrib, abs_mul, abs_of_nonneg ((hν k b).nonneg u)]
      congr 3
      · congr 1; simp only [hit, sum_mul]; exact sum_comm
      · exact sum_comm)
    (by simp [wI, Fintype.sum_prod_type_right, ← sum_mul, (hν _ _).sum])
  refine this.trans (le_of_eq ?_)
  ring

/-- the normalised weights are the unlinkability laws: r conditioned on rk ∈ T, and uniform x marginal -/
theorem nrm_wR (g : X → Y) {T : Finset Y} (hT : T.Nonempty) (P : X × S → ℝ) :
    nrm (wR (fun u _ => unifOn T u) g P)
      = push (fun z : X × S => (g z.1, z.2)) (condT (fun _ => g) T P) := by
  have hN : (0 : ℝ) < Fintype.card Y := by positivity
  have hc : (0 : ℝ) < T.card := by have := hT.card_pos; positivity
  have key : ∀ s u, unifOn T u * (Fintype.card Y * hit g (fun x => P (x, s)) u)
      = Fintype.card Y / T.card * hit g (fun x => if g x ∈ T then P (x, s) else 0) u := fun s u => by
    simp only [hit, mul_sum]
    refine sum_congr rfl fun x _ => ?_
    unfold ind unifOn
    by_cases h : g x = u
    · subst h; split_ifs <;> simp_all; field_simp
    · simp [h]
  have ha : ∑ v : Y × S, unifOn T v.1 * (Fintype.card Y * hit g (fun x => P (x, v.2)) v.1)
      = Fintype.card Y / T.card * ∑ z : X × S, if g z.1 ∈ T then P z else 0 := by
    simp only [key, ← mul_sum, Fintype.sum_prod_type_right]
    congr 1
    refine sum_congr rfl fun s _ => ?_
    simp only [hit]; rw [sum_comm]; simp [ind]
  funext ⟨u, s⟩
  rw [push_side (fun _ => g)]
  simp only [nrm, wR]
  rw [ha, key, mul_div_mul_left _ _ (div_pos hN hc).ne']
  simp only [hit, condT, sum_div]
  exact sum_congr rfl fun x _ => by ring

theorem nrm_wI {T : Finset Y} (hT : T.Nonempty) (P : X × S → ℝ) :
    nrm (wI (fun u _ => unifOn T u) P) = fun v => unifOn T v.1 * (marg P v.2 / ∑ z, P z) := by
  funext v
  simp only [nrm, wI, marg, Fintype.sum_prod_type_right, ← sum_mul, (unifOn_isLaw hT).sum, one_mul,
    mul_div_assoc]
end Main
end ListRejectionSig.ListSignerMasking

#print axioms ListRejectionSig.ListSignerMasking.core_pt
#print axioms ListRejectionSig.ListSignerMasking.cut_mass
#print axioms ListRejectionSig.ListSignerMasking.cut_diag
#print axioms ListRejectionSig.ListSignerMasking.balance
#print axioms ListRejectionSig.ListSignerMasking.bal_pow2
#print axioms ListRejectionSig.ListSignerMasking.cut_balance
#print axioms ListRejectionSig.ListSignerMasking.Xo_avg
#print axioms ListRejectionSig.ListSignerMasking.dev_sel
#print axioms ListRejectionSig.ListSignerMasking.lhl_grid
#print axioms ListRejectionSig.ListSignerMasking.lhl_closed
#print axioms ListRejectionSig.ListSignerMasking.nrm_wR
#print axioms ListRejectionSig.ListSignerMasking.nrm_wI
