import QuantumEngine.CompressedQuerySteps
/-! Programs with one random function, compressed. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical Matrix
variable {W X Y : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
abbrev B1 (W X Y : Type) := B2 W X Y Unit Unit
abbrev S1 (W X Y : Type) := S2 W X Y Unit Unit

section lens
variable {B : Type} [Fintype B] (ℓ : Lens B (Option Y))
/-- The projector on ν. -/
def Qd : Reg B ℂ →ₗ[ℂ] Reg B ℂ := ((1 / 2 : ℝ) : ℂ) • (1 - ℓ.op sw)
theorem Qd_sw : 1 - 2 * Qd ℓ = ℓ.op sw := by
  rw [Qd, two_mul, ← add_smul]; norm_num
theorem Qd_proj : Proj (Qd ℓ) := ⟨sym_rsmul (sym_one.sub (sw_sym ℓ)) _, by
  rw [Qd, smul_mul_smul_comm, show (1 - ℓ.op sw) * (1 - ℓ.op sw) = (2 : ℂ) • (1 - ℓ.op sw) by
    rw [mul_sub, sub_mul, sub_mul, sw_inv, two_smul]; simp only [mul_one, one_mul]; abel, smul_smul]; norm_num⟩
theorem Qd_ap (x : Reg B ℂ) (b : B) : Qd ℓ x b = 1 / 2 * (nu (ℓ.get b) * ∑ v, (nu v : ℂ) * x (ℓ.set b v)) := by
  simp [Qd, sw_ap]
theorem Qd_comm {T : Reg B ℂ →ₗ[ℂ] Reg B ℂ} (h : Commute T (ℓ.op sw)) : Commute T (Qd ℓ) :=
  ((Commute.one_right T).sub_right h).smul_right _
theorem Qd_thin {p : B → Prop} {ϱ : ℝ} (ϱ0 : 0 ≤ ϱ) (h0 : ∀ b, ¬ p (ℓ.set b none))
    (h : ∀ b, ((univ.filter fun y => p (ℓ.set b (some y))).card : ℝ) ≤ ϱ * Fintype.card Y) :
    Bd (Qd ℓ * pj p) √(ϱ / 2) := (bd_sq (Real.sqrt_nonneg _)).2 fun x => by
  rw [Real.sq_sqrt (by positivity), reg_norm, reg_norm, Finset.mul_sum]
  refine ℓ.fibre fun b => ?_
  have c := cs (univ.filter fun v => p (ℓ.set b v)) nu fun v => x (ℓ.set b v)
  have w : ∑ v ∈ univ.filter fun v => p (ℓ.set b v), nu v ^ 2 ≤ ϱ := by
    rw [Finset.sum_filter, Fintype.sum_option, if_neg (h0 b), zero_add, ← Finset.sum_filter]
    simp only [nu_some, Finset.sum_const, nsmul_eq_mul]
    rw [← div_eq_mul_inv, div_le_iff₀ cardY]; exact h b
  have c2 := c.trans (mul_le_mul w (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _) fun _ _ _ => sq_nonneg _)
    (by positivity) ϱ0)
  rw [Finset.sum_filter] at c2
  simp only [Module.End.mul_apply, Qd_ap, ℓ.get_set, ℓ.set_set, pj_ap, mul_ite, mul_zero, norm_mul, mul_pow,
    Complex.norm_real, Real.norm_eq_abs, sq_abs, ← Finset.mul_sum, ← Finset.sum_mul, nu_sum]
  rw [show ‖(1 / 2 : ℂ)‖ ^ 2 = 1 / 4 by norm_num]
  linarith
theorem sw_thin {p : B → Prop} {s : ℝ} (s0 : 0 ≤ s) (h : Bd (Qd ℓ * pj p) s) (x : Reg B ℂ) :
    ‖pj p (ℓ.op sw x)‖ ≤ ‖pj p x‖ + 2 * s * ‖x‖ := by
  have a := (h.adj s0).two x
  rw [adj_mul, sym_adj (pj_proj p).sym, sym_adj (Qd_proj ℓ).sym] at a
  rw [← Qd_sw, ← Module.End.mul_apply, show pj p * (1 - 2 * Qd ℓ) = pj p - 2 * (pj p * Qd ℓ) by noncomm_ring]
  exact (norm_sub_le _ _).trans (add_le_add le_rfl a)
/-- If C x lies in a thin set, x leaves it with small weight. -/
theorem sw_fix {p : B → Prop} {s : ℝ} (h : Bd (Qd ℓ * pj p) s) {x : Reg B ℂ} (e : pj p (ℓ.op sw x) = ℓ.op sw x) :
    ‖(1 - pj p) x‖ ≤ 2 * s * ‖x‖ := by
  have a := ((proj_bd (pj_proj p).compl).con h.two) (ℓ.op sw x)
  rw [(sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).1 ((sw_uni ℓ).norm x),
    show (1 - pj p) * (2 * (Qd ℓ * pj p)) = -((1 - pj p) * ((1 - 2 * Qd ℓ) * pj p)) + (pj p - pj p * pj p) by noncomm_ring,
    (pj_proj p).idem, sub_self, add_zero, Qd_sw, LinearMap.neg_apply, norm_neg, Module.End.mul_apply,
    Module.End.mul_apply, e, show ℓ.op sw (ℓ.op sw x) = x from LinearMap.congr_fun (sw_inv ℓ) x] at a
  exact a
end lens

theorem pj_qm {V : Type} (ad : W → X) (n : V → Matrix W W ℂ) (f : DB X Y → X → V) (p : X → DB X Y → Prop) :
    Commute (pj fun b : B1 W X Y => p (ad b.1.1) b.1.2) (onW fun D _ => qm ad n (f D)) := pj_onW fun D g w w' ne => by
  have : ad w = ad w' := by by_contra c; exact ne (if_neg c)
  simp only [this]
theorem Cs_at (ad : W → X) (x : X) {p : W → Prop} (h : ∀ w, p w → ad w = x) :
    (pj fun b : B1 W X Y => p b.1.1) * Cs ad = (pj fun b => p b.1.1) * Cx x := by
  ext u b
  simp only [Module.End.mul_apply, Cs_ap, pj_ap]
  split_ifs with c
  · simp only [h _ c]
  · rfl
theorem Call_q (ad : W → X) (n : Option Y → Matrix W W ℂ) :
    Call univ * (Cs ad * (onW fun D _ => qm ad n D) * Cs ad) = ((onW fun D _ => qm ad n D) * Call univ : S1 W X Y →ₗ[ℂ] _) := by
  set I : X → S1 W X Y →ₗ[ℂ] S1 W X Y := fun x => pj fun b => ad b.1.1 = x with hI
  set N : S1 W X Y →ₗ[ℂ] S1 W X Y := onW fun D _ => qm ad n D with hN
  have s : ∑ x, I x = 1 := (pj_sum univ fun i _ j _ b h k => h.symm.trans k).trans (pj_true fun b => ⟨_, mem_univ _, rfl⟩)
  rw [← mul_one (_ * _), ← mul_one (N * _), ← s, Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun x _ => ?_
  have a2 : ∀ x', I x * Cx x' = Cx x' * I x := fun x' => pjW_Cs (fun w _ => ad w = x) _
  have a1 : Cs ad * I x = Cx x * I x := by
    rw [← a2, ← (pjW_Cs (fun w _ => ad w = x) ad).eq]; exact Cs_at ad x fun _ h => h
  have a3 : I x * N = N * I x := pj_qm ad n (fun D => D) fun a _ => a = x
  have a4 : I x * N = onW fun D _ => Matrix.of fun w w' => if ad w = x ∧ ad w' = x then n (D x) w w' else 0 := by
    ext u b
    simp only [Module.End.mul_apply, hN, onW_ap, hI, pj_ap, qm, Matrix.of_apply]
    split_ifs with c
    · simp only [c, true_and, eq_comm (a := x)]
    · simp [c]
  have a5 : Commute (I x * N) (Call (univ.erase x)) := Call_comm fun x' h => by
    rw [a4]; exact (Cx_onW x' fun D v => by rw [Function.update_of_ne (mem_erase.1 h).1.symm]).symm
  have a6 : Commute (I x) (Call univ) := Call_comm fun x' _ => a2 x'
  have a7 : (Cx x * Cx x : S1 W X Y →ₗ[ℂ] _) = 1 := sw_inv _
  calc _ = Call univ * (Cs ad * (N * I x) * Cx x) := by simp only [mul_assoc, a1, a2]
    _ = Call (univ.erase x) * (Cx x * Cx x) * (I x * N) * Cx x := by
        rw [← a3, ← mul_assoc (Cs _), a1, ← Call_erase x]; simp only [mul_assoc]
    _ = _ := by rw [a7, mul_one, ← a5.eq, mul_assoc, Call_erase, a3, mul_assoc, a6.eq, mul_assoc]

/-- The function held by a full database, and the purified state of a family of states. -/
def fn (D : DB X Y) (x : X) : Y := (D x).getD (Classical.arbitrary Y)
def lift (f : (X → Y) → W → ℂ) : S1 W X Y := WithLp.toLp 2 fun b => f (fn b.1.2) b.1.1 * (∏ x, plus (b.1.2 x) : ℝ)
theorem lift_ap (f : (X → Y) → W → ℂ) (b : B1 W X Y) : lift f b = f (fn b.1.2) b.1.1 * (∏ x, plus (b.1.2 x) : ℝ) := rfl
theorem lift_supp {f : (X → Y) → W → ℂ} {b : B1 W X Y} (h : lift f b ≠ 0) :
    (∀ x, b.1.2 x = some (fn b.1.2 x)) ∧ f (fn b.1.2) b.1.1 ≠ 0 := by
  rw [lift_ap, mul_ne_zero_iff] at h
  obtain ⟨H, e⟩ := Two.full (D := b.1.2) fun z => h.2 (by simp [z])
  exact ⟨fun x => by simp [fn, e], h.1⟩
theorem lift_norm (f : (X → Y) → W → ℂ) : ‖lift f‖ ^ 2 = (∑ H, ∑ w, ‖f H w‖ ^ 2) / Fintype.card (X → Y) := by
  rw [reg_norm, Fintype.sum_prod_type_right, Fintype.sum_unique, Fintype.sum_prod_type_right, Finset.sum_div]
  symm
  refine Fintype.sum_of_injective (fun (H : X → Y) x => some (H x))
    (fun H H' e => funext fun x => Option.some_injective _ (congrFun e x)) _ _ (fun D hD => ?_) fun H => ?_
  · refine Finset.sum_eq_zero fun w _ => ?_
    have : lift f ((w, D), default) = 0 := by
      by_contra k; exact hD ⟨_, (funext (lift_supp k).1).symm⟩
    rw [this]; simp
  · rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun w _ => ?_
    simp only [lift_ap, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, plus, Option.elim,
      ← Finset.prod_pow, inv_pow, Real.sq_sqrt (cardY (Y := Y)).le]
    rw [Finset.prod_const, card_univ, Fintype.card_fun (β := Y)]
    push_cast
    rw [div_eq_mul_inv, inv_pow]; rfl
theorem pj_lift (p : (X → Y) → W → Prop) (f : (X → Y) → W → ℂ) :
    pj (fun b => p (fn b.1.2) b.1.1) (lift f) = lift fun H w => if p H w then f H w else 0 := by
  ext b; simp only [pj_ap, lift_ap]; split_ifs <;> simp
theorem onW_lift (m : (X → Y) → Matrix W W ℂ) (f : (X → Y) → W → ℂ) :
    onW (fun D _ => m (fn D)) (lift f) = lift fun H => m H *ᵥ f H := by
  ext b; simp only [onW_ap, lift_ap, Matrix.mulVec, dotProduct, Finset.sum_mul, mul_assoc]

/-- A stage: v 0, then q times a query to H and a unitary v (t+1).  The query is diagonal in the address ad t
and applies n t (H x) at the address x. -/
structure Stage (W X Y : Type) [Fintype W] where
  q : ℕ
  v : ℕ → Matrix W W ℂ
  ad : ℕ → W → X
  n : ℕ → Y → Matrix W W ℂ
  uv : ∀ t, UniM (v t)
  un : ∀ t H, UniM (qm (ad t) (n t) H)
namespace Stage
variable (𝒮 : Stage W X Y)
/-- The matrix of the first t queries with the function H. -/
def mat (H : X → Y) : ℕ → Matrix W W ℂ
  | 0 => 𝒮.v 0
  | t + 1 => 𝒮.v (t + 1) * (qm (𝒮.ad t) (𝒮.n t) H * mat H t)
/-- Every query fixes the sum of the queries over all answers, as when the answer is added to a register. -/
def Grp : Prop := ∀ t H, qm (𝒮.ad t) (𝒮.n t) H * ∑ y, qm (𝒮.ad t) (𝒮.n t) (fun _ => y) = ∑ y, qm (𝒮.ad t) (𝒮.n t) fun _ => y
def V (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := onW fun _ _ => 𝒮.v t
def O1 (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := onW fun D _ => qm (𝒮.ad t) (𝒮.n t) (fn D)
def O (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := onW fun D _ => qm (𝒮.ad t) (fun v => v.elim 0 (𝒮.n t)) D
def Oy (t : ℕ) (y : Y) : S1 W X Y →ₗ[ℂ] S1 W X Y := onW fun _ _ => qm (𝒮.ad t) (𝒮.n t) fun _ => y
def A (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := (((2 * Fintype.card Y)⁻¹ : ℝ) : ℂ) • ∑ y, 𝒮.Oy t y
def Q (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := Qd (at' (𝒮.ad t))
def C (t : ℕ) : S1 W X Y →ₗ[ℂ] S1 W X Y := cq (𝒮.Q t) (𝒮.O t)
def Bal (κ : ℝ) : Prop := 0 ≤ κ ∧ ∀ t, Bd (𝒮.O1 t - 𝒮.A t) κ
theorem V_bd (t : ℕ) : Bd (𝒮.V t) 1 := uni_bd (onW_uni fun _ _ => 𝒮.uv t)
theorem O1_uni (t : ℕ) : Uni (𝒮.O1 t) := onW_uni fun _ _ => 𝒮.un t _
theorem Oy_uni (t : ℕ) (y : Y) : Uni (𝒮.Oy t y) := onW_uni fun _ _ => 𝒮.un t _
theorem O_eq (t : ℕ) : 𝒮.O t = (pj fun b => b.1.2 (𝒮.ad t b.1.1) ≠ none) * 𝒮.O1 t := by
  ext x b
  simp only [O, O1, Module.End.mul_apply, pj_ap, onW_ap, qm, Matrix.of_apply, fn]
  cases b.1.2 (𝒮.ad t b.1.1) <;> simp
theorem O_eq' (t : ℕ) : 𝒮.O t = 𝒮.O1 t * pj fun b => b.1.2 (𝒮.ad t b.1.1) ≠ none :=
  (𝒮.O_eq t).trans (pj_qm _ _ _ fun a D => D a ≠ none)
theorem A_bd (t : ℕ) : Bd (𝒮.A t) (1 / 2) := fun x => by
  have c := cardY (Y := Y)
  rw [A, LinearMap.smul_apply, norm_smul, Complex.norm_real, Real.norm_of_nonneg (by positivity), LinearMap.sum_apply]
  refine (mul_le_mul_of_nonneg_left ((norm_sum_le _ _).trans (Finset.sum_le_sum fun y _ => uni_bd (𝒮.Oy_uni t y) x))
    (by positivity)).trans_eq ?_
  rw [Finset.sum_const, card_univ, nsmul_eq_mul]; field_simp
theorem bal : 𝒮.Bal (3 / 2) :=
  ⟨by norm_num, fun t => ((uni_bd (𝒮.O1_uni t)).sub (𝒮.A_bd t)).mono (by norm_num)⟩
theorem onW_sum (t : ℕ) : ∑ y, 𝒮.Oy t y = onW fun _ _ => ∑ y, qm (𝒮.ad t) (𝒮.n t) fun _ => y := by
  ext x b
  simp only [Oy, LinearMap.sum_apply, WithLp.ofLp_sum, Finset.sum_apply, onW_ap, Matrix.sum_apply, Finset.sum_mul]
  exact Finset.sum_comm
theorem Grp.bal {𝒮 : Stage W X Y} (g : 𝒮.Grp) : 𝒮.Bal 1 := ⟨one_pos.le, fun t => (bd_sq one_pos.le).2 fun x => by
  have c := cardY (Y := Y)
  have k : ∀ U : S1 W X Y →ₗ[ℂ] S1 W X Y, Uni U → U * 𝒮.A t = 𝒮.A t → ⟪U x, 𝒮.A t x⟫_ℂ = ⟪x, 𝒮.A t x⟫_ℂ := fun U u e => by
    nth_rw 1 [← e]
    rw [← adjoint_inner_right, ← Module.End.mul_apply, ← mul_assoc, u.left, one_mul]
  have k1 := k _ (𝒮.O1_uni t) (by rw [A, mul_smul_comm, onW_sum, O1, onW_mul]; simp only [g t _])
  have k2 := fun y => k _ (𝒮.Oy_uni t y) (by rw [A, mul_smul_comm, onW_sum, Oy, onW_mul]; simp only [g t _])
  have k3 : ‖𝒮.A t x‖ ^ 2 = (⟪x, 𝒮.A t x⟫_ℂ).re / 2 := by
    rw [← nsq]
    nth_rw 1 [A]
    rw [LinearMap.smul_apply, re_smul_left, LinearMap.sum_apply, sum_inner, Complex.re_sum]
    simp only [k2]
    rw [Finset.sum_const, card_univ, nsmul_eq_mul]; field_simp
  rw [LinearMap.sub_apply, nsub, k1, (𝒮.O1_uni t).norm]
  nlinarith [sq_nonneg ‖𝒮.A t x‖]⟩
theorem Q_nb (t : ℕ) : Bd (𝒮.Q t * pj fun b => b.1.2 (𝒮.ad t b.1.1) ≠ none) √(1 / 2) :=
  Qd_thin _ one_pos.le (fun b => by simp [at']) fun b => by
    rw [one_mul]; exact_mod_cast Finset.card_le_univ _
variable {𝒮} {κ : ℝ}
theorem Bal.qry (h : 𝒮.Bal κ) (t : ℕ) : Qry (𝒮.Q t) (𝒮.O t) (𝒮.A t) (𝒮.O1 t - 𝒮.A t) κ where
  q := Qd_proj _
  o := by rw [O_eq]; exact (proj_bd (pj_proj _)).con (uni_bd (𝒮.O1_uni t))
  a := 𝒮.A_bd t
  k := h.2 t
  κ0 := h.1
  qo := by rw [O_eq, ← mul_assoc]; exact (𝒮.Q_nb t).con' (uni_bd (𝒮.O1_uni t)) (Real.sqrt_nonneg _)
  oq := by
    have := (𝒮.Q_nb t).adj (Real.sqrt_nonneg _)
    rw [adj_mul, sym_adj (pj_proj _).sym, Q, sym_adj (Qd_proj _).sym] at this
    rw [O_eq', mul_assoc]; exact (uni_bd (𝒮.O1_uni t)).con this
  mean := by
    ext x b
    rw [A, onW_sum, Q, O]
    simp only [Module.End.mul_apply, LinearMap.smul_apply, PiLp.smul_apply, smul_eq_mul, onW_ap]
    rw [Qd_ap]
    simp only [onW_ap, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun w _ => ?_
    by_cases c : 𝒮.ad t b.1.1 = 𝒮.ad t w
    · have n : ∀ y : Y, ((nu (some y) : ℝ) : ℂ) ^ 2 = (Fintype.card Y : ℂ)⁻¹ := fun y => by
        rw [← Complex.ofReal_pow, nu_some]; simp
      simp only [Qd_ap, at', qm, Matrix.of_apply, Matrix.sum_apply, c, if_true, Function.update_self, Function.update_idem]
      generalize ∑ v, (nu v : ℂ) * x ((w, Function.update b.1.2 (𝒮.ad t w) v), b.2) = z
      rw [Fintype.sum_option, Finset.sum_mul, Finset.mul_sum]
      simp only [Option.elim, Matrix.zero_apply, zero_mul, mul_zero, zero_add]
      refine Finset.sum_congr rfl fun y _ => ?_
      push_cast
      rw [mul_inv, ← n y]; ring
    · simp [at', qm, Matrix.sum_apply, c]
  qa := Commute.symm (Qd_comm _ (Commute.smul_left (Commute.sum_left _ _ _ fun y _ => by
    ext x b
    simp only [Module.End.mul_apply, Oy, onW_ap, Lens.op_ap, at', Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun v _ => Finset.sum_congr rfl fun w _ => ?_
    by_cases c : 𝒮.ad t b.1.1 = 𝒮.ad t w
    · rw [c]; ring
    · simp [qm, c]) _))
variable (𝒮)
theorem pj_O (t : ℕ) (p : X → DB X Y → Prop) : Commute (pj fun b : B1 W X Y => p (𝒮.ad t b.1.1) b.1.2) (𝒮.O t) :=
  pj_qm _ _ (fun D => D) p
theorem pj_V (t : ℕ) (p : DB X Y → Prop) : Commute (pj fun b : B1 W X Y => p b.1.2) (𝒮.V t) :=
  pj_onW fun _ _ _ _ _ => Iff.rfl
theorem pj_Q (t : ℕ) (p : DB X Y → Prop) :
    Commute (pj fun b : B1 W X Y => p (Function.update b.1.2 (𝒮.ad t b.1.1) none)) (𝒮.Q t) :=
  Qd_comm _ ((at' _).pj_op (fun b v => by simp [at']) _)
theorem thin (t : ℕ) (p : X → DB X Y → Prop) {ϱ : ℝ} (ϱ0 : 0 ≤ ϱ) (h0 : ∀ a D, p a D → D a ≠ none)
    (h : ∀ a D, ((univ.filter fun y => p a (Function.update D a (some y))).card : ℝ) ≤ ϱ * Fintype.card Y) :
    Thin (𝒮.Q t) (𝒮.O t) (𝒮.A t) (𝒮.O1 t - 𝒮.A t) (pj fun b => p (𝒮.ad t b.1.1) b.1.2) √(ϱ / 2) :=
  have a : Commute (pj fun b : B1 W X Y => p (𝒮.ad t b.1.1) b.1.2) (𝒮.A t) :=
    (Commute.sum_right _ _ _ fun y _ => pj_qm (𝒮.ad t) (𝒮.n t) (fun _ _ => y) p).smul_right _
  { p := pj_proj _
    s0 := Real.sqrt_nonneg _
    qs := Qd_thin (at' (𝒮.ad t)) ϱ0 (fun b k => h0 (𝒮.ad t b.1.1) (Function.update b.1.2 (𝒮.ad t b.1.1) none) k (by simp))
      fun b => h (𝒮.ad t b.1.1) b.1.2
    so := 𝒮.pj_O t p
    sa := a
    sk := Commute.sub_right (pj_qm (𝒮.ad t) (𝒮.n t) fn p) a
    k := by rw [sub_mul, sub_mul, O_eq', mul_assoc, pj_mul_of' (p := fun b : B1 W X Y => p (𝒮.ad t b.1.1) b.1.2) fun b k => h0 _ _ k] }
/-- Exactness: ⊗C turns the compressed run into the family of real runs. -/
theorem exact {x : S1 W X Y} {f : (X → Y) → W → ℂ} (e : Call univ x = lift f) (t : ℕ) :
    Call univ (prd 𝒮.V 𝒮.C t x) = lift fun H => 𝒮.mat H t *ᵥ f H := by
  have cV : ∀ t u, Call univ (𝒮.V t u) = 𝒮.V t (Call univ u) := fun t u =>
    (LinearMap.congr_fun (Call_comm (T := 𝒮.V t) fun x _ => (Cx_onW x fun _ _ => rfl).symm).eq u).symm
  induction t with
  | zero => rw [prd, cV, e]; exact onW_lift (fun _ => 𝒮.v 0) f
  | succ t ih =>
    have c : ∀ u, Call univ (𝒮.C t u) = 𝒮.O t (Call univ u) := fun u => by
      rw [C, cq, Q, Qd_sw]; exact LinearMap.congr_fun (Call_q _ _) u
    rw [prd, Module.End.mul_apply, Module.End.mul_apply, cV, c, ih, O_eq', Module.End.mul_apply,
      pj_supp (q := fun _ => True) fun b hb => by simp [(lift_supp hb).1 (𝒮.ad t b.1.1) ▸ Option.some_ne_none _],
      pj_true fun _ => trivial, Module.End.one_apply, O1, onW_lift (qm (𝒮.ad t) (𝒮.n t)), V, onW_lift fun _ => 𝒮.v (t + 1)]
    simp only [mat, Matrix.mulVec_mulVec]
end Stage
theorem start_lift (i : W → ℂ) : Call univ (start i fun _ => bot : S1 W X Y) = lift fun _ => i := by
  rw [Call_start]; ext b; simp [start, lift_ap]

end QueryEngine
