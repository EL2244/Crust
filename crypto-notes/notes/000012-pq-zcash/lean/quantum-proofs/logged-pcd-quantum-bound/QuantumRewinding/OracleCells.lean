import QuantumRewinding.ForkBound
/-! The oracle model: registers, cells, queries.  The fork bound and the bad-set bound in this model. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem swap_bound {D P : E →ₗ[ℂ] E} (hD : Proj D) (hP : Proj P) {c : ℝ} (hc : 0 ≤ c)
    (h : ∀ x, ‖D (P x)‖ ^ 2 ≤ c * ‖x‖ ^ 2) (x : E) : ‖P (D x)‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
  have := adj_bound (T := D * P) hc h x
  rwa [adj_mul, sym_adj hD.sym, sym_adj hP.sym] at this

/-! ### Functions of basis states -/
section dg
variable {B : Type} [Fintype B]
/-- Multiplication by a function of basis states. -/
def dg (f : B → ℂ) : Reg B ℂ →ₗ[ℂ] Reg B ℂ := blk fun b => f b • (1 : ℂ →ₗ[ℂ] ℂ)
open Classical in
/-- The projector [p] of a predicate on basis states. -/
def pj (p : B → Prop) : Reg B ℂ →ₗ[ℂ] Reg B ℂ := dg fun b => if p b then 1 else 0
@[simp] theorem dg_ap (f : B → ℂ) (x : Reg B ℂ) (b : B) : dg f x b = f b * x b := rfl
theorem dg_mul (f g : B → ℂ) : dg f * dg g = dg fun b => f b * g b := by
  ext x b; simp [mul_assoc]
theorem dg_comm (f g : B → ℂ) : dg f * dg g = dg g * dg f := by
  rw [dg_mul, dg_mul]; simp only [mul_comm]
theorem dg_one : dg (fun _ : B => 1) = 1 := by ext x b; simp
theorem dg_sym {f : B → ℂ} (h : ∀ b, starRingEnd ℂ (f b) = f b) : (dg f).IsSymmetric :=
  blk_sym fun b => sym_one.smul (h b)
theorem dg_sum {ι : Type*} (s : Finset ι) (f : ι → B → ℂ) :
    ∑ i ∈ s, dg (f i) = dg fun b => ∑ i ∈ s, f i b := by
  ext x b; simp [LinearMap.sum_apply, Finset.sum_mul]
theorem pj_congr {p q : B → Prop} (h : ∀ b, p b ↔ q b) : pj p = pj q := by
  rw [show p = q from funext fun b => propext (h b)]
theorem pj_mul (p q : B → Prop) : pj p * pj q = pj fun b => p b ∧ q b := by
  unfold pj; rw [dg_mul]; congr; funext b
  by_cases h : p b <;> by_cases k : q b <;> simp [h, k]
theorem pj_comm (p q : B → Prop) : pj p * pj q = pj q * pj p := dg_comm _ _
theorem pj_proj (p : B → Prop) : Proj (pj p) :=
  ⟨dg_sym fun b => by split_ifs <;> simp, by rw [pj_mul]; simp⟩
theorem pj_false {p : B → Prop} (h : ∀ b, ¬ p b) : pj p = 0 := by
  ext x b; simp [pj, h b]
theorem pj_true {p : B → Prop} (h : ∀ b, p b) : pj p = 1 := by
  ext x b; simp [pj, h b]
theorem pj_mul_of {p q : B → Prop} (h : ∀ b, p b → q b) : pj p * pj q = pj p := by
  rw [pj_mul]; exact pj_congr fun b => ⟨And.left, fun k => ⟨k, h b k⟩⟩
theorem pj_mul_of' {p q : B → Prop} (h : ∀ b, p b → q b) : pj q * pj p = pj p := by
  rw [pj_comm, pj_mul_of h]
open Classical in
theorem pj_norm (p : B → Prop) (x : Reg B ℂ) : ‖pj p x‖ ^ 2 = ∑ b, if p b then ‖x b‖ ^ 2 else 0 := by
  rw [reg_norm]; refine Finset.sum_congr rfl fun b _ => ?_
  simp only [pj, dg_ap]; split_ifs <;> simp
open Classical in
theorem pj_count {ι : Type} [Fintype ι] (p : ι → B → Prop) {c : ℝ}
    (h : ∀ b, ((univ.filter fun i => p i b).card : ℝ) ≤ c) (x : Reg B ℂ) :
    ∑ i, ‖pj (p i) x‖ ^ 2 ≤ c * ‖x‖ ^ 2 := by
  simp only [pj_norm]
  rw [Finset.sum_comm, reg_norm, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
  exact mul_le_mul_of_nonneg_right (h b) (by positivity)
theorem pj_orth {ι : Type} {p : ι → B → Prop} (h : ∀ i j b, p i b → p j b → i = j) :
    Orth fun i => pj (p i) :=
  ⟨fun _ => pj_proj _, fun i j ne => by rw [pj_mul]; exact pj_false fun b k => ne (h i j b k.1 k.2)⟩
theorem pj_sum {ι : Type} (s : Finset ι) {p : ι → B → Prop}
    (h : ∀ i ∈ s, ∀ j ∈ s, ∀ b, p i b → p j b → i = j) :
    ∑ i ∈ s, pj (p i) = pj fun b => ∃ i ∈ s, p i b := by
  classical
  unfold pj; rw [dg_sum]; congr; funext b
  split_ifs with k
  · obtain ⟨i, hi, hp⟩ := k
    rw [Finset.sum_eq_single i (fun j hj ne => if_neg fun hq => ne (h j hj i hi b hq hp))
      (fun n => absurd hi n), if_pos hp]
  · exact Finset.sum_eq_zero fun i hi => if_neg fun hp => k ⟨i, hi, hp⟩
theorem pj_le_or {p q r : B → Prop} (h : ∀ b, p b → q b ∨ r b) (x : Reg B ℂ) :
    ‖pj p x‖ ^ 2 ≤ ‖pj q x‖ ^ 2 + ‖pj r x‖ ^ 2 := by
  simp only [pj_norm, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun b _ => ?_
  have := h b
  have : 0 ≤ ‖x b‖ ^ 2 := by positivity
  split_ifs <;> first | linarith | tauto
theorem pj_ne_zero {p : B → Prop} {x : Reg B ℂ} (h : pj p x ≠ 0) : ∃ b, p b := by
  by_contra hc; push Not at hc; exact h (by rw [pj_false hc]; rfl)
end dg

/-! ### Cells -/
section cells
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
/-- Basis states: a state of the register A and a value for each cell. -/
abbrev Bas (A Pt Val : Type) := A × (Pt → Val)
/-- The space A ⊗ ⨂_z C_z. -/
abbrev Sp (A Pt Val : Type) := Reg (Bas A Pt Val) ℂ

/-- The matrix m acting on the cell C_z. -/
def cell (z : Pt) (m : Matrix Val Val ℂ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val where
  toFun x := WithLp.toLp 2 fun b => ∑ v, m (b.2 z) v * x (b.1, Function.update b.2 z v)
  map_add' x y := by ext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext b; simp [Finset.mul_sum, mul_left_comm]
/-- An operator on A controlled by the values of the cells. -/
def ctrl (W : (Pt → Val) → Matrix A A ℂ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val where
  toFun x := WithLp.toLp 2 fun b => ∑ a, W b.2 b.1 a * x (a, b.2)
  map_add' x y := by ext b; simp [mul_add, Finset.sum_add_distrib]
  map_smul' c x := by ext b; simp [Finset.mul_sum, mul_left_comm]
@[simp] theorem cell_ap (z : Pt) (m : Matrix Val Val ℂ) (x : Sp A Pt Val) (b : Bas A Pt Val) :
    cell z m x b = ∑ v, m (b.2 z) v * x (b.1, Function.update b.2 z v) := rfl
@[simp] theorem ctrl_ap (W : (Pt → Val) → Matrix A A ℂ) (x : Sp A Pt Val) (b : Bas A Pt Val) :
    ctrl W x b = ∑ a, W b.2 b.1 a * x (a, b.2) := rfl
theorem dg_ctrl (f : (Pt → Val) → ℂ) (W : (Pt → Val) → Matrix A A ℂ) :
    dg (fun b : Bas A Pt Val => f b.2) * ctrl W = ctrl W * dg (fun b => f b.2) := by
  ext x b; simp [Finset.mul_sum, mul_left_comm]
theorem pj_ctrl (p : (Pt → Val) → Prop) (W : (Pt → Val) → Matrix A A ℂ) :
    pj (fun b : Bas A Pt Val => p b.2) * ctrl W = ctrl W * pj (fun b => p b.2) :=
  dg_ctrl (fun g => @ite _ (p g) (Classical.propDecidable _) 1 0) W
theorem cell_ctrl (z : Pt) (m : Matrix Val Val ℂ) (u : Matrix A A ℂ) :
    cell z m * ctrl (fun _ : Pt → Val => u) = ctrl (fun _ => u) * cell z m := by
  ext x b
  simp only [Module.End.mul_apply, cell_ap, ctrl_ap, Finset.mul_sum]
  rw [Finset.sum_comm]; simp only [mul_left_comm]
theorem dg_cell (f : Bas A Pt Val → ℂ) (z : Pt) (m : Matrix Val Val ℂ)
    (h : ∀ a g v, f (a, Function.update g z v) = f (a, g)) : dg f * cell z m = cell z m * dg f := by
  ext x b; simp [Finset.mul_sum, mul_left_comm, h]
theorem cell_mul (z : Pt) (m m' : Matrix Val Val ℂ) :
    (cell z m * cell z m' : Sp A Pt Val →ₗ[ℂ] _) = cell z (m * m') := by
  ext x b
  simp only [Module.End.mul_apply, cell_ap, Function.update_self, Function.update_idem, Matrix.mul_apply,
    Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [mul_assoc]
theorem cell_smul (z : Pt) (c : ℂ) (m : Matrix Val Val ℂ) :
    (cell z (c • m) : Sp A Pt Val →ₗ[ℂ] _) = c • cell z m := by
  ext x b; simp [Finset.mul_sum, mul_assoc]
theorem cell_diag (z : Pt) (f : Val → ℂ) :
    dg (fun b : Bas A Pt Val => f (b.2 z)) = cell z (Matrix.diagonal f) := by
  ext x b; simp [Matrix.diagonal_apply]
theorem cell_sym (z : Pt) {m : Matrix Val Val ℂ} (h : ∀ v v', starRingEnd ℂ (m v v') = m v' v) :
    (cell z m : Sp A Pt Val →ₗ[ℂ] _).IsSymmetric := by
  intro x y
  let s : Bas A Pt Val × Val → Bas A Pt Val × Val := fun p => ((p.1.1, Function.update p.1.2 z p.2), p.1.2 z)
  have hs : Function.Involutive s := fun p => by simp [s]
  simp only [PiLp.inner_apply, cell_ap, sum_inner, inner_sum]
  rw [← Fintype.sum_prod_type', ← Fintype.sum_prod_type', ← Equiv.sum_comp hs.toPerm]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp [s, h]; ring

/-- The projector on the uniform state over S. -/
def avg (S : Finset Val) : Matrix Val Val ℂ :=
  Matrix.of fun v v' => if v ∈ S ∧ v' ∈ S then (S.card : ℂ)⁻¹ else 0
theorem avg_ap (S : Finset Val) (v v' : Val) :
    avg S v v' = if v ∈ S ∧ v' ∈ S then (S.card : ℂ)⁻¹ else 0 := rfl
theorem avg_diag (S : Finset Val) (f : Val → ℂ) :
    avg S * Matrix.diagonal f * avg S = ((∑ v ∈ S, f v) / S.card) • avg S := by
  ext v v'
  rw [Matrix.mul_apply, Matrix.smul_apply, smul_eq_mul, Finset.sum_div, Finset.sum_mul,
    ← Finset.sum_subset (Finset.subset_univ S) fun w _ hw => by simp [avg_ap, hw]]
  refine Finset.sum_congr rfl fun w hw => ?_
  simp only [Matrix.mul_diagonal, avg_ap, hw, and_true, true_and]
  by_cases h : v ∈ S <;> by_cases k : v' ∈ S <;> simp [h, k]
  left; ring
theorem avg_proj (z : Pt) {S : Finset Val} (hS : S.Nonempty) :
    Proj (cell z (avg S) : Sp A Pt Val →ₗ[ℂ] _) := by
  refine ⟨cell_sym z fun v v' => ?_, ?_⟩
  · simp only [avg, Matrix.of_apply, and_comm (a := v' ∈ S)]; split_ifs <;> simp
  · have := avg_diag S fun _ => 1
    have c : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
    rw [Matrix.diagonal_one, mul_one] at this
    rw [cell_mul, this]; simp [c]
theorem pj_cell (z : Pt) (D : Finset Val) :
    pj (fun b : Bas A Pt Val => b.2 z ∈ D) = cell z (Matrix.diagonal fun v => if v ∈ D then 1 else 0) := by
  rw [← cell_diag]; unfold pj; congr; funext b; congr
/-- ‖D P̄ x‖² ≤ ε‖x‖² for a set D of density at most ε in S. -/
theorem dens_bound (z : Pt) {S : Finset Val} (hS : S.Nonempty) (D : Finset Val) {ε : ℝ}
    (h : ((S ∩ D).card : ℝ) ≤ ε * S.card) (x : Sp A Pt Val) :
    ‖pj (fun b : Bas A Pt Val => b.2 z ∈ D) (cell z (avg S) x)‖ ^ 2 ≤ ε * ‖x‖ ^ 2 := by
  have c : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  rw [← (pj_proj _).ev_eq, ← ev_sandwich (avg_proj z hS).sym, pj_cell, cell_mul, cell_mul, avg_diag, cell_smul]
  have e : (∑ v ∈ S, if v ∈ D then (1 : ℂ) else 0) / S.card = (((S ∩ D).card / S.card : ℝ) : ℂ) := by
    simp [Finset.filter_mem_eq_inter]
  rw [e, ev_smul, (avg_proj z hS).ev_eq]
  have h2 : ((S ∩ D).card / S.card : ℝ) ≤ ε := by rwa [div_le_iff₀ c]
  exact mul_le_mul h2 ((avg_proj z hS).le x) (by positivity) (le_trans (by positivity) h2)
theorem avg_absorb (z : Pt) {S : Finset Val} (hS : S.Nonempty) :
    cell z (avg S) * (pj (fun b : Bas A Pt Val => b.2 z ∈ S) * cell z (avg univ))
      = pj (fun b : Bas A Pt Val => b.2 z ∈ S) * cell z (avg univ) := by
  have c : (S.card : ℂ) ≠ 0 := by exact_mod_cast hS.card_pos.ne'
  rw [pj_cell, cell_mul, cell_mul]; congr 1
  ext v v'
  rw [Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ S) fun w _ hw => by simp [avg_ap, hw]]
  rw [Finset.sum_congr rfl (g := fun _ => (if v ∈ S then (S.card : ℂ)⁻¹ else 0) * (Fintype.card Val : ℂ)⁻¹)
    fun w hw => by simp [Matrix.diagonal_mul, avg_ap, hw]]
  simp only [Matrix.diagonal_mul, avg_ap]
  by_cases h : v ∈ S <;> simp [h, ← mul_assoc, c]

/-- An adversary with q queries.  U_t acts on A.  Query t+1 is diagonal in the address and in all
cells, and at address z it reads the cell C_z only.  Cells start in the uniform state. -/
structure Adv (A Pt Val : Type) [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] where
  q : ℕ
  u : ℕ → Matrix A A ℂ
  addr : ℕ → A → Pt
  o : ℕ → Val → Matrix A A ℂ
  uniU : ∀ t, Uni (ctrl fun _ : Pt → Val => u t)
  uniO : ∀ t, Uni (ctrl fun g : Pt → Val =>
    Matrix.of fun a a' => if addr t a = addr t a' then o t (g (addr t a)) a a' else 0)
  init : Sp A Pt Val
  unit : ‖init‖ = 1
  unif : ∀ a g g', init (a, g) = init (a, g')

namespace Adv
variable (𝒜 : Adv A Pt Val)
def U (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := ctrl fun _ => 𝒜.u t
def O (t : ℕ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := ctrl fun g =>
  Matrix.of fun a a' => if 𝒜.addr t a = 𝒜.addr t a' then 𝒜.o t (g (𝒜.addr t a)) a a' else 0
/-- The final state φ. -/
def φ : Sp A Pt Val := At 𝒜.U 𝒜.O 𝒜.q 0 (𝒜.U 0 𝒜.init)
/-- The frames A_t with the weights w_t. -/
def frames {rb : ℝ} (h : 0 < rb) : Frames (Fin (𝒜.q + 1)) (Sp A Pt Val) :=
  stdFrames (U := 𝒜.U) (O := 𝒜.O) 𝒜.uniU 𝒜.uniO 𝒜.q h
theorem φ_norm : ‖𝒜.φ‖ ^ 2 = 1 := by
  have u : Uni (At 𝒜.U 𝒜.O 𝒜.q 0) := run_uni 𝒜.uniU 𝒜.uniO _ _
  have u0 : Uni (𝒜.U 0) := 𝒜.uniU 0
  rw [φ, u.norm, u0.norm, 𝒜.unit, one_pow]
theorem frames_comm {rb : ℝ} (h : 0 < rb) (f : (Pt → Val) → ℂ) (t : Fin (𝒜.q + 1)) :
    dg (fun b : Bas A Pt Val => f b.2) * (𝒜.frames h).A t = (𝒜.frames h).A t * dg (fun b => f b.2) :=
  run_comm (fun _ => dg_ctrl f _) (fun _ => dg_ctrl f _) _ _
theorem query_cell (t : ℕ) (z : Pt) (m : Matrix Val Val ℂ) :
    cell z m * 𝒜.O t * (1 - pj fun b => 𝒜.addr t b.1 = z)
      = 𝒜.O t * cell z m * (1 - pj fun b => 𝒜.addr t b.1 = z) := by
  ext x b
  simp only [O, Module.End.mul_apply, cell_ap, ctrl_ap, Finset.mul_sum, Matrix.of_apply]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun v _ => ?_
  by_cases h : 𝒜.addr t b.1 = 𝒜.addr t a
  · by_cases k : 𝒜.addr t a = z
    · simp [pj, k]
    · rw [if_pos h, if_pos h, h, Function.update_of_ne k]; ring
  · simp [h]
theorem init_unif [Nonempty Val] (z : Pt) : cell z (avg univ) 𝒜.init = 𝒜.init := by
  ext b
  have c : (Fintype.card Val : ℂ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [cell_ap, avg, Matrix.of_apply, fun v => 𝒜.unif b.1 (Function.update b.2 z v) b.2]
  simp [← mul_assoc, c]
end Adv

/-- Grinding: ok z is the set of values with the zero bits; its density is 2^(-b). -/
def dens (ok : Pt → Finset Val) (z : Pt) : ℝ := (ok z).card / Fintype.card Val
theorem dens_pos {ok : Pt → Finset Val} {z : Pt} (h : (ok z).Nonempty) : 0 < dens ok z := by
  have : Nonempty Val := ⟨h.choose⟩
  exact div_pos (by exact_mod_cast h.card_pos) (by exact_mod_cast Fintype.card_pos)

open Classical in
/-- The fork bound. -/
theorem forks (𝒜 : Adv A Pt Val) {rb τ0 : ℝ} (hr : 0 < rb) (hτ : 0 < τ0)
    (ok : Pt → Finset Val) (hok : ∀ z, (ok z).Nonempty)
    {Site : Type} [Fintype Site] (pt : Site → Pt) (s : Pt → ℝ)
    (hs : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z)
    (acc : Bas A Pt Val → Prop) (shows : Site → A → Prop)
    (hshow : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ rb)
    (hz : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ ok (pt β)) :
    ∑ β, ev ((𝒜.frames hr).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (ok (pt β))))
      (τ0 / (dens ok (pt β) * s (pt β)))) 𝒜.φ ≤ τ0 * Lam 𝒜.q rb ^ 2 := by
  have hL := Lam_pos 𝒜.q hr
  have hsq := Real.sqrt_pos.2 hr
  have s1 : ∀ β, 0 < s (pt β) := fun β => lt_of_lt_of_le (by
    exact_mod_cast Finset.card_pos.2 ⟨β, by simp⟩) (hs _)
  set a : Pt → ℝ := fun z => 2 * ∑ t ∈ range 𝒜.q,
    ‖fr (At 𝒜.U 𝒜.O 𝒜.q t) (pj fun b => 𝒜.addr t b.1 = z) 𝒜.φ‖ ^ 2 with ha
  set c : Site → ℝ := fun β => ‖pj (fun b : Bas A Pt Val => shows β b.1) 𝒜.φ‖ ^ 2 / √rb with hc
  have site : ∀ β, ev ((𝒜.frames hr).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (ok (pt β))))
      (τ0 / (dens ok (pt β) * s (pt β)))) 𝒜.φ ≤ τ0 * Lam 𝒜.q rb * ((a (pt β) + c β) / s (pt β)) := fun β => by
    have : Nonempty Val := ⟨(hok (pt β)).choose⟩
    have d0 := dens_pos (hok (pt β))
    have s0 := s1 β
    have cv : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
    have h := fork_site (U := 𝒜.U) (O := 𝒜.O) 𝒜.uniU 𝒜.uniO 𝒜.q hr (Pi := pj fun b => acc b ∧ shows β b.1)
      (P := cell (pt β) (avg univ)) (Z := pj fun b => b.2 (pt β) ∈ ok (pt β))
      (Ib := pj fun b => shows β b.1) (fun t => pj fun b => 𝒜.addr t b.1 = pt β) (pj_proj _)
      (avg_proj (pt β) (hok (pt β))) (τ := τ0 / (dens ok (pt β) * s (pt β))) (by positivity) d0.le
      (fun t => cell_ctrl _ _ _) (fun t => 𝒜.query_cell t _ _)
      (pj_mul_of fun b k => hz β b k.1 k.2)
      (fun t => pj_ctrl (fun g => g (pt β) ∈ ok (pt β)) _)
      (fun t => pj_ctrl (fun g => g (pt β) ∈ ok (pt β)) _)
      (avg_absorb _ (hok _))
      (dens_bound _ univ_nonempty _ (by simp [dens, cv.ne']))
      (pj_mul_of fun b k => k.2) (dg_cell _ _ _ fun _ _ _ => rfl) 𝒜.init (𝒜.init_unif _)
    refine h.trans (le_of_eq ?_)
    simp only [ha, hc, Adv.φ]; field_simp
  refine (Finset.sum_le_sum fun β _ => site β).trans ?_
  rw [← Finset.mul_sum, sq, ← mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  refine (sum_sites pt s (fun z => by convert hs z) a c (fun z => by positivity) (fun β => by positivity)).trans ?_
  refine add_le_add ?_ ?_
  · simp only [ha]
    rw [← Finset.mul_sum, Finset.sum_comm]
    refine mul_le_mul_of_nonneg_left ?_ two_pos.le
    calc _ ≤ ∑ t ∈ range 𝒜.q, (1 : ℝ) := Finset.sum_le_sum fun t _ => by
          have u : Uni (At 𝒜.U 𝒜.O 𝒜.q t) := run_uni 𝒜.uniU 𝒜.uniO _ _
          simp only [fr_norm u]
          rw [← 𝒜.φ_norm, ← u.adj.norm]
          exact (pj_orth fun i j b h k => h.symm.trans k).sum_le _ _
      _ = _ := by simp
  · simp only [hc]
    rw [← Finset.sum_div, div_le_iff₀ hsq, Real.mul_self_sqrt hr.le]
    simpa [𝒜.φ_norm] using pj_count (fun β (b : Bas A Pt Val) => shows β b.1) (fun b => hshow b.1) 𝒜.φ

/-- Frames that commute with every function of the cells. -/
def Frames.Diag {T : Type} [Fintype T] (f : Frames T (Sp A Pt Val)) : Prop :=
  ∀ (g : (Pt → Val) → ℂ) t, dg (fun b : Bas A Pt Val => g b.2) * f.A t = f.A t * dg (fun b => g b.2)
theorem Frames.Diag.pjc {T : Type} [Fintype T] {f : Frames T (Sp A Pt Val)} (h : f.Diag)
    (p : (Pt → Val) → Prop) (t : T) :
    pj (fun b : Bas A Pt Val => p b.2) * f.A t = f.A t * pj (fun b : Bas A Pt Val => p b.2) := by
  have := h (fun g => @ite _ (p g) (Classical.propDecidable _) 1 0) t
  unfold pj
  exact this

/-- The bad-set bound. -/
theorem bad_challenge {T : Type} [Fintype T] {f : Frames T (Sp A Pt Val)} (hf : f.Diag) (z : Pt)
    {S : Finset Val} (hS : S.Nonempty) (D : Finset Val) {ε τ : ℝ} (hτ : 0 < τ)
    (h : ((S ∩ D).card : ℝ) ≤ ε * S.card) (p : Bas A Pt Val → Prop) :
    pj (fun b => b.2 z ∈ D) * pj p ≼ ((1 + ε / τ : ℝ) : ℂ) • f.filt (pj p) (cell z (avg S)) τ := by
  have c : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have e0 : 0 ≤ ε := nonneg_of_mul_nonneg_left (le_trans (Nat.cast_nonneg _) h) c
  refine f.bad (pj_proj _) (avg_proj z hS) (pj_proj _) hτ e0 (pj_comm _ _) (hf.pjc fun g => g z ∈ D) fun x => ?_
  exact swap_bound (pj_proj _) (avg_proj z hS) e0 (dens_bound z hS D h) x

theorem pj_cell_comm (p : Bas A Pt Val → Prop) (z : Pt) (m : Matrix Val Val ℂ)
    (h : ∀ a g v, p (a, Function.update g z v) ↔ p (a, g)) : pj p * cell z m = cell z m * pj p :=
  dg_cell (fun b => @ite _ (p b) (Classical.propDecidable _) 1 0) z m fun a g v => by
    rw [propext (h a g v)]
theorem pj_dg_comm (p : Bas A Pt Val → Prop) (f : Bas A Pt Val → ℂ) : pj p * dg f = dg f * pj p :=
  dg_comm _ _
/-- The projector [G(z) = v]. -/
def cv (z : Pt) (v : Val) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val := pj fun b => b.2 z = v
theorem cv_cell {z z' : Pt} (ne : z' ≠ z) (v : Val) (m : Matrix Val Val ℂ) :
    (cv z' v : Sp A Pt Val →ₗ[ℂ] _) * cell z m = cell z m * cv z' v :=
  pj_cell_comm _ z m fun a g w => by simp only [Function.update_of_ne ne]
theorem Frames.Diag.cv {T : Type} [Fintype T] {f : Frames T (Sp A Pt Val)} (h : f.Diag) (z : Pt) (v : Val)
    (t : T) : cv z v * f.A t = f.A t * cv z v := h.pjc (fun g => g z = v) t
end cells

open Classical in
theorem pj_ap {B : Type} [Fintype B] (p : B → Prop) (x : Reg B ℂ) (b : B) :
    pj p x b = if p b then x b else 0 := by simp [pj]
attribute [irreducible] pj dg cell ctrl

end QuantumRewinding
