import Cost.Proof.Leak.Plan
import Cost.Proof.Short.Centre
import Flurry.Proof.GridMatrix
import Flurry.Proof.HintWithin
/-! # The matrices of the leak machine in the basis of the roots -/
noncomputable section
set_option linter.unusedVariables false
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Matrix Common.Challenge Common.Negacyclic
open Cost.Short (rev hat unhat hatV unhatV casAt rev_rev)
open scoped MatrixOrder
variable {n : ℕ}

def block (n : ℕ) : Matrix (Fin (n * 256)) (Fin (n * 256)) ℝ := .of fun i k => if i.divNat = k.divNat then casAt i.modNat k.modNat / 16 else 0
theorem block_mulVec (y : Vec n ℝ) : block n *ᵥ y = unhatV y := funext fun i => by
  simp only [mulVec, dotProduct, block, of_apply, sum_places, divNat_pair, modNat_pair, unhatV, unhat, elt]
  rw [sum_eq_single i.divNat (fun p _ h => by simp [Ne.symm h]) (by simp)]
  exact sum_congr rfl fun j _ => by rw [if_pos rfl]; ring
theorem block_transpose (x : Vec n ℝ) : (block n)ᵀ *ᵥ x = hatV x := funext fun i => by
  simp only [mulVec, dotProduct, block, transpose_apply, of_apply, sum_places, divNat_pair, modNat_pair, hatV, hat, elt]
  rw [sum_eq_single i.divNat (fun p _ h => by simp [h]) (by simp)]
  exact sum_congr rfl fun j _ => by rw [if_pos rfl]; ring
/-- The coordinates of both parts in the basis, and back. -/
def hatP (x : Place → ℝ) : Place → ℝ := Sum.elim (hatV fun i => x (.inl i)) (hatV fun i => x (.inr i))
def unhatP (y : Place → ℝ) : Place → ℝ := Sum.elim (unhatV fun i => y (.inl i)) (unhatV fun i => y (.inr i))
def turn : Precision := fromBlocks (block 5) 0 0 (block 6)
theorem turn_mulVec (y : Place → ℝ) : turn *ᵥ y = unhatP y := by
  rw [turn, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add, block_mulVec, block_mulVec]; rfl
theorem turn_transpose (x : Place → ℝ) : turnᵀ *ᵥ x = hatP x := by
  rw [turn, fromBlocks_transpose, transpose_zero, transpose_zero, fromBlocks_mulVec, zero_mulVec, zero_mulVec, add_zero, zero_add,
    block_transpose, block_transpose]; rfl
theorem unhatP_hatP (x : Place → ℝ) : unhatP (hatP x) = x := funext fun
  | .inl i => congrFun (Short.unhatV_hatV fun i => x (.inl i)) i | .inr i => congrFun (Short.unhatV_hatV fun i => x (.inr i)) i
theorem hatP_unhatP (y : Place → ℝ) : hatP (unhatP y) = y := funext fun
  | .inl i => congrFun (Short.hatV_unhatV fun i => y (.inl i)) i | .inr i => congrFun (Short.hatV_unhatV fun i => y (.inr i)) i
theorem hatP_sub (x y : Place → ℝ) : hatP (x - y) = hatP x - hatP y := by simp only [← turn_transpose, mulVec_sub]
theorem hatP_add (x y : Place → ℝ) : hatP (x + y) = hatP x + hatP y := by simp only [← turn_transpose, mulVec_add]
theorem matrix_ext {A B : Precision} (h : ∀ x i, hatP (A *ᵥ x) i = hatP (B *ᵥ x) i) : A = B :=
  toLin'.injective (LinearMap.ext fun x => by
    rw [toLin'_apply, toLin'_apply, ← unhatP_hatP (A *ᵥ x), ← unhatP_hatP (B *ᵥ x), funext (h x)])
/-- The matrix with the eigenvalues β. -/
def diagM (β : Place → ℝ) : Precision := turn * diagonal β * turnᵀ
theorem hat_diagM (β x : Place → ℝ) (i : Place) : hatP (diagM β *ᵥ x) i = β i * hatP x i := by
  rw [diagM, ← mulVec_mulVec, ← mulVec_mulVec, turn_mulVec, hatP_unhatP, turn_transpose, mulVec_diagonal]
theorem diagM_mul (β β' : Place → ℝ) : diagM β * diagM β' = diagM (β * β') := matrix_ext fun x i => by
  rw [← mulVec_mulVec, hat_diagM, hat_diagM, hat_diagM, Pi.mul_apply, mul_assoc]
theorem diagM_one : diagM 1 = 1 := matrix_ext fun x i => by rw [hat_diagM, one_mulVec, Pi.one_apply, one_mul]
theorem diagM_inv {β : Place → ℝ} (h : ∀ i, β i ≠ 0) : (diagM β)⁻¹ = diagM β⁻¹ :=
  inv_eq_right_inv (by rw [diagM_mul, show β * β⁻¹ = 1 from funext fun i => mul_inv_cancel₀ (h i), diagM_one])
theorem hatV_smul (a : ℝ) (x : Vec n ℝ) (i) : hatV (fun k => a * x k) i = a * hatV x i := by
  simp only [hatV, hat, elt, mul_sum]; exact sum_congr rfl fun _ _ => by ring
theorem hat_block (a b : ℝ) (x : Place → ℝ) (i : Place) : hatP (diagonal (perBlock a b) *ᵥ x) i = perBlock a b i * hatP x i := by
  rcases i with i | i <;> simp only [hatP, Sum.elim_inl, Sum.elim_inr, mulVec_diagonal, perBlock] <;> exact hatV_smul ..
theorem diagM_psd {β : Place → ℝ} (h : ∀ i, 0 ≤ β i) : (diagM β).PosSemidef := by
  simpa [diagM] using (PosSemidef.diagonal h).mul_mul_conjTranspose_same turn
theorem sqrt_diagM {β : Place → ℝ} (h : ∀ i, 0 ≤ β i) : CFC.sqrt (diagM β) = diagM fun i => √(β i) :=
  CFC.sqrt_unique (by rw [diagM_mul]; exact congrArg diagM (funext fun i => Real.mul_self_sqrt (h i)))
    (diagM_psd fun i => Real.sqrt_nonneg _).nonneg
theorem dot_hatP (x y : Place → ℝ) : hatP x ⬝ᵥ hatP y = x ⬝ᵥ y := by
  simp only [dotProduct, Fintype.sum_sum_type, hatP, Sum.elim_inl, Sum.elim_inr, Short.dot_hatV]
theorem le_of_psd {β : Place → ℝ} {μ : ℝ} (h : (diagM β - μ • (1 : Precision)).PosSemidef) (i : Place) : μ ≤ β i := by
  have := Bridged.form_nonneg h (unhatP (Pi.single i 1))
  rw [← dot_hatP, hatP_unhatP, sub_mulVec, hatP_sub, single_dotProduct, Pi.sub_apply, hat_diagM, hatP_unhatP, smul_mulVec, one_mulVec,
    ← turn_transpose, mulVec_smul, turn_transpose, hatP_unhatP] at this
  simpa using this

/-! ## Products by a challenge -/
def flip (i : Fin (n * 256)) : Fin (n * 256) := finProdFinEquiv (i.divNat, rev i.modNat)
theorem flip_flip (i : Fin (n * 256)) : flip (flip i) = i := by
  simp only [flip, divNat_pair, modNat_pair, rev_rev]; exact finProdFinEquiv.apply_symm_apply i
def flipP : Place → Place := Sum.map flip flip
theorem flipP_flipP (i : Place) : flipP (flipP i) = i := by cases i <;> simp [flipP, flip_flip]
/-- The number of the root of a place. -/
def rootOf : Place → Fin 256 := Sum.elim Fin.modNat Fin.modNat
theorem rootOf_flip (i : Place) : rootOf (flipP i) = rev (rootOf i) := by cases i <;> exact modNat_pair ..
def reAt (c : Fin 256 → ℤ) (j : Fin 256) : ℝ := (evalAt c (zeta j)).re
def imAt (c : Fin 256 → ℤ) (j : Fin 256) : ℝ := (evalAt c (zeta j)).im
theorem evalAt_rev (c : Fin 256 → ℤ) (j : Fin 256) : evalAt c (zeta (rev j)) = starRingEnd ℂ (evalAt c (zeta j)) := by
  rw [← Short.ev_cast, ← Short.ev_cast, Short.ev_rev]
theorem reAt_rev (c j) : reAt c (rev j) = reAt c j := by rw [reAt, evalAt_rev, Complex.conj_re, reAt]
theorem imAt_rev (c j) : imAt c (rev j) = -imAt c j := by rw [imAt, evalAt_rev, Complex.conj_im, imAt]
theorem hatV_scale (c : Fin 256 → ℤ) (x : Vec n ℝ) (i) : hatV (scale c x) i = reAt c i.modNat * hatV x i + imAt c i.modNat * hatV x (flip i) := by
  have e : elt (scale c x) i.divNat = Challenge.conv c (elt x i.divNat) := funext fun k => by
    simp only [scale, ringMul, Challenge.conv, divNat_pair, modNat_pair, elt]
  simp only [hatV, flip, divNat_pair, modNat_pair, e]
  rw [Short.hat_ev, Short.hat_ev, Short.hat_rev, ev_conv, Complex.mul_re, Complex.mul_im, reAt, imAt]; ring
variable (c : Fin 256 → ℤ)
theorem hat_times (x : Place → ℝ) (i : Place) : hatP (times₂ c *ᵥ x) i = reAt c (rootOf i) * hatP x i + imAt c (rootOf i) * hatP x (flipP i) := by
  rw [Bridged.times₂_mulVec]
  rcases i with i | i <;> exact hatV_scale ..
theorem hat_transpose (x : Place → ℝ) (i : Place) :
    hatP ((times₂ c)ᵀ *ᵥ x) i = reAt c (rootOf i) * hatP x i - imAt c (rootOf i) * hatP x (flipP i) := by
  have := dot_hatP ((times₂ c)ᵀ *ᵥ x) (unhatP (Pi.single i 1))
  rw [hatP_unhatP, dotProduct_single, mul_one, mulVec_transpose, ← dotProduct_mulVec, ← dot_hatP] at this
  rw [mulVec_transpose, this, dotProduct]
  simp only [hat_times, hatP_unhatP, mul_add, sum_add_distrib]
  rw [sum_eq_single i (fun k _ h => by simp [h]) (by simp), sum_eq_single (flipP i) (fun k _ h => by
    rw [Pi.single_eq_of_ne (fun e => h (by rw [← e, flipP_flipP])), mul_zero, mul_zero]) (by simp), flipP_flipP, rootOf_flip, imAt_rev]
  simp only [Pi.single_eq_same]; ring
def specAt (j : Fin 256) : ℝ := reAt c j ^ 2 + imAt c j ^ 2
theorem less_diagM (M : Machine) (x : Ask) (β : Place → ℝ) :
    M.less x (diagM β) = diagM fun i => β i - specAt x.c (rootOf i) / M.noise x i := matrix_ext fun y i => by
  have inv : (M.noise x)⁻¹ = perBlock (M.noise x (.inl 0))⁻¹ (M.noise x (.inr 0))⁻¹ := funext fun i => by cases i <;> rfl
  have same : ∀ i, perBlock (M.noise x (.inl 0))⁻¹ (M.noise x (.inr 0))⁻¹ i = (M.noise x i)⁻¹ := fun i => by cases i <;> rfl
  have fl : M.noise x (flipP i) = M.noise x i := by cases i <;> rfl
  rw [Machine.less, sub_mulVec, hatP_sub, Pi.sub_apply, hat_diagM, hat_diagM, ← mulVec_mulVec, ← mulVec_mulVec, hat_transpose, inv, hat_block, hat_block,
    hat_times, hat_times, same, same, fl, flipP_flipP, rootOf_flip, reAt_rev, imAt_rev, specAt]
  ring
theorem spread_diagM (M : Machine) (x : Ask) {β : Place → ℝ} (h : ∀ i, β i ≠ 0) (sym : ∀ i, β (flipP i) = β i) :
    diagonal (M.noise x) - times₂ x.c * (diagM β)⁻¹ * (times₂ x.c)ᵀ = diagM fun i => M.noise x i - specAt x.c (rootOf i) / β i := matrix_ext fun y i => by
  rw [sub_mulVec, hatP_sub, Pi.sub_apply, diagM_inv h, ← mulVec_mulVec, ← mulVec_mulVec, hat_times, hat_diagM, hat_diagM, hat_diagM, hat_transpose,
    hat_transpose, Machine.noise, hat_block, flipP_flipP, rootOf_flip, reAt_rev, imAt_rev, Pi.inv_apply, Pi.inv_apply, sym, specAt]
  ring
variable {M : Machine} {x : Ask} {w : Walk} {β : Place → ℝ} (g : Pair)
/-- The cells in the basis. -/
def cellHat (g : Pair) : Place → ℝ := hatP (Sum.elim (gridPoint 512 g).1 (gridPoint 512 g).2)
theorem hat_point (e : w.b = diagM β) (h : ∀ i, β i ≠ 0) (sym : ∀ i, β (flipP i) = β i) (pos : ∀ i, 0 ≤ M.noise x i - specAt x.c (rootOf i) / β i) (i : Place) :
    hatP (pointOf M x w g).ofLp i = reAt x.c (rootOf i) * (hatP w.V.ofLp i / β i) + imAt x.c (rootOf i) * (hatP w.V.ofLp (flipP i) / β i) +
      √(M.noise x i - specAt x.c (rootOf i) / β i) * cellHat g i := by
  simp only [pointOf, Ask.point, onCopy, e, WithLp.ofLp_add, spread_diagM M x h sym, sqrt_diagM pos]
  rw [hatP_add, Pi.add_apply, ← mulVec_mulVec, hat_times, diagM_inv h, hat_diagM, hat_diagM, hat_diagM, Pi.inv_apply, Pi.inv_apply, sym, cellHat]
  ring
theorem hat_next (e : w.b = diagM β) (h : ∀ i, β i ≠ 0) (sym : ∀ i, β (flipP i) = β i) (pos : ∀ i, 0 ≤ M.noise x i - specAt x.c (rootOf i) / β i) (i : Place) :
    hatP (w.V - onCopy ((times₂ x.c)ᵀ * diagonal (M.noise x)⁻¹) (pointOf M x w g)).ofLp i = hatP w.V.ofLp i -
      (specAt x.c (rootOf i) * (hatP w.V.ofLp i / β i) + √(M.noise x i - specAt x.c (rootOf i) / β i) *
        (reAt x.c (rootOf i) * cellHat g i - imAt x.c (rootOf i) * cellHat g (flipP i))) / M.noise x i := by
  have inv : (M.noise x)⁻¹ = perBlock (M.noise x (.inl 0))⁻¹ (M.noise x (.inr 0))⁻¹ := funext fun i => by cases i <;> rfl
  have same : ∀ i, perBlock (M.noise x (.inl 0))⁻¹ (M.noise x (.inr 0))⁻¹ i = (M.noise x i)⁻¹ := fun i => by cases i <;> rfl
  have fl : M.noise x (flipP i) = M.noise x i := by cases i <;> rfl
  have sp : specAt x.c (rev (rootOf i)) = specAt x.c (rootOf i) := by rw [specAt, specAt, reAt_rev, imAt_rev, neg_sq]
  simp only [onCopy, WithLp.ofLp_sub]
  rw [hatP_sub, Pi.sub_apply, ← mulVec_mulVec, hat_transpose, inv, hat_block, hat_block, same, same, hat_point g e h sym pos, hat_point g e h sym pos,
    flipP_flipP, rootOf_flip, sp, reAt_rev, imAt_rev, fl, sym]
  generalize √_ = r
  rw [specAt]; ring
end Cost.Leak
