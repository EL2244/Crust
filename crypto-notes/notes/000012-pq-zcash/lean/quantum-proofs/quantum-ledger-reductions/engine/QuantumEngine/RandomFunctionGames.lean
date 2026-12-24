import QuantumEngine.LayerInstance
import QuantumRewinding.CollapsingGames
import QuantumRewinding.PotentialStep
import QuantumEngine.CutAndAmplify
/-! Programs with a random function as collapsing games. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical Matrix
variable {W X Y Dg : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y] [Fintype Dg] {k : ℕ}
/-- A matrix as an operator. -/
def mop (m : Matrix W W ℂ) : Reg W ℂ →ₗ[ℂ] Reg W ℂ where
  toFun x := WithLp.toLp 2 (m *ᵥ x.ofLp)
  map_add' x y := by ext b; simp [mulVec_add]
  map_smul' c x := by ext b; simp [mulVec_smul]
theorem mop_norm {m : Matrix W W ℂ} (h : UniM m) (x : Reg W ℂ) : ‖mop m x‖ ^ 2 = ‖x‖ ^ 2 := by
  rw [← nsq, ← nsq, EuclideanSpace.inner_eq_star_dotProduct, EuclideanSpace.inner_eq_star_dotProduct]
  show ((m *ᵥ x.ofLp) ⬝ᵥ star (m *ᵥ x.ofLp)).re = _
  rw [dotProduct_comm, star_mulVec, dotProduct_mulVec, vecMul_vecMul, h.1, vecMul_one, dotProduct_comm]
theorem UniM.mul' {m m' : Matrix W W ℂ} (h : UniM m) (h' : UniM m') : UniM (m * m') :=
  ⟨by rw [conjTranspose_mul, mul_assoc, ← mul_assoc mᴴ, h.1, one_mul, h'.1],
    by rw [conjTranspose_mul, mul_assoc, ← mul_assoc m', h'.2, one_mul, h.2]⟩
theorem Stage.mat_uni (𝒮 : Stage W X Y) (H : X → Y) (t : ℕ) : UniM (𝒮.mat H t) := by
  induction t with
  | zero => exact 𝒮.uv 0
  | succ t ih => exact (𝒮.uv _).mul' ((𝒮.un t H).mul' ih)
theorem Deep.mat_uni (𝒟 : Deep W X Y) (H : X → Y) (t : ℕ) : UniM (𝒟.mat H t) := by
  induction t with
  | zero => exact 𝒟.uv 0
  | succ t ih => exact (𝒟.uv _).mul' (((𝒟.lay t).mat_uni H _).mul' ih)
/-- Prepare o and measure the digest dg; the register is tup; the second stage applies m and accepts on acc. -/
def yGame {S D : Type} [Fintype D] (o : W → ℂ) (m : Matrix W W ℂ) (dg : W → D) (tup : W → S) (acc : W → Prop) :
    Game ℂ (Reg W ℂ) S D :=
  Prog.meas (fun j : D => { dig := j, B := fun s => pj fun w => tup w = s, T := (mop m)† ∘ₗ pj acc ∘ₗ mop m })
    fun j => pj (fun w => dg w = j) ∘ₗ ket (WithLp.toLp 2 o)
variable {S D : Type} [Fintype S] [Fintype D]
theorem yGame_valid {m1 m : Matrix W W ℂ} (u1 : UniM m1) (u : UniM m) {i : W → ℂ} (hi : ∑ w, ‖i w‖ ^ 2 = 1) {dg : W → D}
    {tup : W → S} {h : S → D} (pre : ∀ w, (m1 *ᵥ i) w ≠ 0 → h (tup w) = dg w) (acc : W → Prop) :
    (yGame (m1 *ᵥ i) m dg tup acc).Valid h := by
  refine ⟨fun c => ?_, fun j c => ⟨pj_orth fun _ _ _ a b => a.symm.trans b, ?_, (pj_proj _).pos.conj _, fun x => ?_⟩⟩
  · simp only [yGame, Prog.wt, Prog.ex_meas, LinearMap.comp_apply]
    refine ((pj_orth (p := fun j w => dg w = j) fun _ _ _ a b => a.symm.trans b).sum_le _ _).trans_eq ?_
    rw [ket_ap, norm_smul, mul_pow, show ‖WithLp.toLp 2 (m1 *ᵥ i)‖ ^ 2 = 1 from
      (mop_norm u1 (WithLp.toLp 2 i)).trans ((reg_norm _).trans hi), mul_one]
  · show ∑ s ∈ univ.filter fun s => h s = j, pj (fun w => tup w = s) (pj (fun w => dg w = j) (c • WithLp.toLp 2 (m1 *ᵥ i)))
      = pj (fun w => dg w = j) (c • WithLp.toLp 2 (m1 *ᵥ i))
    rw [← LinearMap.sum_apply, pj_sum _ fun _ _ _ _ _ a b => a.symm.trans b]
    refine pj_fix_iff.2 fun w ne => ⟨_, mem_filter.2 ⟨mem_univ _, ?_⟩, rfl⟩
    rw [pj_ap] at ne
    split_ifs at ne with e
    exacts [(pre w fun z => ne (by simp [z])).trans e, absurd rfl ne]
  · show ev ((mop m)† ∘ₗ pj acc ∘ₗ mop m) x ≤ _
    rw [ev_conj, ev_one, (pj_proj _).ev_eq, ← mop_norm u x]; exact (pj_proj _).le _
theorem yGame_mean (o : (X → Y) → W → ℂ) (m : (X → Y) → Matrix W W ℂ) (dg : W → D) (tup : W → S) (acc : W → Prop) :
    ∑ H : X → Y, (Fintype.card (X → Y) : ℝ)⁻¹ * (yGame (o H) (m H) dg tup acc).diff 1
      = accPr o acc m dg - accPr o acc m fun w => (dg w, tup w) := by
  rw [← mul_sum, accPr, accPr, ← sub_div, div_eq_inv_mul, ← sum_sub_distrib]
  refine congrArg _ (sum_congr rfl fun H _ => ?_)
  have e : ∀ (p : W → Prop) (f : W → ℂ), (∀ w, f w = if p w then o H w else 0) → ‖pj acc (mop (m H) (pj p (WithLp.toLp 2 (o H))))‖ ^ 2
      = ∑ w, if acc w then ‖(m H *ᵥ f) w‖ ^ 2 else 0 := fun p f h => by
    rw [pj_norm, show f = (pj p (WithLp.toLp 2 (o H))).ofLp from funext fun w => (h w).trans (pj_ap p (WithLp.toLp 2 (o H)) w).symm]; rfl
  simp only [yGame, Game.diff, Prog.ex_meas, ev_conj, (pj_proj _).ev_eq, LinearMap.comp_apply, ket_ap, one_smul, sum_sub_distrib,
    Fintype.sum_prod_type]
  refine congrArg₂ (· - ·) (sum_congr rfl fun j _ => ?_) (sum_congr rfl fun j _ => ?_)
  · exact e (fun w => dg w = j) _ fun w => rfl
  · refine sum_congr rfl fun s _ => ?_
    rw [← Module.End.mul_apply (pj fun w => tup w = s) (pj _), pj_mul]
    exact e (fun w => tup w = s ∧ dg w = j) _ fun w => by by_cases a : tup w = s <;> by_cases b : dg w = j <;> simp [a, b]

end QueryEngine
