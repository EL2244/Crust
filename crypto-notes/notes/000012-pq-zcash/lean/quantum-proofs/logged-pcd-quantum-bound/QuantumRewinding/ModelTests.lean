import QuantumRewinding.ClassicalProver
import QuantumRewinding.NameHashGames
/-! Two attackers that test the model: one wins the collapsing game from a collision, one queries in superposition. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding
open Classical

/-- The uniform state of one qubit, and the projector on it. -/
def plus : Reg Bool ℂ := WithLp.toLp 2 fun _ => (((√2)⁻¹ : ℝ) : ℂ)
def onPlus : Reg Bool ℂ →ₗ[ℂ] Reg Bool ℂ where
  toFun x := WithLp.toLp 2 fun _ => (x true + x false) / 2
  map_add' x y := by ext; simp; ring
  map_smul' c x := by ext; simp; ring
theorem onPlus_proj : Proj onPlus :=
  ⟨fun x y => by simp [onPlus, PiLp.inner_apply, map_ofNat]; ring, by ext x b; simp [onPlus]⟩
theorem onPlus_norm (x : Reg Bool ℂ) : ev onPlus x = ‖x true + x false‖ ^ 2 / 2 := by
  rw [onPlus_proj.ev_eq, reg_norm]; simp [onPlus, div_pow]; ring
theorem half : ((√2)⁻¹ : ℝ) ^ 2 = 1 / 2 := by rw [inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
/-- The qubit selects m₀ or m₁; the second stage tests the uniform state. -/
def pairGame {Str Dg : Type} (h : Str → Dg) (m₀ m₁ : Str) : Game (Reg Bool ℂ) (Reg Bool ℂ) Str Dg :=
  Prog.one { dig := h m₀, B := fun m => pj fun b => (if b then m₁ else m₀) = m, T := onPlus } 1
theorem pairGame_wins {Str Dg : Type} [Fintype Str] {h : Str → Dg} {m₀ m₁ : Str} (ne : m₀ ≠ m₁) (e : h m₀ = h m₁) :
    (pairGame h m₀ m₁).Valid h ∧ ‖plus‖ ^ 2 = 1 ∧ (pairGame h m₀ m₁).adv plus = 1 / 2 := by
  have p : 0 ≤ (√2)⁻¹ := by positivity
  refine ⟨⟨fun x => by simp [pairGame, Prog.wt, Prog.ex_one], fun _ x => ⟨pj_orth fun _ _ _ a b => a.symm.trans b, ?_,
    onPlus_proj.pos, fun y => (onPlus_proj.ev_eq y).trans_le ((onPlus_proj.le y).trans_eq (ev_one y).symm)⟩⟩, ?_, ?_⟩
  · show ∑ m ∈ univ.filter fun m => h m = h m₀, pj (fun b => (if b then m₁ else m₀) = m) x = x
    rw [← LinearMap.sum_apply, pj_sum _ fun _ _ _ _ _ a b => a.symm.trans b, pj_true fun b =>
      ⟨_, mem_filter.2 ⟨mem_univ _, by cases b <;> simp [e]⟩, rfl⟩, Module.End.one_apply]
  · rw [reg_norm]; simp only [plus, Fintype.sum_bool, Complex.norm_real, Real.norm_of_nonneg p, half]; norm_num
  · simp only [Game.adv, Game.diff, pairGame, Prog.ex_one, Module.End.one_apply, onPlus_norm, pj_ap]
    rw [sum_eq_add_of_mem m₀ m₁ (mem_univ _) (mem_univ _) ne fun m _ c => by simp [c.1.symm, c.2.symm]]
    simp only [plus, if_true, Bool.false_eq_true, if_false, ne, ne.symm, zero_add, add_zero, ← Complex.ofReal_add,
      Complex.norm_real, Real.norm_of_nonneg p, Real.norm_of_nonneg (add_nonneg p p), ← two_mul, mul_pow, half]
    rw [norm_mul, mul_pow, Complex.norm_real, Real.norm_of_nonneg p, half]; norm_num [abs_of_pos]

def sg (b : Bool) : ℂ := if b then -1 else 1
/-- Deutsch's algorithm: the register is the address, the query applies the sign of the cell, and a Hadamard gate follows. -/
def deutsch : Adv Bool Bool Bool where
  q := 1
  u t := if t = 0 then 1 else Matrix.of fun a a' => (((√2)⁻¹ : ℝ) : ℂ) * sg (a && a')
  addr _ a := a
  o _ v := Matrix.of fun _ _ => sg v
  uniU t := by
    have h : (((√2)⁻¹ : ℝ) : ℂ) * (((√2)⁻¹ : ℝ) : ℂ) = 1 / 2 := by rw [← Complex.ofReal_mul, ← sq, half]; norm_num
    split_ifs
    · rw [show (ctrl fun _ : Bool → Bool => (1 : Matrix Bool Bool ℂ)) = 1 by ext x b; simp [Matrix.one_apply]]
      exact Uni.one
    · set H := ctrl fun _ : Bool → Bool => Matrix.of fun a a' : Bool => (((√2)⁻¹ : ℝ) : ℂ) * sg (a && a')
      have sy : H.IsSymmetric := fun x y => by
        simp only [H, PiLp.inner_apply, ctrl_ap, Fintype.sum_prod_type, Fintype.sum_bool, Matrix.of_apply, ← sum_add_distrib]
        exact sum_congr rfl fun g _ => by simp [sg]; ring
      have sq : H * H = 1 := by
        ext x ⟨a, g⟩
        simp only [H, Module.End.mul_apply, ctrl_ap, Fintype.sum_bool, Matrix.of_apply, Module.End.one_apply]
        cases a <;> simp only [sg, Bool.and_true, Bool.and_false, if_true, Bool.false_eq_true, if_false]
        · linear_combination 2 * x (false, g) * h
        · linear_combination 2 * x (true, g) * h
      exact ⟨by rw [sym_adj sy, sq], by rw [sym_adj sy, sq]⟩
  uniO _ := by
    set H := ctrl fun g : Bool → Bool => Matrix.of fun a a' : Bool =>
      if a = a' then (Matrix.of fun _ _ : Bool => sg (g a)) a a' else 0
    have ap : ∀ x b, H x b = sg (b.2 b.1) * x b := fun x b => by simp [H]
    have sy : H.IsSymmetric := fun x y => by
      simp only [PiLp.inner_apply, ap]
      exact sum_congr rfl fun b _ => by cases b.2 b.1 <;> simp [sg]
    have sq : H * H = 1 := by
      ext x b; simp only [Module.End.mul_apply, ap, Module.End.one_apply]; cases b.2 b.1 <;> simp [sg]
    exact ⟨by rw [sym_adj sy, sq], by rw [sym_adj sy, sq]⟩
  init := WithLp.toLp 2 fun _ => (((√8)⁻¹ : ℝ) : ℂ)
  unit := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, reg_norm]
    simp [Real.sq_sqrt]
  unif _ _ _ := rfl
theorem deutsch_wins : ‖pj (fun b : Bas Bool Bool Bool => b.1 = xor (b.2 false) (b.2 true)) deutsch.φ‖ ^ 2 = 1 := by
  refine (congrArg (‖·‖ ^ 2) (pj_fix_iff.2 fun ⟨a, g⟩ ne => ?_)).trans deutsch.φ_norm
  by_contra c
  refine ne ?_
  simp only [Adv.φ, At, deutsch, run, Adv.U, Adv.O, one_mul, Module.End.mul_apply, ctrl_ap, Fintype.sum_bool]
  cases a <;> cases e : g false <;> cases e' : g true <;> simp_all [sg]

end QuantumRewinding
