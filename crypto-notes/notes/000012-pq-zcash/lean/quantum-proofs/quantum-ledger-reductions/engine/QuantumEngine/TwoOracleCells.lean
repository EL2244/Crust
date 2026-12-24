import QuantumEngine.CompressedSwap
import QuantumEngine.QueryLayerForks
/-! Two oracles: coin cells in the value basis, name cells compressed or purified. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical Matrix
variable {W X Y Pt Val : Type} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [DecidableEq Y] [Nonempty Y]
  [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Nonempty Val]
/-- The name cells: none is ⊥. -/
abbrev DB (X Y : Type) := X → Option Y
abbrev B2 (W X Y Pt Val : Type) := Bas (W × DB X Y) Pt Val
abbrev S2 (W X Y Pt Val : Type) := Sp (W × DB X Y) Pt Val

theorem ctrl_mul {A : Type} [Fintype A] (m m' : (Pt → Val) → Matrix A A ℂ) :
    ctrl m * ctrl m' = ctrl fun g => m g * m' g := by
  ext x b
  simp only [Module.End.mul_apply, ctrl_ap, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [mul_assoc]
/-- A matrix on W, controlled by the name cells. -/
def kW (m : DB X Y → Matrix W W ℂ) : Matrix (W × DB X Y) (W × DB X Y) ℂ :=
  Matrix.of fun a a' => if a.2 = a'.2 then m a.2 a.1 a'.1 else 0
def onW (m : DB X Y → (Pt → Val) → Matrix W W ℂ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := ctrl fun g => kW fun D => m D g
theorem onW_ap (m : DB X Y → (Pt → Val) → Matrix W W ℂ) (x : S2 W X Y Pt Val) (b : B2 W X Y Pt Val) :
    onW m x b = ∑ w, m b.1.2 b.2 b.1.1 w * x ((w, b.1.2), b.2) := by
  simp [onW, kW, Fintype.sum_prod_type]
theorem onW_mul (m m' : DB X Y → (Pt → Val) → Matrix W W ℂ) : onW m * onW m' = onW fun D g => m D g * m' D g := by
  ext x b
  simp only [Module.End.mul_apply, onW_ap, Matrix.mul_apply, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]; simp only [mul_assoc]
theorem onW_adj (m : DB X Y → (Pt → Val) → Matrix W W ℂ) : (onW m)† = onW fun D g => (m D g)ᴴ := by
  symm; rw [eq_adjoint_iff]; intro x y
  simp only [PiLp.inner_apply, onW_ap, sum_inner, inner_sum, Fintype.sum_prod_type_right]
  refine Finset.sum_congr rfl fun g _ => Finset.sum_congr rfl fun D _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun w _ => Finset.sum_congr rfl fun w' _ => ?_
  simp; ring
/-- A unitary matrix. -/
def UniM (m : Matrix W W ℂ) : Prop := mᴴ * m = 1 ∧ m * mᴴ = 1
theorem onW_uni {m : DB X Y → (Pt → Val) → Matrix W W ℂ} (h : ∀ D g, UniM (m D g)) : Uni (onW m) := by
  have one : onW (fun (_ : DB X Y) (_ : Pt → Val) => (1 : Matrix W W ℂ)) = 1 := by
    ext x b; simp [onW_ap, Matrix.one_apply]
  constructor <;> rw [onW_adj, onW_mul]
  · simp only [fun D g => (h D g).1, one]
  · simp only [fun D g => (h D g).2, one]
theorem pj_onW {p : B2 W X Y Pt Val → Prop} {m : DB X Y → (Pt → Val) → Matrix W W ℂ}
    (h : ∀ D g w w', m D g w w' ≠ 0 → (p ((w, D), g) ↔ p ((w', D), g))) : Commute (pj p) (onW m) := by
  ext x ⟨⟨w, D⟩, g⟩
  simp only [Module.End.mul_apply, onW_ap, pj_ap]
  rw [Finset.sum_congr rfl (g := fun w' => if p ((w, D), g) then m D g w w' * x ((w', D), g) else 0) (s₁ := univ)
    (f := fun w' => m D g w w' * if p ((w', D), g) then x ((w', D), g) else 0) fun w' _ => by
      by_cases k : m D g w w' = 0
      · simp [k]
      · simp [h D g w w' k]]
  split_ifs <;> simp
/-- The name cell at the address ad w. -/
def at' (ad : W → X) : Lens (B2 W X Y Pt Val) (Option Y) where
  get b := b.1.2 (ad b.1.1)
  set b v := ((b.1.1, Function.update b.1.2 (ad b.1.1) v), b.2)
  get_set b v := by simp
  set_set b v v' := by simp
  set_get b := by simp
/-- C on the name cell at the address, as a matrix and as an operator. -/
def swM (ad : W → X) : Matrix (W × DB X Y) (W × DB X Y) ℂ :=
  Matrix.of fun a a' => ∑ v, if (a.1, Function.update a.2 (ad a.1) v) = a' then sw (a.2 (ad a.1)) v else 0
def Cs (ad : W → X) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := (at' ad).op sw
theorem ctrl_swM (ad : W → X) : ctrl (fun _ : Pt → Val => swM (Y := Y) ad) = Cs ad := by
  ext x b
  simp only [ctrl_ap, swM, Matrix.of_apply, Finset.sum_mul, Cs, Lens.op_ap, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp only [Finset.sum_ite_eq, mem_univ, if_true]; rfl
/-- A query: diagonal in the address; at address z it applies o(f z). -/
def qm {Z V : Type} (ad : W → Z) (o : V → Matrix W W ℂ) (f : Z → V) : Matrix W W ℂ :=
  Matrix.of fun w w' => if ad w = ad w' then o (f (ad w)) w w' else 0
/-- The start: amplitudes i on W, a x on the name cell x, uniform coin cells. -/
def start (i : W → ℂ) (a : X → Option Y → ℝ) : S2 W X Y Pt Val :=
  WithLp.toLp 2 fun b => i b.1.1 * ((∏ x, a x (b.1.2 x)) * (√(Fintype.card (Pt → Val)))⁻¹ : ℝ)
theorem start_norm {i : W → ℂ} (hi : ∑ w, ‖i w‖ ^ 2 = 1) {a : X → Option Y → ℝ} (ha : ∀ x, ∑ v, a x v ^ 2 = 1) :
    ‖(start i a : S2 W X Y Pt Val)‖ = 1 := by
  have c : (0 : ℝ) < Fintype.card (Pt → Val) := by exact_mod_cast Fintype.card_pos
  have e : ∑ D : DB X Y, ∏ x, a x (D x) ^ 2 = 1 := by
    rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ) fun x v => a x v ^ 2]; simp only [ha, prod_const_one]
  rw [← sq_eq_sq₀ (norm_nonneg _) zero_le_one, reg_norm]
  simp only [start, Fintype.sum_prod_type, norm_mul, mul_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_pow,
    Real.sq_sqrt c.le, ← Finset.mul_sum, Finset.sum_const, card_univ, nsmul_eq_mul, mul_inv_cancel₀ c.ne', mul_one,
    ← Finset.prod_pow, e, hi, one_pow]
/-- The states ⊥ and + of a name cell. -/
def bot (v : Option Y) : ℝ := v.elim 1 fun _ => 0
def plus (v : Option Y) : ℝ := v.elim 0 fun _ => (√(Fintype.card Y))⁻¹
theorem bot_sum : ∑ v : Option Y, bot v ^ 2 = 1 := by simp [bot]
theorem plus_sum : ∑ v : Option Y, plus v ^ 2 = 1 := by simp [plus, (cardY (Y := Y)).ne']

/-- A program: v 0, then q times a layer of coin queries, a name query and a unitary v (t+1) on W.
On w the layer t+1 reads the coin cells in asks t w only (one cell, several, or none). -/
structure Two (W X Y Pt Val : Type) [Fintype W] [DecidableEq Pt] where
  q : ℕ
  v : ℕ → Matrix W W ℂ
  asks : ℕ → W → Finset Pt
  o : ℕ → (Pt → Val) → Matrix W W ℂ
  loc : ∀ t g z y w w', z ∉ asks t w' → o t (Function.update g z y) w w' = o t g w w'
  nad : ℕ → W → X
  n : ℕ → Option Y → Matrix W W ℂ
  uv : ∀ t, UniM (v t)
  uo : ∀ t g, UniM (o t g)
  un : ∀ t D, UniM (qm (nad t) (n t) D)
  i : W → ℂ
  unit : ∑ w, ‖i w‖ ^ 2 = 1

namespace Two
variable (𝒯 : Two W X Y Pt Val)
def V (t : ℕ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := onW fun _ _ => 𝒯.v t
def O (t : ℕ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := onW fun _ g => 𝒯.o t g
def N (t : ℕ) : S2 W X Y Pt Val →ₗ[ℂ] S2 W X Y Pt Val := onW fun D _ => qm (𝒯.nad t) (𝒯.n t) D
theorem V_uni (t : ℕ) : Uni (𝒯.V t) := onW_uni fun _ _ => 𝒯.uv t
theorem O_uni (t : ℕ) : Uni (𝒯.O t) := onW_uni fun _ => 𝒯.uo t
theorem N_uni (t : ℕ) : Uni (𝒯.N t) := onW_uni fun D _ => 𝒯.un t D
/-- The steps between coin queries, with the name query compressed (C N C) or plain. -/
def uc : ℕ → Matrix (W × DB X Y) (W × DB X Y) ℂ
  | 0 => kW fun _ => 𝒯.v 0
  | t + 1 => kW (fun _ => 𝒯.v (t + 1)) * (swM (𝒯.nad t) * kW (qm (𝒯.nad t) (𝒯.n t)) * swM (𝒯.nad t))
def up : ℕ → Matrix (W × DB X Y) (W × DB X Y) ℂ
  | 0 => kW fun _ => 𝒯.v 0
  | t + 1 => kW (fun _ => 𝒯.v (t + 1)) * kW (qm (𝒯.nad t) (𝒯.n t))
theorem uc_eq (t : ℕ) : ctrl (fun _ : Pt → Val => 𝒯.uc (t + 1)) = 𝒯.V (t + 1) * (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) := by
  simp only [← ctrl_swM, V, N, onW, ctrl_mul, uc]
theorem up_eq (t : ℕ) : ctrl (fun _ : Pt → Val => 𝒯.up (t + 1)) = 𝒯.V (t + 1) * 𝒯.N t := by
  simp only [V, N, onW, ctrl_mul, up]
theorem N'_uni (t : ℕ) : Uni (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) := ((sw_uni _).mul (𝒯.N_uni t)).mul (sw_uni _)
/-- The run with compressed name cells, which start in ⊥. -/
def comp : LayerBudget.Lay (W × DB X Y) Pt Val where
  q := 𝒯.q
  u := 𝒯.uc
  asks t a := 𝒯.asks t a.1
  o t g := kW fun _ => 𝒯.o t g
  loc t g z y a a' h := by simp only [kW, Matrix.of_apply, 𝒯.loc t g z y _ _ h]
  uniU t := by
    cases t
    · exact 𝒯.V_uni 0
    · rw [uc_eq]; exact (𝒯.V_uni _).mul (𝒯.N'_uni _)
  uniO t := 𝒯.O_uni t
  init := start 𝒯.i fun _ => bot
  unit := start_norm 𝒯.unit fun _ => bot_sum
  unif _ _ _ := rfl
/-- The run with purified name cells, which start uniform on Y. -/
def pure : LayerBudget.Lay (W × DB X Y) Pt Val where
  q := 𝒯.q
  u := 𝒯.up
  asks t a := 𝒯.asks t a.1
  o t g := kW fun _ => 𝒯.o t g
  loc t g z y a a' h := by simp only [kW, Matrix.of_apply, 𝒯.loc t g z y _ _ h]
  uniU t := by
    cases t
    · exact 𝒯.V_uni 0
    · rw [up_eq]; exact (𝒯.V_uni _).mul (𝒯.N_uni _)
  uniO t := 𝒯.O_uni t
  init := start 𝒯.i fun _ => plus
  unit := start_norm 𝒯.unit fun _ => plus_sum
  unif _ _ _ := rfl
theorem comp_U (t : ℕ) : 𝒯.comp.U (t + 1) = 𝒯.V (t + 1) * (Cs (𝒯.nad t) * 𝒯.N t * Cs (𝒯.nad t)) := 𝒯.uc_eq t
theorem pure_U (t : ℕ) : 𝒯.pure.U (t + 1) = 𝒯.V (t + 1) * 𝒯.N t := 𝒯.up_eq t
theorem comp_O (t : ℕ) : 𝒯.comp.O t = 𝒯.O t := rfl
theorem pure_O (t : ℕ) : 𝒯.pure.O t = 𝒯.O t := rfl
end Two

/-! ### Readings -/
/-- A decision tree that asks lk(π, y) and gets a call or ⊤ (none found). -/
inductive Tr (Pl X Y L : Type)
  | ret (l : L)
  | ask (π : Pl) (y : Y) (k : WithTop X → Tr Pl X Y L)
variable {Pl L : Type}
def Tr.eval (lk : Pl → Y → WithTop X) : Tr Pl X Y L → L
  | .ret l => l
  | .ask π y k => (k (lk π y)).eval lk
/-- The number of lookups with the place π. -/
def Tr.count (lk : Pl → Y → WithTop X) (π : Pl) : Tr Pl X Y L → ℕ
  | .ret _ => 0
  | .ask π' y k => (if π' = π then 1 else 0) + (k (lk π' y)).count lk π
/-- lk(π, y): the least call x at the place π with D_x = y. -/
def lk [LinearOrder X] (pl : X → Pl) (D : DB X Y) (π : Pl) (y : Y) : WithTop X :=
  (univ.filter fun x => pl x = π ∧ D x = some y).min
theorem Tr.few [LinearOrder X] (pl : X → Pl) (D : DB X Y) (x : X) (t : Tr Pl X Y L) :
    (univ.filter fun y => t.eval (lk pl (Function.update D x (some y))) ≠ t.eval (lk pl (Function.update D x none))).card
      ≤ t.count (lk pl (Function.update D x none)) (pl x) := by
  induction t with
  | ret l => simp [Tr.eval]
  | ask π y k ih =>
    refine le_trans ?_ (add_le_add (show (univ.filter fun y' => π = pl x ∧ y' = y).card ≤ _ by
      split_ifs with c <;> simp [c, Finset.filter_eq']) (ih _))
    refine le_trans (Finset.card_le_card fun y' h => ?_) (Finset.card_union_le _ _)
    simp only [mem_union, mem_filter, mem_univ, true_and] at h ⊢
    by_contra c
    push Not at c
    have e : lk pl (Function.update D x (some y')) π y = lk pl (Function.update D x none) π y := by
      unfold lk; congr 1
      refine Finset.filter_congr fun x' _ => and_congr_right fun p => ?_
      by_cases k : x' = x
      · subst k; simp [c.1 p.symm]
      · simp [k]
    exact h (by rw [Tr.eval, Tr.eval, e, c.2])

end QueryEngine
