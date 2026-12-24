import QuantumRewinding.Basic
/-! Functions of a self-adjoint operator; registers (columns, blocks); programs as families of histories. -/
open scoped InnerProductSpace
open LinearMap Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-! ### Functions of an operator -/

/-- G = g(X): G acts on each eigenvector of X with eigenvalue σ as the scalar g σ. -/
def IsFn (X : E →ₗ[ℂ] E) (g : ℝ → ℂ) (G : E →ₗ[ℂ] E) : Prop :=
  ∀ (σ : ℝ) (v : E), X v = (σ : ℂ) • v → G v = g σ • v

section spec
variable {X : E →ₗ[ℂ] E} (hX : X.IsSymmetric)
abbrev Ix (E : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] := Fin (Module.finrank ℂ E)
def eb : OrthonormalBasis (Ix E) ℂ E := hX.eigenvectorBasis rfl
def el : Ix E → ℝ := hX.eigenvalues rfl
/-- Weight of χ on the i-th eigenvector. -/
def co (χ : E) (i : Ix E) : ℝ := ‖⟪eb hX i, χ⟫_ℂ‖ ^ 2
theorem eb_eig (i : Ix E) : X (eb hX i) = (el hX i : ℂ) • eb hX i := hX.apply_eigenvectorBasis rfl i
theorem co_nonneg (χ : E) (i : Ix E) : 0 ≤ co hX χ i := sq_nonneg _
theorem sum_co (χ : E) : ∑ i, co hX χ i = ‖χ‖ ^ 2 := (eb hX).sum_sq_norm_inner_right χ
theorem eb_norm (i : Ix E) : ‖eb hX i‖ ^ 2 = 1 := by rw [(eb hX).orthonormal.1 i]; simp
theorem el_eq (i : Ix E) : el hX i = ev X (eb hX i) := by
  rw [ev, eb_eig, re_smul_right, nsq, eb_norm, mul_one]
theorem IsFn.coord {g : ℝ → ℂ} {G : E →ₗ[ℂ] E} (h : IsFn X g G) (χ : E) (i : Ix E) :
    ⟪eb hX i, G χ⟫_ℂ = g (el hX i) * ⟪eb hX i, χ⟫_ℂ := by
  nth_rw 1 [← (eb hX).sum_repr' χ]
  rw [map_sum]
  simp only [map_smul, h _ _ (eb_eig hX _), smul_smul]
  rw [(eb hX).orthonormal.inner_right_fintype, mul_comm]
theorem IsFn.co {g : ℝ → ℂ} {G : E →ₗ[ℂ] E} (h : IsFn X g G) (χ : E) (i : Ix E) :
    co hX (G χ) i = ‖g (el hX i)‖ ^ 2 * co hX χ i := by
  rw [QuantumRewinding.co, h.coord hX, norm_mul, mul_pow]; rfl
theorem IsFn.norm {g : ℝ → ℂ} {G : E →ₗ[ℂ] E} (h : IsFn X g G) (χ : E) :
    ‖G χ‖ ^ 2 = ∑ i, ‖g (el hX i)‖ ^ 2 * QuantumRewinding.co hX χ i := by
  rw [← sum_co hX]; exact Finset.sum_congr rfl fun i _ => h.co hX χ i
theorem IsFn.ev {g : ℝ → ℝ} {G : E →ₗ[ℂ] E} (h : IsFn X (fun σ => (g σ : ℂ)) G) (χ : E) :
    ev G χ = ∑ i, g (el hX i) * QuantumRewinding.co hX χ i := by
  rw [QuantumRewinding.ev, ← (eb hX).sum_inner_mul_inner, Complex.re_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [h.coord hX, ← inner_conj_symm χ, mul_left_comm, Complex.re_ofReal_mul, Complex.conj_mul', QuantumRewinding.co]
  norm_cast
theorem isFn_self : IsFn X (fun σ => (σ : ℂ)) X := fun _ _ h => h
/-- A function of X preserves every X-invariant subspace. -/
theorem IsFn.inv {g : ℝ → ℂ} {G : E →ₗ[ℂ] E} (hX : X.IsSymmetric) (h : IsFn X g G)
    (K : Submodule ℂ E) (hK : ∀ v ∈ K, X v ∈ K) : ∀ v ∈ K, G v ∈ K := by
  intro v hv
  have hs := hX.restrict_invariant hK
  have e := (eb hs).sum_repr' ⟨v, hv⟩
  have e' : v = ∑ i, ⟪eb hs i, (⟨v, hv⟩ : K)⟫_ℂ • (eb hs i : E) := by
    simpa using (congrArg Subtype.val e).symm
  rw [e', map_sum]
  refine K.sum_mem fun i _ => ?_
  have : X (eb hs i : E) = (el hs i : ℂ) • (eb hs i : E) := congrArg Subtype.val (eb_eig hs i)
  rw [map_smul, h _ _ this]
  exact K.smul_mem _ (K.smul_mem _ (eb hs i).2)
/-- Every function of X exists. -/
theorem exists_fn (hX : X.IsSymmetric) (g : ℝ → ℂ) : ∃ G, IsFn X g G := by
  refine ⟨(eb hX).toBasis.constr ℂ fun i => g (el hX i) • eb hX i, fun σ v hv => ?_⟩
  nth_rw 2 [← (eb hX).sum_repr' v]
  nth_rw 1 [← (eb hX).sum_repr' v]
  rw [map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have e : (eb hX).toBasis.constr ℂ (fun i => g (el hX i) • eb hX i) (eb hX i) = g (el hX i) • eb hX i := by
    simpa using (eb hX).toBasis.constr_basis ℂ (fun i => g (el hX i) • eb hX i) i
  rw [map_smul, e, smul_comm]
  have c := (isFn_self (X := X)).coord hX v i
  rw [hv, inner_smul_right] at c
  rcases mul_eq_mul_right_iff.1 c with c | c
  · rw [Complex.ofReal_injective c]
  · simp [c]
end spec

theorem ridge_fn {τ : ℝ} {X : E →ₗ[ℂ] E} (hX : Pos X) (hτ : 0 < τ) :
    IsFn X (fun σ => ((τ / (τ + σ) : ℝ) : ℂ)) (ridge τ X) := by
  intro σ v hv
  by_cases v0 : v = 0
  · simp [v0]
  have hσ : 0 ≤ σ := by
    have := hX.nonneg v
    rw [ev, hv, re_smul_right, nsq] at this
    exact nonneg_of_mul_nonneg_left this (by positivity)
  have h : ridge τ X (X v + (τ : ℂ) • v) = (τ : ℂ) • v :=
    congrArg (· v) (congrArg DFunLike.coe (ridge_shift hX hτ))
  rw [hv, ← add_smul, map_smul] at h
  have ne : ((σ : ℂ) + τ) ≠ 0 := by exact_mod_cast (by positivity : σ + τ ≠ 0)
  have ne' : ((τ : ℂ) + σ) ≠ 0 := by rwa [add_comm]
  apply smul_right_injective _ ne
  simp only [h, smul_smul]; congr 1; push_cast; field_simp; ring

/-! ### Registers -/

/-- The space F ⊗ ℂ^ι. -/
abbrev Reg (ι : Type) (F : Type) := PiLp 2 (fun _ : ι => F)

section reg
variable {ι : Type} [Fintype ι]
/-- χ ↦ Σ_i K_i χ ⊗ |i⟩. -/
def col (K : ι → E →ₗ[ℂ] F) : E →ₗ[ℂ] Reg ι F where
  toFun χ := WithLp.toLp 2 fun i => K i χ
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
/-- Σ_i X_i ⊗ |i⟩⟨i|. -/
def blk (X : ι → F →ₗ[ℂ] F) : Reg ι F →ₗ[ℂ] Reg ι F where
  toFun ξ := WithLp.toLp 2 fun i => X i (ξ i)
  map_add' x y := by ext i; simp
  map_smul' c x := by ext i; simp
/-- ξ ↦ Σ_i S_i ξ_i. -/
def row (S : ι → F →ₗ[ℂ] E) : Reg ι F →ₗ[ℂ] E where
  toFun ξ := ∑ i, S i (ξ i)
  map_add' x y := by simp [Finset.sum_add_distrib]
  map_smul' c x := by simp [Finset.smul_sum]
@[simp] theorem col_ap (K : ι → E →ₗ[ℂ] F) (χ : E) (i : ι) : col K χ i = K i χ := rfl
@[simp] theorem blk_ap (X : ι → F →ₗ[ℂ] F) (ξ : Reg ι F) (i : ι) : blk X ξ i = X i (ξ i) := rfl
theorem row_ap (S : ι → F →ₗ[ℂ] E) (ξ : Reg ι F) : row S ξ = ∑ i, S i (ξ i) := rfl
theorem reg_norm (ξ : Reg ι F) : ‖ξ‖ ^ 2 = ∑ i, ‖ξ i‖ ^ 2 := PiLp.norm_sq_eq_of_L2 _ ξ
theorem col_norm (K : ι → E →ₗ[ℂ] F) (χ : E) : ‖col K χ‖ ^ 2 = ∑ i, ‖K i χ‖ ^ 2 := reg_norm _
theorem ev_blk (X : ι → F →ₗ[ℂ] F) (ξ : Reg ι F) : ev (blk X) ξ = ∑ i, ev (X i) (ξ i) := by
  simp only [ev, PiLp.inner_apply, Complex.re_sum]; rfl
theorem adj_row (S : ι → F →ₗ[ℂ] E) : (row S)† = col fun i => (S i)† := by
  symm; rw [eq_adjoint_iff]; intro x y
  simp only [PiLp.inner_apply, row_ap, inner_sum, col_ap, adjoint_inner_left]
theorem adj_col (K : ι → E →ₗ[ℂ] F) : (col K)† = row fun i => (K i)† := by
  have := adj_row fun i => (K i)†
  simp only [adjoint_adjoint] at this
  rw [← this, adjoint_adjoint]
theorem blk_mul (X Y : ι → F →ₗ[ℂ] F) : blk X * blk Y = blk fun i => X i * Y i := rfl
theorem blk_col (X : ι → F →ₗ[ℂ] F) (K : ι → E →ₗ[ℂ] F) : blk X ∘ₗ col K = col fun i => X i ∘ₗ K i := rfl
theorem col_comp (K : ι → E →ₗ[ℂ] F) (X : G →ₗ[ℂ] E) : col K ∘ₗ X = col fun i => K i ∘ₗ X := rfl
theorem row_col (S : ι → F →ₗ[ℂ] G) (K : ι → E →ₗ[ℂ] F) : row S ∘ₗ col K = ∑ i, S i ∘ₗ K i := by
  ext x; simp [row_ap, LinearMap.sum_apply]
theorem blk_one : blk (fun _ : ι => (1 : F →ₗ[ℂ] F)) = 1 := rfl
theorem blk_zero : blk (fun _ : ι => (0 : F →ₗ[ℂ] F)) = 0 := rfl
theorem blk_sum {κ : Type*} (s : Finset κ) (X : κ → ι → F →ₗ[ℂ] F) :
    ∑ k ∈ s, blk (X k) = blk fun i => ∑ k ∈ s, X k i := by
  ext ξ i; simp [LinearMap.sum_apply]
theorem blk_sym {X : ι → F →ₗ[ℂ] F} (h : ∀ i, (X i).IsSymmetric) : (blk X).IsSymmetric := fun x y => by
  simp only [PiLp.inner_apply, blk_ap, fun i => h i (x i) (y i)]
theorem blk_proj {X : ι → F →ₗ[ℂ] F} (h : ∀ i, Proj (X i)) : Proj (blk X) :=
  ⟨blk_sym fun i => (h i).sym, by rw [blk_mul]; simp only [fun i => (h i).idem]⟩
theorem blk_comm {X Y : ι → F →ₗ[ℂ] F} (h : ∀ i, X i * Y i = Y i * X i) :
    blk X * blk Y = blk Y * blk X := by simp only [blk_mul, h]
end reg

/-! ### Programs -/

/-- A program: a finite family of histories, each with a classical output and a Kraus operator.
Missing weight means that the program stopped. -/
structure Prog (E F α : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] where
  H : Type
  [fin : Fintype H]
  out : H → α
  K : H → E →ₗ[ℂ] F
attribute [instance] Prog.fin

namespace Prog
variable {α β : Type}
/-- Sum over histories of f(output, unnormalised state). -/
def ex (p : Prog E F α) (f : α → F → ℝ) (ψ : E) : ℝ := ∑ h, f (p.out h) (p.K h ψ)
/-- Probability (weight) of the event A on the output. -/
def pr (p : Prog E F α) (A : α → Prop) (ψ : E) : ℝ :=
  open Classical in p.ex (fun a x => if A a then ‖x‖ ^ 2 else 0) ψ
/-- Total weight of the histories that do not stop. -/
def wt (p : Prog E F α) (ψ : E) : ℝ := p.ex (fun _ x => ‖x‖ ^ 2) ψ
/-- One history: apply K, output a. -/
def one (a : α) (K : E →ₗ[ℂ] F) : Prog E F α := { H := Unit, out := fun _ => a, K := fun _ => K }
/-- A measurement with Kraus operators K i and outputs o i. -/
def meas {ι : Type} [Fintype ι] (o : ι → α) (K : ι → E →ₗ[ℂ] F) : Prog E F α := { H := ι, out := o, K := K }
def add (p q : Prog E F α) : Prog E F α :=
  { H := p.H ⊕ q.H, out := Sum.elim p.out q.out, K := Sum.elim p.K q.K }
/-- Run p, then the program chosen by its output. -/
def bind (p : Prog E F α) (f : α → Prog F G β) : Prog E G β :=
  { H := Σ h : p.H, (f (p.out h)).H
    out := fun x => (f (p.out x.1)).out x.2
    K := fun x => (f (p.out x.1)).K x.2 ∘ₗ p.K x.1 }
@[simp] theorem ex_one (a : α) (K : E →ₗ[ℂ] F) (f : α → F → ℝ) (ψ : E) :
    (one a K).ex f ψ = f a (K ψ) := Fintype.sum_unique (ι := Unit) (fun _ => f a (K ψ))
@[simp] theorem ex_meas {ι : Type} [Fintype ι] (o : ι → α) (K : ι → E →ₗ[ℂ] F) (f : α → F → ℝ) (ψ : E) :
    (meas o K).ex f ψ = ∑ i, f (o i) (K i ψ) := rfl
@[simp] theorem ex_add (p q : Prog E F α) (f : α → F → ℝ) (ψ : E) :
    (p.add q).ex f ψ = p.ex f ψ + q.ex f ψ := Fintype.sum_sum_type _
@[simp] theorem ex_bind (p : Prog E F α) (g : α → Prog F G β) (f : β → G → ℝ) (ψ : E) :
    (p.bind g).ex f ψ = p.ex (fun a x => (g a).ex f x) ψ := Fintype.sum_sigma _
theorem ex_mono (p : Prog E F α) {f g : α → F → ℝ} (ψ : E)
    (h : ∀ k, f (p.out k) (p.K k ψ) ≤ g (p.out k) (p.K k ψ)) : p.ex f ψ ≤ p.ex g ψ :=
  Finset.sum_le_sum fun k _ => h k
theorem ex_nonneg (p : Prog E F α) {f : α → F → ℝ} (ψ : E) (h : ∀ a x, 0 ≤ f a x) : 0 ≤ p.ex f ψ :=
  Finset.sum_nonneg fun _ _ => h _ _
theorem ex_plus (p : Prog E F α) (f g : α → F → ℝ) (ψ : E) :
    p.ex (fun a x => f a x + g a x) ψ = p.ex f ψ + p.ex g ψ := Finset.sum_add_distrib
theorem ex_minus (p : Prog E F α) (f g : α → F → ℝ) (ψ : E) :
    p.ex (fun a x => f a x - g a x) ψ = p.ex f ψ - p.ex g ψ := Finset.sum_sub_distrib _ _
theorem ex_cmul (p : Prog E F α) (c : ℝ) (f : α → F → ℝ) (ψ : E) :
    p.ex (fun a x => c * f a x) ψ = c * p.ex f ψ := (Finset.mul_sum _ _ _).symm
theorem ex_sum {ι : Type*} (s : Finset ι) (p : Prog E F α) (f : ι → α → F → ℝ) (ψ : E) :
    p.ex (fun a x => ∑ i ∈ s, f i a x) ψ = ∑ i ∈ s, p.ex (f i) ψ := Finset.sum_comm
@[simp] theorem ex_zero (p : Prog E F α) (ψ : E) : p.ex (fun _ _ => 0) ψ = 0 := Finset.sum_const_zero
end Prog

end QuantumRewinding
