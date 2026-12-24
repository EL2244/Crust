import QuantumEngine.OneEnergyCorollary
import QuantumEngine.SiteWeights
import QuantumEngine.ClockCover
import QuantumEngine.MarkBadCoins
/-! The theorem on the clock with no read (Val false), in the model. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical QueryEngine.LayerBudget
set_option synthInstance.maxSize 1024
section tie
variable {E F G B I : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [Fintype B] [Fintype I]
  (N : Nest E (Reg B F) I) (κ : B → G →ₗ[ℂ] F) (A : I → B → E →ₗ[ℂ] G) (W : ℝ)
namespace Nest
/-- 𝓔 = {(χ, v) : Πχ = χ, κ_y† v_(i,y) = c_i A_(i,y) χ}, block by block. -/
def spT : Submodule ℂ (Pr E (Reg I (Reg B F))) where
  carrier := {x | N.Pi x.fst = x.fst ∧ ∀ i y, (κ y)† (x.snd i y) = (N.c i : ℂ) • A i y x.fst}
  add_mem' a b := ⟨by rw [WithLp.add_fst, map_add, a.1, b.1], fun i y => by
    rw [WithLp.add_fst, WithLp.add_snd, PiLp.add_apply, PiLp.add_apply, map_add, a.2, b.2, map_add, smul_add]⟩
  zero_mem' := ⟨map_zero _, fun i y => (map_zero _).trans ((congrArg _ (map_zero _)).trans (smul_zero _)).symm⟩
  smul_mem' r _ a := ⟨by rw [WithLp.smul_fst, map_smul, a.1], fun i y => by
    rw [WithLp.smul_fst, WithLp.smul_snd, PiLp.smul_apply, PiLp.smul_apply, map_smul, a.2, map_smul, smul_comm]⟩
def prjT : Pr E (Reg I (Reg B F)) →ₗ[ℂ] Pr E (Reg I (Reg B F)) := (N.spT κ A).starProjection
def HT : Pr E (Reg I (Reg B F)) →ₗ[ℂ] Pr E (Reg I (Reg B F)) := N.prjT κ A * N.form * N.prjT κ A + (N.e0 : ℂ) • 1
def JT : Pr E (Reg I (Reg B F)) →ₗ[ℂ] E := pfst ∘ₗ N.prjT κ A
def jT (χ : E) : Pr E (Reg I (Reg B F)) := (((√(1 + ∑ i, N.c i ^ 2 * W))⁻¹ : ℝ) : ℂ) •
  pr χ (WithLp.toLp 2 fun i => WithLp.toLp 2 fun y => (N.c i : ℂ) • κ y (A i y χ))
theorem prjT_mem (x) : N.prjT κ A x ∈ N.spT κ A := (N.spT κ A).starProjection_apply_mem x
theorem prjT_fix {x} (h : x ∈ N.spT κ A) : N.prjT κ A x = x := Submodule.starProjection_eq_self_iff.2 h
theorem prjT_proj : Proj (N.prjT κ A) :=
  ⟨(N.spT κ A).starProjection_isSymmetric, LinearMap.ext fun x => N.prjT_fix κ A (N.prjT_mem κ A x)⟩
theorem JT_mem {x} (h : x ∈ N.spT κ A) : N.JT κ A x = x.fst := by rw [JT, comp_apply, N.prjT_fix κ A h]; rfl
theorem JT_le (x) : ‖N.JT κ A x‖ ^ 2 ≤ ‖x‖ ^ 2 :=
  le_trans (by rw [pr_sq]; exact le_add_of_nonneg_right (sq_nonneg _)) ((N.prjT_proj κ A).le x)
theorem JT_adj (y : E) : (N.JT κ A)† y ∈ N.spT κ A := by
  rw [JT, adjoint_comp, comp_apply, sym_adj (N.prjT_proj κ A).sym]; exact N.prjT_mem κ A _
theorem HT_mem {x} (h : x ∈ N.spT κ A) : N.HT κ A x ∈ N.spT κ A :=
  (N.spT κ A).add_mem (N.prjT_mem κ A _) ((N.spT κ A).smul_mem _ h)
theorem ev_HT (x) : ev (N.HT κ A) x = ev N.form (N.prjT κ A x) + N.e0 * ‖x‖ ^ 2 := by
  rw [HT, ev_add, ev_sandwich (N.prjT_proj κ A).sym, ev_smul, ev_one]
variable {N κ A W} {Gm : ℝ}
theorem HT_eq (sub : N.spT κ A ≤ N.sp) {x} (m : x ∈ N.spT κ A) : ev (N.HT κ A) x = ev N.H x := by
  rw [ev_HT, ev_H, N.prjT_fix κ A m, prj_fix (sub m)]
theorem Hyp.HT_range (h : N.Hyp Gm) (sub : N.spT κ A ≤ N.sp) : Pos (N.HT κ A) ∧ (∀ x, N.e0 * ‖x‖ ^ 2 ≤ ev (N.HT κ A) x) ∧
    ∀ x, ev (N.HT κ A) x ≤ (N.ν + Gm + N.e0) * ‖x‖ ^ 2 := by
  refine ⟨(h.form_pos.sandwich (N.prjT_proj κ A).sym).add (Proj.one.pos.smul h.e0),
    fun x => by rw [ev_HT]; exact le_add_of_nonneg_left (h.form_pos.nonneg _), fun x => ?_⟩
  have a := h.H_range.2.2 (N.prjT κ A x)
  rw [ev_H, prj_fix (sub (N.prjT_mem κ A x))] at a
  rw [ev_HT]
  linarith [mul_le_mul_of_nonneg_left ((N.prjT_proj κ A).le x) (add_nonneg h.ν0.le h.Gm0)]
variable (k : ∀ y, (κ y)† ∘ₗ κ y = 1) (W0 : 0 ≤ W) {χ : E} (hχ : N.Pi χ = χ) (a : ∀ i, ∑ y, ‖A i y χ‖ ^ 2 = W * ‖χ‖ ^ 2)
include k hχ in
theorem jT_mem : N.jT κ A W χ ∈ N.spT κ A :=
  (N.spT κ A).smul_mem _ ⟨hχ, fun i y => (map_smul _ _ _).trans (congrArg _ (LinearMap.congr_fun (k y) _))⟩
include k W0 a
theorem jT_norm : ‖N.jT κ A W χ‖ ^ 2 = ‖χ‖ ^ 2 := by
  have p : 0 < 1 + ∑ i, N.c i ^ 2 * W := by positivity
  have kn : ∀ y x, ‖κ y x‖ ^ 2 = ‖x‖ ^ 2 := fun y x => by rw [← ev_gram', k, ev_one]
  rw [jT, nsmul, pr_norm, reg_norm, inv_pow, Real.sq_sqrt p.le]
  simp only [reg_norm (ι := B), nsmul, kn, ← mul_sum, a, ← mul_assoc]
  rw [← sum_mul _ _ (‖χ‖ ^ 2), ← one_add_mul, inv_mul_cancel_left₀ p.ne']
include hχ
theorem Hyp.startT (h : N.Hyp Gm) (X0 : N.X0 = 0) {lam : ℝ} {γ : I → ℝ} (v : ∀ i, ∃ v : Reg B F,
    (∀ y, (κ y)† (v y) = (N.c i : ℂ) • A i y χ) ∧ N.ν * ‖(1 - N.P i) v‖ ^ 2 + (N.G i + lam) * ‖v‖ ^ 2 ≤ γ i) :
    ∃ Ξ, ‖N.jT κ A W χ‖ ^ 2 ≤ (⟪Ξ, N.jT κ A W χ⟫_ℂ).re ∧
      ev (N.HT κ A) Ξ + (lam - N.e0) * ‖Ξ‖ ^ 2 ≤ lam * ‖N.jT κ A W χ‖ ^ 2 + ∑ i, γ i := by
  choose v v1 v2 using v
  have m : pr χ (WithLp.toLp 2 v) ∈ N.spT κ A := ⟨hχ, v1⟩
  have p : 1 ≤ 1 + ∑ i, N.c i ^ 2 * W := le_add_of_nonneg_right (by positivity)
  refine ⟨pr χ (WithLp.toLp 2 v), ?_, ?_⟩
  · rw [jT_norm k W0 a, jT, re_smul_right, pr_inner, pr_fst, pr_snd, Complex.add_re, nsq, PiLp.inner_apply, Complex.re_sum,
      sum_congr rfl (f := fun i => Complex.re _) (g := fun i => N.c i ^ 2 * W * ‖χ‖ ^ 2) fun i _ => by
        rw [PiLp.inner_apply, Complex.re_sum, mul_assoc, ← a i, mul_sum]
        refine sum_congr rfl fun y _ => (re_smul_right _ _ _).trans ?_
        rw [← adjoint_inner_left]
        exact (congrArg (fun w => N.c i * (⟪w, A i y χ⟫_ℂ).re) (v1 i y)).trans (by rw [re_smul_left, nsq]; ring),
      ← sum_mul _ _ (‖χ‖ ^ 2), ← one_add_mul, ← mul_assoc, inv_mul_eq_div, Real.div_sqrt]
    exact le_mul_of_one_le_left (sq_nonneg _) (Real.one_le_sqrt.2 p)
  · have s := sum_le_sum fun i (_ : i ∈ univ) => v2 i
    rw [ev_HT, N.prjT_fix κ A m, h.ev_form, jT_norm k W0 a, X0, ev_zero, pr_norm, reg_norm, pr_snd]
    simp only [add_mul, sum_add_distrib, ← mul_sum] at s ⊢
    linarith
end Nest
/-- V on the component χ. -/
def fstV (V : E →ₗ[ℂ] E) : Pr E F →ₗ[ℂ] Pr E F := pfst† ∘ₗ V ∘ₗ pfst
theorem fstV_orth {ι : Type} {V : ι → E →ₗ[ℂ] E} (h : Orth V) : Orth fun i => fstV (F := F) (V i) := orth_fst h
theorem fst_norm (V : E →ₗ[ℂ] E) (x : Pr E F) : ‖fstV V x‖ ^ 2 = ‖V x.fst‖ ^ 2 := by
  rw [fstV, comp_apply, pfst_adj, pr_norm, norm_zero, zero_pow two_ne_zero, add_zero]; rfl
theorem Line.Jp_norm (c : Line B) (v : E) : ‖c.Jp v‖ ^ 2 = (c.n + 1) * ‖v‖ ^ 2 := by
  have z : (QuantumRewinding.cmp (Fin.last c.n) : Reg (Fin (c.n + 1)) E →ₗ[ℂ] E)† v = WithLp.toLp 2 (Pi.single (Fin.last c.n) v) :=
    ext_inner_left ℂ fun w => by
      rw [adjoint_inner_right, PiLp.inner_apply, sum_eq_single (Fin.last c.n) (fun j _ ne => by simp [ne]) (by simp)]
      exact congrArg _ (Pi.single_eq_same (M := fun _ => E) _ _).symm
  rw [Line.Jp, LinearMap.smul_apply, nsmul, Real.sq_sqrt (by positivity), z, reg_norm,
    sum_eq_single (Fin.last c.n) (fun j _ ne => by simp [ne]) (by simp)]
  simp
theorem col_tie {J : E →ₗ[ℂ] G} {b : B → E →ₗ[ℂ] E} {Pi : E →ₗ[ℂ] E} (p : Proj Pi) (k : ∀ y, (κ y)† ∘ₗ κ y = 1)
    (j : ∀ v, ‖J v‖ ^ 2 = ‖v‖ ^ 2) (s : ∀ v, ∑ y, ‖b y v‖ ^ 2 = ‖Pi v‖ ^ 2) (e : ∀ y, b y * Pi = b y) :
    (col fun y => κ y ∘ₗ J ∘ₗ b y)† ∘ₗ (col fun y => κ y ∘ₗ J ∘ₗ b y) = Pi ∧
      (col fun y => κ y ∘ₗ J ∘ₗ b y) ∘ₗ Pi = col fun y => κ y ∘ₗ J ∘ₗ b y :=
  ⟨gram_eq p fun η => (col_norm _ _).trans ((sum_congr rfl fun y _ => by
    rw [comp_apply, ← ev_gram', k, ev_one, comp_apply, j]).trans (s η)),
    congrArg col (funext fun y => congrArg (fun T => κ y ∘ₗ J ∘ₗ T) (e y))⟩
end tie

variable {σ : Sig}
/-- One key on the clock: data, the run, flags, the line, ν, e₀, λ₀, a, and α, G, τ, τ_β = τ/s by type and round. -/
structure OneC (σ : Sig) where
  M : Data σ
  𝒜 : Lay σ.A σ.Pt σ.Val
  d : ℕ
  L : Flags 𝒜 d
  sg : Seg 𝒜.q
  (R g : ℝ)
  hR : Wts R g
  (ν e0 lam a : ℝ)
  (α G τ τβ : M.Lab → ℕ → ℝ)
attribute [local irreducible] Nest.prj Nest.H Nest.form Nest.prjT Nest.HT Nest.JT Nest.jT Eng.keptV fstV
namespace OneC
variable (I : OneC σ) (r : ℕ)
abbrev φ : σ.Hs := I.𝒜.φ
abbrev ln := I.sg.line I.d I.hR
abbrev Ls := Reg (Fin (I.sg.n + 1)) σ.Hs
/-- X_β at strength s = τ/τ_β. -/
def X (Z : I.M.Lab) (z : σ.Pt) : I.Ls →ₗ[ℂ] I.Ls := I.ln.X (1 - pj (I.M.site z Z) ∘ₗ (pj (I.M.site z Z))†)
  (mark I.L z (I.M.ok Z (I.M.lvl z))) ((I.sg.n + 1) * I.τ Z (I.M.lvl z) / I.τβ Z (I.M.lvl z))
def bk (u : I.M.U) (i : Fin r) (y : I.M.Bk r) : σ.Hs →ₗ[ℂ] σ.Hs := pj fun b => y.1 = i ∧ I.M.blk u y.1 y.2 b
def κ (u : I.M.U) (y : I.M.Bk r) : I.Ls →ₗ[ℂ] Reg Bool I.Ls := (rlz (I.X u.2.2 y.2.1)).1
def A (u : I.M.U) (i : Fin r) (y : I.M.Bk r) : σ.Hs →ₗ[ℂ] I.Ls := I.ln.Jp ∘ₗ I.bk r u i y
def nest (u : I.M.U) : Nest σ.Hs (Reg (I.M.Bk r) (Reg Bool I.Ls)) (Fin r) where
  Pi := pj (I.M.has u)
  ι i := col fun y => I.κ r u y ∘ₗ I.ln.J ∘ₗ I.bk r u i y
  P _ := blk fun y => (rlz (I.X u.2.2 y.2.1)).2
  X0 := 0
  ν := I.ν
  e0 := I.e0
  c i := if i < I.M.rd u.2.2 then √(I.α u.2.2 i / I.ν) else 0
  G i := I.G u.2.2 i
abbrev Big := Pr σ.Hs (Reg (Fin r) (Reg (I.M.Bk r) (Reg Bool I.Ls)))
instance : FiniteDimensional ℂ (I.Big r) := fin_big
def eng : Eng (I.Big r) σ.Hs I.M.U σ.Bs I.M.Pl I.M.Vv I.M.Msg I.M.Dg σ.Bs where
  s u := ⟨{ I.M.supply u with J := (I.nest r u).JT (I.κ r u) (I.A r u), con := Nest.JT_le _ _ _ }, I.M.ch u.2.1 u.2.2,
    (I.nest r u).HT (I.κ r u) (I.A r u), 0, 0, 0, 0, 0, 0, 0⟩
  ψ u := (I.nest r u).jT (I.κ r u) (I.A r u) (I.sg.n + 1) (pj (I.M.occ u) I.φ)
  𝒦 u := (I.nest r u).spT (I.κ r u) (I.A r u)
  Fd ω := fstV (pj fun b => b = ω)
  Co u tb b := I.M.CoT u tb b ∨ I.M.CoB u tb b
/-- Test at τ_i on the clock, for the entry. -/
def ops : Ops I.M where
  FT z Z := cft I.L I.sg I.hR (I.M.site z Z) z (I.M.ok Z (I.M.lvl z)) (I.τ Z (I.M.lvl z)) (I.τβ Z (I.M.lvl z))
    (tpar (I.τ Z (I.M.lvl z))).1 (tpar (I.τ Z (I.M.lvl z))).2
  E _ := 0
  a Z i := 1 + I.M.eps Z i / I.τβ Z i
  c := I.α
  x := 0
  η := 0
@[reducible] def inst : Inst σ := ⟨I.M, I.ops, I.φ⟩
/-- ν s = ν τ/τ_β is ν_i; x bounds σΣπ_i/3 = Σ 4.05 W² α_i τ_i/3. -/
structure Ok (n t lb : ℕ) (cm : ℕ → ℝ) (P : UP) (x : ℝ) : Prop where
  hyp : I.M.Hyp r n t lb
  none : ∀ u, I.M.valid u = ∅
  Wt : ∃ k : ℕ, Marks I.L I.sg k ∧ ∀ Z i, 200 * I.τ Z i * (I.sg.n + 1) * (√I.R + k * I.g) ≤ LamG I.d I.R I.g * I.τβ Z i
  ε0 : ∀ Z i, 0 ≤ I.M.eps Z i
  ν0 : 0 < I.ν
  e0 : 0 ≤ I.e0
  lam : 0 ≤ I.lam
  a0 : 0 < I.a
  α1 : ∀ Z i, 1 < I.α Z i
  τ0 : ∀ Z i, 0 < I.τ Z i
  τβ0 : ∀ Z i, 0 < I.τβ Z i
  G : ∀ Z i, 1 + I.ν * (I.τ Z i / I.τβ Z i * I.M.eps Z i) / (I.α Z i - 1) ≤ I.G Z i
  τ : ∀ Z i, I.G Z i + I.lam ≤ I.ν * I.τ Z i
  τ1 : ∀ Z i, I.τ Z i ≤ 1 / 2 ^ 20
  τ2 : ∀ Z i, 2 * √(I.τ Z i) ≤ 1 / (I.sg.n + 1)
  hop : ∀ Z, ∑ i ∈ range (I.M.rd Z), I.α Z i * (4.05 * I.τ Z i * (I.sg.n + 1) ^ 2 / 3) ≤ x
  cm0 : ∀ i, 0 < cm i
  cm : ∀ Z i, I.α Z i ≤ cm i
  par : P.Hyp
  floor : P.e0 = I.e0
  top : ∀ Z i, I.ν + I.G Z i + I.e0 + 2 ≤ P.ν
  places : (Fintype.card I.M.Pl : ℝ) ≤ P.ℓ
variable {I r}
theorem bk_sum (u : I.M.U) (i : Fin r) (f : σ.Pt → σ.Hs → ℝ) (f0 : ∀ z, f z 0 = 0) (η : σ.Hs) :
    ∑ y, f y.2.1 (I.bk r u i y η) = ∑ x, f x.1 (pj (I.M.blk u i x) η) := by
  rw [Fintype.sum_sigma, sum_eq_single i (fun j _ ne => ?_) (by simp)]
  · simp only [bk, true_and]
  · simp [bk, ne, pj_false, f0]
theorem bk_norm (u : I.M.U) (i : Fin r) (η : σ.Hs) : ∑ y, ‖I.bk r u i y η‖ ^ 2 = ‖pj (I.M.has u) η‖ ^ 2 := by
  rw [bk_sum u i (fun _ v => ‖v‖ ^ 2) (by simp), ← (I.M.blk_orth u i).norm_sum, Data.blk_sum]
theorem Fd_norm (ω : σ.Bs) (x : I.Big r) : ‖(I.eng r).Fd ω x‖ ^ 2 = ‖pj (fun b => b = ω) x.fst‖ ^ 2 :=
  fst_norm (F := Reg (Fin r) (Reg (I.M.Bk r) (Reg Bool I.Ls))) (pj fun b => b = ω) x
theorem occ_has (u : I.M.U) : pj (I.M.has u) (pj (I.M.occ u) I.φ) = pj (I.M.occ u) I.φ :=
  LinearMap.congr_fun (pj_mul_of' (p := I.M.occ u) fun b k => k.1) I.φ
theorem A_norm (u : I.M.U) (i : Fin r) : ∑ y, ‖I.A r u i y (pj (I.M.occ u) I.φ)‖ ^ 2 = (I.sg.n + 1) * ‖pj (I.M.occ u) I.φ‖ ^ 2 := by
  simp only [A, comp_apply, Line.Jp_norm, ← mul_sum, bk_norm, occ_has]
theorem sub (u : I.M.U) : (I.nest r u).spT (I.κ r u) (I.A r u) ≤ (I.nest r u).sp := fun x m => ⟨m.1, fun i => by
  have jj : ∀ v : σ.Hs, I.ln.J† (I.ln.Jp v) = v := fun v => by
    have := I.ln.J_Jp (I.ln.J† (I.ln.Jp v) - v) v
    rw [← adjoint_inner_right, ← sub_eq_zero, ← Complex.sub_re, ← inner_sub_right, nsq] at this
    exact sub_eq_zero.1 (by simpa using this)
  have s : ∑ y, I.bk r u i y = pj (I.M.has u) := eq_of_ev (Pos.sum _ fun y _ => (pj_proj _).pos).sym (pj_proj _).sym fun η => by
    rw [ev_sum, (pj_proj _).ev_eq, ← bk_norm u i]; exact sum_congr rfl fun y _ => (pj_proj _).ev_eq _
  have p : ∀ y, Proj (I.bk r u i y) := fun y => pj_proj _
  refine (LinearMap.congr_fun (adj_col _) _).trans ((row_ap _ _).trans ?_)
  simp only [adjoint_comp, comp_apply, m.2 i, map_smul, A, jj, fun y => sym_adj (p y).sym, fun y => (p y).ap, ← smul_sum,
    ← LinearMap.sum_apply, s]
  exact congrArg _ m.1⟩
variable {n t lb : ℕ} {cm : ℕ → ℝ} {P : UP} {x : ℝ} (o : I.Ok r n t lb cm P x)
include o
theorem Ok.unit : ‖I.φ‖ ^ 2 = 1 := I.𝒜.φ_norm
theorem Ok.sy (u : I.M.U) (v : I.M.valid u ≠ ∅) : I.M.SY := absurd (o.none u) v
theorem Ok.se (Z i) : 0 ≤ I.τ Z i / I.τβ Z i * I.M.eps Z i := mul_nonneg (div_pos (o.τ0 _ _) (o.τβ0 _ _)).le (o.ε0 _ _)
theorem Ok.G1 (Z : I.M.Lab) (i : ℕ) : 1 ≤ I.G Z i :=
  le_trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg o.ν0.le (o.se _ _)) (by linarith [o.α1 Z i]))) (o.G Z i)
theorem Ok.rl (Z z) : (rlz (I.X Z z)).1† ∘ₗ (rlz (I.X Z z)).1 = 1 ∧ Proj (rlz (I.X Z z)).2 ∧
    (rlz (I.X Z z)).1† ∘ₗ (rlz (I.X Z z)).2 ∘ₗ (rlz (I.X Z z)).1 = I.X Z z := by
  obtain ⟨k, a, b⟩ := o.Wt
  exact rlz_spec (pos_gram' _) (cX_le I.L I.sg I.hR a (o.τ0 _ _) (o.τβ0 _ _) (b _ _) _ z (o.hyp.ok_ne _ _))
theorem Ok.ft (z Z y) : ev (cfilt I.L I.sg I.hR (I.M.site z Z) z (I.M.ok Z (I.M.lvl z)) (I.τ Z (I.M.lvl z)) (I.τβ Z (I.M.lvl z))) y
      ≤ ev (I.ops.FT z Z) y ∧ ev (I.ops.FT z Z) y ≤ ((1 + 0.00675) / (1 - 0.00675)) ^ 2 * ev (cfilt I.L I.sg I.hR (I.M.site z Z) z
      (I.M.ok Z (I.M.lvl z)) (I.τ Z (I.M.lvl z)) (I.τβ Z (I.M.lvl z))) y ∧ ev (I.ops.FT z Z) y ≤ ‖pj (I.M.site z Z) y‖ ^ 2 := by
  obtain ⟨k, a, b⟩ := o.Wt
  obtain ⟨c1, c2, c3, c4⟩ := tpar_spec (o.τ0 Z (I.M.lvl z))
  have e : Real.exp (-5) ≤ 0.00675 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), show Real.exp 5 = Real.exp 1 ^ 5 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5)
  exact cft_ok I.L I.sg I.hR a (o.τ0 _ _) (o.τβ0 _ _) (b _ _) _ z (o.hyp.ok_ne _ _) ⟨c1, c2, c3, c4.trans e, by norm_num⟩ y
theorem Ok.c_sq (u : I.M.U) (i : Fin r) :
    (I.nest r u).c i ^ 2 * (I.nest r u).ν = if i < I.M.rd u.2.2 then I.α u.2.2 i else 0 := by
  simp only [nest]; split_ifs
  · rw [Real.sq_sqrt (div_nonneg (by linarith [o.α1 u.2.2 i]) o.ν0.le), div_mul_cancel₀ _ o.ν0.ne']
  · simp
theorem Ok.nest (u : I.M.U) : (I.nest r u).Hyp (P.ν - 2 - I.ν - I.e0) where
  proj := pj_proj _
  gram i := by
    simp only [OneC.nest]
    exact (col_tie (I.κ r u) (pj_proj _) (fun y => (o.rl _ _).1) I.ln.J_norm (bk_norm u i) fun y => pj_mul_of fun b k => k.2.1).1
  sup i := by
    simp only [OneC.nest]
    exact (col_tie (I.κ r u) (pj_proj _) (fun y => (o.rl _ _).1) I.ln.J_norm (bk_norm u i) fun y => pj_mul_of fun b k => k.2.1).2
  pP _ := by simp only [OneC.nest]; exact blk_proj fun y => (o.rl _ _).2.1
  pos := Pos.zero
  le y := (ev_zero _).trans_le (by rw [ev_one]; positivity)
  ν0 := o.ν0
  e0 := o.e0
  c0 i := by simp only [OneC.nest]; split_ifs <;> positivity
  G1 i := o.G1 _ _
  Gm0 := by linarith [o.top u.2.2 0, o.G1 u.2.2 0]
  Gm i := by show I.G u.2.2 i ≤ _; linarith [o.top u.2.2 i]
theorem Ok.ops : I.ops.Ok cm where
  pos z Z := I.ln.ft_pos
  le z Z y := ((o.ft z Z y).2.2.trans ((pj_proj _).le y)).trans_eq (ev_one y).symm
  F2 z Z D own d y := by
    have := bad_event_bound I.L I.sg I.hR (I.M.site z Z) z (I.M.ok Z (I.M.lvl z)) (fun g => g z ∈ D g) (o.ε0 Z (I.M.lvl z)) (o.τ0 Z (I.M.lvl z))
      (o.τβ0 Z (I.M.lvl z)) (dens_ctrl z (o.hyp.ok_ne Z _) D own (o.ε0 _ _) d) y
    rw [pj_mul, (pj_proj _).ev_eq, ev_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_left (o.ft z Z y).1 (add_nonneg one_pos.le (div_nonneg (o.ε0 _ _) (o.τβ0 _ _).le)))
  Epos _ := Pos.zero
  Ele _ _ := by simp [OneC.ops]
  Ecomm _ := Commute.zero_right _
  Ezero _ _ _ := ev_zero _
  read u _ v := absurd v (o.none u ▸ Finset.notMem_empty _)
  a0 Z i := add_nonneg one_pos.le (div_nonneg (o.ε0 _ _) (o.τβ0 _ _).le)
  x0 := le_rfl
  η0 := le_rfl
  ac Z i := by
    show 1 + I.M.eps Z i / I.τβ Z i + (if i = 0 then 0 else 0) ≤ I.α Z i
    rw [ite_self, add_zero, ← le_sub_iff_add_le', ← div_le_one (sub_pos.2 (o.α1 Z i))]
    refine le_of_mul_le_mul_left (le_of_eq_of_le (b := I.ν * (I.τ Z i / I.τβ Z i * I.M.eps Z i) / (I.α Z i - 1)) (by ring) ?_)
      (mul_pos o.ν0 (o.τ0 Z i))
    linarith [o.G Z i, o.τ Z i, o.lam]
  cm0 := o.cm0
  cm := o.cm
theorem Ok.bad (u : I.M.U) {i : Fin r} (hi : i < I.M.rd u.2.2) (f : I.M.Pl → I.M.Col) {q : σ.Bs → Prop}
    (hq : ∀ b, q b → I.M.Dp u f i b) (y : σ.Hs) : ‖(I.nest r u).P i ((I.nest r u).ι i (pj q y))‖
      ≤ √(I.τ u.2.2 i / I.τβ u.2.2 i * I.M.eps u.2.2 i) * ‖pj q y‖ := by
  have h := o.hyp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt (o.se _ _)]
  refine ((reg_norm _).trans (bk_sum u i (fun z v => ‖(rlz (I.X u.2.2 z)).2 ((rlz (I.X u.2.2 z)).1 (I.ln.J v))‖ ^ 2) (by simp) _)).trans_le
    (le_trans (sum_le_sum fun x _ => ?_) ((mul_sum _ _ _).ge.trans
      (mul_le_mul_of_nonneg_left ((I.M.blk_orth u i).sum_le univ _) (o.se _ _))))
  by_cases c : I.M.lvl x.1 = i
  swap
  · rw [pj_false (p := I.M.blk u i x) fun b k => c (k.2.1 ▸ (h.shown _ _ _ k.1.1 i hi).2.2)]; simp
  set D : (σ.Pt → σ.Val) → Finset σ.Val := fun g =>
    I.M.B u.2.2 i f (fun j => if c : j < i + 1 then x.2 ⟨j, c⟩ else x.2 0) fun j => g (I.M.low x.1 g j) with hD
  have e : pj (I.M.blk u i x) (pj q y) = pj (fun b : σ.Bs => b.2 x.1 ∈ D b.2) (pj (I.M.blk u i x) (pj q y)) := by
    simp only [← Module.End.mul_apply, pj_mul]
    refine LinearMap.congr_fun (pj_congr fun b => ⟨fun k => ⟨?_, k⟩, fun k => k.2⟩) y
    obtain ⟨z, w⟩ := x
    obtain ⟨⟨a, rfl, rfl⟩, k⟩ := k
    rw [hD]
    simp only
    rw [h.B_loc _ _ _ _ (I.M.msg u.1 b) _ (I.M.coin u.1 b) (fun j hj => by rw [dif_pos (by omega)]; rfl)
      fun j hj => by rw [h.low_pt a.1 hi j hj]; rfl]
    exact (hq b k).2
  have e2 : pj (I.M.site x.1 u.2.2) (pj (I.M.blk u i x) (pj q y)) = pj (I.M.blk u i x) (pj q y) :=
    LinearMap.congr_fun (pj_mul_of' (p := I.M.blk u i x) fun b k => k.2.1 ▸ h.site_pt k.1.1 hi) _
  generalize pj (I.M.blk u i x) (pj q y) = v at e e2
  have m := marks_bad I.L I.sg I.hR (I.M.site x.1 u.2.2) x.1 (h.ok_ne u.2.2 (I.M.lvl x.1)) D (fun g v => h.B_loc _ _ _ _ _ _ _
    (fun _ _ => rfl) fun j hj => h.low_upd _ _ _ j (by omega)) (o.ε0 u.2.2 i) (fun g => by rw [c]; exact h.B_dens _ _ _ _ _) v
  rw [← e, e2] at m
  have t := div_pos (o.τ0 u.2.2 i) (o.τβ0 u.2.2 i)
  rw [← (o.rl _ _).2.1.ev_eq, ← ev_conj (rlz (I.X u.2.2 x.1)).1, (o.rl _ _).2.2, X, Line.X, ev_gram', Clock.proj_end (pj_proj _),
    mul_div_assoc, show I.τ u.2.2 (I.M.lvl x.1) / I.τβ u.2.2 (I.M.lvl x.1) = I.τ u.2.2 i / I.τβ u.2.2 i by rw [c],
    I.ln.B_J (by positivity) m.1, mul_div_cancel_left₀ _ (by positivity), mul_assoc]
  exact mul_le_mul_of_nonneg_left m.2 t.le
theorem Ok.cover {u : I.M.U} (w : I.M.W u) : (I.eng r).Cover 0 u := fun tb ent x m => by
  have h := o.hyp
  set f : I.M.Pl → I.M.Col := fun p => I.M.col (tb p)
  have a := ((o.nest u).cover (sub u m) (univ.filter fun i : Fin r => i < I.M.rd u.2.2) (fun _ => False) (fun _ _ a => a.elim)
    (R := fun i => pj (I.M.Dp u f i)) (fun _ => pj_proj _) (fun i => o.se u.2.2 i) (κ := 0) le_rfl ((zero_mul _).trans_le o.e0)
    (fun i k => by rw [o.c_sq, if_pos (mem_filter.1 k).2]; exact o.α1 _ _)
    (fun i k => by rw [o.c_sq, if_pos (mem_filter.1 k).2, if_neg not_false, add_zero]; exact o.G u.2.2 i) fun i k => by
      rw [if_neg not_false, add_zero]; exact o.bad u (mem_filter.1 k).2 f (fun b a => a) _).trans_eq (Nest.HT_eq (sub u) m).symm
  have v : ∀ s : Finset σ.Bs, ev (∑ ω ∈ s, ((I.eng r).s u).S.Vc ω) x = ‖pj (fun b => b ∈ s) x.fst‖ ^ 2 := fun s => by
    rw [← (pj_proj _).ev_eq, ← Data.Vc_sum u, ev_sum, ev_sum]
    exact sum_congr rfl fun ω _ => (ev_conj _ _ _).trans (by rw [Data.Vc_eq, ← Nest.JT_mem _ _ _ m]; rfl)
  have k1 := pj_le_or (p := fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb))
    (fun b k => h.core (o.sy u) w ent k) x.fst
  have k2 := pj_le_sumS (univ.filter fun i : Fin r => i < I.M.rd u.2.2)
    (p := fun b => (∃ i < I.M.rd u.2.2, I.M.Dp u f i b) ∨ I.M.Tp u f b)
    (fun i b => I.M.Dp u f i b) x.fst fun b k => by
      rcases k with ⟨i, hi, k⟩ | k
      · exact ⟨⟨i, hi.trans_le (h.rd_le _)⟩, mem_filter.2 ⟨mem_univ _, hi⟩, k⟩
      · exact absurd (o.none u ▸ k.1) (Finset.notMem_empty _)
  have k3 := pj_le_sumS (univ.filter ((I.eng r).Co u tb)) (p := fun b => I.M.CoT u tb b ∨ I.M.CoB u tb b)
    (fun ω b => b = ω) x.fst fun b k => ⟨b, mem_filter.2 ⟨mem_univ _, k⟩, rfl⟩
  have k4 : pj (fun b => b ∈ ((I.eng r).s u).S.s) x.fst = x.fst :=
    (LinearMap.congr_fun (pj_congr fun b => by simp [eng, Data.supply]) _).trans m.1
  rw [FillIn.after, ev_sub, ev_add, v, v, k4, ← sum_filter, zero_mul, add_zero, pr_sq]
  simp only [Fd_norm]
  change _ ≤ ev ((I.nest r u).HT (I.κ r u) (I.A r u)) x + _ - ‖pj (fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb)) x.fst‖ ^ 2 + _
  linarith
theorem Ok.start (u : I.M.U) : (I.eng r).Start P I.lam (1.002 * (1 + I.a) * ev (I.ops.Fs u) (pj (I.M.occ u) I.φ)
    + (1 + 1 / I.a) * x * ‖pj (I.M.occ u) I.φ‖ ^ 2) u := by
  have a0 := o.a0
  obtain ⟨Ξ, a, b⟩ := Nest.Hyp.startT (κ := I.κ r u) (fun y => (o.rl _ _).1) (by positivity) (occ_has u) (A_norm u) (o.nest u) rfl
    (lam := I.lam) (γ := fun i => if i.1 < I.M.rd u.2.2 then 1.002 * (1 + I.a) * (I.α u.2.2 i * ev (I.ops.F u i) (pj (I.M.occ u) I.φ))
      + (1 + 1 / I.a) * (I.α u.2.2 i * (4.05 * I.τ u.2.2 i * (I.sg.n + 1) ^ 2 / 3)) * ‖pj (I.M.occ u) I.φ‖ ^ 2 else 0) fun i => by
    have cs := o.c_sq u i
    split_ifs at cs ⊢ with hi
    swap
    · exact ⟨0, fun y => by simp [OneC.nest, hi], by simp⟩
    have one : ∀ y : I.M.Bk r, ∃ v, (I.κ r u y)† v = ((I.nest r u).c i : ℂ) • I.A r u i y (pj (I.M.occ u) I.φ) ∧
        I.ν * ‖(1 - (rlz (I.X u.2.2 y.2.1)).2) v‖ ^ 2 + (I.G u.2.2 i + I.lam) * ‖v‖ ^ 2
        ≤ 1.002 * (1 + I.a) * (I.α u.2.2 i * ev (I.ops.FT y.2.1 u.2.2) (I.bk r u i y (pj (I.M.occ u) I.φ)))
        + (1 + 1 / I.a) * (I.α u.2.2 i * (4.05 * I.τ u.2.2 i * (I.sg.n + 1) ^ 2 / 3))
          * ‖I.bk r u i y (pj (I.M.occ u) I.φ)‖ ^ 2 := fun y => by
      by_cases c : I.M.lvl y.2.1 = i
      swap
      · have z : I.bk r u i y = 0 := pj_false fun b k => c (by
          have := (o.hyp.shown _ _ _ k.2.1.1 y.1 (k.1 ▸ hi)).2.2
          rw [← k.1]; exact k.2.2.1 ▸ this)
        exact ⟨0, by simp [A, z], by simp [z]⟩
      have t0 := o.τ0 u.2.2 (I.M.lvl y.2.1)
      have t1 := o.τβ0 u.2.2 (I.M.lvl y.2.1)
      obtain ⟨v, v1, v2⟩ := I.ln.startK (cc := (I.nest r u).c i) (o.rl u.2.2 y.2.1).1 (o.rl _ _).2.1 (o.rl _ _).2.2 (by positivity)
        o.ν0 t0 (o.τ1 _ _) (o.τ2 _ _) (o.τ _ _) a0 (I.bk r u i y (pj (I.M.occ u) I.φ))
      have f := (o.ft y.2.1 u.2.2 (I.bk r u i y (pj (I.M.occ u) I.φ))).1
      rw [cfilt, Line.ev_filt, show pj (I.M.site y.2.1 u.2.2) (I.bk r u i y (pj (I.M.occ u) I.φ)) = I.bk r u i y (pj (I.M.occ u) I.φ)
        from LinearMap.congr_fun (pj_mul_of' (p := fun b => y.1 = i ∧ I.M.blk u y.1 y.2 b) fun b k =>
          k.2.2.1 ▸ o.hyp.site_pt k.2.1.1 (k.1 ▸ hi)) _] at f
      have v3 := v2.trans (mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul_of_nonneg_left f (by positivity)) le_rfl)
        (mul_nonneg (sq_nonneg _) o.ν0.le))
      rw [show (I.nest r u).c i ^ 2 * I.ν = I.α u.2.2 i from cs, c] at v3
      exact ⟨v, v1, v3.trans_eq (by ring)⟩
    choose v v1 v2 using one
    refine ⟨WithLp.toLp 2 v, v1, ?_⟩
    have s := sum_le_sum fun y (_ : y ∈ univ) => v2 y
    simp only [sum_add_distrib, ← mul_sum, bk_norm, occ_has] at s
    rw [bk_sum u i (fun z w => ev (I.ops.FT z u.2.2) w) (fun _ => ev_zero' _), ← Ops.ev_F] at s
    rw [reg_norm, reg_norm (WithLp.toLp 2 v)]
    exact s
  refine ⟨Ξ, a, ?_⟩
  rw [o.floor]
  refine b.trans (add_le_add le_rfl ?_)
  rw [QueryEngine.LayerBudget.sum_min r _ fun i => 1.002 * (1 + I.a) * (I.α u.2.2 i * ev (I.ops.F u i) (pj (I.M.occ u) I.φ))
      + (1 + 1 / I.a) * (I.α u.2.2 i * (4.05 * I.τ u.2.2 i * (I.sg.n + 1) ^ 2 / 3)) * ‖pj (I.M.occ u) I.φ‖ ^ 2,
    min_eq_left (o.hyp.rd_le _), sum_add_distrib, ← mul_sum, ← sum_mul, ← mul_sum, Ops.Fs, ev_sum]
  exact add_le_add (le_of_eq (congrArg _ (sum_congr rfl fun i _ => (ev_smul _ _ _).symm)))
    (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (o.hop _) (by positivity)) (sq_nonneg _))
theorem Ok.eng : (I.eng r).OkU P (fun _ => I.M.h) lb t where
  par := o.par
  fill u := ⟨o.par, ((o.nest u).HT_range (sub u)).1, o.floor ▸ ((o.nest u).HT_range (sub u)).2.1, fun x => (((o.nest u).HT_range (sub u)).2.2 x).trans_eq
    (by show (I.ν + _ + I.e0) * _ = _; ring), o.places⟩
  chains u := ⟨(o.hyp.chains u).len, (o.hyp.chains u).link, (o.hyp.chains u).inj⟩
  t0 := Nat.cast_nonneg t
  opens u ω a := Nat.cast_le.2 (o.hyp.opens_le _ _ _ (mem_filter.1 a).2.1)
  mem u := Nest.jT_mem (κ := I.κ r u) (fun y => (o.rl _ _).1) (occ_has u)
  invH u v hv := Nest.HT_mem _ _ _ hv
  invV u ω _ v _ := Nest.JT_adj _ _ _ _
  orth := fstV_orth (pj_orth fun _ _ _ a b => a.symm.trans b)
theorem Ok.ψ_norm (u : I.M.U) : ‖(I.eng r).ψ u‖ ^ 2 = ‖pj (I.M.occ u) I.φ‖ ^ 2 :=
  Nest.jT_norm (κ := I.κ r u) (fun y => (o.rl _ _).1) (by positivity) (A_norm u)
theorem Ok.b_eq (Θ : I.M.U → Prop) : (I.eng r).b Θ = I.inst.b Θ := sum_congr rfl fun u _ => by rw [o.ψ_norm]
theorem Ok.wt : ∑ u, ‖(I.eng r).ψ u‖ ^ 2 ≤ n := by
  simpa only [o.ψ_norm, o.unit, mul_one] using pj_count I.M.occ (fun b => by convert Ops.occ_count o.hyp b) I.φ
theorem Ok.occurs {u : I.M.U} (ne : (I.eng r).ψ u ≠ 0) : pj (I.M.occ u) I.φ ≠ 0 := fun z => ne (by
  have := o.ψ_norm u
  rw [z] at this
  simpa using this)
end OneC

end QueryEngine
