import QuantumEngine.OneEnergyAbstract
import QuantumEngine.ClockModelReads
/-! One energy, no nesting, in the model. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
theorem ftFrames {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype T]
    (f : Frames T E) {Pi Pb : E →ₗ[ℂ] E} (hPi : Proj Pi) (hPb : Proj Pb) {τ : ℝ} (hτ : 0 < τ) (χ : E) :
    ev (f.ft Pi Pb (tpar τ).1 (tpar τ).2) χ ≤ 1.0274 * ev (f.filt Pi Pb τ) χ := by
  obtain ⟨a, b, c, d⟩ := tpar_spec hτ
  have e : Real.exp (-5) ≤ 0.00675 := by
    rw [Real.exp_neg, inv_le_comm₀ (Real.exp_pos _) (by norm_num), show Real.exp 5 = Real.exp 1 ^ 5 by
      rw [← Real.exp_nat_mul]; norm_num]
    exact le_trans (by norm_num) (pow_le_pow_left₀ (by norm_num) Real.exp_one_gt_d9.le 5)
  have i := piso_of (f.iw_gram hPi) (f.iw_Pi hPi)
  have y := f.Yw_proj hPb
  rw [f.ev_filt hPi hPb hτ, ← f.ft_Pi hPi, ← f.iw_Yw hPi hPb, (ridge_fn (X_pos y) hτ).ev (X_pos y).sym, Frames.ft,
    test_spec i y _ ((LinearMap.congr_fun (f.iw_gram hPi) _).trans (hPi.ap χ)), mul_sum]
  refine sum_le_sum fun j _ => ?_
  have m := el_mem i y j
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right ((test_ca hτ a b c (d.trans e) (by norm_num) m.1 m.2).2.trans
    (mul_le_mul_of_nonneg_right (by norm_num) (div_nonneg hτ.le (add_nonneg hτ.le m.1)))) (co_nonneg _ _ _)
theorem fin_big {E F ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype ι] : FiniteDimensional ℂ (Pr E (Reg ι F)) := inferInstance
theorem orth_fst {E F ι : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [NormedAddCommGroup F]
    [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] {V : ι → E →ₗ[ℂ] E} (h : Orth V) :
    Orth fun i => (pfst† ∘ₗ V i ∘ₗ pfst : Pr E F →ₗ[ℂ] Pr E F) := by
  have e : ∀ i j, (pfst† ∘ₗ V i ∘ₗ pfst : Pr E F →ₗ[ℂ] Pr E F) * (pfst† ∘ₗ V j ∘ₗ pfst : Pr E F →ₗ[ℂ] Pr E F)
      = pfst† ∘ₗ (V i * V j) ∘ₗ pfst :=
    fun i j => LinearMap.ext fun x => by simp only [Module.End.mul_apply, comp_apply, pfst_adj (V j _)]; rfl
  exact ⟨fun i => ⟨sym_conj _ (h.proj i).sym, by rw [e, (h.proj i).idem]⟩, fun i j ne => by
    rw [e, h.orth i j ne, zero_comp, comp_zero]⟩
namespace Data
variable (M : Data σ)
/-- The blocks (β, m) of all rounds. -/
abbrev Bk (r : ℕ) := Σ i : Fin r, σ.Pt × (Fin (i + 1) → M.Msg)
def Dp (u : M.U) (f : M.Pl → M.Col) (i : ℕ) (b : σ.Bs) : Prop :=
  M.has u b ∧ M.coin u.1 b i ∈ M.B u.2.2 i f (M.msg u.1 b) (M.coin u.1 b)
def Tp (u : M.U) (f : M.Pl → M.Col) (b : σ.Bs) : Prop := M.Oms u.2.2 f ∈ M.valid u ∧
  M.sym u.2.2 (M.msg u.1 b 1) = (b.2 u.1).1 ⬝ᵥ M.Oms u.2.2 f + M.y0 u.2.2 f (b.2 u.1).2
variable {M}
theorem Hyp.core {r n t lb : ℕ} (h : M.Hyp r n t lb) {u : M.U} (sy : M.valid u ≠ ∅ → M.SY) (w : M.W u) {tb : Bx M.Pl M.Vv}
    (ent : (M.supply u).ent tb) {b : σ.Bs} (k : b ∈ (M.supply u).s.filter ((M.supply u).full tb)) :
    (M.CoT u tb b ∨ M.CoB u tb b) ∨ (∃ i < M.rd u.2.2, M.Dp u (fun p => M.col (tb p)) i b) ∨ M.Tp u (fun p => M.col (tb p)) b := by
  obtain ⟨mem, full⟩ := mem_filter.1 k
  have hb : M.has u b := (mem_filter.1 mem).2
  by_contra c
  simp only [not_or, not_exists, not_and, Dp, Tp] at c
  obtain ⟨⟨c1, c2⟩, c3, c4⟩ := c
  have g : M.good u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b) := by
    refine ⟨h.check _ _ _ _ hb.1 fun p op => ?_, fun i hi => c3 i hi hb⟩
    obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (full p op)
    obtain ⟨ω, a, op', rfl⟩ := ent p v hv
    by_contra ne
    obtain ⟨l, hl, d⟩ := (h.chains u).collide a mem op' op fun e => ne (congrArg M.col (hv.trans (congrArg some e)))
    exact c1 ⟨p, op, _, hv, l, hl, d⟩
  have v : M.Om u.2.2 (M.dec u.2.2 (fun p => M.col (tb p)) (M.msg u.1 b) (M.coin u.1 b)) ∈ M.valid u := by
    by_contra nv; exact c2 (w b _ hb (hb.2 ▸ h.CK _ _ _ _ g) nv)
  have s := sy (Finset.ne_empty_of_mem v) _ _ _ _ g
  rw [show M.coin u.1 b 0 = b.2 u.1 from congrArg b.2 (h.pt0 _ _ _ hb.1)] at s
  exact c4 (s.1 ▸ v) s.2
theorem blk_sum (u : M.U) (i : ℕ) : ∑ x, pj (M.blk u i x) = pj (M.has u) :=
  (pj_sum univ fun _ _ _ _ _ a b => Prod.ext (a.2.1.symm.trans b.2.1) (a.2.2.symm.trans b.2.2)).trans
    (pj_congr fun b => ⟨fun ⟨_, _, k⟩ => k.1, fun k => ⟨(_, _), mem_univ _, k, rfl, rfl⟩⟩)
end Data

/-- One key: data, frames and τ, the final state, ν, e₀, λ₀, and α_i, G_i by type. -/
structure One (σ : Sig) where
  M : Data σ
  S : Std M
  φ : σ.Hs
  (ν e0 lam : ℝ)
  (α G : M.Lab → ℕ → ℝ)
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form
namespace One
variable (I : One σ) (r : ℕ)
/-- ι₀† Y₀ ι₀. -/
def X0 (u : I.M.U) : σ.Hs →ₗ[ℂ] σ.Hs := (iota (I.S.f u.1) I.S.ψ (fun b => I.M.sym u.2.2 (I.M.msg u.1 b 1)) (I.M.has u))† ∘ₗ
  (∑ Ω ∈ I.M.valid u, Qop (I.S.f u.1) I.S.ψ u.1 Ω) ∘ₗ iota (I.S.f u.1) I.S.ψ (fun b => I.M.sym u.2.2 (I.M.msg u.1 b 1)) (I.M.has u)
/-- ι_i χ = Σ |β, m⟩ Π_(β,m) χ |w⟩ over the blocks of round i, P = Σ |β, m, f⟩⟨β, m, f| ⊗ P̄^(f), c_i² = α_i/ν. -/
def nest (u : I.M.U) : Nest σ.Hs (Reg (I.M.Bk r × I.S.T) σ.Hs) (Fin r) where
  Pi := pj (I.M.has u)
  ι i := col fun y => ((√((I.S.f y.1.2.1).w y.2) : ℝ) : ℂ) • pj fun b => y.1.1 = i ∧ I.M.blk u y.1.1 y.1.2 b
  P _ := blk fun y => fr ((I.S.f y.1.2.1).A y.2) (cell y.1.2.1 (avg (I.M.ok u.2.2 (I.M.lvl y.1.2.1))))
  X0 := I.X0 u
  ν := I.ν
  e0 := I.e0
  c i := if i < I.M.rd u.2.2 then √(I.α u.2.2 i / I.ν) else 0
  G i := I.G u.2.2 i
abbrev Big := Pr σ.Hs (Reg (Fin r) (Reg (I.M.Bk r × I.S.T) σ.Hs))
instance : FiniteDimensional ℂ (I.Big r) := fin_big
/-- The blocks: 𝓔_u, H, the supply acting on χ, the start jΠ_u M_Z φ; Find measures the component and the basis state. -/
def eng : Eng (I.Big r) σ.Hs I.M.U σ.Bs I.M.Pl I.M.Vv I.M.Msg I.M.Dg σ.Bs where
  s u := ⟨{ I.M.supply u with J := (I.nest r u).J, con := Nest.J_le }, I.M.ch u.2.1 u.2.2, (I.nest r u).H, 0, 0, 0, 0, 0, 0, 0⟩
  ψ u := (I.nest r u).j (pj (I.M.occ u) I.φ)
  𝒦 u := (I.nest r u).sp
  Fd ω := pfst† ∘ₗ (pj fun b => b = ω) ∘ₗ pfst
  Co u tb b := I.M.CoT u tb b ∨ I.M.CoB u tb b
/-- The filters, used at the entry only, with the weights α. -/
def ops : Ops I.M := { I.S.ops with E := fun _ => 0, c := I.α, x := 0, η := 1 }
@[reducible] def inst : Inst σ := ⟨I.M, I.ops, I.φ⟩
/-- x_Θ. -/
def xT (Θ : I.M.U → Prop) : ℝ := ∑ u, if Θ u then ev (I.X0 u) (pj (I.M.occ u) I.φ) else 0
structure Ok (n t lb : ℕ) (cm : ℕ → ℝ) (P : UP) : Prop where
  hyp : I.M.Hyp r n t lb
  unit : ‖I.φ‖ ^ 2 = 1
  diag : ∀ z, (I.S.f z).Diag
  ε0 : ∀ Z i, 0 ≤ I.M.eps Z i
  ν0 : 0 < I.ν
  e0 : 0 ≤ I.e0
  lam : 0 ≤ I.lam
  α1 : ∀ Z i, 1 < I.α Z i
  G : ∀ Z i, 1 + I.ν * I.M.eps Z i / (I.α Z i - 1) + (if i = 0 ∧ I.S.o then 1 / I.α Z i else 0) ≤ I.G Z i
  τ : ∀ Z i, I.G Z i + I.lam ≤ I.ν * I.S.τ Z i
  τ1 : ∀ Z i, I.S.τ Z i ≤ 1 / 2 ^ 20
  cm0 : ∀ i, 0 < cm i
  cm : ∀ Z i, I.α Z i ≤ cm i
  read : I.S.o → I.S.ψ ≠ 1 ∧ (∀ Z a a' x, (a, x) ∈ I.M.ok Z 0 → (a', x) ∈ I.M.ok Z 0) ∧ I.M.SY ∧
    √I.ν / Fintype.card σ.K ≤ I.e0
  none : ¬ I.S.o → ∀ u, I.M.valid u = ∅
  par : P.Hyp
  floor : P.e0 = I.e0
  top : ∀ Z i, I.ν + I.G Z i + I.e0 + 2 ≤ P.ν
  places : (Fintype.card I.M.Pl : ℝ) ≤ P.ℓ
variable {I r}
theorem ι_sum (u : I.M.U) (i : Fin r) (X : σ.Pt → I.S.T → σ.Hs →ₗ[ℂ] σ.Hs) (η : σ.Hs) :
    ‖blk (fun y : I.M.Bk r × I.S.T => X y.1.2.1 y.2) ((I.nest r u).ι i η)‖ ^ 2
      = ∑ x, ∑ t, (I.S.f x.1).w t * ‖X x.1 t (pj (I.M.blk u i x) η)‖ ^ 2 := by
  rw [reg_norm, Fintype.sum_prod_type, Fintype.sum_sigma, sum_eq_single i (fun j _ ne => ?_) (by simp)]
  · simp only [nest, blk_ap, col_ap, LinearMap.smul_apply, map_smul, nsmul, fun z t => Real.sq_sqrt ((I.S.f z).pos t).le, true_and]
  · simp [nest, ne, pj_false]
theorem Fd_norm (ω : σ.Bs) (x : I.Big r) : ‖(I.eng r).Fd ω x‖ ^ 2 = ‖pj (fun b => b = ω) x.fst‖ ^ 2 := by
  show ‖(pfst : I.Big r →ₗ[ℂ] _)† (pj (fun b => b = ω) x.fst)‖ ^ 2 = _
  rw [pfst_adj, pr_norm, norm_zero, zero_pow two_ne_zero, add_zero]
theorem occ_has (u : I.M.U) : (I.nest r u).Pi (pj (I.M.occ u) I.φ) = pj (I.M.occ u) I.φ :=
  LinearMap.congr_fun (pj_mul_of' (p := I.M.occ u) fun b k => k.1) I.φ
variable {n t lb : ℕ} {cm : ℕ → ℝ} {P : UP} (o : I.Ok r n t lb cm P)
include o
theorem Ok.G1 (Z : I.M.Lab) (i : ℕ) : 1 + I.ν * I.M.eps Z i / (I.α Z i - 1) ≤ I.G Z i ∧ 1 ≤ I.G Z i := by
  have a := o.α1 Z i
  have b : 1 + I.ν * I.M.eps Z i / (I.α Z i - 1) ≤ I.G Z i :=
    le_trans (le_add_of_nonneg_right (by split_ifs <;> positivity)) (o.G Z i)
  exact ⟨b, le_trans (le_add_of_nonneg_right (div_nonneg (mul_nonneg o.ν0.le (o.ε0 _ _)) (by linarith))) b⟩
theorem Ok.τ0 (Z : I.M.Lab) (i : ℕ) : 0 < I.S.τ Z i :=
  (mul_pos_iff_of_pos_left o.ν0).1 (by linarith [o.τ Z i, (o.G1 Z i).2, o.lam])
theorem Ok.sy (u : I.M.U) (v : I.M.valid u ≠ ∅) : I.M.SY := (o.read (by by_contra c; exact v (o.none c u))).2.2.1
theorem Ok.Y0 (u : I.M.U) : Proj (∑ Ω ∈ I.M.valid u, Qop (I.S.f u.1) I.S.ψ u.1 Ω) := by
  by_cases c : I.S.o
  · exact (Qop_orth (o.diag _) (o.read c).1 _).sum _
  · rw [o.none c, sum_empty]; exact ⟨IsSymmetric.zero, mul_zero _⟩
theorem Ok.c_sq (u : I.M.U) (i : Fin r) :
    (I.nest r u).c i ^ 2 * (I.nest r u).ν = if i < I.M.rd u.2.2 then I.α u.2.2 i else 0 := by
  simp only [nest]; split_ifs
  · rw [Real.sq_sqrt (div_nonneg (by linarith [o.α1 u.2.2 i]) o.ν0.le), div_mul_cancel₀ _ o.ν0.ne']
  · simp
theorem Ok.nest (u : I.M.U) : (I.nest r u).Hyp (P.ν - 2 - I.ν - I.e0) where
  proj := pj_proj _
  gram i := gram_eq (pj_proj _) fun η => by
    have := ι_sum u i (fun _ _ => 1) η
    simp only [blk_one, Module.End.one_apply, ← sum_mul, Frames.sum, one_mul] at this
    rw [this, ← (I.M.blk_orth u i).norm_sum, Data.blk_sum]; rfl
  sup i := congrArg col (funext fun y => (smul_comp _ _ _).trans (congrArg _ (pj_mul_of fun b k => k.2.1)))
  pP _ := blk_proj fun y => fr_proj ((I.S.f _).uni _) (avg_proj _ (o.hyp.ok_ne _ _))
  pos := X_pos (o.Y0 u)
  le y := by
    rw [ev_one]
    exact (ev_conj _ _ _).trans_le (((o.Y0 u).ev_eq _).trans_le (((o.Y0 u).le _).trans
      ((iota_norm _ _ _).trans_le ((pj_proj _).le _))))
  ν0 := o.ν0
  e0 := o.e0
  c0 i := by simp only [One.nest]; split_ifs <;> positivity
  G1 i := (o.G1 _ _).2
  Gm0 := by linarith [o.top u.2.2 0, (o.G1 u.2.2 0).2]
  Gm i := by show I.G u.2.2 i ≤ _; linarith [o.top u.2.2 i]
theorem Ok.ops : I.ops.Ok cm where
  pos z Z := (I.S.f z).ft_pos _ _
  le z Z y := (((I.S.f z).ft_le (pj_proj _) (avg_proj z (o.hyp.ok_ne _ _)) (tpar_spec (o.τ0 _ _)).pos.le _ y).trans
    ((pj_proj _).le y)).trans_eq (ev_one y).symm
  F2 z Z D own d y := by
    have := bad_ctrl (o.diag z) z (o.hyp.ok_ne Z _) D own (o.ε0 _ _) (o.τ0 Z (I.M.lvl z)) d (I.M.site z Z) y
    rw [pj_mul, (pj_proj _).ev_eq, ev_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((I.S.f z).ft_bounds (pj_proj _) (avg_proj z (o.hyp.ok_ne _ _)) (o.τ0 _ _)
      (tpar_spec (o.τ0 _ _)) y).1 (add_nonneg one_pos.le (div_nonneg (o.ε0 _ _) (o.τ0 _ _).le)))
  Epos _ := Pos.zero
  Ele _ _ := by simp [One.ops]
  Ecomm _ := Commute.zero_right _
  Ezero _ _ _ := ev_zero _
  read _ _ _ _ y _ := ((pj_proj _).le y).trans_eq (by simp [One.ops])
  a0 Z i := add_nonneg one_pos.le (div_nonneg (o.ε0 _ _) (o.τ0 _ _).le)
  x0 := le_rfl
  η0 := one_pos.le
  ac Z i := by
    show 1 + I.M.eps Z i / I.S.τ Z i + (if i = 0 then 0 else 0) ≤ I.α Z i
    rw [ite_self, add_zero, ← le_sub_iff_add_le', div_le_comm₀ (o.τ0 Z i) (sub_pos.2 (o.α1 Z i))]
    refine le_of_mul_le_mul_left ?_ o.ν0
    rw [← mul_div_assoc]; linarith [(o.G1 Z i).1, o.τ Z i, o.lam]
  cm0 := o.cm0
  cm := o.cm
/-- |D_i S_i|² ≤ ε_i. -/
theorem Ok.bad (u : I.M.U) {i : Fin r} (hi : i < I.M.rd u.2.2) (f : I.M.Pl → I.M.Col) {q : σ.Bs → Prop}
    (hq : ∀ b, q b → I.M.Dp u f i b) (y : σ.Hs) :
    ‖(I.nest r u).P i ((I.nest r u).ι i (pj q y))‖ ≤ √(I.M.eps u.2.2 i) * ‖pj q y‖ := by
  have h := o.hyp
  refine (abs_le_of_sq_le_sq' ?_ (by positivity)).2
  rw [mul_pow, Real.sq_sqrt (o.ε0 _ _)]
  refine (ι_sum u i (fun z t => fr ((I.S.f z).A t) (cell z (avg (I.M.ok u.2.2 (I.M.lvl z))))) _).trans_le (le_trans
    (sum_le_sum fun x _ => ?_) ((mul_sum _ _ _).ge.trans (mul_le_mul_of_nonneg_left ((I.M.blk_orth u i).sum_le univ _) (o.ε0 _ _))))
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
  generalize pj (I.M.blk u i x) (pj q y) = v at e
  rw [← one_mul (_ * _), ← (I.S.f x.1).sum, sum_mul]
  refine sum_le_sum fun s _ => mul_le_mul_of_nonneg_left ?_ ((I.S.f x.1).pos s).le
  rw [fr_norm ((I.S.f x.1).uni s), ← ((I.S.f x.1).uni s).adj.norm v]
  nth_rw 1 [e]
  rw [← QueryEngine.LayerBudget.capp (comm_adj (pj_proj _).sym ((o.diag x.1).pjc (fun g => g x.1 ∈ D g) s))]
  exact dens_ctrl x.1 (h.ok_ne _ _) D (fun g v => h.B_loc _ _ _ _ _ _ _ (fun _ _ => rfl) fun j hj =>
    h.low_upd _ _ _ j (by omega)) (o.ε0 _ _) (fun g => by rw [c]; exact h.B_dens _ _ _ _ _) _
theorem Ok.site (u : I.M.U) {i : Fin r} (hi : i < I.M.rd u.2.2) (η : σ.Hs) : ‖(I.nest r u).P i ((I.nest r u).ι i η)‖ ^ 2
    = ∑ x, ‖((I.S.f x.1).S (pj (I.M.site x.1 u.2.2)) (cell x.1 (avg (I.M.ok u.2.2 (I.M.lvl x.1)))))† (pj (I.M.blk u i x) η)‖ ^ 2 :=
  (ι_sum u i (fun z t => fr ((I.S.f z).A t) (cell z (avg (I.M.ok u.2.2 (I.M.lvl z))))) _).trans (sum_congr rfl fun x _ => by
    rw [Frames.adjS_norm _ (pj_proj _) (avg_proj _ (o.hyp.ok_ne _ _)), ← Module.End.mul_apply (pj _) (pj _),
      pj_mul_of' fun b k => k.2.1 ▸ o.hyp.site_pt k.1.1 hi])
/-- The read. -/
theorem Ok.tru (c : I.S.o) (u : I.M.U) {i : Fin r} (hi : i.1 = 0) (f : I.M.Pl → I.M.Col) (y : σ.Hs) :
    ‖(I.nest r u).P i ((I.nest r u).ι i (pj (I.M.Tp u f) y))‖ ≤ √(ev (I.X0 u) y) + 1 / Fintype.card σ.K * ‖y‖ := by
  have h := o.hyp
  have k0 := kappa_pos (K := σ.K)
  by_cases v : I.M.Oms u.2.2 f ∈ I.M.valid u
  swap; · rw [pj_false fun b k => v k.1, LinearMap.zero_apply, map_zero, map_zero, norm_zero]; positivity
  by_cases ex : ∃ b, I.M.has u b
  swap
  · rw [← (o.nest u).sup, comp_apply, show (I.nest r u).Pi = 0 from pj_false fun b k => ex ⟨b, k⟩, LinearMap.zero_apply,
      map_zero, map_zero, norm_zero]; positivity
  obtain ⟨b, hb⟩ := ex
  have l : I.M.lvl u.1 = 0 := by rw [← h.pt0 _ _ _ hb.1]; exact (h.shown _ _ _ hb.1 0 (h.rd_pos _)).2.2
  have d := off_dom (o.diag u.1) (o.read c).1 (fun b => I.M.sym u.2.2 (I.M.msg u.1 b 1)) (p := I.M.has u)
    (q := I.M.site u.1 u.2.2) (fun b k => h.pt0 _ _ _ k.1 ▸ h.site_pt k.1 (h.rd_pos _)) u.1 (fun g => I.M.y0 u.2.2 f (g u.1).2)
    (fun g a => by simp) (h.ok_ne u.2.2 (I.M.lvl u.1)) (by rw [l]; exact (o.read c).2.1 _) v y
  have s : ∀ η, ‖((I.S.f u.1).S (pj (I.M.site u.1 u.2.2)) (cell u.1 (avg (I.M.ok u.2.2 (I.M.lvl u.1)))))† (pj (I.M.has u) η)‖ ^ 2
      = ‖(I.nest r u).P i ((I.nest r u).ι i η)‖ ^ 2 := fun η => by
    obtain ⟨i, p⟩ := i
    obtain rfl : i = 0 := hi
    have e : ∀ b, I.M.has u b → I.M.blk u 0 (u.1, fun _ => u.2.1) b := fun b k => ⟨k, h.pt0 _ _ _ k.1, funext fun j => by
      rw [Fin.fin_one_eq_zero j]; exact k.2⟩
    rw [o.site u (h.rd_pos _), sum_eq_single (u.1, fun _ => u.2.1) (fun x _ ne => by
      rw [pj_false (p := I.M.blk u 0 x) fun b k => ne (Prod.ext (k.2.1.symm.trans (e b k.1).2.1) (k.2.2.symm.trans (e b k.1).2.2))]
      simp) (by simp), pj_congr (p := I.M.has u) fun b => ⟨e b, fun k => k.1⟩]
  simp only [s] at d
  have e := LinearMap.congr_fun (ph_sum (o.read c).1 (fun b : σ.Bs => I.M.sym u.2.2 (I.M.msg u.1 b 1))
    fun b => (b.2 u.1).1 ⬝ᵥ I.M.Oms u.2.2 f + I.M.y0 u.2.2 f (b.2 u.1).2) y
  rw [sub_add_cancel, LinearMap.sub_apply, eq_sub_iff_add_eq, LinearMap.sum_apply, LinearMap.smul_apply,
    pj_congr (q := I.M.Tp u f) fun b => (and_iff_right v).symm, Module.End.one_apply] at e
  have e2 := congrArg (fun x => ‖(I.nest r u).P i ((I.nest r u).ι i x)‖) e
  simp only [map_add, map_sum, map_smul, norm_smul, Complex.norm_real, Real.norm_natCast] at e2
  have a := e2.ge.trans ((norm_add_le _ _).trans (add_le_add (norm_sum_le _ _)
    ((((o.nest u).pP i).le' _).trans ((o.nest u).ι_le i y))))
  have cd : ((univ : Finset (Nz σ.K)).card : ℝ) ≤ Fintype.card σ.K := Nat.cast_le.2 (Fintype.card_subtype_le _)
  rw [inv_mul_le_iff₀ k0, ← X0] at d
  have x0 : 0 ≤ ev (I.X0 u) y := (o.nest u).pos.nonneg y
  have g := (abs_le_of_sq_le_sq' (b := Fintype.card σ.K * √(ev (I.X0 u) y)) (sq_sum_le_card_mul_sum_sq.trans
    ((mul_le_mul cd (d.trans (mul_le_mul_of_nonneg_right (sub_le_self _ one_pos.le) x0)) (sum_nonneg fun _ _ => sq_nonneg _)
      (by positivity)).trans_eq (by rw [mul_pow, Real.sq_sqrt x0]; ring))) (by positivity)).2
  refine le_of_mul_le_mul_left (a := (Fintype.card σ.K : ℝ)) ((a.trans (add_le_add g le_rfl)).trans_eq ?_) (by linarith)
  rw [mul_add, ← mul_assoc, mul_one_div_cancel (by linarith), one_mul]
/-- The cover. -/
theorem Ok.cover {u : I.M.U} (w : I.M.W u) : (I.eng r).Cover 0 u := fun tb ent x m => by
  have h := o.hyp
  set f : I.M.Pl → I.M.Col := fun p => I.M.col (tb p)
  have a := (o.nest u).cover m (univ.filter fun i : Fin r => i < I.M.rd u.2.2) (fun i => i.1 = 0 ∧ I.S.o)
    (fun i j a b => Fin.ext (a.1.trans b.1.symm))
    (R := fun i => pj fun b => I.M.Dp u f i b ∨ (i.1 = 0 ∧ I.S.o) ∧ I.M.Tp u f b) (fun _ => pj_proj _)
    (ε := fun i => I.M.eps u.2.2 i) (fun _ => o.ε0 _ _) (κ := if I.S.o then 1 / Fintype.card σ.K else 0)
    (by split_ifs <;> positivity) (by
      split_ifs with c
      exacts [(one_div_mul_eq_div _ _).trans_le (o.read c).2.2.2, (zero_mul _).trans_le o.e0])
    (fun i k => by rw [o.c_sq, if_pos (mem_filter.1 k).2]; exact o.α1 _ _)
    (fun i k => by rw [o.c_sq, if_pos (mem_filter.1 k).2]; convert o.G u.2.2 i using 3 <;> rfl) fun i k => by
      have k := (mem_filter.1 k).2
      by_cases c : i.1 = 0 ∧ I.S.o
      · rw [if_pos c, if_pos c.2]
        nth_rw 1 [pj_split _ (I.M.Tp u f)]
        rw [LinearMap.add_apply, map_add, map_add, add_comm,
          pj_congr (p := fun b => (_ ∨ _) ∧ I.M.Tp u f b) (q := I.M.Tp u f) fun b => ⟨fun a => a.2, fun a => ⟨Or.inr ⟨c, a⟩, a⟩⟩]
        refine (norm_add_le _ _).trans (add_le_add ((o.bad u k f (fun b a => a.1.resolve_right fun d => a.2 d.2) _).trans
          (mul_le_mul_of_nonneg_left ?_ (Real.sqrt_nonneg _))) (o.tru c.2 u c.1 f _))
        exact (pow_le_pow_iff_left₀ (norm_nonneg _) (norm_nonneg _) two_ne_zero).1
          ((pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b a => a.1) _)
      · rw [if_neg c, add_zero]; exact o.bad u k f (fun b a => a.resolve_right fun d => c d.1) _
  have v : ∀ s : Finset σ.Bs, ev (∑ ω ∈ s, ((I.eng r).s u).S.Vc ω) x = ‖pj (fun b => b ∈ s) x.fst‖ ^ 2 := fun s => by
    rw [← (pj_proj _).ev_eq, ← Data.Vc_sum u, ev_sum, ev_sum]
    exact sum_congr rfl fun ω _ => (ev_conj _ _ _).trans (by rw [Data.Vc_eq, ← Nest.J_mem m]; rfl)
  have k1 := pj_le_or (p := fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb))
    (fun b k => h.core (o.sy u) w ent k) x.fst
  have k2 := pj_le_sumS (univ.filter fun i : Fin r => i < I.M.rd u.2.2)
    (p := fun b => (∃ i < I.M.rd u.2.2, I.M.Dp u f i b) ∨ I.M.Tp u f b)
    (fun i b => I.M.Dp u f i b ∨ (i.1 = 0 ∧ I.S.o) ∧ I.M.Tp u f b) x.fst fun b k => by
      rcases k with ⟨i, hi, k⟩ | k
      · exact ⟨⟨i, hi.trans_le (h.rd_le _)⟩, mem_filter.2 ⟨mem_univ _, hi⟩, Or.inl k⟩
      · exact ⟨⟨0, (h.rd_pos _).trans_le (h.rd_le u.2.2)⟩, mem_filter.2 ⟨mem_univ _, h.rd_pos _⟩, Or.inr ⟨⟨rfl, by
          by_contra c; exact Finset.notMem_empty _ (o.none c u ▸ k.1)⟩, k⟩⟩
  have k3 := pj_le_sumS (univ.filter ((I.eng r).Co u tb)) (p := fun b => I.M.CoT u tb b ∨ I.M.CoB u tb b)
    (fun ω b => b = ω) x.fst fun b k => ⟨b, mem_filter.2 ⟨mem_univ _, k⟩, rfl⟩
  have k4 : pj (fun b => b ∈ ((I.eng r).s u).S.s) x.fst = x.fst :=
    (LinearMap.congr_fun (pj_congr fun b => by simp [eng, Data.supply]) _).trans m.1
  rw [FillIn.after, ev_sub, ev_add, v, v, k4, ← sum_filter, zero_mul, add_zero, pr_sq]
  simp only [Fd_norm]
  change _ ≤ ev (I.nest r u).H x + _ - ‖pj (fun b => b ∈ (I.M.supply u).s.filter ((I.M.supply u).full tb)) x.fst‖ ^ 2 + _
  linarith
/-- The test vector: Γ' = 1.002 Γ + ν x. -/
theorem Ok.start (u : I.M.U) : (I.eng r).Start P I.lam
    (1.002 * ev (I.ops.Fs u) (pj (I.M.occ u) I.φ) + I.ν * ev (I.X0 u) (pj (I.M.occ u) I.φ)) u := by
  obtain ⟨Ξ, a, b⟩ := (o.nest u).start (occ_has u) (lam := I.lam) (τ := fun i => I.S.τ u.2.2 i) (fun _ => o.τ0 _ _)
    (fun _ => o.τ1 _ _) fun _ => o.τ _ _
  refine ⟨Ξ, a, ?_⟩
  rw [o.floor, add_comm (1.002 * _)]
  refine b.trans (add_le_add le_rfl (add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (by norm_num))))
  have hχ := occ_has (r := r) u
  generalize pj (I.M.occ u) I.φ = χ at *
  refine (sum_le_sum (g := fun i : Fin r => if i.1 < I.M.rd u.2.2 then I.α u.2.2 i * ev (I.ops.F u i) χ else 0)
    fun i _ => ?_).trans_eq ?_
  swap
  · rw [QueryEngine.LayerBudget.sum_min r _ fun i => I.α u.2.2 i * ev (I.ops.F u i) χ, min_eq_left (o.hyp.rd_le _), Ops.Fs, ev_sum]
    exact sum_congr rfl fun i _ => (ev_smul _ _ _).symm
  rw [o.c_sq]
  split_ifs with hi
  swap; · rw [zero_mul]
  refine mul_le_mul_of_nonneg_left (ridge_up _ (o.τ0 _ _) _ fun η => ?_) (by linarith [o.α1 u.2.2 i])
  have e : (⟪η, χ⟫_ℂ).re = ∑ x, (⟪pj (I.M.blk u i x) η, pj (I.M.blk u i x) χ⟫_ℂ).re := by
    simp only [fun x => (pj_proj (I.M.blk u i x)).sym η, fun x => (pj_proj (I.M.blk u i x)).ap]
    rw [← Complex.re_sum, ← inner_sum, ← LinearMap.sum_apply, Data.blk_sum]
    exact congrArg (fun y => (⟪η, y⟫_ℂ).re) hχ.symm
  rw [comp_apply, o.site u hi, e, Ops.ev_F]
  refine (sub_le_sub_right (sub_le_sub_left ((I.M.blk_orth u i).sum_le univ η) _) _).trans ?_
  rw [mul_sum, sum_div, ← sum_sub_distrib, ← sum_sub_distrib]
  refine sum_le_sum fun x _ => ?_
  by_cases c : I.M.lvl x.1 = i
  swap
  · have z := pj_false (p := I.M.blk u i x) fun b k => c (k.2.1 ▸ (o.hyp.shown _ _ _ k.1.1 i hi).2.2)
    refine le_trans (le_of_eq ?_) ((o.ops.pos _ _).nonneg _)
    rw [z]; simp
  have pb := avg_proj (A := σ.A) x.1 (o.hyp.ok_ne u.2.2 (I.M.lvl x.1))
  have t0 := o.τ0 u.2.2 (I.M.lvl x.1)
  refine le_trans ?_ ((I.S.f x.1).ft_bounds (pj_proj (I.M.site x.1 u.2.2)) pb t0 (tpar_spec t0) (pj (I.M.blk u i x) χ)).1
  rw [Frames.ev_filt _ (pj_proj _) pb t0, ← Module.End.mul_apply (pj _) (pj _),
    pj_mul_of' fun b k => k.2.1 ▸ o.hyp.site_pt k.1.1 hi, ← ev_gram, show I.S.τ u.2.2 i = I.S.τ u.2.2 (I.M.lvl x.1) by rw [c]]
  exact ridge_dual (Pos.gram _) t0 _ _
theorem Ok.eng : (I.eng r).OkU P (fun _ => I.M.h) lb t where
  par := o.par
  fill u := ⟨o.par, (o.nest u).H_range.1, o.floor ▸ (o.nest u).H_range.2.1, fun x => ((o.nest u).H_range.2.2 x).trans_eq
    (by show (I.ν + _ + I.e0) * _ = _; ring), o.places⟩
  chains u := ⟨(o.hyp.chains u).len, (o.hyp.chains u).link, (o.hyp.chains u).inj⟩
  t0 := Nat.cast_nonneg t
  opens u ω a := Nat.cast_le.2 (o.hyp.opens_le _ _ _ (mem_filter.1 a).2.1)
  mem u := (o.nest u).j_mem (occ_has u)
  invH u v hv := Nest.H_mem hv
  invV u ω _ v _ := Nest.J_adj _
  orth := orth_fst (pj_orth fun _ _ _ a b => a.symm.trans b)
theorem Ok.ψ_norm (u : I.M.U) : ‖(I.eng r).ψ u‖ ^ 2 = ‖pj (I.M.occ u) I.φ‖ ^ 2 := (o.nest u).j_norm (occ_has u)
theorem Ok.b_eq (Θ : I.M.U → Prop) : (I.eng r).b Θ = I.inst.b Θ := sum_congr rfl fun u _ => by rw [o.ψ_norm]
theorem Ok.wt : ∑ u, ‖(I.eng r).ψ u‖ ^ 2 ≤ n := by
  simpa only [o.ψ_norm, o.unit, mul_one] using pj_count I.M.occ (fun b => by convert Ops.occ_count o.hyp b) I.φ
theorem Ok.gam (Θ : I.M.U → Prop) : (∑ u, if Θ u then 1.002 * ev (I.ops.Fs u) (pj (I.M.occ u) I.φ)
    + I.ν * ev (I.X0 u) (pj (I.M.occ u) I.φ) else 0) ≤ 1.002 * I.ops.Gam I.φ + I.ν * I.xT Θ := by
  rw [Ops.Gam, xT, mul_sum, mul_sum]
  refine le_trans (sum_le_sum fun u _ => ?_) sum_add_distrib.le
  split_ifs
  · exact le_rfl
  · rw [mul_zero, add_zero]; exact mul_nonneg (by norm_num) ((o.ops.Fs_pos u).nonneg _)
theorem Ok.occurs {u : I.M.U} (ne : (I.eng r).ψ u ≠ 0) : pj (I.M.occ u) I.φ ≠ 0 := fun z => ne (by
  have := o.ψ_norm u
  rw [z] at this
  simpa using this)
theorem Ok.xT_zero {Θ : I.M.U → Prop} (h : ∀ u, Θ u → I.M.valid u = ∅) : I.xT Θ = 0 :=
  sum_eq_zero fun u _ => by split_ifs with c; exacts [by simp [X0, h u c], rfl]
/-- x_Θ ≤ n Pr[Peek meets a hit]. -/
theorem Ok.xT_le (c : I.S.o) (n0 : 0 < n) (Θ : I.M.U → Prop) (hit : I.M.U × (Fin σ.k → σ.K) → Prop)
    (hh : ∀ u, Θ u → ∀ Ω ∈ I.M.valid u, hit (u, Ω)) : I.xT Θ ≤ n * (I.S.peek n).pr hit I.φ := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  simp only [Std.peek, pick, Prog.pr, Prog.ex_bind, Prog.ex_meas, LinearMap.smul_apply, map_smul, nsmul, inv_sqrt_sq' n1.le,
    Finset.mul_sum, mul_ite, mul_zero, mul_inv_cancel_left₀ n1.ne', comp_apply]
  refine Finset.sum_le_sum fun u _ => ?_
  have z : ∀ Ω, 0 ≤ if hit (u, Ω) then ‖Qop (I.S.f u.1) I.S.ψ u.1 Ω (iota (I.S.f u.1) I.S.ψ
    (fun b => I.M.sym u.2.2 (I.M.msg u.1 b 1)) (I.M.has u) (pj (I.M.occ u) I.φ))‖ ^ 2 else 0 := fun Ω => by
      split_ifs <;> positivity
  split_ifs with k
  swap; · exact Finset.sum_nonneg fun Ω _ => z Ω
  rw [X0, ev_conj, (o.Y0 u).ev_eq, (Qop_orth (o.diag _) (o.read c).1 _).norm_sum]
  exact le_trans (le_of_eq (Finset.sum_congr rfl fun Ω v => (if_pos (hh u k Ω v)).symm))
    (Finset.sum_le_sum_of_subset_of_nonneg (subset_univ (I.M.valid u)) fun Ω _ _ => z Ω)
end One

end QueryEngine
