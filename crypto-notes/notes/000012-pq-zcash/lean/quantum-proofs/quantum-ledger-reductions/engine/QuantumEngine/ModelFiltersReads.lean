import QuantumEngine.EngineEntryLemma
import QuantumEngine.ReadAsTest
import QuantumEngine.SelectionBound
/-! Filters and reads from Test, their bounds, and the main theorems in the model. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
section
variable {A Pt Val T : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val] [Fintype T]
theorem bad_ctrl {f : Frames T (Sp A Pt Val)} (hf : f.Diag) (z : Pt) {S : Finset Val} (hS : S.Nonempty)
    (D : (Pt → Val) → Finset Val) (own : ∀ g v, D (Function.update g z v) = D g) {ε τ : ℝ} (e0 : 0 ≤ ε) (hτ : 0 < τ)
    (h : ∀ g, ((S ∩ D g).card : ℝ) ≤ ε * S.card) (p : Bas A Pt Val → Prop) :
    pj (fun b => b.2 z ∈ D b.2) * pj p ≼ ((1 + ε / τ : ℝ) : ℂ) • f.filt (pj p) (cell z (avg S)) τ := by
  refine f.bad (pj_proj _) (avg_proj z hS) (pj_proj _) hτ e0 (pj_comm _ _) (hf.pjc fun g => g z ∈ D g)
    (swap_bound (pj_proj _) (avg_proj z hS) e0 fun x => ?_)
  refine (pj_le_sumS univ (fun (s : Finset Val) (b : Bas A Pt Val) => b.2 z ∈ s ∧ D b.2 = s) _
    fun b k => ⟨_, mem_univ _, k, rfl⟩).trans (le_trans (Finset.sum_le_sum fun s _ => ?_) ((Finset.mul_sum _ _ _).ge.trans
      (mul_le_mul_of_nonneg_left ((pj_orth (p := fun s (b : Bas A Pt Val) => D b.2 = s)
        fun _ _ _ a b => a.symm.trans b).sum_le univ x) e0)))
  rw [← pj_mul, Module.End.mul_apply, ← Module.End.mul_apply _ (cell z _),
    pj_cell_comm (fun b => D b.2 = s) z _ fun a g v => by rw [own], Module.End.mul_apply]
  by_cases c : ∃ g, D g = s
  · obtain ⟨g, rfl⟩ := c
    exact dens_bound z hS _ (h g) _
  · rw [pj_false (p := fun b : Bas A Pt Val => D b.2 = s) fun b k => c ⟨_, k⟩]; simp
end

/-- Frames, a character, τ for each type and round, and whether words are read. -/
structure Std (M : Data σ) where
  T : Type
  [fT : Fintype T]
  f : σ.Pt → Frames T σ.Hs
  ψ : AddChar σ.K ℂ
  τ : M.Lab → ℕ → ℝ
  o : Prop
attribute [instance] Std.fT
namespace Std
variable {M : Data σ} (S : Std M)
/-- F̃_β is Test at the site; E_u is the rejection of Test on the valid words, or 0 if words are not read; c_β = 1 + [i = 0 and words are read] + ε/τ. -/
def ops : Ops M where
  FT z Z := (S.f z).ft (pj (M.site z Z)) (cell z (avg (M.ok Z (M.lvl z)))) (tpar (S.τ Z (M.lvl z))).1
    (tpar (S.τ Z (M.lvl z))).2
  E u := if S.o then Erd (S.f u.1) S.ψ (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u) u.1 (M.valid u)
    (tpar (S.τ u.2.2 (M.lvl u.1))).1 (tpar (S.τ u.2.2 (M.lvl u.1))).2 else 0
  a Z i := 1 + M.eps Z i / S.τ Z i
  c Z i := 1 + M.eps Z i / S.τ Z i + if i = 0 then (if S.o then 1 else 0) else 0
  x := if S.o then 1 else 0
  η := if S.o then 0.03 + 2 / (Fintype.card σ.K - 2) else 0
structure Hyp (e : ℝ) (cm : ℕ → ℝ) : Prop where
  diag : ∀ z, (S.f z).Diag
  τ0 : ∀ Z i, 0 < S.τ Z i
  ε0 : ∀ Z i, 0 ≤ M.eps Z i
  e0 : 0 ≤ e
  e : ∀ Z i, S.ops.c Z i * (S.τ Z i * dens (M.ok Z) i) ≤ e
  cm0 : ∀ i, 0 < cm i
  cm : ∀ Z i, S.ops.c Z i ≤ cm i
  read : S.o → S.ψ ≠ 1 ∧ 3 ≤ Fintype.card σ.K ∧ (∀ Z a a' x, (a, x) ∈ M.ok Z 0 → (a', x) ∈ M.ok Z 0) ∧ M.SY
  none : ¬ S.o → ∀ u, M.valid u = ∅
variable {S} {e : ℝ} {cm : ℕ → ℝ} (s : S.Hyp e cm) {r n t lb : ℕ} (h : M.Hyp r n t lb)
include s h
theorem Hyp.bounds (z : σ.Pt) (Z : M.Lab) (y : σ.Hs) :
    ev ((S.f z).filt (pj (M.site z Z)) (cell z (avg (M.ok Z (M.lvl z)))) (S.τ Z (M.lvl z))) y ≤ ev (S.ops.FT z Z) y ∧
    ev (S.ops.FT z Z) y ≤ 1.03 * ev ((S.f z).filt (pj (M.site z Z)) (cell z (avg (M.ok Z (M.lvl z)))) (S.τ Z (M.lvl z))) y :=
  (S.f z).ft_bounds (pj_proj _) (avg_proj z (h.ok_ne _ _)) (s.τ0 _ _) (tpar_spec (s.τ0 _ _)) y
theorem Hyp.ok : S.ops.Ok cm where
  pos z Z := (S.f z).ft_pos _ _
  le z Z y := (((S.f z).ft_le (pj_proj _) (avg_proj z (h.ok_ne _ _)) (tpar_spec (s.τ0 _ _)).pos.le _ y).trans
    ((pj_proj _).le y)).trans_eq (ev_one y).symm
  F2 z Z D own d y := by
    have := bad_ctrl (s.diag z) z (h.ok_ne Z _) D own (s.ε0 _ _) (s.τ0 Z (M.lvl z)) d (M.site z Z) y
    rw [pj_mul, (pj_proj _).ev_eq, ev_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_left (s.bounds h z Z y).1
      (add_nonneg one_pos.le (div_nonneg (s.ε0 _ _) (s.τ0 _ _).le)))
  Epos u := by
    simp only [ops]; split_ifs with c
    exacts [Erd_pos (s.diag _) (s.read c).1 _ _ _ _ (tpar_spec (s.τ0 _ _)).pos.le, Pos.zero]
  Ele u y := by
    simp only [ops]; split_ifs with c
    · rw [one_mul]; exact (Erd_le _ _ _ _ y).trans ((pj_proj _).le y)
    · simp
  Ecomm u := by
    simp only [ops]; split_ifs with c
    exacts [Erd_comm (s.diag _) (s.read c).1 _ _ _ _ (tpar_spec (s.τ0 _ _)).pos.le, Commute.zero_right _]
  Ezero u y v := by
    simp only [ops]; split_ifs with c
    · rw [v, Erd_empty (s.diag _) (s.read c).1 _ _ _ (s.τ0 _ _) (tpar_spec (s.τ0 _ _)), ev_zero]
    · simp
  read u Ω v y0 y hy := by
    have c : S.o := by
      by_contra c; rw [s.none c u] at v; exact Finset.notMem_empty _ v
    by_cases y0' : y = 0
    · simp [y0']
    obtain ⟨b, -, hb⟩ := pj_support (p := M.has u) (x := y) (by rwa [hy])
    have l : M.lvl u.1 = 0 := by rw [← h.pt0 _ _ _ hb.1]; exact (h.shown _ _ _ hb.1 0 (h.rd_pos _)).2.2
    have k := read_test (s.diag u.1) (s.read c).1 (fun b => M.sym u.2.2 (M.msg u.1 b 1)) u.1 (s.read c).2.1
      (p := M.has u) (q := M.site u.1 u.2.2) (fun b k => h.pt0 _ _ _ k.1 ▸ h.site_pt k.1 (h.rd_pos _))
      (fun g => y0 (g u.1).2) (fun g a => by simp) (h.ok_ne u.2.2 (M.lvl u.1)) (by rw [l]; exact (s.read c).2.2.1 _) v
      (s.τ0 u.2.2 (M.lvl u.1)) (tpar_spec (s.τ0 _ _)) y
    rw [((pj_proj _).mul (pj_proj _) (pj_comm _ _)).ev_eq, Module.End.mul_apply, ev_add, ev_add, ev_smul,
      ev_sandwich (pj_proj (M.has u)).sym, (pj_proj _).ev_eq, hy] at k
    have := (s.bounds h u.1 u.2.2 y).1
    simp only [ops, if_pos c, one_mul] at this ⊢
    linarith
  a0 Z i := add_nonneg one_pos.le (div_nonneg (s.ε0 _ _) (s.τ0 _ _).le)
  x0 := by simp only [ops]; split_ifs <;> norm_num
  η0 := by
    simp only [ops]; split_ifs with c
    · have : (3 : ℝ) ≤ Fintype.card σ.K := by exact_mod_cast (s.read c).2.1
      exact add_nonneg (by norm_num) (div_nonneg two_pos.le (by linarith))
    · exact le_rfl
  ac Z i := le_rfl
  cm0 := s.cm0
  cm := s.cm
omit h in
theorem Hyp.sy (u : M.U) (v : M.valid u ≠ ∅) : M.SY := (s.read (by by_contra c; exact v (s.none c u))).2.2.2
end Std

/-- The sum that Std.Hyp.F1 bounds, for the tested filters. -/
def Ops.F1 {M : Data σ} (P : Ops M) (φ : σ.Hs) : ℝ :=
  ∑ z, ∑ Z, P.c Z (M.lvl z) * ev (P.FT z Z) (pj (fun b => M.site z Z b ∧ M.lab z b = Z) φ)
section
variable {M : Data σ} {𝒜 : LayerBudget.Lay σ.A σ.Pt σ.Val} {d q qc Q : ℕ} (L : LayerBudget.Flags 𝒜 d) {rb g : ℝ} (hr : 0 < qc + rb) (hg : 0 < g)
/-- The frames of the fork bound. -/
def Std.on (S : Std M) : Std M := ⟨_, LayerBudget.fw L hr hg, S.ψ, S.τ, S.o⟩
theorem Std.Hyp.F1 [Nonempty σ.Rs] {S : Std M} {e cb p : ℝ} {cm : ℕ → ℝ} (s : (S.on L hr hg).Hyp e cm) {r n t lb : ℕ}
    (h : M.Hyp r n t lb) (hc : ∀ i, cm i ≤ cb) {c : ℕ → ℝ} (Λ : LayerBudget.Labels 𝒜 M.Lab c) (hl : Λ.lab = M.lab)
    {𝒵 : Finset σ.Pt} (B : L.Bud 𝒵 q qc Q) (hq : q ≤ d * g ^ 2) (hz : ∀ z a, M.shows z a → z ∈ 𝒵)
    (hs : ∀ a, ((univ.filter fun z => M.shows z a).card : ℝ) ≤ rb) (ok0 : Finset σ.Val) (h0 : ∀ Z i, M.ok Z i ⊆ ok0)
    (p0 : 0 ≤ p) (hp : (ok0.card : ℝ) ≤ p * Fintype.card σ.Val) :
    (S.on L hr hg).ops.F1 𝒜.φ ≤ 1.03 * ((2 * d * g + √(qc + rb)) ^ 2 * e
      + cb * ((∑ t ∈ range 𝒜.q, c (t + 1)) ^ 2 * (min 1 (2 * √p + p) * Q))) := by
  have o := s.ok h
  have k := Λ.forks L hr hg s.e0 B hq (fun z Z => M.ok Z (M.lvl z)) (fun _ _ => h.ok_ne _ _) (fun _ => ok0)
    (fun _ _ => h0 _ _) p0 (fun _ => hp) (fun β Z => M.Sel (M.fst β) Z) M.shows
    (fun a => le_trans (Nat.cast_le.2 (Finset.card_le_card (filter_subset_filter _ (subset_univ _)))) (hs a))
    (fun β Z b k k' => by
      have q := h.only _ _ _ k k'
      have := h.zero _ _ _ k _ q.1
      rwa [Data.coin, q.2] at this)
    (τ := fun β Z => S.τ Z (M.lvl β)) (w := fun β Z => (S.on L hr hg).ops.c Z (M.lvl β)) (cb := cb) (fun _ _ => s.τ0 _ _)
    (fun _ _ => o.c0 _ _) (fun _ _ => (s.cm _ _).trans (hc _)) ((s.cm0 0).le.trans (hc 0)) fun β Z => s.e _ _
  rw [mul_comm e] at k
  refine le_trans ?_ (mul_le_mul_of_nonneg_left k (by norm_num))
  rw [Ops.F1, ← Finset.sum_subset (subset_univ 𝒵) fun z _ n => Finset.sum_eq_zero fun Z _ => by
    rw [pj_false fun b k => n (hz _ _ k.1.2)]; simp, Finset.mul_sum]
  refine Finset.sum_le_sum fun β _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun Z _ => ?_
  rw [mul_left_comm, ← pj_mul, Module.End.mul_apply, LayerBudget.Labels.M, hl]
  exact mul_le_mul_of_nonneg_left ((Frames.ft_Pi _ (pj_proj _) _ _ _).trans_le (s.bounds h β Z _).2) (o.c0 _ _)
end

/-- Parameters of the Fill. -/
structure FPar where
  (ν ζ N N' : ℝ)
  (J n C : ℕ)
namespace Ops
variable {M : Data σ} (P : Ops M) (Φ : FPar) (φ : σ.Hs)
/-- The blocks: H_u, the supply, Π_u M_Z φ; Find measures the basis state. -/
def eng : Eng σ.Hs σ.Hs M.U σ.Bs M.Pl M.Vv M.Msg M.Dg σ.Bs where
  s u := ⟨M.supply u, M.ch u.2.1 u.2.2, P.H u, Φ.ν, Φ.ζ, Φ.N, Φ.N', Φ.J, Φ.n, Φ.C⟩
  ψ u := pj (M.occ u) φ
  𝒦 u := LinearMap.eqLocus (pj (M.has u)) 1
  Fd ω := pj fun b => b = ω
  Co u tb b := M.CoT u tb b ∨ M.CoB u tb b
/-- e_Θ. -/
def eT (Θ : M.U → Prop) : ℝ := ∑ u, if Θ u then ev (P.E u) (pj (M.occ u) φ) else 0
/-- ν ≥ x + Σ c_i, ℓ ≤ N places, t ≤ N' opened. -/
structure Fit (cm : ℕ → ℝ) (r t : ℕ) : Prop where
  par : FillPar Φ.ν Φ.ζ Φ.N Φ.N' Φ.J Φ.n Φ.C
  ν : P.x + ∑ i ∈ range r, cm i ≤ Φ.ν
  N : (Fintype.card M.Pl : ℝ) ≤ Φ.N
  N' : (t : ℝ) ≤ Φ.N'
variable {P Φ} {cm : ℕ → ℝ} (o : P.Ok cm) {r n t lb : ℕ} (h : M.Hyp r n t lb)
include h in
theorem eng_wt : ∑ u, ‖(P.eng Φ φ).ψ u‖ ^ 2 ≤ n * ‖φ‖ ^ 2 := pj_count M.occ (fun b => by convert occ_count h b) φ
/-- p ≤ b. -/
theorem p_le (Θ : M.U → Prop) : ‖pj (fun b => ∃ u, Θ u ∧ M.occ u b) φ‖ ^ 2 ≤ (P.eng Φ φ).b Θ := by
  rw [Eng.b, ← Finset.sum_filter]
  exact pj_le_sumS _ M.occ φ fun b ⟨u, a, k⟩ => ⟨u, mem_filter.2 ⟨mem_univ _, a⟩, k⟩
include o
theorem Ok.en_le (Θ : M.U → Prop) : (P.eng Φ φ).en Θ ≤ P.Gam φ + P.eT φ Θ := by
  rw [Gam, eT, ← Finset.sum_add_distrib]
  refine Finset.sum_le_sum fun u _ => ?_
  split_ifs with c
  · exact ((ev_add _ _ _).trans (add_comm _ _)).le
  · exact ((o.Fs_pos u).nonneg _).trans_eq (add_zero _).symm
theorem Ok.eT_zero {Θ : M.U → Prop} (hΘ : ∀ u, Θ u → M.valid u = ∅) : P.eT φ Θ = 0 :=
  Finset.sum_eq_zero fun u _ => by split_ifs with c; exacts [o.Ezero u _ (hΘ u c), rfl]
theorem Ok.eT_nonneg (Θ : M.U → Prop) : 0 ≤ P.eT φ Θ :=
  Finset.sum_nonneg fun u _ => by split_ifs; exacts [(o.Epos u).nonneg _, le_rfl]
include h
theorem Ok.eng (f : P.Fit Φ cm r t) : (P.eng Φ φ).Ok (fun _ => M.h) lb Φ.J Φ.ν Φ.ζ where
  fill u := ⟨o.H_pos u, fun y => (o.H_le h u y).trans (mul_le_mul_of_nonneg_right f.ν (sq_nonneg _)), f.par, f.N,
    fun ω a => le_trans (Nat.cast_le.2 (h.opens_le _ _ _ (mem_filter.1 a).2.1)) f.N', h.chains u⟩
  J _ := le_rfl
  ζ _ := le_rfl
  ν _ := le_rfl
  mem u := LinearMap.congr_fun (pj_mul_of' (p := M.occ u) fun b k => k.1) φ
  invH u v hv := (LinearMap.congr_fun (o.H_comm u) v).trans (congrArg (P.H u) hv)
  invV u ω _ v hv := by
    show pj _ ((M.supply u).Vc ω v) = (M.supply u).Vc ω v
    rw [Data.Vc_eq]
    exact (LinearMap.congr_fun (pj_comm _ _) v).trans (congrArg _ hv)
  orth := pj_orth fun _ _ _ a b => a.symm.trans b
theorem Ok.eng_cover {u : M.U} (sy : M.valid u ≠ ∅ → M.SY) (w : M.W u) : (P.eng Φ φ).Cover P.η u := fun tb e y hy => by
  refine (o.cover h sy w e hy).trans (add_le_add (add_le_add le_rfl ?_) le_rfl)
  rw [← Finset.sum_filter]
  exact pj_le_sumS _ (fun ω b => b = ω) y fun b k => ⟨b, mem_filter.2 ⟨mem_univ _, k⟩, rfl⟩
end Ops

namespace Std
variable {M : Data σ} (S : Std M)
/-- Peek: pick one of n forms, measure u, apply ι and measure the Q_Ω. -/
def peek (n : ℕ) : Prog σ.Hs (Reg (Nz σ.K × S.T) σ.Hs) (M.U × (Fin σ.k → σ.K)) :=
  (pick n M.occ).bind fun u => Prog.meas (fun Ω => (u, Ω)) fun Ω =>
    Qop (S.f u.1) S.ψ u.1 Ω ∘ₗ iota (S.f u.1) S.ψ (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u)
variable {S} {e : ℝ} {cm : ℕ → ℝ} (s : S.Hyp e cm) {r n t lb : ℕ} (h : M.Hyp r n t lb) (c : S.o)
include s h c
theorem Hyp.peek_wt (x : σ.Hs) : (S.peek n).wt x ≤ ‖x‖ ^ 2 := by
  refine le_trans ?_ (pick_wt (Nat.cast_nonneg n) (p := M.occ) (fun b => by convert Ops.occ_count h b) x)
  simp only [peek, Prog.wt, Prog.ex_bind, Prog.ex_meas, comp_apply]
  exact Prog.ex_mono _ _ fun u => ((Qop_orth (s.diag _) (s.read c).1 _).sum_le _ _).trans
    ((iota_norm _ _ _).trans_le ((pj_proj _).le _))
/-- e_Θ ≤ n Pr[Peek meets a hit]/τ₁ if all valid words of labels in Θ are hits. -/
theorem Hyp.eT_le (n0 : 0 < n) {τ1 : ℝ} (t0 : 0 < τ1) (t1 : ∀ Z, τ1 ≤ S.τ Z 0) (Θ : M.U → Prop)
    (hit : M.U × (Fin σ.k → σ.K) → Prop) (hh : ∀ u, Θ u → ∀ Ω ∈ M.valid u, hit (u, Ω)) (φ : σ.Hs) :
    S.ops.eT φ Θ ≤ n * (S.peek n).pr hit φ / τ1 := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  simp only [peek, pick, Prog.pr, Prog.ex_bind, Prog.ex_meas, LinearMap.smul_apply, map_smul, nsmul, inv_sqrt_sq' n1.le,
    Finset.mul_sum, mul_ite, mul_zero, mul_inv_cancel_left₀ n1.ne', comp_apply]
  rw [Finset.sum_div]
  refine Finset.sum_le_sum fun u _ => ?_
  have z : ∀ Ω, 0 ≤ if hit (u, Ω) then ‖Qop (S.f u.1) S.ψ u.1 Ω (iota (S.f u.1) S.ψ
    (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u) (pj (M.occ u) φ))‖ ^ 2 else 0 := fun Ω => by split_ifs <;> positivity
  have z' := div_nonneg (Finset.sum_nonneg fun Ω (_ : Ω ∈ univ) => z Ω) t0.le
  split_ifs with k
  swap; · exact z'
  by_cases y0 : pj (M.occ u) φ = 0
  · rw [y0, ev_zero', ← y0]; exact z'
  obtain ⟨b, hb⟩ := pj_ne_zero y0
  have l : M.lvl u.1 = 0 := by rw [← h.pt0 _ _ _ hb.1.1]; exact (h.shown _ _ _ hb.1.1 0 (h.rd_pos _)).2.2
  have hy : pj (M.has u) (pj (M.occ u) φ) = pj (M.occ u) φ :=
    LinearMap.congr_fun (pj_mul_of' (p := M.occ u) fun b k => k.1) φ
  generalize pj (M.occ u) φ = y at *
  have o := Qop_orth (s.diag u.1) (s.read c).1 u.1
  have a := (test_bounds (iota_piso (f := S.f u.1) (ψ := S.ψ) (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u))
    (o.sum (M.valid u)) (s.τ0 u.2.2 0) (tpar_spec (s.τ0 _ _)) _ (iota_fix _ _ y)).1
  have d := ridge_dual (X_pos (ι := iota (S.f u.1) S.ψ (fun b => M.sym u.2.2 (M.msg u.1 b 1)) (M.has u))
    (o.sum (M.valid u))) (s.τ0 u.2.2 0) y y
  rw [nsq, ev_conj, (o.sum _).ev_eq, o.norm_sum] at d
  simp only [ops, if_pos c, ev_Erd, l, hy] at a ⊢
  refine le_trans (by linarith) (div_le_div₀ (Finset.sum_nonneg fun Ω _ => z Ω) (le_trans (le_of_eq
    (Finset.sum_congr rfl fun Ω v => (if_pos (hh u k Ω v)).symm)) (Finset.sum_le_sum_of_subset_of_nonneg
      (subset_univ (M.valid u)) fun Ω _ _ => z Ω)) t0 (t1 u.2.2))
end Std

end QueryEngine
