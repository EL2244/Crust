import QuantumEngine.ClockModelReads
import QuantumEngine.LinearAmpTheorem
import QuantumEngine.ReadAsTest
/-! The clock: E ≼ X₀(X₀+τ)⁻¹ and one payment. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
namespace Line
variable {T : Type} [Fintype T] (c : Line T) {τ τβ g : ℝ}
/-- X₀ = Σ w ι† Mk† Mk ι. -/
def X0 (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) : E →ₗ[ℂ] E := ∑ t, (c.w t : ℂ) • ((Mk t ∘ₗ ι)† ∘ₗ (Mk t ∘ₗ ι))
theorem X0_pos (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) : Pos (c.X0 ι Mk) := Pos.sum _ fun t _ => (pos_gram' _).smul (c.pos t).le
theorem ev_X0 (ι : E →ₗ[ℂ] F) (Mk : T → F →ₗ[ℂ] F) (x : E) : ev (c.X0 ι Mk) x = ∑ t, c.w t * ‖Mk t (ι x)‖ ^ 2 := by
  simp only [X0, ev_sum, ev_smul, ev_gram', comp_apply]
theorem filt_X0 {ι : E →ₗ[ℂ] F} {Mk : T → F →ₗ[ℂ] F} (hι : PIso ι) (t0 : 0 < τ) (hτ : 0 < τβ) {χ : E} (h : ι† (ι χ) = χ) :
    ev (ridge τβ (c.X0 ι Mk)) χ ≤ ev (c.filt ι Mk τ τβ) χ := by
  rw [ridge_dual_eq (c.X0_pos ι Mk) hτ, ev_filt]
  generalize ridge τβ (c.X0 ι Mk) χ = η
  refine le_trans ?_ (ridge_dual (pos_gram' (c.B (1 - ι ∘ₗ ι†) Mk ((c.n + 1) * τ / τβ))) t0 (c.J (ι χ)) (c.J (ι η)))
  rw [ev_gram', c.B_J (by positivity) (by simp [hι.ap]), J_inner, J_norm, ← adjoint_inner_right, h, ev_X0]
  exact sub_le_sub (sub_le_sub_left (hι.le η) _) (le_of_eq (by field_simp))
variable {Mk : T → E →ₗ[ℂ] E}
/-- A smaller projector at the end costs the root of hτW²(1/3 + 1/W). -/
theorem filt_sub {Pi Pi' : E →ₗ[ℂ] E} (h : Proj Pi) (h' : Proj Pi') (k : Pi' * Pi = Pi') (t0 : 0 < τ) (hτ : 0 < τβ) {s : ℝ}
    (s0 : 0 < s) (φ : E) : ev (c.filt Pi' Mk τ τβ) φ ≤ (1 + s) * ev (c.filt Pi Mk τ τβ) φ
      + (1 + 1 / s) * (c.h * τ * (c.n + 1) ^ 2 * (1 / 3 + 1 / (c.n + 1))) * ‖Pi φ‖ ^ 2 := by
  have hg : 0 < (c.n + 1) * τ / τβ := by positivity
  have n0 : (0 : ℝ) < c.n + 1 := by positivity
  have h0 := c.h0
  rw [ev_filt, ev_filt, Clock.proj_end h, Clock.proj_end h', show Pi' φ = Pi φ - (1 - Pi') (Pi φ) by
    rw [LinearMap.sub_apply, Module.End.one_apply, sub_sub_cancel, ← Module.End.mul_apply, k]]
  generalize (c.n + 1) * τ / τβ = g at *
  obtain ⟨ξ, hξ⟩ := ridge_attain t0 (c.B (1 - Pi) Mk g)† (c.J (Pi φ))
  rw [adjoint_adjoint] at hξ
  obtain ⟨x, nx, hx⟩ := c.pair (En := 1 - Pi') (Mk := Mk) hg
    (fun j => ((-(((j : ℝ) + 1) / (c.n + 1)) : ℝ) : ℂ) • (1 - Pi') (Pi φ)) ((1 - Pi') (Pi φ)) fun _ => 0
  simp only [nsmul, ← Finset.sum_mul, norm_zero, zero_pow two_ne_zero, zero_div, Finset.sum_const_zero, add_zero, neg_sq] at nx
  rw [X, X, hξ]
  refine ridge_up _ t0 _ fun ψ => ?_
  have i : (⟪ψ, c.J ((1 - Pi') (Pi φ))⟫_ℂ).re = (⟪c.B (1 - Pi') Mk g ψ, ((√(c.n + 1) : ℝ) : ℂ) • x⟫_ℂ).re := by
    rw [re_smul_right, hx, inner_J, h'.compl.sym, h'.compl.ap]
    simp only [re_smul_right, neg_mul, Finset.sum_neg_distrib, inner_zero_right, Complex.zero_re, Finset.sum_const_zero]
    ring
  have dom : ‖c.B (1 - Pi) Mk g ψ‖ ^ 2 ≤ ‖c.B (1 - Pi') Mk g ψ‖ ^ 2 := by
    rw [c.B_norm hg.le, c.B_norm hg.le]
    exact add_le_add (add_le_add le_rfl (mul_le_mul_of_nonneg_left (h.compl.le_of h'.compl (by
      rw [sub_mul, one_mul, mul_sub, mul_one, k, sub_self, sub_zero]) _) (by positivity))) le_rfl
  have a1 := two_re ψ (c.J (Pi φ) - (c.B (1 - Pi) Mk g)† ξ) one_pos
  have a2 := two_re (c.B (1 - Pi) Mk g ψ) ξ (show 0 < (1 + s) * τ by positivity)
  have a3 := two_re (c.B (1 - Pi') Mk g ψ) (-(((√(c.n + 1) : ℝ) : ℂ) • x)) (show 0 < (1 + 1 / s) * τ by positivity)
  rw [inner_neg_right, Complex.neg_re, norm_neg, nsmul, Real.sq_sqrt n0.le, ← i] at a3
  rw [inner_sub_right, Complex.sub_re, adjoint_inner_right] at a1
  have a4 := div_le_div_of_nonneg_right dom (show 0 ≤ (1 + s) * τ by positivity)
  have a5 : ∀ b : ℝ, b / τ = b / ((1 + s) * τ) + b / ((1 + 1 / s) * τ) := fun b => by field_simp; ring
  have a6 : ‖x‖ ^ 2 ≤ c.h * ((c.n + 1) / 3 + 1) * ‖Pi φ‖ ^ 2 := by
    rw [nx, ← mul_add, mul_assoc, add_mul, one_mul]
    exact mul_le_mul_of_nonneg_left (add_le_add (mul_le_mul (sq_gauss c.n).1 (h'.compl.le _) (sq_nonneg _) (by positivity))
      (h'.compl.le _)) h0.le
  have a7 := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left a6 n0.le) (show 0 ≤ (1 + 1 / s) * τ by positivity)
  have a8 : (1 + 1 / s) * τ * ((c.n + 1) * (c.h * ((c.n + 1) / 3 + 1) * ‖Pi φ‖ ^ 2))
      = (1 + 1 / s) * (c.h * τ * (c.n + 1) ^ 2 * (1 / 3 + 1 / (c.n + 1))) * ‖Pi φ‖ ^ 2 := by field_simp
  rw [map_sub, inner_sub_right, Complex.sub_re, a5]
  linarith [mul_nonneg s0.le (sq_nonneg ‖c.J (Pi φ) - (c.B (1 - Pi) Mk g)† ξ‖)]
end Line

open Classical LayerBudget
theorem LayerBudget.cE_X0 {A Pt Rs K : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
    [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {kk : ℕ} {𝒜 : Lay A Pt (Vl K kk Rs)} {d : ℕ} (L : Flags 𝒜 d)
    (sg : Seg 𝒜.q) {R g : ℝ} (hR : Wts R g) {ψ : AddChar K ℂ} (y : Bas A Pt (Vl K kk Rs) → K)
    (p : Bas A Pt (Vl K kk Rs) → Prop) (z : Pt) (valid : Finset (Fin kk → K)) (hψ : ψ ≠ 1) {k : ℕ}
    (hk : Marks L sg k) {τ τβ μ x : ℝ} {n : ℕ} (t0 : 0 < τ) (hτ : 0 < τβ)
    (w : 200 * τ * (sg.n + 1) * (√R + k * g) ≤ LamG d R g * τβ) (t : TestA τ μ x n) (χ : Sp A Pt (Vl K kk Rs)) :
    ev (cE L sg hR ψ y p z valid τ τβ μ n) χ
      ≤ ev (1 - ridge τβ ((sg.line d hR).X0 (iota0 ψ y p) (markQ L ψ z valid))) (pj p χ) := by
  rw [ev_cE, ev_sub, ev_one]
  exact sub_le_sub_left (((sg.line d hR).filt_X0 (iota0_piso y p) t0 hτ (iota_fix y p χ)).trans
    ((sg.line d hR).ft_ok t0 t (cXQ_le L sg hR y p z valid hψ hk t0 hτ w) _).1) _

variable {σ : Sig}
namespace Clk
variable {M : Data σ} {𝒜 : Lay σ.A σ.Pt σ.Val} {d : ℕ} (S : Clk M 𝒜.q) (L : Flags 𝒜 d) {R g : ℝ} (hR : Wts R g)
  (N : σ.Pt → M.Lab → σ.Bs → Prop) (hw : M.Msg → M.Dg) (Brk : M.U → σ.Bs → M.Wit → M.Msg × M.Msg)
/-- The same line with the end 1 − N Π_(β,m), m a control; no read. -/
def once : Ops (M.charge N hw Brk) where
  FT z Z := ∑ w, cft L S.sg hR (Std.pw N z Z w) z (M.ok Z (M.lvl z)) S.τ (S.τβ Z (M.lvl z)) S.μ S.n
  E _ := 0
  a Z i := 1 + M.eps Z i / S.τβ Z i
  c Z i := 1 + M.eps Z i / S.τβ Z i
  x := 0
  η := 0
variable {S L hR N hw Brk} {k : ℕ} {θ : ℝ} {cm cm' : ℕ → ℝ} (s : S.Hyp L hR k θ cm) {r n t lb : ℕ} (h : M.Hyp r n t lb)
theorem cft_pos (p z A a b c m) : Pos (cft L S.sg hR p z A a b c m) := (S.sg.line d hR).ft_pos
include s h
theorem Hyp.once_ok (c0 : ∀ i, 0 < cm' i) (c1 : ∀ Z i, 1 + M.eps Z i / S.τβ Z i ≤ cm' i) : (S.once L hR N hw Brk).Ok cm' where
  pos z Z := Pos.sum _ fun w _ => cft_pos _ _ _ _ _ _ _
  le z Z y := by
    rw [ev_one]
    exact (ev_sum _ _ _).le.trans ((sum_le_sum fun w _ => (cft_ok L S.sg hR s.seg s.τ0 (s.τβ0 _ _) (s.Wt _ _) _ z
      (h.ok_ne _ _) s.test y).2.2).trans ((pj_orth (p := Std.pw N z Z) fun _ _ _ a b => a.2.symm.trans b.2).sum_le _ _))
  F2 z Z D own dd y := by
    refine (pj_le_sumS univ (fun w b => b.2 z ∈ D b.2 ∧ Std.pw N z Z w b) y fun b k =>
      ⟨_, mem_univ _, k.1, ⟨⟨k.2.1.1, k.2.2⟩, k.2.1.2⟩, rfl⟩).trans ?_
    simp only [once, ev_sum, mul_sum]
    refine sum_le_sum fun w _ => ?_
    have := bad_event_bound L S.sg hR (Std.pw N z Z w) z (M.ok Z (M.lvl z)) (fun g => g z ∈ D g) (s.ε0 Z (M.lvl z)) s.τ0
      (s.τβ0 Z (M.lvl z)) (dens_ctrl z (h.ok_ne Z _) D own (s.ε0 _ _) dd) y
    rw [pj_mul, (pj_proj _).ev_eq, ev_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_left (cft_ok L S.sg hR s.seg s.τ0 (s.τβ0 _ _) (s.Wt _ _) _ z
      (h.ok_ne _ _) s.test y).1 (add_nonneg one_pos.le (div_nonneg (s.ε0 _ _) (s.τβ0 _ _).le)))
  Epos _ := Pos.zero
  Ele _ _ := by simp [once]
  Ecomm _ := Commute.zero_right _
  Ezero _ _ _ := ev_zero _
  read _ _ v := absurd v (Finset.notMem_empty _)
  a0 Z i := add_nonneg one_pos.le (div_nonneg (s.ε0 _ _) (s.τβ0 _ _).le)
  x0 := le_rfl
  η0 := le_rfl
  ac Z i := by simp [once]
  cm0 := c0
  cm := c1
theorem Hyp.once_le {a σ' : ℝ} (a0 : 0 < a) (hσ : 4.05 * S.τ * (S.sg.n + 1) ^ 2 * (1 / 3 + 1 / (S.sg.n + 1)) ≤ σ')
    (u : M.U) (φ : σ.Hs) : ev ((S.once L hR N hw Brk).H u) (pj ((M.charge N hw Brk).occ u) φ)
      ≤ S.ca * (1 + a) * ev ((S.ops L hR).Fs u) (pj (M.occ u) φ)
        + S.ca * (1 + 1 / a) * σ' * (∑ i ∈ range r, cm i) * ‖pj (M.occ u) φ‖ ^ 2 := by
  have o := s.ok h
  have c0 := zero_le_one.trans s.ca1
  have t0 := s.τ0
  have σ0 : 0 ≤ σ' := le_trans (by positivity) hσ
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    ((sum_le_sum fun i _ => s.cm u.2.2 i).trans (sum_le_sum_of_subset_of_nonneg (range_subset_range.2 (h.rd_le u.2.2))
      fun i _ _ => (s.cm0 i).le)) (by positivity)) (sq_nonneg _)))
  rw [Ops.H, ev_add, show ev ((S.once L hR N hw Brk).E u) _ = 0 from ev_zero _, zero_add, Ops.Fs, Ops.Fs, ev_sum, ev_sum,
    mul_sum, mul_sum, sum_mul, ← sum_add_distrib]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.1 hi
  rw [ev_smul, ev_smul, mul_left_comm, mul_right_comm _ ((S.ops L hR).c _ _), mul_comm _ ((S.ops L hR).c _ _), ← mul_add]
  refine mul_le_mul (le_trans (le_add_of_nonneg_right (by split_ifs; exacts [o.x0, le_rfl])) (o.ac _ _)) ?_
    ((Pos.sum _ fun x _ => (Pos.sum _ fun w _ => cft_pos _ _ _ _ _ _ _).sandwich (pj_proj _).sym).nonneg _) (o.c0 _ _)
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left ((M.blk_orth u i).sum_le univ _) (by positivity)))
  rw [Ops.ev_F, Ops.ev_F, mul_sum, mul_sum, ← sum_add_distrib]
  refine sum_le_sum fun ⟨z, w⟩ _ => ?_
  by_cases c : M.lvl z = i ∧ M.fst z = u.1
  swap
  · rw [pj_false (p := (M.charge N hw Brk).blk u i (z, w)) fun b k => c (by
      have := (h.shown _ _ _ k.1.1.1 i hi).2
      rw [show M.pt u.1 i b.1 = z from k.2.1] at this; exact this.symm), LinearMap.zero_apply, ev_zero']
    exact add_nonneg (mul_nonneg (by positivity) ((o.pos _ _).nonneg _)) (by positivity)
  obtain ⟨rfl, c⟩ := c
  have b := fun p => cft_ok L S.sg hR s.seg s.τ0 (s.τβ0 u.2.2 (M.lvl z)) (s.Wt _ _) p z (h.ok_ne u.2.2 (M.lvl z)) s.test
  refine (ev_sum _ _ _).le.trans ((sum_eq_single w (fun w' _ ne => ?_) (by simp)).le.trans ?_)
  · refine le_antisymm ((b _ _).2.2.trans_eq ?_) ((cft_pos _ _ _ _ _ _ _).nonneg _)
    rw [← Module.End.mul_apply, pj_mul, pj_false (p := fun b => Std.pw N z u.2.2 w' b ∧
      (M.charge N hw Brk).blk u (M.lvl z) (z, w) b) fun b k => ne (k.1.2.symm.trans (c ▸ k.2.2.2))]
    simp
  have f := (S.sg.line d hR).filt_sub (Mk := mark L z (M.ok u.2.2 (M.lvl z))) (pj_proj (M.site z u.2.2))
    (pj_proj (Std.pw N z u.2.2 w)) (pj_mul_of fun b k => k.1.1) s.τ0 (s.τβ0 u.2.2 (M.lvl z)) a0
    (pj (M.blk u (M.lvl z) (z, w)) (pj (M.occ u) φ))
  refine (b _ _).2.1.trans ((mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_) (f.trans (add_le_add
    (mul_le_mul_of_nonneg_left (s.bounds h z u.2.2 _).1 (by positivity)) (mul_le_mul (mul_le_mul_of_nonneg_left hσ
      (by positivity)) ((pj_proj _).le _) (sq_nonneg _) (by positivity))))) c0).trans_eq (by ring))
  rw [cfilt, Line.ev_filt, Line.ev_filt]
  simp only [← Module.End.mul_apply, pj_mul]
  congr 3
  exact pj_congr fun b => and_congr_right fun a => ⟨fun k => ⟨⟨⟨k.1.1.1.1, k.1.1.2⟩, k.1.2⟩, ⟨k.2.1.1.1, k.2.1.2⟩, k.2.2⟩,
    fun k => ⟨⟨⟨⟨k.1.1.1, c ▸ a.1.2⟩, k.1.1.2⟩, k.1.2⟩, ⟨⟨k.2.1.1, c ▸ a.1.2⟩, k.2.1.2⟩, k.2.2⟩⟩
end Clk

section two
variable {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {pl : X → Pl}
structure ChargeC {𝒯 : Two W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} (U : UseC 𝒯 pl Γ β) where
  N : Pt → U.M.Lab → B2 W X Y Pt (Vl K k Rs) → Prop
  hw : U.M.Msg → U.M.Dg
  Brk : U.M.U → B2 W X Y Pt (Vl K k Rs) → U.M.Wit → U.M.Msg × U.M.Msg
def ChargeC.inst {𝒯 : Two W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} {U : UseC 𝒯 pl Γ β} (C : ChargeC U) :
    Inst (sig2 W X Y Pt K Rs k) := ⟨U.M.charge C.N C.hw C.Brk,
  Clk.once (M := U.M) (𝒜 := 𝒯.comp) U.S U.f.flags ⟨β.hr, β.hg⟩ C.N C.hw C.Brk, 𝒯.comp.φ⟩
structure ChargeC.Ok {𝒯 : Two W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} {U : UseC 𝒯 pl Γ β} (C : ChargeC U) (ν : Num) :
    Prop where
  count : ∀ b, (univ.filter fun z => U.M.Sel z (U.M.lab z b) b ∧ C.N z (U.M.lab z b) b).card ≤ ν.n
  cm0 : ∀ i, 0 < ν.cm i
  cm1 : ∀ Z i, 1 + U.M.eps Z i / U.S.τβ Z i ≤ ν.cm i
  η0 : 0 ≤ ν.η
  fit : C.inst.P.Fit ν.Φ ν.cm ν.r ν.t
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {ν ν' : Num}
  {U : ∀ κ, UseC (𝒯 κ) pl ν.Γ ν.β} {Θ bad bad' : ∀ κ, (U κ).M.U → Prop} {cn : CNum}
  (o : ∀ κ, (U κ).Ok cn ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb) {C : ∀ κ, ChargeC (U κ)}
  (c : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r) (ht : ν'.t = ν.t) (hl : ν'.lb = ν.lb)
include o in
variable (C Θ) in
theorem ChargeC.en (Φ : FPar) {a σ' : ℝ} (a0 : 0 < a) (hσ : ∀ κ, 4.05 * (U κ).S.τ * cn.Wv ^ 2 * (1 / 3 + 1 / cn.Wv) ≤ σ') (κ : Key) :
    ((C κ).inst.P.eng Φ (C κ).inst.φ).en (fun u => ¬ Θ κ u) ≤ cn.ca * (1 + a) * (∑ u : (U κ).inst.M.U, if Θ κ u then 0 else
      ev ((U κ).inst.P.Fs u) (pj ((U κ).inst.M.occ u) (U κ).inst.φ))
      + cn.ca * (1 + 1 / a) * σ' * (∑ i ∈ range ν.r, ν.cm i) * ν.n := by
  have w : ((U κ).S.sg.n : ℝ) + 1 = cn.Wv := by exact_mod_cast (o κ).Wv
  have t0 := (o κ).clk.τ0
  have σ0 : 0 ≤ σ' := le_trans (by positivity) (hσ κ)
  have s0 : 0 ≤ ∑ i ∈ range ν.r, ν.cm i := sum_nonneg fun i _ => ((o κ).clk.cm0 i).le
  have c0 : 0 ≤ cn.ca := (zero_le_one.trans (o κ).clk.ca1).trans (o κ).ca
  refine le_trans ?_ (add_le_add le_rfl (mul_le_mul_of_nonneg_left (o κ).inst.wt (by positivity)))
  rw [mul_sum univ, mul_sum univ, ← sum_add_distrib]
  refine sum_le_sum fun u _ => ?_
  by_cases d : Θ κ u
  · rw [if_neg (not_not.2 d), if_pos d, mul_zero, zero_add]; positivity
  · rw [if_pos d, if_neg d]
    refine ((o κ).clk.once_le (o κ).hyp a0 (w ▸ hσ κ) u _).trans (add_le_add (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (o κ).ca (by positivity)) (((o κ).inst.ops.Fs_pos u).nonneg _))
      (mul_le_mul_of_nonneg_right ?_ (sq_nonneg _)))
    have := (o κ).ca
    gcongr
include o c hr ht hl
theorem ChargeC.inst_ok (κ : Key) : (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η :=
  ⟨by rw [hr, ht, hl]; exact (o κ).hyp.charge (c κ).count, (o κ).clk.once_ok (o κ).hyp (c κ).cm0 (c κ).cm1,
    (c κ).fit, (𝒯 κ).comp.φ_norm, (c κ).η0, fun _ v => absurd rfl v⟩
include π0 π1
theorem onceC (h : Rest π ν (fun κ => (U κ).inst) Θ bad) (h' : Second π ν' (fun κ => (C κ).inst) bad') {a σ' : ℝ} (a0 : 0 < a)
    (hσ : ∀ κ, 4.05 * (U κ).S.τ * cn.Wv ^ 2 * (1 / 3 + 1 / cn.Wv) ≤ σ') (he : cn.ca * (1 + a) * ν.P.e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.from (cn.F1 ν.β ν.Γ (Fintype.card Y))
        + cn.ca * (1 + 1 / a) * σ' * (∑ i ∈ range ν.r, ν.cm i) * ν.n / ν'.P.e1 + ν'.second := by
  have b := once_gen π0 π1 h (fun κ => (o κ).inst) (fun κ => (o κ).F1) h' (ChargeC.inst_ok o c hr ht hl)
    (Θ' := fun κ u => ¬ Θ κ u) (x := cn.ca * (1 + 1 / a) * σ' * (∑ i ∈ range ν.r, ν.cm i) * ν.n) he (ChargeC.en Θ o C _ a0 hσ)
  rw [← sum_add_distrib] at b
  refine le_trans (sum_le_sum fun κ _ => ?_) b
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (pj_le_or (fun b ⟨u, x, y⟩ => ?_) _) (π0 κ)
  by_cases d : Θ κ u
  · exact Or.inl ⟨u, d, x⟩
  · exact Or.inr ⟨u, d, ⟨⟨x.1.1, y.resolve_left d⟩, x.1.2⟩, x.2⟩
theorem onceCL {y y' : ℝ} (h : RestL π ν y (fun κ => (U κ).inst) Θ bad)
    (h' : SecondL π ν' y' (fun κ => (C κ).inst) bad') {a σ' : ℝ} (a0 : 0 < a)
    (hσ : ∀ κ, 4.05 * (U κ).S.τ * cn.Wv ^ 2 * (1 / 3 + 1 / cn.Wv) ≤ σ') (he : cn.ca * (1 + a) * ν.P.e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.main (cn.F1 ν.β ν.Γ (Fintype.card Y)) + ν.ph y / (1 - ν.P.δ) ^ 2
        + cn.ca * (1 + 1 / a) * σ' * (∑ i ∈ range ν.r, ν.cm i) * ν.n / ν'.P.e1 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 := by
  have b := once_lin π0 π1 (fun κ => (o κ).inst) (fun κ => (o κ).F1) h h' (ChargeC.inst_ok o c hr ht hl)
    (Θ' := fun κ u => ¬ Θ κ u) (x := cn.ca * (1 + 1 / a) * σ' * (∑ i ∈ range ν.r, ν.cm i) * ν.n) he (ChargeC.en Θ o C _ a0 hσ)
  rw [← sum_add_distrib] at b
  refine le_trans (sum_le_sum fun κ _ => ?_) b
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (pj_le_or (fun b ⟨u, x, y⟩ => ?_) _) (π0 κ)
  by_cases d : Θ κ u
  · exact Or.inl ⟨u, d, x⟩
  · exact Or.inr ⟨u, d, ⟨⟨x.1.1, y.resolve_left d⟩, x.1.2⟩, x.2⟩
end two

end QueryEngine
