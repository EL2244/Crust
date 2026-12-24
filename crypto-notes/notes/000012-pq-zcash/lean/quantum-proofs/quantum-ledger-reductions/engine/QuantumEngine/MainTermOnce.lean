import QuantumEngine.RunToHashGames
/-! The main term is paid once. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
/-- A smaller projector has a smaller filter. -/
theorem filt_mono {E T : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] [Fintype T]
    (f : Frames T E) {Pi Pi' Pb : E →ₗ[ℂ] E} (h : Proj Pi) (h' : Proj Pi') (hb : Proj Pb) (c : Pi' * Pi = Pi') {τ : ℝ}
    (hτ : 0 < τ) : f.filt Pi' Pb τ ≼ f.filt Pi Pb τ := fun χ => by
  obtain ⟨ξ, e⟩ := ridge_attain hτ (f.S Pi Pb) (Pi χ)
  rw [f.ev_filt h hb hτ, f.ev_filt h' hb hτ, e]
  refine (ridge_le (Pos.gram _) hτ (f.S Pi' Pb) (fun _ => le_rfl) _ ξ).trans (add_le_add (le_trans (le_of_eq ?_)
    (h'.le _)) le_rfl)
  rw [map_sub, Frames.S, Frames.S, comp_apply, comp_apply, ← Module.End.mul_apply Pi' Pi, ← Module.End.mul_apply Pi' Pi, c]
/-- Sel' = Sel ∧ N, no valid word, its own Brk. -/
abbrev Data.charge (M : Data σ) (N : σ.Pt → M.Lab → σ.Bs → Prop) (hw : M.Msg → M.Dg)
    (Brk : M.U → σ.Bs → M.Wit → M.Msg × M.Msg) : Data σ :=
  { M with Sel := fun z Z b => M.Sel z Z b ∧ N z Z b, valid := fun _ => ∅, hw := hw, Brk := Brk }
variable {M : Data σ} {N : σ.Pt → M.Lab → σ.Bs → Prop} {hw : M.Msg → M.Dg} {Brk : M.U → σ.Bs → M.Wit → M.Msg × M.Msg}
theorem Data.Hyp.charge {r n t lb n' : ℕ} (h : M.Hyp r n t lb)
    (c : ∀ b, (univ.filter fun z => M.Sel z (M.lab z b) b ∧ N z (M.lab z b) b).card ≤ n') :
    (M.charge N hw Brk).Hyp r n' t lb :=
  ⟨h.rd_pos, h.rd_le, h.lvl_fst, h.lvl_below, h.ok_ne, h.lab_fst, fun b => by convert c b, fun z Z b s => h.pt0 z Z b s.1,
    fun z Z b s => h.shown z Z b s.1, fun z Z b s => h.only z Z b s.1, fun z Z b s => h.zero z Z b s.1,
    fun z Z b s => h.links z Z b s.1, fun z Z b s => h.dg z Z b s.1, fun z Z b s => h.chain z Z b s.1,
    fun z Z b s => h.opens_le z Z b s.1, h.len, fun z Z b s => h.tree z Z b s.1,
    fun z Z b b' s s' => h.inj z Z b b' s.1 s'.1, fun z Z b f s => h.check z Z b f s.1, h.B_loc, h.B_dens, h.CK⟩
namespace Std
variable (S : Std M) (N hw Brk)
/-- N Π_(β,m). -/
def pw (z : σ.Pt) (Z : M.Lab) (w : Fin (M.lvl z + 1) → M.Msg) (b : σ.Bs) : Prop :=
  (M.site z Z b ∧ N (M.fst z) Z b) ∧ pf (M.msg (M.fst z)) (M.lvl z + 1) b = w
/-- Tests on the images of the N Π_(β,m), with m a control; the same τ; no read. -/
def once : Ops (M.charge N hw Brk) where
  FT z Z := ∑ w, (S.f z).ft (pj (pw N z Z w)) (cell z (avg (M.ok Z (M.lvl z)))) (tpar (S.τ Z (M.lvl z))).1
    (tpar (S.τ Z (M.lvl z))).2
  E _ := 0
  a Z i := 1 + M.eps Z i / S.τ Z i
  c Z i := 1 + M.eps Z i / S.τ Z i
  x := 0
  η := 0
variable {S N hw Brk} {e : ℝ} {cm cm' : ℕ → ℝ} (s : S.Hyp e cm) {r n t lb : ℕ} (h : M.Hyp r n t lb)
include s h
theorem Hyp.once_ok (c0 : ∀ i, 0 < cm' i) (c1 : ∀ Z i, 1 + M.eps Z i / S.τ Z i ≤ cm' i) : (S.once N hw Brk).Ok cm' where
  pos z Z := Pos.sum _ fun w _ => (S.f z).ft_pos _ _
  le z Z y := by
    rw [ev_one]
    exact (ev_sum _ _ _).le.trans ((sum_le_sum fun w _ => (S.f z).ft_le (pj_proj _) (avg_proj z (h.ok_ne _ _))
      (tpar_spec (s.τ0 _ _)).pos.le _ y).trans ((pj_orth (p := pw N z Z) fun _ _ _ a b => a.2.symm.trans b.2).sum_le _ _))
  F2 z Z D own d y := by
    refine (pj_le_sumS univ (fun w b => b.2 z ∈ D b.2 ∧ pw N z Z w b) y fun b k =>
      ⟨_, mem_univ _, k.1, ⟨⟨k.2.1.1, k.2.2⟩, k.2.1.2⟩, rfl⟩).trans ?_
    simp only [once, ev_sum, mul_sum]
    refine sum_le_sum fun w _ => ?_
    have := bad_ctrl (s.diag z) z (h.ok_ne Z _) D own (s.ε0 _ _) (s.τ0 Z (M.lvl z)) d (pw N z Z w) y
    rw [pj_mul, (pj_proj _).ev_eq, ev_smul] at this
    exact this.trans (mul_le_mul_of_nonneg_left ((S.f z).ft_bounds (pj_proj _) (avg_proj z (h.ok_ne _ _)) (s.τ0 _ _)
      (tpar_spec (s.τ0 _ _)) y).1 (add_nonneg one_pos.le (div_nonneg (s.ε0 _ _) (s.τ0 _ _).le)))
  Epos _ := Pos.zero
  Ele _ _ := by simp [once]
  Ecomm _ := Commute.zero_right _
  Ezero _ _ _ := ev_zero _
  read _ _ v := absurd v (Finset.notMem_empty _)
  a0 Z i := add_nonneg one_pos.le (div_nonneg (s.ε0 _ _) (s.τ0 _ _).le)
  x0 := le_rfl
  η0 := le_rfl
  ac Z i := by simp [once]
  cm0 := c0
  cm := c1
/-- For each label the start of Sel' has at most 1.03 times the filters of Sel. -/
theorem Hyp.once_le (u : M.U) (φ : σ.Hs) :
    ev ((S.once N hw Brk).H u) (pj ((M.charge N hw Brk).occ u) φ) ≤ 1.03 * ev (S.ops.Fs u) (pj (M.occ u) φ) := by
  have o := s.ok h
  rw [Ops.H, ev_add, show ev ((S.once N hw Brk).E u) _ = 0 from ev_zero _, zero_add, Ops.Fs, Ops.Fs, ev_sum, ev_sum, mul_sum]
  refine sum_le_sum fun i hi => ?_
  have hi := mem_range.1 hi
  rw [ev_smul, ev_smul, mul_left_comm]
  refine mul_le_mul (le_trans (le_add_of_nonneg_right (by split_ifs; exacts [o.x0, le_rfl])) (o.ac _ _)) ?_
    ((Pos.sum _ fun x _ => (Pos.sum _ fun w _ => (S.f x.1).ft_pos _ _).sandwich (pj_proj _).sym).nonneg _) (o.c0 _ _)
  rw [Ops.ev_F, Ops.ev_F, mul_sum]
  refine sum_le_sum fun ⟨z, w⟩ _ => ?_
  by_cases c : M.lvl z = i ∧ M.fst z = u.1
  swap
  · rw [pj_false (p := (M.charge N hw Brk).blk u i (z, w)) fun b k => c (by
      have := (h.shown _ _ _ k.1.1.1 i hi).2
      rw [show M.pt u.1 i b.1 = z from k.2.1] at this; exact this.symm), LinearMap.zero_apply, ev_zero']
    exact mul_nonneg (by norm_num) ((o.pos _ _).nonneg _)
  obtain ⟨rfl, c⟩ := c
  have pb := avg_proj (A := σ.A) z (h.ok_ne u.2.2 (M.lvl z))
  have t := s.τ0 u.2.2 (M.lvl z)
  refine (ev_sum _ _ _).le.trans ((sum_eq_single w (fun w' _ ne => ?_) (by simp)).le.trans ?_)
  · rw [← Frames.ft_Pi _ (pj_proj _), ← Module.End.mul_apply, pj_mul, pj_false (p := fun b => pw N z u.2.2 w' b ∧
      (M.charge N hw Brk).blk u (M.lvl z) (z, w) b) fun b k => ne (k.1.2.symm.trans (c ▸ k.2.2.2)), LinearMap.zero_apply, ev_zero']
  refine ((S.f z).ft_bounds (pj_proj _) pb t (tpar_spec t) _).2.trans (mul_le_mul_of_nonneg_left (le_trans (le_of_eq ?_)
    ((filt_mono (S.f z) (pj_proj _) (pj_proj (pw N z u.2.2 w)) pb (pj_mul_of fun b k => k.1.1) t _).trans
      (s.bounds h z u.2.2 _).1)) (by norm_num))
  rw [Frames.ev_filt _ (pj_proj _) pb t, Frames.ev_filt _ (pj_proj _) pb t]
  simp only [← Module.End.mul_apply, pj_mul]
  congr 2
  exact pj_congr fun b => and_congr_right fun a => ⟨fun k => ⟨⟨⟨k.1.1.1.1, k.1.1.2⟩, k.1.2⟩, ⟨k.2.1.1.1, k.2.1.2⟩, k.2.2⟩,
    fun k => ⟨⟨⟨⟨k.1.1.1, c ▸ a.1.2⟩, k.1.1.2⟩, k.1.2⟩, ⟨⟨k.2.1.1, c ▸ a.1.2⟩, k.2.1.2⟩, k.2.2⟩⟩
end Std

section keys
variable {Key : Type} [Fintype Key] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1)
include π0 π1
/-- The main theorem in terms of the energy on Θ. -/
theorem key_mean_bound_energy {I : Key → Inst σ} {cm : ℕ → ℝ} {Φ : FPar} {r n lb t : ℕ} {η : ℝ} (o : ∀ k, (I k).Ok cm Φ r n t lb η)
    (n0 : 0 < n) {Cf X : ℝ} {Q : EP} (hQ : Q.Hyp) (hν : Q.ν = Φ.ν) (r0 : 0 < r) (c0 : 0 < 1 - Q.e2 - (η + Φ.ζ))
    (Θ : ∀ k, (I k).M.U → Prop) {bad : ∀ k, (I k).M.U → Prop}
    (w : ∀ k u, pj ((I k).M.occ u) (I k).φ ≠ 0 → ¬ bad k u → (I k).M.W u) {Xb : ℝ} (hb : ∑ k, π k * (I k).p (bad k) ≤ Xb)
    (hC : 1 ≤ Q.C) {ω0 : ℝ} (ω : 0 ≤ ω0) (hm : 1 ≤ 2 * ((1 - Q.δ) ^ 2 * (ω0 / n)) * Q.m ^ 2)
    (hδ : 4 * Q.C * Q.m ^ 2 * Q.ν * Q.δ ^ 2 ≤ (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * ω0)
    (c : AdvRun π I Φ lb (fun k => (I k).amp Φ Q n) Cf X) :
    ∑ k, π k * (I k).p (Θ k) ≤ (∑ k, π k * ((I k).P.eng Φ (I k).φ).en (Θ k)) / Q.e1 + ω0
      + (ω0 + (Φ.J / 2 * (lb * Cf) + X + 4 * Q.C * Q.m ^ 2 * Xb) / ((1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C))) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have W0 : (0 : ℝ) < 1 - (3 / 4) ^ Q.C := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have e := fun k => hν ▸ (o k).ops.eng (I k).φ (o k).hyp (o k).fit
  have ν := fun k => hν ▸ (o k).ν_pos r0
  have k := keyed π (fun k => (I k).p (Θ k)) (fun k => (I k).b (Θ k))
    (fun k => ((I k).P.eng Φ (I k).φ).en (Θ k)) (fun k => ((I k).amp Φ Q n).wt 1)
    (fun k => Q.e2 * ((I k).amp Φ Q n).wt 1 + (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * ω0) π0 π1
    (Hash := Φ.J / 2 * (lb * Cf) + X + 4 * Q.C * Q.m ^ 2 * Xb) hQ.e0 ω W0 c0
    (fun k => sum_nonneg fun u _ => by split_ifs; exacts [((o k).ops.H_pos u).nonneg _, le_rfl]) (fun k => (o k).unit ▸ (pj_proj _).le _)
    (fun k => Ops.p_le (P := (I k).P) (Φ := Φ) _ _) (fun k => Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _)
    (fun k => Eng.prior_heavy hQ (ν k) (e k) n1 (o k).wt _ hm) (fun k => le_rfl) (by
      refine le_trans ?_ (add_le_add le_rfl (add_le_add c.hash (mul_le_mul_of_nonneg_left hb (by positivity))))
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [mul_left_comm, ← mul_add, ← mul_add]
      have := Eng.prior_run_bad hQ (ν k) (e k) n1 (o k).wt ((o k).ops.η0.trans (o k).η) (bad k)
        fun u c d => (o k).cover (w k u c d)
      have b : 4 * Q.C * Q.m ^ 2 * (((I k).P.eng Φ (I k).φ).b (bad k) / n) ≤ _ :=
        mul_le_mul_of_nonneg_left ((o k).b_le n0 (bad k)) (by positivity)
      exact mul_le_mul_of_nonneg_left (by simp only [Inst.amp]; linarith) (π0 k))
  rw [add_div (_ + _ * Xb), mul_div_cancel_left₀ _ (mul_pos c0 W0).ne'] at k
  linarith
omit π0 π1
/-- δ₀ + p'_h: what the second use costs. -/
def Num.second (ν : Num) : ℝ := ν.ω0 + (ν.ω0 + (ν.Φ.J / 2 * (ν.lb * ν.Cf) + ν.Xc + 4 * ν.P.C * ν.P.m ^ 2 * ν.Xb)
  / ((1 - ν.P.e2 - (ν.η + ν.Φ.ζ)) * (1 - (3 / 4) ^ ν.P.C)))
variable (π) in
/-- The hypotheses of the main theorem less the entry games and e_Θ. -/
structure Second (ν : Num) (I : Key → Inst σ) (bad : ∀ κ, (I κ).M.U → Prop) : Prop where
  W : ∀ κ u, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ¬ bad κ u → (I κ).M.W u
  hb : ∑ κ, π κ * (I κ).p (bad κ) ≤ ν.Xb
  n0 : 0 < ν.n
  r0 : 0 < ν.r
  par : ν.P.Hyp
  hν : ν.P.ν = ν.Φ.ν
  c0 : 0 < 1 - ν.P.e2 - (ν.η + ν.Φ.ζ)
  hC : 1 ≤ ν.P.C
  ω : 0 ≤ ν.ω0
  hm : 1 ≤ 2 * ((1 - ν.P.δ) ^ 2 * (ν.ω0 / ν.n)) * ν.P.m ^ 2
  hδ : 4 * ν.P.C * ν.P.m ^ 2 * ν.P.ν * ν.P.δ ^ 2 ≤ (1 - ν.P.e2 - (ν.η + ν.Φ.ζ)) * (1 - (3 / 4) ^ ν.P.C) * ν.ω0
  run : AdvRun π I ν.Φ ν.lb (fun κ => (I κ).amp ν.Φ ν.P ν.n) ν.Cf ν.Xc
include π0 π1
/-- One payment, for any two families: the energy of the second on Θ' is at most ρ times the filters of the first
off Θ, plus x, and ρ e₁ ≤ e₁'. -/
theorem once_gen {ν ν' : Num} {I I' : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop} {Θ' bad' : ∀ κ, (I' κ).M.U → Prop}
    (h : Rest π ν I Θ bad) (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η) {B : ℝ} (f1 : ∀ κ, (I κ).P.F1 (I κ).φ ≤ B)
    (h' : Second π ν' I' bad') (o' : ∀ κ, (I' κ).Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) {ρ x : ℝ}
    (he : ρ * ν.P.e1 ≤ ν'.P.e1) (en : ∀ κ, ((I' κ).P.eng ν'.Φ (I' κ).φ).en (Θ' κ)
      ≤ ρ * (∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ)) + x) :
    ∑ κ, π κ * (I κ).p (Θ κ) + ∑ κ, π κ * (I' κ).p (Θ' κ) ≤ ν.from B + x / ν'.P.e1 + ν'.second := by
  have a := key_mean_bound_energy π0 π1 o h.n0 h.par h.hν h.r0 h.c0 Θ h.W h.hb h.hC h.ω h.hm h.hδ h.run
  have a' := key_mean_bound_energy π0 π1 o' h'.n0 h'.par h'.hν h'.r0 h'.c0 Θ' h'.W h'.hb h'.hC h'.ω h'.hm h'.hδ h'.run
  have g := div_le_div_of_nonneg_right (gam_mean' o π0 π1 h.n0 f1 h.entry h.he) h.par.e0.le
  have k : ∀ κ, ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ) / ν.P.e1 + ((I' κ).P.eng ν'.Φ (I' κ).φ).en (Θ' κ) / ν'.P.e1
      ≤ ((I κ).P.Gam (I κ).φ + (I κ).P.eT (I κ).φ (Θ κ)) / ν.P.e1 + x / ν'.P.e1 := fun κ => by
    have z : 0 ≤ ∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ) :=
      sum_nonneg fun u _ => by split_ifs; exacts [le_rfl, ((o κ).ops.Fs_pos u).nonneg _]
    have e : (I κ).P.Gam (I κ).φ + (I κ).P.eT (I κ).φ (Θ κ) = ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ)
        + ∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ) := by
      rw [Ops.Gam, Ops.eT, Eng.en, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun u _ => ?_
      split_ifs
      · rw [add_zero, add_comm]; exact (ev_add _ _ _).symm
      · exact add_comm _ _
    have b := div_le_div_of_nonneg_right (en κ) h'.par.e0.le
    generalize (∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ)) = y at *
    have c : ρ * y / ν'.P.e1 ≤ y / ν.P.e1 := by
      rw [div_le_div_iff₀ h'.par.e0 h.par.e0]; nlinarith [mul_le_mul_of_nonneg_left he z]
    rw [add_div] at b
    rw [e, add_div]; linarith
  have s := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (k κ) (π0 κ)
  simp only [mul_add (π _) (_ / _), sum_add_distrib, ← mul_div_assoc, ← sum_div, ← sum_mul, π1, one_mul] at s
  rw [Num.from, Num.second]
  linarith
end keys

section two
variable {W X Y Pt K Rs Pl Key : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] {pl : X → Pl}
/-- A charge on a use: the predicate N, the hash h_* and Brk of the second use. -/
structure Charge {𝒯 : Two W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} (U : Use 𝒯 pl Γ β) where
  N : Pt → U.M.Lab → B2 W X Y Pt (Vl K k Rs) → Prop
  hw : U.M.Msg → U.M.Dg
  Brk : U.M.U → B2 W X Y Pt (Vl K k Rs) → U.M.Wit → U.M.Msg × U.M.Msg
def Charge.inst {𝒯 : Two W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} {U : Use 𝒯 pl Γ β} (C : Charge U) :
    Inst (sig2 W X Y Pt K Rs k) := ⟨U.M.charge C.N C.hw C.Brk, U.std.once C.N C.hw C.Brk, 𝒯.comp.φ⟩
structure Charge.Ok {𝒯 : Two W X Y Pt (Vl K k Rs)} {Γ : ℕ} {β : Bg} {U : Use 𝒯 pl Γ β} (C : Charge U) (ν : Num) :
    Prop where
  count : ∀ b, (univ.filter fun z => U.M.Sel z (U.M.lab z b) b ∧ C.N z (U.M.lab z b) b).card ≤ ν.n
  cm0 : ∀ i, 0 < ν.cm i
  cm1 : ∀ Z i, 1 + U.M.eps Z i / U.τ Z i ≤ ν.cm i
  η0 : 0 ≤ ν.η
  fit : C.inst.P.Fit ν.Φ ν.cm ν.r ν.t
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)} {ν ν' : Num}
  {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad bad' : ∀ κ, (U κ).M.U → Prop} (h : Full π ν U Θ bad) {C : ∀ κ, Charge (U κ)}
  (c : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r) (ht : ν'.t = ν.t) (hl : ν'.lb = ν.lb)
include h c hr ht hl
theorem Charge.inst_ok (κ : Key) : (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η :=
  ⟨by rw [hr, ht, hl]; exact (h.ok κ).hyp.charge (c κ).count, (h.ok κ).std.once_ok (h.ok κ).hyp (c κ).cm0 (c κ).cm1,
    (c κ).fit, (𝒯 κ).comp.φ_norm, (c κ).η0, fun _ v => absurd rfl v⟩
include π0 π1
/-- One payment: a selected label in Θ, or a charged form. -/
theorem once (h' : Second π ν' (fun κ => (C κ).inst) bad') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.bound (Fintype.card Y) + ν'.second := by
  have a := once_gen π0 π1 h.toRest (fun κ => (h.ok κ).inst) (fun κ => (h.ok κ).F1) h' (Charge.inst_ok h c hr ht hl)
    (Θ' := fun κ u => ¬ Θ κ u) (x := 0) he fun κ => by
      rw [add_zero, mul_sum]
      refine sum_le_sum fun u _ => ?_
      by_cases d : Θ κ u
      · rw [if_neg (not_not.2 d), if_pos d, mul_zero]
      · rw [if_pos d, if_neg d]; exact (h.ok κ).std.once_le (h.ok κ).hyp u _
  rw [zero_div, add_zero, ← sum_add_distrib] at a
  refine le_trans (sum_le_sum fun κ _ => ?_) a
  rw [← mul_add]
  refine mul_le_mul_of_nonneg_left (pj_le_or (fun b ⟨u, x, y⟩ => ?_) _) (π0 κ)
  by_cases d : Θ κ u
  · exact Or.inl ⟨u, d, x⟩
  · exact Or.inr ⟨u, d, ⟨⟨x.1.1, y.resolve_left d⟩, x.1.2⟩, x.2⟩
end two

end QueryEngine
