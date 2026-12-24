import QuantumEngine.CutWithoutUndoing
/-! The main theorem for abstract blocks. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
theorem ex_hom {α : Type} (p : Prog E F α) (f : α → F → ℝ) (hf : ∀ o (a : ℂ) y, f o (a • y) = ‖a‖ ^ 2 * f o y) (a : ℂ) (x : E) :
    p.ex f (a • x) = ‖a‖ ^ 2 * p.ex f x := by simp only [Prog.ex, map_smul, hf, mul_sum]
theorem ev_hom (X : E →ₗ[ℂ] E) (a : ℂ) (x : E) : ev X (a • x) = ‖a‖ ^ 2 * ev X x := by
  rw [ev, ev, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
    Complex.re_ofReal_mul]
/-- ζ₀ + ζ + J(3/4)^R. -/
def UP.acc (P : UP) (t : ℝ) : ℝ := P.μ0 * t + P.J * (2.25 * P.ℓ * P.η + (3 / 4) ^ P.R)
/-- c₀. -/
def EU.c0 (Q : EU) (P : UP) (t : ℝ) : ℝ := 1 - Q.e2 - (2 * Q.η + (3 / 4) ^ P.R) - P.acc t
namespace Eng
variable {U Ω Pl Vv Str Dg O : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  [Fintype O] (M : Eng E F U Ω Pl Vv Str Dg O) (P : UP)
/-- Of M.s u only the supply, the chains and the energy are used. -/
structure OkU (h : ℕ → Str → Dg) (lb : ℕ) (t : ℝ) : Prop where
  par : P.Hyp
  fill : ∀ u, UOk (M.s u).S (M.s u).H P
  chains : ∀ u, (M.s u).S.IsChains (M.s u).ch h lb
  t0 : 0 ≤ t
  opens : ∀ u, ∀ ω ∈ (M.s u).S.s, (((M.s u).S.opens ω).card : ℝ) ≤ t
  mem : ∀ u, M.ψ u ∈ M.𝒦 u
  invH : ∀ u, ∀ v ∈ M.𝒦 u, (M.s u).H v ∈ M.𝒦 u
  invV : ∀ u, ∀ ω ∈ (M.s u).S.s, ∀ v ∈ M.𝒦 u, (M.s u).S.Vc ω v ∈ M.𝒦 u
  orth : Orth M.Fd
/-- A test vector for ψ_u. -/
def Start (lam γ : ℝ) (u : U) : Prop := ∃ Ξ : E, ‖M.ψ u‖ ^ 2 ≤ (⟪Ξ, M.ψ u⟫_ℂ).re ∧
  ev (M.s u).H Ξ + (lam - P.e0) * ‖Ξ‖ ^ 2 ≤ lam * ‖M.ψ u‖ ^ 2 + γ
def fillV (u : U) : Prog E E (Bx Pl Vv) := fillU (M.s u).S (M.s u).H P P.J P.μ0 fun _ => none
variable (p₀ : Prog G E U)
def gameV (j l : ℕ) : Game G (Reg (Bx Pl Vv) F) Str Dg :=
  p₀.bind fun u => gameU (M.s u).S (M.s u).ch (M.s u).H P l j P.μ0 fun _ => none
def findV : Prog G E (U × Bx Pl Vv × O) :=
  p₀.bind fun u => (M.fillV P u).bind fun tb => Prog.meas (fun o => (u, tb, o)) M.Fd
-- 5 / 3 / 1.0274 < 1.63 is the constant of Section S4, where 1.0274 bounds coth²(5/2).
def hashV (lb : ℕ) (φ : G) : ℝ := 5 / 3 / 1.0274 * ∑ j ∈ range P.J, ∑ l ∈ range lb, (M.gameV P p₀ j l).diff φ
  + (M.findV P p₀).pr (fun o => M.Co o.1 o.2.1 o.2.2) φ
variable (Q : EU) (n : ℝ)
/-- The flagged part of the start after Cut; Amp towards it; then Dephase and the measurement of the label. -/
def keptV : Reg (Fin Q.n) (Reg Bool (Reg U E)) := Q.kept (rlz (M.X P.ν)).1 (rlz (M.X P.ν)).2 (M.Ψ n)
def ampV : Prog ℂ (Reg (Fin Q.n) (Reg Bool (Reg U E))) Unit :=
  Q.amp (rlz (M.X P.ν)).1 (rlz (M.X P.ν)).2 (M.Ψ n) ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)
def backV (q : Prog ℂ (Reg (Fin Q.n) (Reg Bool (Reg U E))) Unit) : Prog ℂ E U :=
  lab (q.bind fun _ => Q.back P (rlz (M.X P.ν)).1 (rlz (M.X P.ν)).2)
def priorV : Prog ℂ E U := M.backV P Q (M.ampV P Q n)
/-- One copy of the state: no Amp. -/
def priorOneCopy : Prog ℂ E U := M.backV P Q (Prog.one () (ket (M.keptV P Q n)))
variable {M P p₀ Q n} {h : ℕ → Str → Dg} {lb : ℕ} {t : ℝ} (o : M.OkU P h lb t)
include o
theorem OkU.ν0 : 0 < P.ν := by linarith [o.par.deph.ν2]
theorem OkU.acc0 : 0 ≤ P.acc t := by
  have := o.par.η0; have := o.par.ℓ1; have := o.t0
  have : 0 < P.μ0 := by linarith [o.par.ημ]
  unfold UP.acc; positivity
theorem OkU.valid (hp : ∀ x, p₀.wt x ≤ ‖x‖ ^ 2) (j l : ℕ) : (M.gameV P p₀ j l).Valid (h l) :=
  Game.Valid.after p₀ hp fun u => (o.fill u).valid (o.chains u) l j _ _ (o.fill u).μ0
theorem OkU.find_wt (x : G) : (M.findV P p₀).wt x ≤ p₀.wt x := by
  simp only [findV, Prog.wt, Prog.ex_bind, Prog.ex_meas]
  exact Prog.ex_mono _ _ fun k => le_trans (Prog.ex_mono _ _ fun a => o.orth.sum_le _ _) ((o.fill _).wt _ _ _ _ (o.fill (p₀.out k)).μ0)
theorem OkU.run (φ : G) (bad : U → Prop)
    (on : ∀ k, p₀.K k φ ≠ 0 → p₀.K k φ ∈ M.𝒦 (p₀.out k) ∧ (¬ bad (p₀.out k) → M.Cover 0 (p₀.out k))) :
    p₀.wt φ ≤ p₀.ex (fun u x => ev (M.s u).H x) φ + P.acc t * p₀.wt φ + M.hashV P p₀ lb φ + p₀.pr bad φ := by
  simp only [hashV, gameV, findV, Game.diff_after, Prog.pr, Prog.wt, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_sum,
    ← Prog.ex_cmul, ← Prog.ex_plus]
  refine Prog.ex_mono _ _ fun k => ?_
  have hx := on k
  generalize p₀.K k φ = x at *
  generalize p₀.out k = u at *
  have f := (o.fill u).spec (o.chains u) o.t0 (o.opens u)
  have b := f.bound x
  change (_ - (M.fillV P u).wt x) + (M.fillV P u).ex (fun tb y => ev ((M.s u).after tb) y) x ≤ _ + P.acc t * _ + _ at b
  split_ifs with d
  · have k1 : (M.fillV P u).wt x ≤ ‖x‖ ^ 2 := (o.fill u).wt _ _ _ _ (o.fill u).μ0
    have k2 : 0 ≤ (M.fillV P u).ex (fun tb y => ev ((M.s u).after tb) y) x := Prog.ex_nonneg _ _ fun tb y => by
      rw [FillIn.after, add_sub_assoc, ← (M.s u).S.pen_top 1 tb le_rfl]
      exact ((o.fill u).pos.add ((M.s u).S.pen_pos 1 tb one_pos.le)).nonneg y
    have k3 : 0 ≤ (M.fillV P u).ex (fun tb y => ∑ o, if M.Co u tb o then ‖M.Fd o y‖ ^ 2 else 0) x :=
      Prog.ex_nonneg _ _ fun tb y => sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith
  have k : (M.fillV P u).wt x ≤ (M.fillV P u).ex (fun tb y => ev ((M.s u).after tb) y
      + (∑ o, if M.Co u tb o then ‖M.Fd o y‖ ^ 2 else 0)) x := Prog.ex_mono _ _ fun a => by
    by_cases y0 : (M.fillV P u).K a x = 0
    · simp [y0]
    obtain ⟨m, c⟩ := hx fun z => y0 (by rw [z, map_zero])
    have i := (o.fill u).inv (o.invH u) (o.invV u) _ _ _ (o.fill u).μ0 a x m
    exact (c d _ (i.2 (fun _ _ e => by simp at e) y0) _ i.1).trans_eq (by rw [zero_mul, add_zero]; rfl)
  rw [Prog.ex_plus] at k
  linarith
theorem OkU.rlz : (rlz (M.X P.ν)).1† ∘ₗ (rlz (M.X P.ν)).1 = 1 ∧ Proj (rlz (M.X P.ν)).2 ∧
    (rlz (M.X P.ν)).1† ∘ₗ (rlz (M.X P.ν)).2 ∘ₗ (rlz (M.X P.ν)).1 = M.X P.ν ∧
    ∀ v, P.e0 * ‖v‖ ^ 2 ≤ P.ν * ev ((rlz (M.X P.ν)).1† ∘ₗ (rlz (M.X P.ν)).2 ∘ₗ (rlz (M.X P.ν)).1) v := by
  have ν0 := o.ν0
  obtain ⟨a, b, c⟩ := rlz_spec (X := M.X P.ν) ⟨blk_sym fun u => sym_rsmul (o.fill u).pos.sym _, fun x => by
    rw [X, ev_blk]; exact sum_nonneg fun u _ => ((o.fill u).pos.smul (by positivity)).nonneg _⟩ fun x => by
    rw [X, ev_blk, ev_one, reg_norm]
    refine sum_le_sum fun u _ => ?_
    rw [ev_smul, inv_mul_le_iff₀ ν0]
    exact ((o.fill u).le _).trans (mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _))
  refine ⟨a, b, c, fun v => ?_⟩
  rw [c, ← ev_smul, ev_X ν0, reg_norm, mul_sum]
  exact sum_le_sum fun u _ => (o.fill u).lo _
variable (hQ : Q.Hyp P) (hn : 0 < n)
include hQ hn
/-- The test vector and Cut: the flagged weight. -/
theorem OkU.low (Θ : U → Prop) (γ : U → ℝ) (st : ∀ u, Θ u → M.Start P Q.lam (γ u) u) :
    (1 - Q.δ) * ((M.b Θ - (∑ u, if Θ u then γ u else 0) / Q.e) / (n * (1 + Q.e / Q.lam))) ≤ ‖M.keptV P Q n‖ ^ 2 := by
  obtain ⟨a, b, c, lo⟩ := o.rlz
  obtain ⟨t1, t2, t3, -⟩ := Th_facts (M := M) Θ o.ν0 hn.le
  choose! Ξ h1 h2 using st
  have s : ((√n)⁻¹) ^ 2 = n⁻¹ := by rw [inv_pow, Real.sq_sqrt hn.le]
  have k := EU.kept_low (ψ := M.Ψ n) hQ a b lo t1 (by rw [c]; exact t2)
    (WithLp.toLp 2 fun u => if Θ u then (((√n)⁻¹ : ℝ) : ℂ) • Ξ u else 0) (γ := (∑ u, if Θ u then γ u else 0) / n) (by
      rw [reg_norm, PiLp.inner_apply, Complex.re_sum]
      refine sum_le_sum fun u _ => ?_
      simp only [Th, blk_ap, Ψ]
      split_ifs with k
      · rw [Module.End.one_apply, nsmul, re_smul_left, re_smul_right, ← mul_assoc, ← sq]
        exact mul_le_mul_of_nonneg_left (h1 u k) (sq_nonneg _)
      · simp) (by
      rw [c, ← ev_smul, ev_X o.ν0, reg_norm, reg_norm, mul_sum, mul_sum, sum_div, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun u _ => ?_
      simp only [Th, blk_ap, Ψ]
      split_ifs with k
      · rw [Module.End.one_apply, nsmul, nsmul, ev_vsmul, s, div_eq_inv_mul]
        linarith [mul_le_mul_of_nonneg_left (h2 u k) (inv_pos.2 hn).le]
      · simp)
  rw [t3, div_right_comm, ← sub_div, div_div] at k
  exact k
variable (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n)
include w
theorem OkU.after {q : Prog ℂ (Reg (Fin Q.n) (Reg Bool (Reg U E))) Unit} {g : ℝ} (g0 : 0 ≤ g)
    (out : ∀ k c, ∃ a : ℂ, q.K k c = Q.kept (QuantumRewinding.rlz (M.X P.ν)).1 (QuantumRewinding.rlz (M.X P.ν)).2 (a • M.Ψ n))
    (ex : ∀ f : _ → ℝ, (∀ (a : ℂ) x, f (a • x) = ‖a‖ ^ 2 * f x) → ∀ c,
      q.ex (fun _ x => f x) c = ‖c‖ ^ 2 * (g * f (M.keptV P Q n))) :
    (∀ c, (M.backV P Q q).wt c ≤ ‖c‖ ^ 2 * (g * ‖M.keptV P Q n‖ ^ 2)) ∧ ∀ bad : U → Prop, (∀ u, M.ψ u ≠ 0 → ¬ bad u → M.Cover 0 u) →
      Q.c0 P t * (g * ‖M.keptV P Q n‖ ^ 2) ≤ M.hashV P (M.backV P Q q) lb 1 + g * (M.b bad / n + Q.δ) := by
  obtain ⟨a, b, c, lo⟩ := o.rlz
  obtain ⟨i, s'⟩ := EU.back_spec hQ a b lo
  have s := s' (M.Ψ n)
  have e1 : ∀ c, (M.backV P Q q).wt c = ‖c‖ ^ 2 * (g * (Q.back P (QuantumRewinding.rlz (M.X P.ν)).1 (QuantumRewinding.rlz (M.X P.ν)).2).wt (M.keptV P Q n)) :=
    fun c => by
      rw [backV, lab_wt, Prog.wt, Prog.ex_bind]
      exact ex _ (ex_hom _ _ fun _ a x => by rw [norm_smul, mul_pow]) c
  have s1 := mul_le_mul_of_nonneg_left s.1 g0
  refine ⟨fun c => (e1 c).trans_le (mul_le_mul_of_nonneg_left s1 (sq_nonneg _)), fun bad hc => ?_⟩
  have e3 : (M.backV P Q q).pr bad 1 ≤ g * (M.b bad / n) := by
    obtain ⟨t1, t2, t3, -⟩ := Th_facts (M := M) bad o.ν0 hn.le
    have e : (M.backV P Q q).pr bad 1 = q.ex (fun _ x => (Q.back P (QuantumRewinding.rlz (M.X P.ν)).1 (QuantumRewinding.rlz (M.X P.ν)).2).ex
        (fun _ y => ‖Th bad y‖ ^ 2) x) 1 := by
      simp only [backV, lab, Prog.pr, Prog.ex_bind, Prog.ex_meas]
      congr 1; funext _ x; congr 1; funext _ y
      rw [reg_norm]
      exact sum_congr rfl fun u _ => by rw [Th, blk_ap]; split_ifs; exacts [rfl, by simp]
    rw [e, ex _ (ex_hom _ _ fun _ a x => by rw [map_smul, norm_smul, mul_pow]), norm_one, one_pow, one_mul, ← t3]
    refine mul_le_mul_of_nonneg_left (le_trans (le_of_eq (sum_congr rfl fun k _ => ?_)) ((s' (Th bad (M.Ψ n))).1.trans
      (((flag_proj _ _).le _).trans_eq (EU.est_norm hQ a b _)))) g0
    have i1 := i (LinearMap.eqLocus (Th bad) 1) (fun v hv => by
      rw [c]; exact (LinearMap.congr_fun t2 v).trans (congrArg (M.X P.ν) hv)) k _ (t1.ap (M.Ψ n))
    have i2 := i (LinearMap.ker (Th bad)) (fun v hv => by
      rw [c]; exact (LinearMap.congr_fun t2 v).trans ((congrArg (M.X P.ν) hv).trans (map_zero _))) k (M.Ψ n - Th bad (M.Ψ n))
      (by rw [LinearMap.mem_ker, map_sub, t1.ap, sub_self])
    rw [LinearMap.mem_ker, map_sub, map_sub, map_sub, sub_eq_zero] at i2
    exact congrArg (‖·‖ ^ 2) (i2.trans i1)
  have r := o.run (p₀ := M.backV P Q q) 1 bad fun k ne => by
    obtain ⟨a, e⟩ := out k.1.1 1
    have m := i M.live (fun v hv u => by
      rw [c]; exact ⟨(M.𝒦 u).smul_mem _ (o.invH u _ (hv u).1), fun z => by simp [X, (hv u).2 z]⟩) k.1.2 _
      (M.live.smul_mem a (show M.Ψ n ∈ M.live from fun u => ⟨(M.𝒦 u).smul_mem _ (o.mem u), fun z => by simp [Ψ, z]⟩)) k.2
    rw [← e] at m
    exact ⟨m.1, hc _ fun z => ne (m.2 z)⟩
  have e2 : (M.backV P Q q).ex (fun u x => ev (M.s u).H x) 1 = g * (Q.back P (QuantumRewinding.rlz (M.X P.ν)).1 (QuantumRewinding.rlz (M.X P.ν)).2).ex
      (fun _ y => ev ((P.ν : ℂ) • M.X P.ν) y) (M.keptV P Q n) := by
    rw [backV, lab_en o.ν0, Prog.ex_bind]
    exact (ex _ (ex_hom _ _ fun _ => ev_hom _) 1).trans (by rw [norm_one, one_pow, one_mul])
  rw [e1, e2, norm_one, one_pow, one_mul] at r
  rw [c] at s
  have s2 := mul_le_mul_of_nonneg_left s.2 g0
  have s3 := mul_le_mul_of_nonneg_left s1 o.acc0
  have s4 := mul_le_of_le_one_right (mul_nonneg g0 (show 0 ≤ Q.δ from le_trans (by positivity) hQ.err))
    (show ‖M.Ψ n‖ ^ 2 ≤ 1 by rwa [Ψ_norm hn.le, div_le_one hn])
  rw [EU.c0]
  simp only [keptV] at r ⊢
  linarith
theorem OkU.kept_le : ‖M.keptV P Q n‖ ^ 2 ≤ 1 := EU.kept_le hQ o.rlz.1 o.rlz.2.1 (unit hn w)
theorem OkU.amp_wt : (M.ampV P Q n).wt 1 = gain Q.m (‖M.keptV P Q n‖ ^ 2) Q.C * ‖M.keptV P Q n‖ ^ 2 :=
  (EU.amp_ex hQ o.rlz.1 o.rlz.2.1 (unit hn w) (fun x => ‖x‖ ^ 2) (fun a x => by rw [norm_smul, mul_pow]) 1).trans
    (by rw [norm_one, one_pow, one_mul]; rfl)
/-- One key: the entry is a program, and the weight W of Amp obeys c₀W ≤ hash + cap (δ_W + δ), cap ≥ W/σ. -/
theorem OkU.prior {cap : ℝ} (c0 : 0 ≤ cap) (hc : 0 < ‖M.keptV P Q n‖ ^ 2 → gain Q.m (‖M.keptV P Q n‖ ^ 2) Q.C ≤ cap) :
    (∀ c, (M.priorV P Q n).wt c ≤ ‖c‖ ^ 2) ∧ ∀ bad : U → Prop, (∀ u, M.ψ u ≠ 0 → ¬ bad u → M.Cover 0 u) →
    Q.c0 P t * (M.ampV P Q n).wt 1 ≤ M.hashV P (M.priorV P Q n) lb 1 + cap * (M.b bad / n + Q.δ) := by
  have l := o.kept_le hQ hn w
  have δ0 : 0 ≤ Q.δ := le_trans (by positivity) hQ.err
  have k := o.after hQ hn w (q := M.ampV P Q n) (g := min (gain Q.m (‖M.keptV P Q n‖ ^ 2) Q.C) cap)
    (le_min (gain_nonneg hQ.m0 (sq_nonneg _) l _) c0) (EU.amp_out hQ o.rlz.1 o.rlz.2.1 (unit hn w))
    fun f hf c => (EU.amp_ex hQ o.rlz.1 o.rlz.2.1 (unit hn w) f hf c).trans (by
      change _ * (gain Q.m (‖M.keptV P Q n‖ ^ 2) Q.C * f (M.keptV P Q n)) = _
      by_cases z : M.keptV P Q n = 0
      · rw [show f (M.keptV P Q n) = 0 by simpa [z] using hf 0 0]; simp
      · rw [min_eq_left (hc (by positivity))])
  have e : min (gain Q.m (‖M.keptV P Q n‖ ^ 2) Q.C) cap * ‖M.keptV P Q n‖ ^ 2
      = gain Q.m (‖M.keptV P Q n‖ ^ 2) Q.C * ‖M.keptV P Q n‖ ^ 2 := by
    by_cases z : M.keptV P Q n = 0
    · simp [z]
    · rw [min_eq_left (hc (by positivity))]
  rw [e] at k
  rw [o.amp_wt hQ hn w]
  exact ⟨fun c => (k.1 c).trans (mul_le_of_le_one_right (sq_nonneg _) (gain_one hQ.m0 (sq_nonneg _) l _)),
    fun bad hb => (k.2 bad hb).trans (add_le_add le_rfl (mul_le_mul_of_nonneg_right (min_le_right _ _)
      (add_nonneg (div_nonneg (sum_nonneg fun _ _ => by split_ifs <;> positivity) hn.le) δ0)))⟩
theorem OkU.prior1 : (∀ c, (M.priorOneCopy P Q n).wt c ≤ ‖c‖ ^ 2) ∧ ∀ bad : U → Prop, (∀ u, M.ψ u ≠ 0 → ¬ bad u → M.Cover 0 u) →
    Q.c0 P t * ‖M.keptV P Q n‖ ^ 2 ≤ M.hashV P (M.priorOneCopy P Q n) lb 1 + (M.b bad / n + Q.δ) := by
  have k := o.after hQ hn w (q := Prog.one () (ket (M.keptV P Q n))) one_pos.le (fun _ c => ⟨c, (map_smul _ _ _).symm⟩)
    fun f hf c => by rw [Prog.ex_one, ket_ap, hf, one_mul]
  simp only [one_mul] at k
  exact ⟨fun c => (k.1 c).trans (mul_le_of_le_one_right (sq_nonneg _) (o.kept_le hQ hn w)), k.2⟩
end Eng

end QueryEngine
