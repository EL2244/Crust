import QuantumEngine.CentredParameters
import QuantumEngine.LinearAmpTheorem
/-! The one-use bound, linear form, with the centred Fill. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
section eng
variable {U Ω Pl Vv Str Dg O : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  [Fintype O]
/-- Fill and its games, with the powers of Dephase centred at n/2. -/
def fillC (s : FillIn E F Ω Pl Vv Str Dg) : Prog E E (Bx Pl Vv) :=
  s.S.fill s.H s.ν (dpC (s.n / 2) s.n s.C) s.J (s.ζ / (2 * s.N')) fun _ => none
def gameF (s : FillIn E F Ω Pl Vv Str Dg) (j l : ℕ) : Game E (Reg (Bx Pl Vv) F) Str Dg :=
  if j < s.J then s.S.game s.ch s.H s.ν (s.ζ / (4 * s.J * s.N)) (dpC (s.n / 2) s.n s.C) l j (s.ζ / (2 * s.N')) fun _ => none
  else Prog.stop
namespace Eng
variable (M : Eng E F U Ω Pl Vv Str Dg O) (p₀ : Prog G E U)
/-- The game of epoch j and link l, after p₀. -/
def gameC (j l : ℕ) : Game G (Reg (Bx Pl Vv) F) Str Dg := p₀.bind fun u => gameF (M.s u) j l
/-- p₀, Fill and the last measurement. -/
def findC : Prog G E (U × Bx Pl Vv × O) :=
  p₀.bind fun u => (fillC (M.s u)).bind fun tb => Prog.meas (fun o => (u, tb, o)) M.Fd
/-- The signed hash terms of the run after p₀. -/
def hashC (lb J : ℕ) (φ : G) : ℝ := 6 / 14.21 * ∑ j ∈ range J, ∑ l ∈ range lb, (M.gameC p₀ j l).diff φ
  + (M.findC p₀).pr (fun o => M.Co o.1 o.2.1 o.2.2) φ
variable {M p₀} {h : ℕ → Str → Dg} {lb J : ℕ} {ν ζ η : ℝ} (o : M.Ok h lb J ν ζ)
include o
theorem gameC_valid (hp : ∀ x, p₀.wt x ≤ ‖x‖ ^ 2) (j l : ℕ) : (M.gameC p₀ j l).Valid (h l) :=
  Game.Valid.after p₀ hp fun u => by
    rw [gameF]; split_ifs; exacts [(fill_centre (o.fill u) _).2 j l, Game.valid_stop _]
theorem specC (u : U) : FillSpec (M.s u).H (M.s u).S.Vc (M.s u).S.s (M.s u).S.full (M.s u).ζ (fillC (M.s u)) fun x =>
    6 / 14.21 * ∑ j ∈ range J, ∑ l ∈ range lb, Game.diff (gameF (M.s u) j l) x := by
  convert (fill_centre (o.fill u) ((M.s u).n / 2)).1 using 3 with x
  · rfl
  rw [← Finset.sum_subset (range_subset_range.2 (o.J u)) fun j _ hj => by
    simp [gameF, mt mem_range.2 hj, Game.diff_stop]]
  exact Finset.sum_congr rfl fun j hj => by simp only [gameF, if_pos (mem_range.1 hj)]
theorem find_wtC (x : G) : (M.findC p₀).wt x ≤ p₀.wt x := by
  simp only [findC, Prog.wt, Prog.ex_bind, Prog.ex_meas]
  exact Prog.ex_mono _ _ fun k => le_trans (Prog.ex_mono _ _ fun a => o.orth.sum_le _ _) ((specC o _).wt_le _)
/-- The run after any program: the weight of covered labels is paid by energy, accuracy and hash terms. -/
theorem runC (η0 : 0 ≤ η) {cov : U → Prop} (hc : ∀ u, cov u → M.Cover η u) (φ : G)
    (on : ∀ k, p₀.K k φ ∈ M.𝒦 (p₀.out k)) :
    p₀.pr cov φ ≤ p₀.ex (fun u x => ev (M.s u).H x) φ + ζ * p₀.wt φ + η * p₀.pr cov φ + M.hashC p₀ lb J φ := by
  simp only [hashC, gameC, findC, Game.diff_after, Prog.pr, Prog.wt, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_sum,
    ← Prog.ex_cmul, ← Prog.ex_plus]
  refine Prog.ex_mono _ _ fun k => ?_
  have hx := on k
  generalize p₀.K k φ = x at *
  generalize p₀.out k = u at *
  have f := specC o u
  have b := f.bound x
  have w := f.wt_le x
  have z := mul_le_mul_of_nonneg_right (o.ζ u) (sq_nonneg ‖x‖)
  change _ + (fillC (M.s u)).ex (fun tb y => ev ((M.s u).after tb) y) x ≤ _ at b
  split_ifs with c
  · have k : (fillC (M.s u)).wt x ≤ (fillC (M.s u)).ex (fun tb y => ev ((M.s u).after tb) y
        + (∑ o, if M.Co u tb o then ‖M.Fd o y‖ ^ 2 else 0) + η * ‖y‖ ^ 2) x := Prog.ex_mono _ _ fun a => by
      by_cases y0 : (fillC (M.s u)).K a x = 0
      · simp [y0]
      exact hc u c _ (((M.s u).S.fill_inv (o.fill u).pos (o.fill u).par.ν0 (o.fill u).le (dpC_ok (o.fill u).par.two _ _)
        (by positivity) (Supply.window_ok (o.fill u).par) (𝒦 := ⊤) (fun _ _ => trivial) (fun _ _ _ _ => trivial) _ _ _
        (div_pos (o.fill u).par.ζ0 (by linarith [(o.fill u).par.N1])) a x trivial).2 (fun _ _ e => by cases e) y0) _
        (f.inv _ (o.invH u) (o.invV u) a x hx)
    rw [Prog.ex_plus, Prog.ex_plus, Prog.ex_cmul] at k
    have := mul_le_mul_of_nonneg_left w η0
    simp only [Prog.wt] at *
    linarith
  · have a1 : 0 ≤ (fillC (M.s u)).ex (fun tb y => ev ((M.s u).after tb) y) x := Prog.ex_nonneg _ _ fun tb y => by
      have := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset ((M.s u).S.full tb) (M.s u).S.s)
        fun ω _ _ => ((M.s u).S.Vc_pos ω).nonneg y
      rw [FillIn.after, ev_sub, ev_add, ev_sum, ev_sum]
      linarith [(o.fill u).pos.nonneg y]
    have a2 : 0 ≤ (fillC (M.s u)).ex (fun tb y => ∑ o, if M.Co u tb o then ‖M.Fd o y‖ ^ 2 else 0) x :=
      Prog.ex_nonneg _ _ fun tb y => sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith
end Eng
variable {M : Eng E F U Ω Pl Vv Str Dg O} {h : ℕ → Str → Dg}
  {lb J : ℕ} {ζ η n y α : ℝ} {P : EP} (hP : P.Hyp) (hν : 0 < P.ν) (o : M.Ok h lb J P.ν ζ) (hn : 0 < n)
  (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) (e : α * y = (4 * P.m ^ 2 - 1) / 3)
include hP hν o hn w e
/-- One key: there is s ≥ 0 (the weight after Cut) that bounds b from above and is bounded by the hash terms. -/
theorem Eng.linC (y0 : 0 < y) (a1 : α ≤ 1 / 4) (η0 : 0 ≤ η) (c0 : 0 ≤ 1 - P.e2 - (η + ζ)) (Θ bad : U → Prop)
    (hc : ∀ u, M.ψ u ≠ 0 → ¬ bad u → M.Cover η u) : ∃ s, 0 ≤ s ∧ (1 - P.δ) ^ 2 * (M.b Θ - M.en Θ / P.e1) ≤ n * s ∧
    (1 - P.e2 - (η + ζ)) * (1 - (1 - α * (1 - 1.1 * α)) ^ P.C) * min 1 (y * s)
      ≤ M.hashC (M.prior P n) lb J 1 + P.C * (α * y) * (M.b bad / n + P.ν * P.δ ^ 2) := by
  obtain ⟨a, b, c⟩ := rlz_spec (Eng.X_eff o hν).1 (Eng.X_eff o hν).2
  obtain ⟨t1, t2, t3, t4⟩ := Eng.Th_facts (M := M) Θ hν hn.le
  obtain ⟨-, s2, s3, -⟩ := Eng.Th_facts (M := M) bad hν hn.le
  have k := EP.cut_weight hP a b t1 (by rw [c]; exact t2) (M.Ψ n)
  rw [c, t3, t4, div_right_comm, ← sub_div, ← mul_div_assoc, div_le_iff₀' hn] at k
  refine ⟨_, sq_nonneg _, k, ?_⟩
  have g := gain_conc hP.m0 (EP.cut_le hP a b (Eng.unit hn w)) e P.C (sq_nonneg _) y0 a1
  have g' := EP.entry_wt_eq hP a b (Eng.unit hn w) 1
  rw [norm_one, one_pow, one_mul, ← Eng.lab_wt] at g'
  rw [← g'] at g
  rw [mul_assoc]
  refine (mul_le_mul_of_nonneg_left g c0).trans ?_
  change _ * (M.prior P n).wt 1 ≤ _
  have e' : (M.prior P n).pr bad 1 = (P.entry (rlz (M.X P.ν)).1 (rlz (M.X P.ν)).2 (M.Ψ n)
      ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)).ex (fun _ x => ‖Eng.Th bad x‖ ^ 2) 1 := by
    simp only [Eng.prior, Eng.lab, Prog.pr, Prog.ex_bind, Prog.ex_meas]
    congr 1; funext _ x
    rw [reg_norm]
    exact sum_congr rfl fun u _ => by rw [Eng.Th, blk_ap]; split_ifs; exacts [rfl, by simp]
  have on := fun k => EP.entry_inv hP a b (Eng.unit hn w) M.live (by rw [c]; exact Eng.live_X o) (Eng.live_Ψ o n) k 1
  have r := Eng.runC o (p₀ := M.prior P n) η0 (cov := fun u => M.ψ u ≠ 0 ∧ ¬ bad u) (fun u k => hc u k.1 k.2) 1
    fun k => (on k.1 k.2).1
  have s : (M.prior P n).wt 1 = (M.prior P n).pr (fun u => M.ψ u ≠ 0 ∧ ¬ bad u) 1 + (M.prior P n).pr bad 1 := by
    rw [Prog.pr, Prog.pr, ← Prog.ex_plus]
    refine sum_congr rfl fun k _ => ?_
    by_cases c : M.ψ ((M.prior P n).out k) = 0
    · rw [show (M.prior P n).K k 1 = 0 from (on k.1 k.2).2 c]; simp
    · by_cases d : bad ((M.prior P n).out k) <;> simp [c, d]
  obtain ⟨p, q⟩ := EP.entry_lin hP e a b (Eng.unit hn w) (Θ := Eng.Th bad) (by rw [c]; exact s2)
  rw [← e', s3] at p
  rw [c, ← Eng.lab_en hν, ← Eng.lab_wt] at q
  have z := mul_nonneg η0 (show 0 ≤ (M.prior P n).pr bad 1 from Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)
  change (M.prior P n).ex _ 1 ≤ P.e2 * (M.prior P n).wt 1 + _ at q
  rw [s] at q r ⊢
  linarith
end eng

variable {σ : Sig} {Key : Type} [Fintype Key]
section adv
variable (π : Key → ℝ) (I : Key → Inst σ) (Φ : FPar) (lb : ℕ)
structure AdvRunCen (p₀ : ∀ k, Prog ℂ σ.Hs (I k).M.U) (Cf X : ℝ) : Prop where
  fill : |∑ k, π k * (grid Φ.J lb (((I k).P.eng Φ (I k).φ).gameC (p₀ k))).diff 1| ≤ Cf
  find : ∑ k, π k * (((I k).P.eng Φ (I k).φ).findC (p₀ k)).pr
    (fun o => (I k).M.CoT o.1 o.2.1 o.2.2 ∨ (I k).M.CoB o.1 o.2.1 o.2.2) 1 ≤ X
variable {π I Φ lb}
theorem AdvRunCen.hash {p₀ : ∀ k, Prog ℂ σ.Hs (I k).M.U} {Cf X : ℝ} (a : AdvRunCen π I Φ lb p₀ Cf X) :
    ∑ k, π k * ((I k).P.eng Φ (I k).φ).hashC (p₀ k) lb Φ.J 1 ≤ Φ.J / 2 * (lb * Cf) + X := by
  obtain ⟨b1, b2⟩ := mean_grid (J := Φ.J) (lb := lb) a.fill
  have c : ∑ k, π k * (((I k).P.eng Φ (I k).φ).findC (p₀ k)).pr
    (fun o => ((I k).P.eng Φ (I k).φ).Co o.1 o.2.1 o.2.2) 1 ≤ X := a.find
  simp only [Eng.hashC, grid_diff, mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum]
  linarith
theorem Inst.Ok.afterC {I : Inst σ} {cm : ℕ → ℝ} {r n t : ℕ} {η : ℝ} (o : I.Ok cm Φ r n t lb η) {p₀ : Prog ℂ σ.Hs I.M.U}
    (hp : ∀ c, p₀.wt c ≤ ‖c‖ ^ 2) : (grid Φ.J lb ((I.P.eng Φ I.φ).gameC p₀)).Valid I.M.h ∧
      ∀ c, ((I.P.eng Φ I.φ).findC p₀).wt c ≤ ‖c‖ ^ 2 :=
  ⟨grid_valid (Eng.gameC_valid (o.ops.eng _ o.hyp o.fit) hp), fun c => (Eng.find_wtC (o.ops.eng _ o.hyp o.fit) c).trans (hp c)⟩
end adv
structure SecondCen (π : Key → ℝ) (ν : Num) (y : ℝ) (I : Key → Inst σ) (bad : ∀ κ, (I κ).M.U → Prop) : Prop where
  W : ∀ κ u, pj ((I κ).M.occ u) (I κ).φ ≠ 0 → ¬ bad κ u → (I κ).M.W u
  hb : ∑ κ, π κ * ((I κ).b (bad κ) / ν.n) ≤ ν.Xb
  n0 : 0 < ν.n
  r0 : 0 < ν.r
  par : ν.P.Hyp
  δ1 : ν.P.δ < 1
  hν : ν.P.ν = ν.Φ.ν
  c0 : 0 < 1 - ν.P.e2 - (ν.η + ν.Φ.ζ)
  hC : 1 ≤ ν.P.C
  hy : ν.n ≤ y
  a1 : ν.a y ≤ 1 / 4
  run : AdvRunCen π I ν.Φ ν.lb (fun κ => (I κ).amp ν.Φ ν.P ν.n) ν.Cf ν.Xc
/-- With the entry games and e_Θ. -/
structure RestCen (π : Key → ℝ) (ν : Num) (y : ℝ) (I : Key → Inst σ) (Θ bad : ∀ κ, (I κ).M.U → Prop) : Prop
    extends SecondCen π ν y I bad where
  he : ∑ κ, π κ * (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.eT
  entry : AdvIn π I ν.cm ν.r ν.n ν.Cd ν.Ch
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : Num} {y : ℝ}
section gen
variable {I : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop} (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η)
include π0 π1 o
theorem SecondCen.core (h : SecondCen π ν y I bad) (Θ : ∀ κ, (I κ).M.U → Prop) : ∃ s : Key → ℝ, (∀ κ, 0 ≤ s κ ∧
    (1 - ν.P.δ) ^ 2 * ((I κ).b (Θ κ) - ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ) / ν.P.e1) ≤ ν.n * s κ) ∧
    ∑ κ, π κ * min 1 (y * s κ) ≤ ν.ph y := by
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have y0 := n1.trans_le h.hy
  have m1 : (1 : ℝ) ≤ ν.P.m := by exact_mod_cast h.par.m0
  have a0 : 0 < ν.a y := div_pos (by nlinarith) (by positivity)
  have a1 := h.a1
  choose s s0 s1 s2 using fun κ => Eng.linC h.par (h.hν ▸ (o κ).ν_pos h.r0) (h.hν ▸ (o κ).ops.eng (I κ).φ (o κ).hyp (o κ).fit)
    n1 (o κ).wt (α := ν.a y) (by rw [Num.a]; field_simp) y0 a1 ((o κ).ops.η0.trans (o κ).η) h.c0.le (Θ κ) (bad κ)
    fun u c d => (o κ).cover (h.W κ u c d)
  refine ⟨s, fun κ => ⟨s0 κ, s1 κ⟩, ?_⟩
  rw [Num.ph, le_div_iff₀' (mul_pos h.c0 (sub_pos.2 (pow_lt_one₀ (by nlinarith) (by nlinarith) (by have := h.hC; omega))))]
  have k := sum_le_sum fun κ (_ : κ ∈ univ) => mul_le_mul_of_nonneg_left (s2 κ) (π0 κ)
  have b : ν.P.C * (ν.a y * y) * ∑ κ, π κ * (((I κ).P.eng ν.Φ (I κ).φ).b (bad κ) / ν.n) ≤ _ :=
    mul_le_mul_of_nonneg_left h.hb (by positivity)
  have c := h.run.hash
  generalize ν.P.C * (ν.a y * y) = G at *
  generalize (1 - ν.P.e2 - (ν.η + ν.Φ.ζ)) * (1 - (1 - ν.a y * (1 - 1.1 * ν.a y)) ^ ν.P.C) = Z at *
  simp only [mul_add (π _), mul_left_comm (π _) G, mul_left_comm (π _) Z, sum_add_distrib, ← mul_sum, ← sum_mul, π1,
    one_mul] at k
  simp only [Inst.amp] at c
  linarith
theorem SecondCen.en (h : SecondCen π ν y I bad) (Θ : ∀ κ, (I κ).M.U → Prop) : ∑ κ, π κ * (I κ).p (Θ κ)
    ≤ (∑ κ, π κ * ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ)) / ν.P.e1 + ν.ph y / (1 - ν.P.δ) ^ 2 := by
  obtain ⟨s, a, b⟩ := h.core π0 π1 o Θ
  have d0 : 0 ≤ ν.P.δ := le_trans (by positivity) h.par.err
  have d1 := sub_pos.2 h.δ1
  refine le_trans ?_ (add_le_add le_rfl (div_le_div_of_nonneg_right b (sq_nonneg _)))
  rw [sum_div, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_div_assoc, mul_div_assoc, ← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (π0 κ)
  rw [← sub_le_iff_le_add', le_div_iff₀' (by positivity)]
  have e0 : 0 ≤ ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ) / ν.P.e1 := div_nonneg (sum_nonneg fun u _ => by
    split_ifs; exacts [((o κ).ops.H_pos u).nonneg _, le_rfl]) h.par.e0.le
  have p1 : (I κ).p (Θ κ) ≤ 1 := ((pj_proj _).le _).trans_eq (o κ).unit
  have pb : (I κ).p (Θ κ) ≤ (I κ).b (Θ κ) := Ops.p_le (P := (I κ).P) (Φ := ν.Φ) _ _
  refine le_min ((mul_le_mul_of_nonneg_left ((sub_le_self _ e0).trans p1) (sq_nonneg _)).trans (by nlinarith))
    ((mul_le_mul_of_nonneg_left (sub_le_sub_right pb _) (sq_nonneg _)).trans ((a κ).2.trans
      (mul_le_mul_of_nonneg_right h.hy (a κ).1)))
variable {B : ℝ} (f1 : ∀ κ, (I κ).P.F1 (I κ).φ ≤ B) (h : RestCen π ν y I Θ bad)
include f1 h
theorem RestCen.main : (∑ κ, π κ * ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ)) / ν.P.e1 ≤ ν.main B :=
  div_le_div_of_nonneg_right ((sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ((o κ).ops.en_le _ _) (π0 κ)).trans
    (gam_mean' o π0 π1 h.n0 f1 h.entry h.he)) h.par.e0.le
theorem RestCen.bound : ∑ κ, π κ * (I κ).p (Θ κ) ≤ ν.main B + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  (h.toSecondCen.en π0 π1 o Θ).trans (add_le_add (h.main π0 π1 o f1) le_rfl)
theorem RestCen.fixed [Unique Key] (small : ν.ph y < 1) :
    (I default).b (Θ default) ≤ ν.main B + ν.n * ν.ph y / y / (1 - ν.P.δ) ^ 2 := by
  obtain ⟨s, a, b⟩ := h.toSecondCen.core π0 π1 o Θ
  have g := h.main π0 π1 o f1
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have d1 := sub_pos.2 h.δ1
  rw [Fintype.sum_unique] at π1 b g
  rw [π1, one_mul] at b g
  refine le_trans ?_ (add_le_add g le_rfl)
  rw [← sub_le_iff_le_add', le_div_iff₀' (by positivity), mul_div_assoc]
  refine (a default).2.trans (mul_le_mul_of_nonneg_left ?_ n1.le)
  rw [le_div_iff₀' (n1.trans_le h.hy)]
  exact (min_le_iff.1 b).resolve_left (not_le.2 small)
/-- One payment, for any two families. -/
theorem once_cen {ν' : Num} {y' : ℝ} {I' : Key → Inst σ} {Θ' bad' : ∀ κ, (I' κ).M.U → Prop}
    (h' : SecondCen π ν' y' I' bad') (o' : ∀ κ, (I' κ).Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) {ρ x : ℝ}
    (he : ρ * ν.P.e1 ≤ ν'.P.e1) (en : ∀ κ, ((I' κ).P.eng ν'.Φ (I' κ).φ).en (Θ' κ)
      ≤ ρ * (∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ)) + x) :
    ∑ κ, π κ * (I κ).p (Θ κ) + ∑ κ, π κ * (I' κ).p (Θ' κ)
      ≤ ν.main B + ν.ph y / (1 - ν.P.δ) ^ 2 + x / ν'.P.e1 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 := by
  have a := h.toSecondCen.en π0 π1 o Θ
  have a' := h'.en π0 π1 o' Θ'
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
  rw [Num.main]
  linarith
end gen

section two
variable {W X Y Pt K Rs Pl : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] {pl : X → Pl} {𝒯 : Key → Two W X Y Pt (Vl K k Rs)}
structure FullCen (π : Key → ℝ) (ν : Num) (y : ℝ) (U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β) (Θ bad : ∀ κ, (U κ).M.U → Prop) : Prop
    extends RestCen π ν y (fun κ => (U κ).inst) Θ bad where
  ok : ∀ κ, (U κ).Ok ν.e ν.cb ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb
variable {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad bad' : ∀ κ, (U κ).M.U → Prop} (h : FullCen π ν y U Θ bad)
include π0 π1 h
theorem FullCen.bound : ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  h.toRestCen.bound π0 π1 (fun κ => (h.ok κ).inst) fun κ => (h.ok κ).F1
theorem onceCen {ν' : Num} {y' : ℝ} {C : ∀ κ, Charge (U κ)} (c : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r) (ht : ν'.t = ν.t)
    (hl : ν'.lb = ν.lb) (h' : SecondCen π ν' y' (fun κ => (C κ).inst) bad') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    (∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 := by
  have o' : ∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η := fun κ =>
    ⟨by rw [hr, ht, hl]; exact (h.ok κ).hyp.charge (c κ).count, (h.ok κ).std.once_ok (h.ok κ).hyp (c κ).cm0 (c κ).cm1,
      (c κ).fit, (𝒯 κ).comp.φ_norm, (c κ).η0, fun _ v => absurd rfl v⟩
  refine ⟨o', ?_⟩
  have a := once_cen π0 π1 (fun κ => (h.ok κ).inst) (fun κ => (h.ok κ).F1) h.toRestCen h' o'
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
