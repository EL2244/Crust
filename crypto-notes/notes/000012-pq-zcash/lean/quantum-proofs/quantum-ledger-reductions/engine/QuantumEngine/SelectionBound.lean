import QuantumEngine.EntryStep
import QuantumRewinding.TestCalls
/-! key_mean_bound for abstract blocks: entry, one Fill, Find. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
/-- One block for each label u: the setting of Fill (energy H_u, supply, chains), the part ψ u of the final state,
the subspace 𝒦 u (image of Π_u), the last measurement Fd, and the outcomes Co on which Find has a collision. -/
structure Eng (E F U Ω Pl Vv Str Dg O : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] where
  s : U → FillIn E F Ω Pl Vv Str Dg
  ψ : U → E
  𝒦 : U → Submodule ℂ E
  Fd : O → E →ₗ[ℂ] E
  Co : U → Bx Pl Vv → O → Prop

namespace Eng
variable {U Ω Pl Vv Str Dg O : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
  [Fintype O] (M : Eng E F U Ω Pl Vv Str Dg O)
structure Ok (h : ℕ → Str → Dg) (lb J : ℕ) (ν ζ : ℝ) : Prop where
  fill : ∀ u, (M.s u).Ok h lb
  J : ∀ u, (M.s u).J ≤ J
  ζ : ∀ u, (M.s u).ζ ≤ ζ
  ν : ∀ u, (M.s u).ν ≤ ν
  mem : ∀ u, M.ψ u ∈ M.𝒦 u
  invH : ∀ u, ∀ v ∈ M.𝒦 u, (M.s u).H v ∈ M.𝒦 u
  invV : ∀ u, ∀ ω ∈ (M.s u).S.s, ∀ v ∈ M.𝒦 u, (M.s u).S.Vc ω v ∈ M.𝒦 u
  orth : Orth M.Fd
/-- The cover inequality at u, for tables whose entries are values of the supply. -/
def Cover (η : ℝ) (u : U) : Prop := ∀ tb, (M.s u).S.ent tb → ∀ x ∈ M.𝒦 u,
  ‖x‖ ^ 2 ≤ ev ((M.s u).after tb) x + (∑ o, if M.Co u tb o then ‖M.Fd o x‖ ^ 2 else 0) + η * ‖x‖ ^ 2
variable (p₀ : Prog G E U)
/-- The game of epoch j and link l, after p₀. -/
def game (j l : ℕ) : Game G (Reg (Bx Pl Vv) F) Str Dg := p₀.bind fun u => (M.s u).game j l
/-- p₀, Fill and the last measurement. -/
def find : Prog G E (U × Bx Pl Vv × O) :=
  p₀.bind fun u => (M.s u).fill.bind fun tb => Prog.meas (fun o => (u, tb, o)) M.Fd
/-- The signed hash terms of the run after p₀. -/
def hash (lb J : ℕ) (φ : G) : ℝ := 6 / 14.21 * ∑ j ∈ range J, ∑ l ∈ range lb, (M.game p₀ j l).diff φ
  + (M.find p₀).pr (fun o => M.Co o.1 o.2.1 o.2.2) φ
/-- H/ν on the space with the label in a register, and the start n^(-1/2) Σ |u⟩ ψ_u. -/
def X (ν : ℝ) : Reg U E →ₗ[ℂ] Reg U E := blk fun u => ((ν⁻¹ : ℝ) : ℂ) • (M.s u).H
def Ψ (n : ℝ) : Reg U E := WithLp.toLp 2 fun u => (((√n)⁻¹ : ℝ) : ℂ) • M.ψ u
/-- b = Σ_Θ ‖ψ_u‖² and the energy of Θ. -/
def b (Θ : U → Prop) : ℝ := ∑ u, if Θ u then ‖M.ψ u‖ ^ 2 else 0
def en (Θ : U → Prop) : ℝ := ∑ u, if Θ u then ev (M.s u).H (M.ψ u) else 0
/-- Measure the label after a program. -/
def lab (p : Prog G (Reg U E) Unit) : Prog G E U := p.bind fun _ => Prog.meas (fun u => u) cmp

variable {M p₀} {h : ℕ → Str → Dg} {lb J : ℕ} {ν ζ η : ℝ}
theorem lab_wt (p : Prog G (Reg U E) Unit) (x : G) : (lab p).wt x = p.wt x := by
  simp only [lab, Prog.wt, Prog.ex_bind, Prog.ex_meas, reg_norm]; rfl
theorem Ψ_norm {n : ℝ} (hn : 0 ≤ n) : ‖M.Ψ n‖ ^ 2 = (∑ u, ‖M.ψ u‖ ^ 2) / n := by
  rw [reg_norm]; simp only [Ψ, nsmul, inv_pow, Real.sq_sqrt hn, ← mul_sum, div_eq_inv_mul]
theorem ev_X (hν : 0 < ν) (x : Reg U E) : ev ((ν : ℂ) • M.X ν) x = ∑ u, ev (M.s u).H (x u) := by
  simp only [X, ev_smul, ev_blk, ← mul_sum, ← mul_assoc, mul_inv_cancel₀ hν.ne', one_mul]
theorem lab_en (hν : 0 < ν) (p : Prog G (Reg U E) Unit) (x : G) :
    (lab p).ex (fun u y => ev (M.s u).H y) x = p.ex (fun _ y => ev ((ν : ℂ) • M.X ν) y) x := by
  simp only [lab, Prog.ex_bind, Prog.ex_meas, ev_X hν]; rfl
/-- Vectors whose blocks lie in 𝒦 u and vanish at labels that do not occur. -/
def live (M : Eng E F U Ω Pl Vv Str Dg O) : Submodule ℂ (Reg U E) where
  carrier := {x | ∀ u, x u ∈ M.𝒦 u ∧ (M.ψ u = 0 → x u = 0)}
  add_mem' a b u := ⟨(M.𝒦 u).add_mem (a u).1 (b u).1, fun z => by simp [(a u).2 z, (b u).2 z]⟩
  zero_mem' u := ⟨(M.𝒦 u).zero_mem, fun _ => rfl⟩
  smul_mem' c _ a u := ⟨(M.𝒦 u).smul_mem c (a u).1, fun z => by simp [(a u).2 z]⟩
section o
variable (o : M.Ok h lb J ν ζ)
include o
theorem X_eff (hν : 0 < ν) : Pos (M.X ν) ∧ M.X ν ≼ 1 :=
  ⟨⟨blk_sym fun u => sym_rsmul (o.fill u).pos.sym _, fun x => by
    rw [X, ev_blk]; exact sum_nonneg fun u _ => ((o.fill u).pos.smul (by positivity)).nonneg _⟩, fun x => by
    rw [X, ev_blk, ev_one, reg_norm]
    refine sum_le_sum fun u _ => ?_
    rw [ev_smul, inv_mul_le_iff₀ hν]
    exact ((o.fill u).le _).trans (mul_le_mul_of_nonneg_right (o.ν u) (sq_nonneg _))⟩
theorem live_X : ∀ v ∈ M.live, M.X ν v ∈ M.live := fun v a u =>
  ⟨(M.𝒦 u).smul_mem _ (o.invH u _ (a u).1), fun z => by simp [X, (a u).2 z]⟩
theorem live_Ψ (n : ℝ) : M.Ψ n ∈ M.live := fun u => ⟨(M.𝒦 u).smul_mem _ (o.mem u), fun z => by simp [Ψ, z]⟩
theorem game_valid (hp : ∀ x, p₀.wt x ≤ ‖x‖ ^ 2) (j l : ℕ) : (M.game p₀ j l).Valid (h l) :=
  Game.Valid.after p₀ hp fun u => (o.fill u).valid j l
theorem spec (u : U) : FillSpec (M.s u).H (M.s u).S.Vc (M.s u).S.s (M.s u).S.full (M.s u).ζ (M.s u).fill fun x =>
    6 / 14.21 * ∑ j ∈ range J, ∑ l ∈ range lb, Game.diff ((M.s u).game j l) x := by
  simp only [← (o.fill u).gaps (o.J u)]
  exact (M.s u).S.Fill_spec (o.fill u).pos (o.fill u).le (o.fill u).par (o.fill u).places (o.fill u).opens
theorem find_wt (x : G) : (M.find p₀).wt x ≤ p₀.wt x := by
  simp only [find, Prog.wt, Prog.ex_bind, Prog.ex_meas]
  exact Prog.ex_mono _ _ fun k => le_trans (Prog.ex_mono _ _ fun a => o.orth.sum_le _ _) ((spec o _).wt_le _)
/-- The run after any program: the weight of covered labels is paid by energy, accuracy and hash terms. -/
theorem run (η0 : 0 ≤ η) {cov : U → Prop} (hc : ∀ u, cov u → M.Cover η u) (φ : G)
    (on : ∀ k, p₀.K k φ ∈ M.𝒦 (p₀.out k)) :
    p₀.pr cov φ ≤ p₀.ex (fun u x => ev (M.s u).H x) φ + ζ * p₀.wt φ + η * p₀.pr cov φ + M.hash p₀ lb J φ := by
  simp only [hash, game, find, Game.diff_after, Prog.pr, Prog.wt, Prog.ex_bind, Prog.ex_meas, ← Prog.ex_sum,
    ← Prog.ex_cmul, ← Prog.ex_plus]
  refine Prog.ex_mono _ _ fun k => ?_
  have hx := on k
  generalize p₀.K k φ = x at *
  generalize p₀.out k = u at *
  have f := spec o u
  have b := f.bound x
  have w := f.wt_le x
  have z := mul_le_mul_of_nonneg_right (o.ζ u) (sq_nonneg ‖x‖)
  change _ + (M.s u).fill.ex (fun tb y => ev ((M.s u).after tb) y) x ≤ _ at b
  split_ifs with c
  · have k : (M.s u).fill.wt x ≤ (M.s u).fill.ex (fun tb y => ev ((M.s u).after tb) y
        + (∑ o, if M.Co u tb o then ‖M.Fd o y‖ ^ 2 else 0) + η * ‖y‖ ^ 2) x := Prog.ex_mono _ _ fun a => by
      by_cases y0 : (M.s u).fill.K a x = 0
      · simp [y0]
      exact hc u c _ ((M.s u).S.Fill_ent (o.fill u).pos (o.fill u).le (o.fill u).par a x y0) _
        (f.inv _ (o.invH u) (o.invV u) a x hx)
    rw [Prog.ex_plus, Prog.ex_plus, Prog.ex_cmul] at k
    have := mul_le_mul_of_nonneg_left w η0
    simp only [Prog.wt] at *
    linarith
  · have a1 : 0 ≤ (M.s u).fill.ex (fun tb y => ev ((M.s u).after tb) y) x := Prog.ex_nonneg _ _ fun tb y => by
      have := Finset.sum_le_sum_of_subset_of_nonneg (filter_subset ((M.s u).S.full tb) (M.s u).S.s)
        fun ω _ _ => ((M.s u).S.Vc_pos ω).nonneg y
      rw [FillIn.after, ev_sub, ev_add, ev_sum, ev_sum]
      linarith [(o.fill u).pos.nonneg y]
    have a2 : 0 ≤ (M.s u).fill.ex (fun tb y => ∑ o, if M.Co u tb o then ‖M.Fd o y‖ ^ 2 else 0) x :=
      Prog.ex_nonneg _ _ fun tb y => sum_nonneg fun _ _ => by split_ifs <;> positivity
    linarith
/-- The same after a program that stays on the labels that occur. -/
theorem run_live (η0 : 0 ≤ η) (hν : 0 < ν) (hc : ∀ u, M.ψ u ≠ 0 → M.Cover η u) (p : Prog G (Reg U E) Unit) (φ : G)
    (on : ∀ k, p.K k φ ∈ M.live) :
    p.wt φ ≤ p.ex (fun _ y => ev ((ν : ℂ) • M.X ν) y) φ + (η + ζ) * p.wt φ + M.hash (lab p) lb J φ := by
  have r := run o (p₀ := lab p) η0 hc φ fun k => (on k.1 k.2).1
  have e : (lab p).pr (fun u => M.ψ u ≠ 0) φ = (lab p).wt φ := sum_congr rfl fun k _ => by
    by_cases c : M.ψ ((lab p).out k) = 0
    · rw [show (lab p).K k φ = 0 from (on k.1 k.2).2 c]; simp
    · exact if_pos c
  rw [e, lab_wt, lab_en hν] at r
  linarith
/-- No filter, no amplifier; the cover is needed on Θ only. -/
theorem plain (η0 : 0 ≤ η) (ζ0 : 0 ≤ ζ) {Θ : U → Prop} (hc : ∀ u, Θ u → M.Cover η u) {n : ℝ} (hn : 0 < n)
    (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) :
    (1 - η) * M.b Θ ≤ M.en (fun _ => True) + n * (ζ + M.hash (lab (Prog.one () (ket (M.Ψ n)))) lb J 1) := by
  have r := run o (p₀ := lab (Prog.one () (ket (M.Ψ n)))) η0 hc 1 fun k =>
    ((M.live.smul_mem 1 (live_Ψ o n)) k.2).1
  have e1 : (lab (Prog.one () (ket (M.Ψ n)))).pr Θ 1 = M.b Θ / n := by
    simp only [lab, Prog.pr, Prog.ex_bind, Prog.ex_one, Prog.ex_meas, ket_ap, one_smul, b, sum_div]
    refine sum_congr rfl fun u _ => ?_
    split_ifs
    · exact (nsmul _ _).trans (by rw [inv_pow, Real.sq_sqrt hn.le, div_eq_inv_mul])
    · simp
  have e2 : (lab (Prog.one () (ket (M.Ψ n)))).ex (fun u x => ev (M.s u).H x) 1 = M.en (fun _ => True) / n := by
    simp only [lab, Prog.ex_bind, Prog.ex_one, Prog.ex_meas, ket_ap, one_smul, en, sum_div, if_true]
    exact sum_congr rfl fun u _ => (ev_vsmul _ _ _).trans (by rw [inv_pow, Real.sq_sqrt hn.le, div_eq_inv_mul])
  rw [e1, e2, lab_wt, Prog.wt, Prog.ex_one, ket_ap, one_smul, Ψ_norm hn.le] at r
  have z := mul_le_of_le_one_right ζ0 ((div_le_one hn).2 w)
  have r' := mul_le_mul_of_nonneg_left (r.trans (add_le_add (add_le_add (add_le_add le_rfl z) le_rfl) le_rfl)) hn.le
  have : n * (M.b Θ / n) = M.b Θ := by field_simp
  have : n * (M.en (fun _ => True) / n) = M.en fun _ => True := by field_simp
  have : n * (η * (M.b Θ / n)) = η * M.b Θ := by field_simp
  linarith
end o
/-- The projector on the labels in Θ. -/
def Th (Θ : U → Prop) : Reg U E →ₗ[ℂ] Reg U E := blk fun u => if Θ u then 1 else 0
theorem Th_facts (Θ : U → Prop) (hν : 0 < ν) {n : ℝ} (hn : 0 ≤ n) : Proj (Th (E := E) Θ) ∧ Commute (Th Θ) (M.X ν) ∧
    ‖Th Θ (M.Ψ n)‖ ^ 2 = M.b Θ / n ∧ ev ((ν : ℂ) • M.X ν) (Th Θ (M.Ψ n)) = M.en Θ / n := by
  refine ⟨blk_proj fun _ => Proj.one.ite _, blk_comm fun u => by split_ifs <;> simp, ?_, ?_⟩
  · rw [reg_norm, b, sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [Th, blk_ap]; split_ifs
    · exact (nsmul _ _).trans (by rw [inv_pow, Real.sq_sqrt hn, div_eq_inv_mul])
    · simp
  · rw [ev_X hν, en, sum_div]
    refine sum_congr rfl fun u _ => ?_
    rw [Th, blk_ap]; split_ifs
    · exact (ev_vsmul _ _ _).trans (by rw [inv_pow, Real.sq_sqrt hn, div_eq_inv_mul])
    · simp

variable (M) in
/-- Entry on the fixed realisation of H/ν, then the measurement of the label.  The rest of the prepared unit vector
is one more dimension. -/
def prior (P : EP) (n : ℝ) : Prog ℂ E U :=
  lab (P.entry (rlz (M.X P.ν)).1 (rlz (M.X P.ν)).2 (M.Ψ n) ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ))
variable (M) in
/-- One copy of the state: Cut once, no amplifier. -/
def prior1 (P : EP) (n : ℝ) : Prog ℂ E U :=
  lab (Prog.one () (cut (rlz (M.X P.ν)).1 (rlz (M.X P.ν)).2 P.θ1 P.θ2 P.N P.n ∘ₗ ket (M.Ψ n)))
variable {P : EP} (hP : P.Hyp) (hν : 0 < P.ν) (o : M.Ok h lb J P.ν ζ) {n : ℝ} (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n)
include hn w in
theorem unit : ‖M.Ψ n‖ ^ 2 + ‖((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)‖ ^ 2 = 1 := by
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (by rwa [Ψ_norm hn.le, sub_nonneg, div_le_one hn])]; ring
include hP hν o hn w
theorem prior_wt (c : ℂ) : (M.prior P n).wt c ≤ ‖c‖ ^ 2 := by
  obtain ⟨a, b, -⟩ := rlz_spec (X_eff o hν).1 (X_eff o hν).2
  rw [prior, lab_wt]; exact EP.entry_wt hP a b (unit hn w) c
theorem prior1_wt (c : ℂ) : (M.prior1 P n).wt c ≤ ‖c‖ ^ 2 := by
  obtain ⟨a, b, -⟩ := rlz_spec (X_eff o hν).1 (X_eff o hν).2
  rw [prior1, lab_wt, Prog.wt, Prog.ex_one, comp_apply, ket_ap, map_smul, norm_smul, mul_pow]
  exact mul_le_of_le_one_right (sq_nonneg _) (EP.cut_le hP a b (unit hn w))
/-- One key: the weight W of the entry obeys c₀ W ≤ hash + 4Cm²νδ². -/
theorem prior_run (η0 : 0 ≤ η) (hc : ∀ u, M.ψ u ≠ 0 → M.Cover η u) :
    (1 - P.e2 - (η + ζ)) * (M.prior P n).wt 1 ≤ M.hash (M.prior P n) lb J 1 + 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 := by
  obtain ⟨a, b, c⟩ := rlz_spec (X_eff o hν).1 (X_eff o hν).2
  have r := run_live o η0 hν hc _ 1 fun k => EP.entry_inv hP a b (unit hn w) M.live (by rw [c]; exact live_X o)
    (live_Ψ o n) k 1
  have e := EP.entry_energy hP a b (unit hn w)
  rw [c] at e
  rw [prior, lab_wt]; linarith
theorem prior_heavy (Θ : U → Prop) {ω0 : ℝ} (hm : 1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2)
    (heavy : M.en Θ / P.e1 + ω0 ≤ M.b Θ) : 1 - (3 / 4) ^ P.C ≤ (M.prior P n).wt 1 := by
  obtain ⟨a, b, c⟩ := rlz_spec (X_eff o hν).1 (X_eff o hν).2
  obtain ⟨t1, t2, t3, t4⟩ := Th_facts (M := M) Θ hν hn.le
  rw [prior, lab_wt]
  refine EP.entry_heavy hP a b (unit hn w) t1 (by rw [c]; exact t2) hm ?_
  rw [c, t3, t4, div_right_comm, ← add_div]
  exact div_le_div_of_nonneg_right heavy hn.le
/-- The bound with no key: if the hash terms are below c₀W₀ − 4Cm²νδ², then b < Γ/e₁ + ω₀. -/
theorem fixed (η0 : 0 ≤ η) (hc : ∀ u, M.ψ u ≠ 0 → M.Cover η u) (c0 : 0 ≤ 1 - P.e2 - (η + ζ)) (Θ : U → Prop) {ω0 : ℝ}
    (hm : 1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2)
    (small : M.hash (M.prior P n) lb J 1 + 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2
      < (1 - P.e2 - (η + ζ)) * (1 - (3 / 4) ^ P.C)) : M.b Θ < M.en Θ / P.e1 + ω0 := by
  by_contra k
  have := mul_le_mul_of_nonneg_left (prior_heavy hP hν o hn w Θ hm (not_lt.1 k)) c0
  linarith [prior_run hP hν o hn w η0 hc]
/-- One copy of the state (quantum advice). -/
theorem advice (η0 : 0 ≤ η) (hc : ∀ u, M.ψ u ≠ 0 → M.Cover η u) (c0 : 0 ≤ 1 - P.e2 - (η + ζ)) (Θ : U → Prop) :
    (1 - P.e2 - (η + ζ)) * (1 - P.δ) ^ 2 * (M.b Θ - M.en Θ / P.e1)
      ≤ n * (M.hash (M.prior1 P n) lb J 1 + P.ν * P.δ ^ 2) := by
  obtain ⟨a, b, c⟩ := rlz_spec (X_eff o hν).1 (X_eff o hν).2
  obtain ⟨t1, t2, t3, t4⟩ := Th_facts (M := M) Θ hν hn.le
  obtain ⟨f, hf, -⟩ := cut_spec a b hP.θ0 hP.θ12 hP.θ2 hP.len hP.two
  have r := run_live o η0 hν hc (Prog.one () (cut (rlz (M.X P.ν)).1 (rlz (M.X P.ν)).2 P.θ1 P.θ2 P.N P.n ∘ₗ ket (M.Ψ n))) 1
    fun k => hf.inv (X_pos b).sym M.live (by rw [c]; exact live_X o) _ (M.live.smul_mem 1 (live_Ψ o n))
  have e := EP.cut_energy hP a b (M.Ψ n)
  have k := mul_le_mul_of_nonneg_left (EP.cut_weight hP a b t1 (by rw [c]; exact t2) (M.Ψ n)) c0
  rw [c] at e k
  rw [t3, t4, div_right_comm, ← sub_div, ← mul_assoc, ← mul_div_assoc, div_le_iff₀' hn] at k
  simp only [Prog.wt, Prog.ex_one, comp_apply, ket_ap, one_smul] at r
  have z := mul_le_of_le_one_right (show 0 ≤ P.ν * P.δ ^ 2 by positivity)
    (show ‖M.Ψ n‖ ^ 2 ≤ 1 by rwa [Ψ_norm hn.le, div_le_one hn])
  refine k.trans (mul_le_mul_of_nonneg_left ?_ hn.le)
  rw [prior1]; linarith
end Eng

section keys
variable {U Ω Pl Vv Str Dg O Key : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
  [Fintype Str] [Fintype O] [Fintype Key] (π : Key → ℝ) (M : Key → Eng E F U Ω Pl Vv Str Dg O)
/-- The mean of the hash terms is at most (J/2) Σ_l Clp_l + Col. -/
theorem hash_mean (p₀ : Key → Prog G E U) (φ : G) {lb J : ℕ} {Clp : ℕ → ℝ} {Col : ℝ}
    (a : ∀ j < J, ∀ l < lb, |∑ k, π k * ((M k).game (p₀ k) j l).diff φ| ≤ Clp l)
    (c : ∑ k, π k * ((M k).find (p₀ k)).pr (fun o => (M k).Co o.1 o.2.1 o.2.2) φ ≤ Col) :
    ∑ k, π k * (M k).hash (p₀ k) lb J φ ≤ J / 2 * ∑ l ∈ range lb, Clp l + Col := by
  have e : ∑ k, π k * ∑ j ∈ range J, ∑ l ∈ range lb, ((M k).game (p₀ k) j l).diff φ
      = ∑ j ∈ range J, ∑ l ∈ range lb, ∑ k, π k * ((M k).game (p₀ k) j l).diff φ := by
    simp only [Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_comm
  have b1 : _ ≤ ∑ j ∈ range J, ∑ l ∈ range lb, Clp l := e.le.trans (sum_le_sum fun j hj => sum_le_sum fun l hl =>
    (le_abs_self _).trans (a j (mem_range.1 hj) l (mem_range.1 hl)))
  have b2 : 0 ≤ ∑ j ∈ range J, ∑ l ∈ range lb, Clp l := sum_nonneg fun j hj => sum_nonneg fun l hl =>
    (abs_nonneg _).trans (a j (mem_range.1 hj) l (mem_range.1 hl))
  rw [sum_const, card_range, nsmul_eq_mul] at b1 b2
  simp only [Eng.hash, mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum]
  linarith
/-- The bound, mean over keys. -/
theorem key_mean_bound (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {h : Key → ℕ → Str → Dg} {lb J : ℕ} {ζ η n ω0 Hash : ℝ} {P : EP}
    (hP : P.Hyp) (hν : 0 < P.ν) (hC : 1 ≤ P.C) (o : ∀ k, (M k).Ok (h k) lb J P.ν ζ) (hn : 0 < n)
    (w : ∀ k, ∑ u, ‖(M k).ψ u‖ ^ 2 ≤ n) (η0 : 0 ≤ η) (hc : ∀ k u, (M k).ψ u ≠ 0 → (M k).Cover η u)
    (c0 : 0 < 1 - P.e2 - (η + ζ)) (ω : 0 ≤ ω0) (hm : 1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2)
    (hδ : 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 ≤ (1 - P.e2 - (η + ζ)) * (1 - (3 / 4) ^ P.C) * ω0)
    (Θ : Key → U → Prop) (p : Key → ℝ) (p1 : ∀ k, p k ≤ 1) (pb : ∀ k, p k ≤ (M k).b (Θ k))
    (hH : ∑ k, π k * (M k).hash ((M k).prior P n) lb J 1 ≤ Hash) :
    ∑ k, π k * p k ≤ (∑ k, π k * (M k).en (Θ k)) / P.e1 + ω0
      + (ω0 + Hash / ((1 - P.e2 - (η + ζ)) * (1 - (3 / 4) ^ P.C))) := by
  have W0 : (0 : ℝ) < 1 - (3 / 4) ^ P.C := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have k := keyed π p (fun k => (M k).b (Θ k)) (fun k => (M k).en (Θ k)) (fun k => ((M k).prior P n).wt 1)
    (fun k => P.e2 * ((M k).prior P n).wt 1 + (1 - P.e2 - (η + ζ)) * (1 - (3 / 4) ^ P.C) * ω0) π0 π1 (Hash := Hash)
    hP.e0 ω W0 c0
    (fun k => sum_nonneg fun u _ => by split_ifs; exacts [((o k).fill u).pos.nonneg _, le_rfl]) p1 pb
    (fun k => Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _)
    (fun k => Eng.prior_heavy hP hν (o k) hn (w k) (Θ k) hm) (fun k => le_rfl) (by
      refine le_trans ?_ (add_le_add le_rfl hH)
      rw [← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [← mul_add]
      exact mul_le_mul_of_nonneg_left (by linarith [Eng.prior_run hP hν (o k) hn (w k) η0 (hc k)]) (π0 k))
  refine k.trans_eq ?_
  rw [add_div Hash, mul_div_cancel_left₀ _ (mul_pos c0 W0).ne', add_comm ω0]
end keys

/-- The parameters of key_mean_bound exist. -/
theorem ep_ex {ν e1 e2 c0 n ω0 : ℝ} (hν : 1 ≤ ν) (e0 : 0 < e1) (e12 : e1 < e2) (eν : e2 ≤ ν) (c00 : 0 < c0) (c1 : c0 ≤ 1)
    (hn : 1 ≤ n) (ω : 0 < ω0) (ω1 : ω0 ≤ 1 / 8) {C : ℕ} (hC : 1 ≤ C) :
    ∃ P : EP, P.Hyp ∧ P.ν = ν ∧ P.e1 = e1 ∧ P.e2 = e2 ∧ P.C = C ∧ P.m = ⌈3 / 4 * √(n / ω0)⌉₊ ∧ P.n = P.N + 1 ∧
      1 ≤ 2 * ((1 - P.δ) ^ 2 * (ω0 / n)) * P.m ^ 2 ∧ 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 = c0 * (1 - (3 / 4) ^ P.C) * ω0 ∧
      P.N ≤ 1 + √ν * Real.log (4 * P.N / P.δ) / (√e2 - √e1) := by
  have ν0 : 0 < ν := by linarith
  have p := Real.pi_pos
  obtain ⟨θ1, a0, a1, ea⟩ := exists_angle (σ := e1 / ν) (by positivity) ((div_le_one ν0).2 (by linarith))
  obtain ⟨θ2, b0, b1, eb⟩ := exists_angle (σ := e2 / ν) (div_nonneg (by linarith) ν0.le) ((div_le_one ν0).2 eν)
  have sν := Real.sqrt_pos.2 ν0
  have sa : √e1 = Real.sin θ1 * √ν := by
    rw [← Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi a0 (by linarith)), ← ea, Real.sqrt_div e0.le]; field_simp
  have sb : √e2 = Real.sin θ2 * √ν := by
    rw [← Real.sqrt_sq (Real.sin_nonneg_of_nonneg_of_le_pi b0 (by linarith)), ← eb, Real.sqrt_div (by linarith)]; field_simp
  have se : 0 < √e2 - √e1 := sub_pos.2 (Real.sqrt_lt_sqrt e0.le e12)
  have t12 : θ1 ≤ θ2 := angle_le a0 a1 b0 b1 (by rw [← ea, ← eb]; gcongr)
  have gap : √e2 - √e1 ≤ (θ2 - θ1) * √ν := by
    rw [sa, sb, ← sub_mul]
    refine mul_le_mul_of_nonneg_right ((le_abs_self _).trans ((Real.abs_sin_sub_sin_le _ _).trans_eq ?_)) sν.le
    exact abs_of_nonneg (by linarith)
  have d0 : 0 < θ2 - θ1 := (mul_pos_iff_of_pos_right sν).1 (se.trans_le gap)
  set m := ⌈3 / 4 * √(n / ω0)⌉₊ with hm
  have q8 : 8 ≤ n / ω0 := by rw [le_div_iff₀ ω]; linarith
  have m1 : 9 / 16 * (n / ω0) ≤ (m : ℝ) ^ 2 := by
    have := pow_le_pow_left₀ (by positivity) (Nat.le_ceil (3 / 4 * √(n / ω0))) 2
    rw [mul_pow, Real.sq_sqrt (by positivity)] at this; linarith
  have m0 : 0 < m := Nat.pos_of_ne_zero fun z => by rw [z] at m1; norm_num at m1; linarith
  have W0 : (0 : ℝ) < 1 - (3 / 4) ^ C := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have W1 : (1 : ℝ) - (3 / 4) ^ C ≤ C / 4 := by
    have := one_add_mul_le_pow (a := (-(1 / 4) : ℝ)) (by norm_num) C
    norm_num at this ⊢; linarith
  have C0 : (0 : ℝ) < C := by positivity
  set δ := √(c0 * (1 - (3 / 4) ^ C) * ω0 / (4 * C * m ^ 2 * ν)) with hδ
  have δ0 : 0 < δ := Real.sqrt_pos.2 (by positivity)
  have δ2 : 4 * C * m ^ 2 * ν * δ ^ 2 = c0 * (1 - (3 / 4) ^ C) * ω0 := by
    rw [hδ, Real.sq_sqrt (by positivity)]; field_simp
  have δ1 : δ ≤ 1 / 20 := by
    rw [hδ, Real.sqrt_le_left (by norm_num), div_le_iff₀ (by positivity)]
    have h1 : c0 * (1 - (3 / 4) ^ C) * ω0 ≤ 1 * (C / 4) * (1 / 8) := by gcongr
    have h2 : 4 * C * (9 / 2) * 1 ≤ 4 * C * (m : ℝ) ^ 2 * ν := by gcongr; linarith
    linarith
  have ex : ∃ N : ℕ, 4 * (N + 1) * Real.exp (-(N * (θ2 - θ1))) ≤ δ := by
    obtain ⟨N, hN⟩ := exists_nat_ge (max 1 (16 / (δ * (θ2 - θ1) ^ 2)))
    have n1 := (le_max_left _ _).trans hN
    have n2 := (le_max_right _ _).trans hN
    rw [div_le_iff₀ (by positivity)] at n2
    have e := Real.pow_div_factorial_le_exp (N * (θ2 - θ1)) (by positivity) 2
    refine ⟨N, ?_⟩
    rw [Real.exp_neg, ← div_eq_mul_inv, div_le_iff₀ (Real.exp_pos _)]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left e δ0.le)
    norm_num [Nat.factorial]
    nlinarith [mul_le_mul_of_nonneg_left n2 (show (0 : ℝ) ≤ N by linarith)]
  have sp := Nat.find_spec ex
  have N0 : Nat.find ex ≠ 0 := fun z => by rw [z] at sp; norm_num at sp; linarith
  obtain ⟨N, hN⟩ := Nat.exists_eq_succ_of_ne_zero N0
  have mn := not_le.1 (Nat.find_min ex (m := N) (by omega))
  refine ⟨⟨ν, e1, e2, θ1, θ2, δ, Nat.find ex, Nat.find ex + 1, m, C⟩, ⟨ν0.le, e0, a0, t12, b1, ?_, ?_, Nat.lt_succ_self _,
    by show 2 ≤ Nat.find ex + 1; omega, sp, by show δ ≤ 1; linarith, m0⟩, rfl, rfl, rfl, rfl, rfl, rfl, ?_, δ2, ?_⟩
  · show e1 ≤ ν * Real.sin θ1 ^ 2; rw [← ea, mul_div_cancel₀ _ ν0.ne']
  · show ν * Real.sin θ2 ^ 2 ≤ e2; rw [← eb, mul_div_cancel₀ _ ν0.ne']
  · show 1 ≤ 2 * ((1 - δ) ^ 2 * (ω0 / n)) * (m : ℝ) ^ 2
    have h1 : 2 * ((19 / 20) ^ 2 * (ω0 / n)) * (9 / 16 * (n / ω0)) ≤ 2 * ((1 - δ) ^ 2 * (ω0 / n)) * (m : ℝ) ^ 2 := by
      gcongr; linarith
    refine le_trans ?_ h1
    have : 2 * ((19 / 20) ^ 2 * (ω0 / n)) * (9 / 16 * (n / ω0)) = 2 * (19 / 20) ^ 2 * (9 / 16) := by field_simp
    rw [this]; norm_num
  · show ((Nat.find ex : ℕ) : ℝ) ≤ 1 + √ν * Real.log (4 * (Nat.find ex : ℕ) / δ) / (√e2 - √e1)
    rw [hN, Nat.cast_succ, add_comm, add_le_add_iff_left, le_div_iff₀ se]
    have l : N * (θ2 - θ1) ≤ Real.log (4 * (1 + N) / δ) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ δ0]
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at mn
      linarith
    nlinarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg N), mul_le_mul_of_nonneg_left l sν.le]

end QueryEngine
