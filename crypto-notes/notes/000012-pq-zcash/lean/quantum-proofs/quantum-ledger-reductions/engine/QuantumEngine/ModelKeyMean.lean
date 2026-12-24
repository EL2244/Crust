import QuantumEngine.ModelFiltersReads
import QuantumEngine.RowGames
/-! The main theorems in the model, with the mean over keys. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
variable {σ : Sig}
section bad
variable {E F U Ω Pl Vv Str Dg O : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype U] [Fintype Pl] [DecidableEq Pl]
  [Fintype Vv] [DecidableEq Vv] [Fintype Str] [Fintype O] {M : Eng E F U Ω Pl Vv Str Dg O} {h : ℕ → Str → Dg}
  {lb J : ℕ} {ζ η n : ℝ} {P : EP} (hP : P.Hyp) (hν : 0 < P.ν) (o : M.Ok h lb J P.ν ζ) (hn : 0 < n)
  (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n)
include hP in
theorem EP.entry_pr {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (a : ι† ∘ₗ ι = 1) (b : Proj Y) {ψ : E} {rest : ℂ}
    (u : ‖ψ‖ ^ 2 + ‖rest‖ ^ 2 = 1) {Θ : E →ₗ[ℂ] E} (c : Commute Θ (ι† ∘ₗ Y ∘ₗ ι)) :
    (P.entry ι Y ψ rest).ex (fun _ x => ‖Θ x‖ ^ 2) 1 ≤ 4 * P.C * P.m ^ 2 * ‖Θ ψ‖ ^ 2 := by
  obtain ⟨f, hf, g⟩ := cut_spec a b hP.θ0 hP.θ12 hP.θ2 hP.len hP.two
  have hX := (X_pos (ι := ι) b).sym
  rw [EP.entry_ex hP a b u (fun x => ‖Θ x‖ ^ 2) (fun s x => by rw [map_smul, norm_smul, mul_pow]) 1, norm_one, one_pow,
    one_mul]
  by_cases z : cut ι Y P.θ1 P.θ2 P.N P.n ψ = 0
  · rw [z, map_zero, norm_zero, zero_pow two_ne_zero, mul_zero]; positivity
  refine mul_le_mul (gain_le hP.m0 (by positivity) (EP.cut_le hP a b u) _) ?_ (sq_nonneg _) (by positivity)
  rw [show Θ (cut ι Y P.θ1 P.θ2 P.N P.n ψ) = cut ι Y P.θ1 P.θ2 P.N P.n (Θ ψ) from
    LinearMap.congr_fun (fn_comm hX hf c) ψ, hf.norm hX, ← sum_co hX]
  refine sum_le_sum fun i _ => mul_le_of_le_one_left (co_nonneg _ _ _) ?_
  have m := el_mem (piso_of a rfl) b i
  rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
  exact pow_le_one₀ (g _ m.1 m.2).1 (g _ m.1 m.2).2.1
include hP hν o hn w
/-- The entry raises the weight of any set of labels by at most 4Cm². -/
theorem Eng.prior_pr (bad : U → Prop) : (M.prior P n).pr bad 1 ≤ 4 * P.C * P.m ^ 2 * (M.b bad / n) := by
  obtain ⟨a, b, c⟩ := rlz_spec (Eng.X_eff o hν).1 (Eng.X_eff o hν).2
  obtain ⟨t1, t2, t3, -⟩ := Eng.Th_facts (M := M) bad hν hn.le
  have e' : (M.prior P n).pr bad 1 = (P.entry (rlz (M.X P.ν)).1 (rlz (M.X P.ν)).2 (M.Ψ n)
      ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)).ex (fun _ x => ‖Eng.Th bad x‖ ^ 2) 1 := by
    simp only [Eng.prior, Eng.lab, Prog.pr, Prog.ex_bind, Prog.ex_meas]
    congr 1; funext _ x
    rw [reg_norm]
    exact sum_congr rfl fun u _ => by rw [Eng.Th, blk_ap]; split_ifs; exacts [rfl, by simp]
  rw [e', ← t3]
  exact EP.entry_pr hP a b (Eng.unit hn w) (by rw [c]; exact t2)
/-- prior_run when the cover may fail on bad labels. -/
theorem Eng.prior_run_bad (η0 : 0 ≤ η) (bad : U → Prop) (hc : ∀ u, M.ψ u ≠ 0 → ¬ bad u → M.Cover η u) :
    (1 - P.e2 - (η + ζ)) * (M.prior P n).wt 1 ≤ M.hash (M.prior P n) lb J 1 + 4 * P.C * P.m ^ 2 * (M.b bad / n)
      + 4 * P.C * P.m ^ 2 * P.ν * P.δ ^ 2 := by
  obtain ⟨a, b, c⟩ := rlz_spec (Eng.X_eff o hν).1 (Eng.X_eff o hν).2
  have on := fun k => EP.entry_inv hP a b (Eng.unit hn w) M.live (by rw [c]; exact Eng.live_X o) (Eng.live_Ψ o n) k 1
  have r := Eng.run o (p₀ := M.prior P n) η0 (cov := fun u => M.ψ u ≠ 0 ∧ ¬ bad u) (fun u k => hc u k.1 k.2) 1
    fun k => (on k.1 k.2).1
  have s : (M.prior P n).wt 1 = (M.prior P n).pr (fun u => M.ψ u ≠ 0 ∧ ¬ bad u) 1 + (M.prior P n).pr bad 1 := by
    rw [Prog.pr, Prog.pr, ← Prog.ex_plus]
    refine sum_congr rfl fun k _ => ?_
    by_cases c : M.ψ ((M.prior P n).out k) = 0
    · rw [show (M.prior P n).K k 1 = 0 from (on k.1 k.2).2 c]; simp
    · by_cases d : bad ((M.prior P n).out k) <;> simp [c, d]
  have e := EP.entry_energy hP a b (Eng.unit hn w)
  rw [c, ← Eng.lab_en hν, ← Eng.lab_wt] at e
  have p := Eng.prior_pr hP hν o hn w bad
  have z := mul_nonneg η0 (show 0 ≤ (M.prior P n).pr bad 1 from Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)
  change (M.prior P n).ex _ 1 ≤ P.e2 * (M.prior P n).wt 1 + _ at e
  rw [s] at e r ⊢
  linarith
end bad

/-- The two entry programs: each draws its index in proportion to c_i. -/
def Ops.entryD {M : Data σ} (P : Ops M) (cm : ℕ → ℝ) (r n : ℕ) : Game σ.Hs σ.Hs M.Msg M.Dg :=
  draw (range r) cm fun i => P.entry cm n i 0
def Ops.entryH {M : Data σ} (P : Ops M) (cm : ℕ → ℝ) (r n : ℕ) : Game σ.Hs σ.Hs M.Msg M.Dg :=
  draw ((range r).sigma range) (fun x => cm x.1) fun x => P.entry cm n x.1 (x.2 + 1)
/-- One key: the data, filters and reads, and the final state φ. -/
structure Inst (σ : Sig) where
  M : Data σ
  P : Ops M
  φ : σ.Hs
namespace Inst
variable (I : Inst σ)
structure Ok (cm : ℕ → ℝ) (Φ : FPar) (r n t lb : ℕ) (η : ℝ) : Prop where
  hyp : I.M.Hyp r n t lb
  ops : I.P.Ok cm
  fit : I.P.Fit Φ cm r t
  unit : ‖I.φ‖ ^ 2 = 1
  η : I.P.η ≤ η
  sy : ∀ u, I.M.valid u ≠ ∅ → I.M.SY
/-- b_Θ, and the chance p that a measurement of φ has a selected form with label in Θ. -/
def b (Θ : I.M.U → Prop) : ℝ := ∑ u, if Θ u then ‖pj (I.M.occ u) I.φ‖ ^ 2 else 0
def p (Θ : I.M.U → Prop) : ℝ := ‖pj (fun b => ∃ u, Θ u ∧ I.M.occ u b) I.φ‖ ^ 2
/-- W for all labels that occur. -/
def W : Prop := ∀ u, pj (I.M.occ u) I.φ ≠ 0 → I.M.W u
/-- Three ways to start: the state Π_u M_Z φ/√n as it is; after Cut and Amp; after one Cut. -/
def plain (Φ : FPar) (n : ℝ) : Prog ℂ σ.Hs I.M.U := Eng.lab (Prog.one () (ket ((I.P.eng Φ I.φ).Ψ n)))
def amp (Φ : FPar) (Q : EP) (n : ℝ) : Prog ℂ σ.Hs I.M.U := (I.P.eng Φ I.φ).prior Q n
def once (Φ : FPar) (Q : EP) (n : ℝ) : Prog ℂ σ.Hs I.M.U := (I.P.eng Φ I.φ).prior1 Q n
variable {I} {cm : ℕ → ℝ} {Φ : FPar} {r n t lb : ℕ} {η : ℝ} (o : I.Ok cm Φ r n t lb η)
include o
theorem Ok.wt : ∑ u, ‖(I.P.eng Φ I.φ).ψ u‖ ^ 2 ≤ n := by simpa [o.unit] using Ops.eng_wt (P := I.P) (Φ := Φ) I.φ o.hyp
theorem Ok.cover {u : I.M.U} (w : I.M.W u) : (I.P.eng Φ I.φ).Cover η u := fun tb e y hy =>
  (o.ops.eng_cover I.φ o.hyp (o.sy u) w tb e y hy).trans
    (add_le_add le_rfl (mul_le_mul_of_nonneg_right o.η (sq_nonneg _)))
theorem Ok.ν_pos : 0 < r → 0 < Φ.ν := fun r0 => lt_of_lt_of_le (add_pos_of_nonneg_of_pos o.ops.x0
  (Finset.sum_pos (fun i _ => o.ops.cm0 i) ⟨0, mem_range.2 r0⟩)) o.fit.ν
theorem Ok.b_le (n0 : 0 < n) (Θ : I.M.U → Prop) : I.b Θ / n ≤ I.p Θ := by
  rw [div_le_iff₀' (by exact_mod_cast n0)]
  refine le_trans (sum_le_sum fun u _ => ?_) (pj_count I.M.occ (fun b => by convert Ops.occ_count o.hyp b) _)
  split_ifs with c
  · rw [← Module.End.mul_apply, pj_mul_of fun b k => ⟨u, c, k⟩]
  · positivity
theorem Ok.entry_valid : (I.P.entryD cm r n).Valid I.M.hd ∧ (I.P.entryH cm r n).Valid I.M.h :=
  ⟨draw_valid (fun i => (o.ops.cm0 i).le) fun i _ => o.ops.entry_valid o.hyp (Nat.zero_le i),
    draw_valid (fun x => (o.ops.cm0 x.1).le) fun x hx =>
      o.ops.entry_valid o.hyp (j := x.2 + 1) (mem_range.1 (mem_sigma.1 hx).2)⟩
theorem Ok.plain_wt (n0 : 0 < n) (c : ℂ) : (I.plain Φ n).wt c ≤ ‖c‖ ^ 2 := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  rw [plain, Eng.lab_wt, Prog.wt, Prog.ex_one, ket_ap, norm_smul, mul_pow, Eng.Ψ_norm n1.le]
  exact mul_le_of_le_one_right (sq_nonneg _) ((div_le_one n1).2 o.wt)
end Inst

section keys
variable {Key : Type} [Fintype Key] (π : Key → ℝ) (I : Key → Inst σ) (cm : ℕ → ℝ) (Φ : FPar) (r n lb : ℕ)
/-- Bounds on the mean advantages of the two entry programs: Cd for h_d, Ch for h. -/
structure AdvIn (Cd Ch : ℝ) : Prop where
  d : |∑ k, π k * ((I k).P.entryD cm r n).diff (I k).φ| ≤ Cd
  h : |∑ k, π k * ((I k).P.entryH cm r n).diff (I k).φ| ≤ Ch
/-- Bounds on the mean advantages of the game of Fill and of Find after the start p₀. -/
structure AdvRun (p₀ : ∀ k, Prog ℂ σ.Hs (I k).M.U) (Cf X : ℝ) : Prop where
  fill : |∑ k, π k * (grid Φ.J lb (((I k).P.eng Φ (I k).φ).game (p₀ k))).diff 1| ≤ Cf
  find : ∑ k, π k * (((I k).P.eng Φ (I k).φ).find (p₀ k)).pr
    (fun o => (I k).M.CoT o.1 o.2.1 o.2.2 ∨ (I k).M.CoB o.1 o.2.1 o.2.2) 1 ≤ X
variable {π I cm Φ r n lb}
theorem AdvRun.hash {p₀ : ∀ k, Prog ℂ σ.Hs (I k).M.U} {Cf X : ℝ} (a : AdvRun π I Φ lb p₀ Cf X) :
    ∑ k, π k * ((I k).P.eng Φ (I k).φ).hash (p₀ k) lb Φ.J 1 ≤ Φ.J / 2 * (lb * Cf) + X := by
  obtain ⟨b1, b2⟩ := mean_grid (J := Φ.J) (lb := lb) a.fill
  have c : ∑ k, π k * (((I k).P.eng Φ (I k).φ).find (p₀ k)).pr
    (fun o => ((I k).P.eng Φ (I k).φ).Co o.1 o.2.1 o.2.2) 1 ≤ X := a.find
  simp only [Eng.hash, grid_diff, mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum]
  linarith
theorem Inst.Ok.advIn0 {I : Inst σ} {t : ℕ} {η : ℝ} (o : I.Ok cm Φ r n t lb η) (a : Function.Injective I.M.hd)
    (b : Function.Injective I.M.h) : AdvIn (fun _ : Unit => 1) (fun _ => I) cm r n 0 0 := by
  constructor <;> rw [Fintype.sum_unique, one_mul]
  exacts [(o.entry_valid.1.adv_inj a _).le, (o.entry_valid.2.adv_inj b _).le]
variable {t : ℕ} {η : ℝ} (o : ∀ k, (I k).Ok cm Φ r n t lb η) (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) (n0 : 0 < n)
  {B Cd Ch Cf X : ℝ} (f1 : ∀ k, (I k).P.F1 (I k).φ ≤ B) (a : AdvIn π I cm r n Cd Ch)
include o π0 π1 n0 f1 a
/-- The entry lemma. -/
theorem gam_mean : ∑ k, π k * (I k).P.Gam (I k).φ ≤ B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) := by
  obtain ⟨k0⟩ : Nonempty Key := by
    by_contra c; rw [not_nonempty_iff] at c; simp at π1
  refine (sum_le_sum fun k _ => mul_le_mul_of_nonneg_left (((o k).ops.entry_le (o k).hyp n0 (I k).φ).trans
    (sub_le_sub_right (f1 k) _)) (π0 k)).trans ?_
  simp only [mul_sub, sum_sub_distrib, ← sum_mul, π1, one_mul, mul_left_comm (π _) (n : ℝ), ← mul_sum _ _ (n : ℝ)]
  rw [sub_eq_add_neg, ← mul_neg]
  refine add_le_add le_rfl (mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg n))
  have c0 := (o k0).ops.cm0
  have e : ∀ k, ∑ i ∈ range r, cm i * ∑ j ∈ range (i + 1), ((I k).P.entry cm n i j).diff (I k).φ
      = (∑ i ∈ range r, cm i) * ((I k).P.entryD cm r n).diff (I k).φ
        + (∑ i ∈ range r, cm i * i) * ((I k).P.entryH cm r n).diff (I k).φ := fun k => by
    have := draw_diff (s := (range r).sigma range) (g := fun x => (I k).P.entry cm n x.1 (x.2 + 1)) (fun x => c0 x.1) (I k).φ
    simp only [sum_sigma, sum_const, card_range, nsmul_eq_mul, mul_comm _ (cm _), ← mul_sum] at this
    rw [Ops.entryD, Ops.entryH, ← draw_diff c0, ← this, ← sum_add_distrib]
    exact sum_congr rfl fun i _ => by rw [sum_range_succ']; ring
  have a1 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a.d) (sum_nonneg fun i (_ : i ∈ range r) => (c0 i).le)
  have a2 := mul_le_mul_of_nonneg_left ((neg_le_abs _).trans a.h)
    (sum_nonneg fun i (_ : i ∈ range r) => mul_nonneg (c0 i).le (Nat.cast_nonneg i))
  simp only [e, mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum, ← mul_assoc (cm _), ← sum_mul]
  linarith
/-- No word is read; every witness of a label in Θ gives a collision. -/
theorem main_amp_no_read (hη : η = 0) (nv : ∀ k u, (I k).M.valid u = ∅) (Θ : ∀ k, (I k).M.U → Prop) (w : ∀ k u, Θ k u → (I k).M.W u)
    (c : AdvRun π I Φ lb (fun k => (I k).plain Φ n) Cf X) :
    ∑ k, π k * (I k).b (Θ k) ≤ B + n * (Φ.ζ + ∑ i ∈ range r, cm i * (Cd + i * Ch) + (Φ.J / 2 * (lb * Cf) + X)) := by
  subst hη
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have k := sum_le_sum fun k (_ : k ∈ univ) => mul_le_mul_of_nonneg_left ((Eng.plain ((o k).ops.eng (I k).φ (o k).hyp
    (o k).fit) le_rfl (o k).fit.par.ζ0.le (fun u c => (o k).cover (w k u c)) n1 (o k).wt).trans
    (add_le_add (((o k).ops.en_le _ _).trans_eq (by rw [(o k).ops.eT_zero _ fun u _ => nv k u, add_zero])) le_rfl)) (π0 k)
  simp only [sub_zero, one_mul, mul_add, sum_add_distrib, mul_left_comm (π _) (n : ℝ), ← mul_sum, ← sum_mul, π1] at k
  have g := gam_mean o π0 π1 n0 f1 a
  have e := mul_le_mul_of_nonneg_left c.hash n1.le
  change ∑ k, π k * (I k).b (Θ k) ≤ _ + (_ + n * ∑ k, π k * ((I k).P.eng Φ (I k).φ).hash ((I k).plain Φ n) lb Φ.J 1) at k
  linarith
variable {Q : EP} (hQ : Q.Hyp) (hν : Q.ν = Φ.ν) (r0 : 0 < r) (w : ∀ k, (I k).W) (c0 : 0 < 1 - Q.e2 - (η + Φ.ζ))
  {Θ : ∀ k, (I k).M.U → Prop} {eT : ℝ} (he : ∑ k, π k * (I k).P.eT (I k).φ (Θ k) ≤ eT)
include he in
theorem gam_mean' : ∑ k, π k * ((I k).P.Gam (I k).φ + (I k).P.eT (I k).φ (Θ k))
    ≤ B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + eT := by
  simp only [mul_add (π _), sum_add_distrib]
  exact add_le_add (gam_mean o π0 π1 n0 f1 a) he
include hQ hν r0 c0 he
/-- The main theorem; W may fail on bad labels, whose weight joins Hash. -/
theorem main_amp_bound_bad {bad : ∀ k, (I k).M.U → Prop} (w : ∀ k u, pj ((I k).M.occ u) (I k).φ ≠ 0 → ¬ bad k u → (I k).M.W u)
    {Xb : ℝ} (hb : ∑ k, π k * ((I k).b (bad k) / n) ≤ Xb) (hC : 1 ≤ Q.C) {ω0 : ℝ} (ω : 0 ≤ ω0) (hm : 1 ≤ 2 * ((1 - Q.δ) ^ 2 * (ω0 / n)) * Q.m ^ 2)
    (hδ : 4 * Q.C * Q.m ^ 2 * Q.ν * Q.δ ^ 2 ≤ (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * ω0)
    (c : AdvRun π I Φ lb (fun k => (I k).amp Φ Q n) Cf X) :
    ∑ k, π k * (I k).p (Θ k) ≤ (B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + eT) / Q.e1 + ω0
      + (ω0 + (Φ.J / 2 * (lb * Cf) + X + 4 * Q.C * Q.m ^ 2 * Xb) / ((1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C))) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have W0 : (0 : ℝ) < 1 - (3 / 4) ^ Q.C := sub_pos.2 (pow_lt_one₀ (by norm_num) (by norm_num) (by omega))
  have e := fun k => hν ▸ (o k).ops.eng (I k).φ (o k).hyp (o k).fit
  have ν := fun k => hν ▸ (o k).ν_pos r0
  have k := keyed π (fun k => (I k).p (Θ k)) (fun k => (I k).b (Θ k))
    (fun k => (I k).P.Gam (I k).φ + (I k).P.eT (I k).φ (Θ k)) (fun k => ((I k).amp Φ Q n).wt 1)
    (fun k => Q.e2 * ((I k).amp Φ Q n).wt 1 + (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * ω0) π0 π1
    (Hash := Φ.J / 2 * (lb * Cf) + X + 4 * Q.C * Q.m ^ 2 * Xb) hQ.e0 ω W0 c0
    (fun k => add_nonneg (sum_nonneg fun u _ => ((o k).ops.Fs_pos u).nonneg _) ((o k).ops.eT_nonneg _ _)) (fun k => (o k).unit ▸ (pj_proj _).le _)
    (fun k => Ops.p_le (P := (I k).P) (Φ := Φ) _ _) (fun k => Prog.ex_nonneg _ _ fun _ _ => sq_nonneg _)
    (fun k hv => Eng.prior_heavy hQ (ν k) (e k) n1 (o k).wt _ hm (le_trans (add_le_add
      (div_le_div_of_nonneg_right ((o k).ops.en_le _ _) hQ.e0.le) le_rfl) hv)) (fun k => le_rfl) (by
      refine le_trans ?_ (add_le_add le_rfl (add_le_add c.hash (mul_le_mul_of_nonneg_left hb (by positivity))))
      rw [mul_sum, ← sum_add_distrib, ← sum_add_distrib]
      refine sum_le_sum fun k _ => ?_
      rw [mul_left_comm, ← mul_add, ← mul_add]
      have := Eng.prior_run_bad hQ (ν k) (e k) n1 (o k).wt ((o k).ops.η0.trans (o k).η) (bad k)
        fun u c d => (o k).cover (w k u c d)
      have b : ((I k).P.eng Φ (I k).φ).b (bad k) = (I k).b (bad k) := rfl
      rw [b] at this
      exact mul_le_mul_of_nonneg_left (by simp only [Inst.amp]; linarith) (π0 k))
  rw [add_div (_ + _ * Xb), mul_div_cancel_left₀ _ (mul_pos c0 W0).ne'] at k
  linarith [div_le_div_of_nonneg_right (gam_mean' o π0 π1 n0 f1 a he) hQ.e0.le]
include w
/-- The main theorem. -/
theorem main_amp_bound (hC : 1 ≤ Q.C) {ω0 : ℝ} (ω : 0 ≤ ω0) (hm : 1 ≤ 2 * ((1 - Q.δ) ^ 2 * (ω0 / n)) * Q.m ^ 2)
    (hδ : 4 * Q.C * Q.m ^ 2 * Q.ν * Q.δ ^ 2 ≤ (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * ω0)
    (c : AdvRun π I Φ lb (fun k => (I k).amp Φ Q n) Cf X) :
    ∑ k, π k * (I k).p (Θ k) ≤ (B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + eT) / Q.e1 + ω0
      + (ω0 + (Φ.J / 2 * (lb * Cf) + X) / ((1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C))) := by
  simpa using main_amp_bound_bad o π0 π1 n0 f1 a hQ hν r0 c0 he (bad := fun _ _ => False) (fun k u c _ => w k u c) (Xb := 0)
    (by simp [Inst.b]) hC ω hm hδ c
/-- The main theorem with no key: if the last term is below 1 it is not paid, and b obeys the bound. -/
theorem main_amp_bound_fixed [Unique Key] {ω0 : ℝ} (hm : 1 ≤ 2 * ((1 - Q.δ) ^ 2 * (ω0 / n)) * Q.m ^ 2)
    (hδ : 4 * Q.C * Q.m ^ 2 * Q.ν * Q.δ ^ 2 ≤ (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * ω0)
    (c : AdvRun π I Φ lb (fun k => (I k).amp Φ Q n) Cf X)
    (small : Φ.J / 2 * (lb * Cf) + X < (1 - Q.e2 - (η + Φ.ζ)) * (1 - (3 / 4) ^ Q.C) * (1 - ω0)) :
    (I default).b (Θ default)
      ≤ (B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + eT) / Q.e1 + ω0 := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have g := gam_mean' o π0 π1 n0 f1 a he
  have s := c.hash
  rw [Fintype.sum_unique] at g s π1
  rw [π1, one_mul] at g s
  have k := Eng.fixed hQ (hν ▸ (o default).ν_pos r0) (hν ▸ (o default).ops.eng _ (o default).hyp (o default).fit) n1
    (o default).wt ((o default).ops.η0.trans (o default).η) (fun u c => (o default).cover (w default u c)) c0.le
    (Θ default) hm (by simp only [Inst.amp] at s; linarith)
  exact k.le.trans (add_le_add (div_le_div_of_nonneg_right (((o default).ops.en_le _ _).trans g) hQ.e0.le) le_rfl)
/-- One copy of the start (quantum advice). -/
theorem main_amp_bound_advice (c : AdvRun π I Φ lb (fun k => (I k).once Φ Q n) Cf X) :
    (1 - Q.e2 - (η + Φ.ζ)) * (1 - Q.δ) ^ 2 * (∑ k, π k * (I k).b (Θ k)
      - (B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + eT) / Q.e1) ≤ n * (Φ.J / 2 * (lb * Cf) + X + Q.ν * Q.δ ^ 2) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have z : 0 ≤ (1 - Q.e2 - (η + Φ.ζ)) * (1 - Q.δ) ^ 2 := mul_nonneg c0.le (sq_nonneg _)
  have k := sum_le_sum fun k (_ : k ∈ univ) => mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left
    (sub_le_sub_left (div_le_div_of_nonneg_right ((o k).ops.en_le _ _) hQ.e0.le) _) z)
    (Eng.advice hQ (hν ▸ (o k).ν_pos r0) (hν ▸ (o k).ops.eng _ (o k).hyp (o k).fit) n1 (o k).wt
      ((o k).ops.η0.trans (o k).η) (fun u c => (o k).cover (w k u c)) c0.le (Θ k))) (π0 k)
  have g := div_le_div_of_nonneg_right (gam_mean' o π0 π1 n0 f1 a he) hQ.e0.le
  have e := mul_le_mul_of_nonneg_left c.hash n1.le
  generalize (1 - Q.e2 - (η + Φ.ζ)) * (1 - Q.δ) ^ 2 = y at *
  simp only [mul_left_comm (π _) y, mul_left_comm (π _) (n : ℝ), ← mul_sum, mul_sub (π _), mul_add (π _), sum_sub_distrib,
    sum_add_distrib, ← sum_mul, π1, one_mul, ← mul_div_assoc, ← sum_div] at k
  simp only [mul_add (π _), sum_add_distrib] at g
  refine (mul_le_mul_of_nonneg_left (sub_le_sub_left g _) z).trans (k.trans ?_)
  simp only [Inst.once] at e
  linarith
end keys

end QueryEngine
