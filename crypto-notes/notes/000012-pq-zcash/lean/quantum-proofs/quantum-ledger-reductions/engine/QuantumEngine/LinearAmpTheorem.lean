import QuantumEngine.MainTermOnce
import QuantumEngine.KeyedBlocks
/-! The main theorem with a linear Amp. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
section scalar
variable {m : ℕ} (hm : 0 < m) {s y a : ℝ} (h1 : s ≤ 1) (e : a * y = (4 * m ^ 2 - 1) / 3) (C : ℕ)
theorem conc {b v : ℝ} (b0 : 0 ≤ b) (b1 : b ≤ 1) (v0 : 0 ≤ v) (v1 : v ≤ 1) : (1 - (1 - b) ^ C) * v ≤ 1 - (1 - b * v) ^ C := by
  induction C with
  | zero => simp
  | succ C ih =>
    have x1 : (1 - b) ^ C ≤ 1 := pow_le_one₀ (by linarith) (by linarith)
    have k := mul_le_mul_of_nonneg_right ih (show 0 ≤ 1 - b * v by nlinarith)
    have := mul_nonneg (mul_nonneg (mul_nonneg b0 v0) (sub_nonneg.2 v1)) (sub_nonneg.2 x1)
    rw [pow_succ, pow_succ]; nlinarith
include hm h1 e
theorem gain_lin (h0 : 0 < s) : gain m s C ≤ C * (a * y) := by
  have k := one_add_mul_le_pow (a := -(g1 m s * s)) (by linarith [g1_one hm h0.le h1]) C
  have b := mul_le_mul_of_nonneg_left (g1_up hm h0.le h1) (Nat.cast_nonneg C)
  refine le_of_mul_le_mul_right ?_ h0
  rw [gain_eq, sub_eq_add_neg 1 (g1 m s * s), e]; linarith
theorem gain_conc (h0 : 0 ≤ s) (y0 : 0 < y) (a1 : a ≤ 1 / 4) :
    (1 - (1 - a * (1 - 1.1 * a)) ^ C) * min 1 (y * s) ≤ gain m s C * s := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < a := by by_contra k; push Not at k; nlinarith
  rw [gain_eq]
  exact (conc C (by nlinarith) (by nlinarith) (le_min one_pos.le (by positivity)) (min_le_left _ _)).trans
    (sub_le_sub_left (pow_le_pow_left₀ (sub_nonneg.2 (g1_one hm h0 h1)) (by linarith [(amp_try_scalar hm h0 h1 y0 e a1).1]) _) _)
end scalar

section eng
variable {E F U Ω Pl Vv Str Dg O : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F] [Fintype U] [Fintype Pl] [DecidableEq Pl]
  [Fintype Vv] [DecidableEq Vv] [Fintype Str] [Fintype O] {M : Eng E F U Ω Pl Vv Str Dg O} {h : ℕ → Str → Dg}
  {lb J : ℕ} {ζ η n y α : ℝ} {P : EP} (hP : P.Hyp) (hν : 0 < P.ν) (o : M.Ok h lb J P.ν ζ) (hn : 0 < n)
  (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) (e : α * y = (4 * P.m ^ 2 - 1) / 3)
include hP e in
theorem EP.entry_lin {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (a : ι† ∘ₗ ι = 1) (b : Proj Y) {ψ : E} {rest : ℂ}
    (u : ‖ψ‖ ^ 2 + ‖rest‖ ^ 2 = 1) {Θ : E →ₗ[ℂ] E} (c : Commute Θ (ι† ∘ₗ Y ∘ₗ ι)) :
    (P.entry ι Y ψ rest).ex (fun _ x => ‖Θ x‖ ^ 2) 1 ≤ P.C * (α * y) * ‖Θ ψ‖ ^ 2 ∧
    (P.entry ι Y ψ rest).ex (fun _ x => ev ((P.ν : ℂ) • (ι† ∘ₗ Y ∘ₗ ι)) x) 1
      ≤ P.e2 * (P.entry ι Y ψ rest).wt 1 + P.C * (α * y) * (P.ν * P.δ ^ 2) := by
  obtain ⟨f, hf, g⟩ := cut_spec a b hP.θ0 hP.θ12 hP.θ2 hP.len hP.two
  have hX := (X_pos (ι := ι) b).sym
  have m1 : (1 : ℝ) ≤ P.m := by exact_mod_cast hP.m0
  have g0 : 0 ≤ α * y := by rw [e]; nlinarith
  have ν0 := hP.ν0
  rw [EP.entry_wt_eq hP a b u, EP.entry_ex hP a b u (fun x => ‖Θ x‖ ^ 2) (fun s x => by rw [map_smul, norm_smul, mul_pow]) 1,
    EP.entry_ex hP a b u _ fun a x => by
      rw [ev, ev, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
        Complex.re_ofReal_mul], norm_one, one_pow, one_mul, one_mul, one_mul]
  by_cases z : cut ι Y P.θ1 P.θ2 P.N P.n ψ = 0
  · simp only [z, map_zero, ev_zero', norm_zero, mul_zero, zero_pow two_ne_zero, zero_add]
    constructor <;> positivity
  have gl := gain_lin hP.m0 (EP.cut_le hP a b u) e P.C (by positivity)
  constructor
  · refine mul_le_mul gl ?_ (sq_nonneg _) (by positivity)
    rw [show Θ (cut ι Y P.θ1 P.θ2 P.N P.n ψ) = cut ι Y P.θ1 P.θ2 P.N P.n (Θ ψ) from
      LinearMap.congr_fun (fn_comm hX hf c) ψ, hf.norm hX, ← sum_co hX]
    refine sum_le_sum fun i _ => mul_le_of_le_one_left (co_nonneg _ _ _) ?_
    have m := el_mem (piso_of a rfl) b i
    rw [Complex.norm_real, Real.norm_eq_abs, sq_abs]
    exact pow_le_one₀ (g _ m.1 m.2).1 (g _ m.1 m.2).2.1
  · have k := mul_le_mul_of_nonneg_left (EP.cut_energy hP a b ψ) (gain_nonneg hP.m0 (sq_nonneg _) (EP.cut_le hP a b u) P.C)
    have l := mul_le_mul gl
      (mul_le_of_le_one_right (show 0 ≤ P.ν * P.δ ^ 2 by positivity) (show ‖ψ‖ ^ 2 ≤ 1 by linarith [sq_nonneg ‖rest‖]))
      (by positivity) (by positivity)
    linarith
include hP hν o hn w e
/-- One key: there is s ≥ 0 (the weight after Cut) that bounds b from above and is bounded by the hash terms. -/
theorem Eng.lin (y0 : 0 < y) (a1 : α ≤ 1 / 4) (η0 : 0 ≤ η) (c0 : 0 ≤ 1 - P.e2 - (η + ζ)) (Θ bad : U → Prop)
    (hc : ∀ u, M.ψ u ≠ 0 → ¬ bad u → M.Cover η u) : ∃ s, 0 ≤ s ∧ (1 - P.δ) ^ 2 * (M.b Θ - M.en Θ / P.e1) ≤ n * s ∧
    (1 - P.e2 - (η + ζ)) * (1 - (1 - α * (1 - 1.1 * α)) ^ P.C) * min 1 (y * s)
      ≤ M.hash (M.prior P n) lb J 1 + P.C * (α * y) * (M.b bad / n + P.ν * P.δ ^ 2) := by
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
  have r := Eng.run o (p₀ := M.prior P n) η0 (cov := fun u => M.ψ u ≠ 0 ∧ ¬ bad u) (fun u k => hc u k.1 k.2) 1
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
/-- b = (4m² − 1)/3y and p_h = (Hash + C b y (δ_W + ν δ²))/(ζ₀ W₀), W₀ = 1 − (1 − b(1 − 1.1b))^C. -/
def Num.a (ν : Num) (y : ℝ) : ℝ := (4 * ν.P.m ^ 2 - 1) / (3 * y)
def Num.ph (ν : Num) (y : ℝ) : ℝ :=
  (ν.Φ.J / 2 * (ν.lb * ν.Cf) + ν.Xc + ν.P.C * (ν.a y * y) * (ν.Xb + ν.P.ν * ν.P.δ ^ 2))
    / ((1 - ν.P.e2 - (ν.η + ν.Φ.ζ)) * (1 - (1 - ν.a y * (1 - 1.1 * ν.a y)) ^ ν.P.C))
/-- (B + entry games + e_Θ)/e₁. -/
def Num.main (ν : Num) (B : ℝ) : ℝ := (B + ν.n * ∑ i ∈ range ν.r, ν.cm i * (ν.Cd + i * ν.Ch) + ν.eT) / ν.P.e1
structure SecondL (π : Key → ℝ) (ν : Num) (y : ℝ) (I : Key → Inst σ) (bad : ∀ κ, (I κ).M.U → Prop) : Prop where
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
  run : AdvRun π I ν.Φ ν.lb (fun κ => (I κ).amp ν.Φ ν.P ν.n) ν.Cf ν.Xc
/-- With the entry games and e_Θ. -/
structure RestL (π : Key → ℝ) (ν : Num) (y : ℝ) (I : Key → Inst σ) (Θ bad : ∀ κ, (I κ).M.U → Prop) : Prop
    extends SecondL π ν y I bad where
  he : ∑ κ, π κ * (I κ).P.eT (I κ).φ (Θ κ) ≤ ν.eT
  entry : AdvIn π I ν.cm ν.r ν.n ν.Cd ν.Ch
variable {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) {ν : Num} {y : ℝ}
section gen
variable {I : Key → Inst σ} {Θ bad : ∀ κ, (I κ).M.U → Prop} (o : ∀ κ, (I κ).Ok ν.cm ν.Φ ν.r ν.n ν.t ν.lb ν.η)
include π0 π1 o
theorem SecondL.core (h : SecondL π ν y I bad) (Θ : ∀ κ, (I κ).M.U → Prop) : ∃ s : Key → ℝ, (∀ κ, 0 ≤ s κ ∧
    (1 - ν.P.δ) ^ 2 * ((I κ).b (Θ κ) - ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ) / ν.P.e1) ≤ ν.n * s κ) ∧
    ∑ κ, π κ * min 1 (y * s κ) ≤ ν.ph y := by
  have n1 : (0 : ℝ) < ν.n := by exact_mod_cast h.n0
  have y0 := n1.trans_le h.hy
  have m1 : (1 : ℝ) ≤ ν.P.m := by exact_mod_cast h.par.m0
  have a0 : 0 < ν.a y := div_pos (by nlinarith) (by positivity)
  have a1 := h.a1
  choose s s0 s1 s2 using fun κ => Eng.lin h.par (h.hν ▸ (o κ).ν_pos h.r0) (h.hν ▸ (o κ).ops.eng (I κ).φ (o κ).hyp (o κ).fit)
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
theorem SecondL.en (h : SecondL π ν y I bad) (Θ : ∀ κ, (I κ).M.U → Prop) : ∑ κ, π κ * (I κ).p (Θ κ)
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
variable {B : ℝ} (f1 : ∀ κ, (I κ).P.F1 (I κ).φ ≤ B) (h : RestL π ν y I Θ bad)
include f1 h
theorem RestL.main : (∑ κ, π κ * ((I κ).P.eng ν.Φ (I κ).φ).en (Θ κ)) / ν.P.e1 ≤ ν.main B :=
  div_le_div_of_nonneg_right ((sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ((o κ).ops.en_le _ _) (π0 κ)).trans
    (gam_mean' o π0 π1 h.n0 f1 h.entry h.he)) h.par.e0.le
theorem RestL.bound : ∑ κ, π κ * (I κ).p (Θ κ) ≤ ν.main B + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  (h.toSecondL.en π0 π1 o Θ).trans (add_le_add (h.main π0 π1 o f1) le_rfl)
theorem RestL.fixed [Unique Key] (small : ν.ph y < 1) :
    (I default).b (Θ default) ≤ ν.main B + ν.n * ν.ph y / y / (1 - ν.P.δ) ^ 2 := by
  obtain ⟨s, a, b⟩ := h.toSecondL.core π0 π1 o Θ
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
theorem once_lin {ν' : Num} {y' : ℝ} {I' : Key → Inst σ} {Θ' bad' : ∀ κ, (I' κ).M.U → Prop}
    (h' : SecondL π ν' y' I' bad') (o' : ∀ κ, (I' κ).Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) {ρ x : ℝ}
    (he : ρ * ν.P.e1 ≤ ν'.P.e1) (en : ∀ κ, ((I' κ).P.eng ν'.Φ (I' κ).φ).en (Θ' κ)
      ≤ ρ * (∑ u, if Θ κ u then 0 else ev ((I κ).P.Fs u) (pj ((I κ).M.occ u) (I κ).φ)) + x) :
    ∑ κ, π κ * (I κ).p (Θ κ) + ∑ κ, π κ * (I' κ).p (Θ' κ)
      ≤ ν.main B + ν.ph y / (1 - ν.P.δ) ^ 2 + x / ν'.P.e1 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 := by
  have a := h.toSecondL.en π0 π1 o Θ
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
structure FullL (π : Key → ℝ) (ν : Num) (y : ℝ) (U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β) (Θ bad : ∀ κ, (U κ).M.U → Prop) : Prop
    extends RestL π ν y (fun κ => (U κ).inst) Θ bad where
  ok : ∀ κ, (U κ).Ok ν.e ν.cb ν.η ν.cm ν.Φ ν.r ν.n ν.t ν.lb
def Num.Psi (ν : Num) (N : ℕ) : ℝ := ν.main (1.03 * (ν.β.Lam ^ 2 * ν.e + ν.cb * ν.β.res ν.Γ N))
variable {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β} {Θ bad bad' : ∀ κ, (U κ).M.U → Prop} (h : FullL π ν y U Θ bad)
include π0 π1 h
theorem FullL.bound : ∑ κ, π κ * (U κ).inst.p (Θ κ) ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 :=
  h.toRestL.bound π0 π1 (fun κ => (h.ok κ).inst) fun κ => (h.ok κ).F1
theorem onceL {ν' : Num} {y' : ℝ} {C : ∀ κ, Charge (U κ)} (c : ∀ κ, (C κ).Ok ν') (hr : ν'.r = ν.r) (ht : ν'.t = ν.t)
    (hl : ν'.lb = ν.lb) (h' : SecondL π ν' y' (fun κ => (C κ).inst) bad') (he : 1.03 * ν.P.e1 ≤ ν'.P.e1) :
    (∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η) ∧
    ∑ κ, π κ * ‖pj (fun b => ∃ u, (U κ).M.occ u b ∧ (Θ κ u ∨ (C κ).N u.1 u.2.2 b)) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.Psi (Fintype.card Y) + ν.ph y / (1 - ν.P.δ) ^ 2 + ν'.ph y' / (1 - ν'.P.δ) ^ 2 := by
  have o' : ∀ κ, (C κ).inst.Ok ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η := fun κ =>
    ⟨by rw [hr, ht, hl]; exact (h.ok κ).hyp.charge (c κ).count, (h.ok κ).std.once_ok (h.ok κ).hyp (c κ).cm0 (c κ).cm1,
      (c κ).fit, (𝒯 κ).comp.φ_norm, (c κ).η0, fun _ v => absurd rfl v⟩
  refine ⟨o', ?_⟩
  have a := once_lin π0 π1 (fun κ => (h.ok κ).inst) (fun κ => (h.ok κ).F1) h.toRestL h' o'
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
/-- Cut exists for any δ, with any m and C. -/
theorem ep_lin {ν e1 e2 δ : ℝ} (e0 : 0 < e1) (e12 : e1 < e2) (eν : e2 ≤ ν) (δ0 : 0 < δ) (δ1 : δ ≤ 1) {m : ℕ} (m0 : 0 < m)
    (C : ℕ) : ∃ P : EP, P.Hyp ∧ P.ν = ν ∧ P.e1 = e1 ∧ P.e2 = e2 ∧ P.δ = δ ∧ P.m = m ∧ P.C = C ∧ P.n = P.N + 1 ∧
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
    by show 2 ≤ Nat.find ex + 1; omega, sp, by show δ ≤ 1; linarith, m0⟩, rfl, rfl, rfl, rfl, rfl, rfl, rfl, ?_⟩
  · show e1 ≤ ν * Real.sin θ1 ^ 2; rw [← ea, mul_div_cancel₀ _ ν0.ne']
  · show ν * Real.sin θ2 ^ 2 ≤ e2; rw [← eb, mul_div_cancel₀ _ ν0.ne']
  · show ((Nat.find ex : ℕ) : ℝ) ≤ 1 + √ν * Real.log (4 * (Nat.find ex : ℕ) / δ) / (√e2 - √e1)
    rw [hN, Nat.cast_succ, add_comm, add_le_add_iff_left, le_div_iff₀ se]
    have l : N * (θ2 - θ1) ≤ Real.log (4 * (1 + N) / δ) := by
      rw [Real.le_log_iff_exp_le (by positivity), le_div_iff₀ δ0]
      rw [Real.exp_neg, ← div_eq_mul_inv, lt_div_iff₀ (Real.exp_pos _)] at mn
      linarith
    nlinarith [mul_le_mul_of_nonneg_left gap (Nat.cast_nonneg N), mul_le_mul_of_nonneg_left l sν.le]

end QueryEngine
