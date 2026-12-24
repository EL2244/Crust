import QuantumEngine.KeyBoundsModel
/-! A bound for any decider on the label. -/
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
/-- A unitary controlled by the label leaves the unit vector v u on fresh registers; fl is the flag; fin is run after
Find and wins with an output in win. -/
structure Dc (G U T An Out : Type) [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G] [Fintype An] where
  v : U → Reg An ℂ
  unit : ∀ u, ‖v u‖ ^ 2 = 1
  fl : U × An → Prop
  fin : U × T → Prog ℂ G Out
  wt : ∀ t c, (fin t).wt c ≤ ‖c‖ ^ 2
  win : Out → Prop
def Dc.sure {U T An Out : Type} [Fintype An] (K : Dc G U T An Out) (u : U) : Prop := ∀ a, K.v u a ≠ 0 → K.fl (u, a)
def Dc.can {U T An Out : Type} [Fintype An] (K : Dc G U T An Out) (u : U) : Prop := ∃ a, K.v u a ≠ 0 ∧ K.fl (u, a)
namespace Eng
variable {U Ω Pl Vv Str Dg O An Out : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
  [Fintype Str] [Fintype O] [Fintype An] (M : Eng E F U Ω Pl Vv Str Dg O) (K : Dc G U (Bx Pl Vv × O) An Out) (n : ℝ) (m : ℕ)
/-- n^(-1/2) Σ |u⟩ ψ_u ⊗ v_u. -/
def ΨD : Reg (U × An) E := WithLp.toLp 2 fun x => K.v x.1 x.2 • M.Ψ n x.1
/-- One try of Amp towards the flag, then the measurement of the label and of the fresh registers. -/
def priorD : Prog ℂ E U :=
  (ampP (pr (M.ΨD K n) ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)) (pin ∘ₗ Th K.fl) m 1).bind fun _ => Prog.meas (fun x => x.1) QuantumRewinding.cmp
def findD : Prog ℂ G Out := (M.find (M.priorD K n m)).bind fun o => drop.bind fun _ => K.fin o
def σD : ℝ := ‖Th (K.fl) (M.ΨD K n)‖ ^ 2
-- 6 / 14.21 < 1/2 is the constant from the proof of Fill (logged-pcd-quantum-lemmas, part 1).
def hashD (lb J : ℕ) : ℝ := 6 / 14.21 * ∑ i ∈ range J, ∑ l ∈ range lb, (M.game (M.priorD K n m) i l).diff 1
  + 4 * (M.findD K n m).pr (K.win) 1
variable {M n m} (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) (hm : 0 < m)
theorem κD_piso : PIso ((pin : Reg (U × An) E →ₗ[ℂ] Pr (Reg (U × An) E) ℂ) ∘ₗ Th (K.fl)) :=
  piso_of (Θ := Th (K.fl)) (gram_eq (Th_proj _) fun x => by
    show ‖pr (Th (K.fl) x) (0 : ℂ)‖ ^ 2 = _
    simp [pr_norm]) (by rw [comp_assoc]; exact congrArg _ (Th_proj _).idem)
theorem κD_adj (x : Reg (U × An) E) (c : ℂ) : (pin ∘ₗ Th (K.fl))† (pr x c) = Th (K.fl) x := by
  rw [adjoint_comp, comp_apply, pin_adj, sym_adj (Th_proj _).sym]
theorem sumD (f : U → E → ℝ) (hf : ∀ u (a : ℂ) x, f u (a • x) = ‖a‖ ^ 2 * f u x) :
    ∑ x, f x.1 (M.ΨD K n x) = ∑ u, f u (M.Ψ n u) := by
  rw [Fintype.sum_prod_type]
  simp only [ΨD, hf, ← sum_mul, ← reg_norm, K.unit, one_mul]
include hn
theorem bD_le : M.b K.sure ≤ n * M.σD K n := by
  rw [← div_le_iff₀' hn, ← (Th_facts (M := M) _ one_pos hn.le).2.2.1, reg_norm, σD, reg_norm]
  simp only [Th, blk_ap]
  rw [← sumD K (fun u x => ‖(@ite _ (K.sure u) (propDecidable _) (1 : E →ₗ[ℂ] E) 0) x‖ ^ 2)
    fun u a x => by rw [map_smul, norm_smul, mul_pow]]
  refine sum_le_sum fun x _ => ?_
  split_ifs with a b b
  exacts [le_rfl, by simp [ΨD, show K.v x.1 x.2 = 0 from by_contra fun z => b (a _ z)], by simp, le_rfl]
include w
theorem sD_unit : ‖pr (M.ΨD K n) ((√(1 - ‖M.Ψ n‖ ^ 2) : ℝ) : ℂ)‖ = 1 := unit_of (by
  rw [pr_norm, reg_norm, sumD K (fun _ x => ‖x‖ ^ 2) fun _ a x => by rw [norm_smul, mul_pow], ← reg_norm, unit hn w])
theorem σD_le : M.σD K n ≤ 1 := by rw [σD, ← κD_adj]; exact good_le (sD_unit K hn w) (κD_piso K)
theorem priorD_out (k) (c : ℂ) : ∃ (a : ℂ) (y : An), (M.priorD K n m).K k c = a • M.ψ ((M.priorD K n m).out k) ∧
    (a ≠ 0 → K.fl ((M.priorD K n m).out k, y) ∧ K.v ((M.priorD K n m).out k) y ≠ 0) := by
  obtain ⟨k, u, y⟩ := k
  obtain ⟨a, e⟩ := ampP_out (sD_unit K hn w) (κD_piso K) m 1 k c
  rw [κD_adj] at e
  refine ⟨if K.fl (u, y) then a * (K.v u y * ((√n)⁻¹ : ℝ)) else 0, y, (congrArg (· (u, y)) e).trans ?_, fun ne => ?_⟩
  · show a • Th (K.fl) (M.ΨD K n) (u, y) = _ • M.ψ u
    rw [Th, blk_ap]; split_ifs <;> simp [ΨD, Ψ, smul_smul]
  · split_ifs at ne with d
    exacts [⟨d, fun z => ne (by rw [show K.v u y = 0 from z]; simp)⟩, absurd rfl ne]
include hm
theorem priorD_ex (f : U → E → ℝ) (hf : ∀ u (a : ℂ) x, f u (a • x) = ‖a‖ ^ 2 * f u x) (c : ℂ) :
    (M.priorD K n m).ex f c = ‖c‖ ^ 2 * (g1 m (M.σD K n) * ∑ x, f x.1 (Th (K.fl) (M.ΨD K n) x)) := by
  have := ampP_ex (sD_unit K hn w) (κD_piso K) hm (fun y => ∑ x, f x.1 (y x))
    (fun a y => by simp only [PiLp.smul_apply, hf, mul_sum]) 1 c
  rw [κD_adj, gain, gain, mul_zero, add_zero] at this
  rw [σD, ← this]
  simp only [priorD, Prog.ex_bind, Prog.ex_meas]; rfl
theorem priorD_wt (c : ℂ) : (M.priorD K n m).wt c = ‖c‖ ^ 2 * (g1 m (M.σD K n) * M.σD K n) := by
  rw [Prog.wt, priorD_ex K hn w hm (fun _ x => ‖x‖ ^ 2) fun _ a x => by rw [norm_smul, mul_pow], ← reg_norm]; rfl
theorem priorD_le (c : ℂ) : (M.priorD K n m).wt c ≤ ‖c‖ ^ 2 := by
  rw [priorD_wt K hn w hm]
  exact mul_le_of_le_one_right (sq_nonneg _) (g1_one hm (sq_nonneg _) (σD_le K hn w))
variable {h : ℕ → Str → Dg} {lb J : ℕ} {ν ζ : ℝ} (o : M.Ok h lb J ν ζ)
include o
theorem findD_wt (c : ℂ) : (M.findD K n m).wt c ≤ ‖c‖ ^ 2 := by
  refine le_trans ?_ ((find_wt o c).trans (priorD_le K hn w hm c))
  rw [findD, Prog.wt, Prog.ex_bind]
  refine Prog.ex_mono _ _ fun k => le_trans ?_ (drop_wt _).le
  rw [Prog.ex_bind]
  exact Prog.ex_mono _ _ fun i => K.wt _ _
/-- One key: (1 − ζ) s ≤ (s/σ) Γ/n + hash, s = g1 σ. -/
theorem runD (hc : ∀ u, M.ψ u ≠ 0 → K.can u → M.Cover 0 u)
    (co : ∀ u tb b, M.ψ u ≠ 0 → K.can u → M.Co u tb b → ∀ c, ‖c‖ ^ 2 ≤ 4 * (K.fin (u, tb, b)).pr K.win c) :
    (1 - ζ) * (g1 m (M.σD K n) * M.σD K n)
      ≤ (if M.σD K n = 0 then 0 else g1 m (M.σD K n) * (M.en (fun _ => True) / n)) + M.hashD K n m lb J := by
  have r := run o (p₀ := M.priorD K n m) le_rfl (cov := fun u => M.ψ u ≠ 0 ∧ K.can u) (fun u c => hc u c.1 c.2) 1
    fun k => by
      obtain ⟨a, -, e, -⟩ := priorD_out K hn w k 1
      rw [e]; exact (M.𝒦 _).smul_mem _ (o.mem _)
  have e : (M.priorD K n m).pr (fun u => M.ψ u ≠ 0 ∧ K.can u) 1 = (M.priorD K n m).wt 1 := sum_congr rfl fun k _ => by
    obtain ⟨a, y, e, d⟩ := priorD_out K hn w k 1
    by_cases z : (M.priorD K n m).K k 1 = 0
    · rw [z]; simp
    · rw [e, smul_eq_zero, not_or] at z
      exact if_pos ⟨z.2, y, (d z.1).2, (d z.1).1⟩
  have hv : ∀ u (a : ℂ) x, ev (M.s u).H (a • x) = ‖a‖ ^ 2 * ev (M.s u).H x := fun u a x => by
    rw [ev, ev, map_smul, inner_smul_left, inner_smul_right, ← mul_assoc, Complex.conj_mul', ← Complex.ofReal_pow,
      Complex.re_ofReal_mul]
  have en : (M.priorD K n m).ex (fun u x => ev (M.s u).H x) 1
      ≤ if M.σD K n = 0 then 0 else g1 m (M.σD K n) * (M.en (fun _ => True) / n) := by
    rw [priorD_ex K hn w hm _ hv, norm_one, one_pow, one_mul]
    split_ifs with z
    · rw [show Th (K.fl) (M.ΨD K n) = 0 by simpa [σD] using z]; simp
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => ?_).trans ((sumD (M := M) (n := n) K _ hv).trans_le (le_of_eq ?_)))
      (g1_nonneg _ _)
    · rw [Th, blk_ap]; split_ifs
      exacts [le_rfl, by simpa using (o.fill _).pos.nonneg _]
    · simp only [Eng.en, if_true, sum_div]
      exact sum_congr rfl fun u _ => (ev_vsmul _ _ _).trans (by rw [inv_pow, Real.sq_sqrt hn.le, div_eq_inv_mul])
  have f : (M.find (M.priorD K n m)).pr (fun o => M.Co o.1 o.2.1 o.2.2) 1 ≤ 4 * (M.findD K n m).pr (K.win) 1 := by
    rw [findD, Prog.pr, Prog.pr, Prog.ex_bind, ← Prog.ex_cmul]
    refine Prog.ex_mono _ _ fun k => ?_
    obtain ⟨a, y, e, d⟩ := priorD_out K hn w k.1 1
    have nn : ∀ (p : Prog E G Out) x, 0 ≤ 4 * p.ex (fun a y => if K.win a then ‖y‖ ^ 2 else 0) x :=
      fun p x => mul_nonneg (by norm_num) (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity)
    by_cases z : (M.priorD K n m).K k.1 1 = 0
    · refine le_trans (le_of_eq ?_) (nn _ _)
      rw [show (M.find (M.priorD K n m)).K k 1 = 0 by
        show (((M.s _).fill.bind fun tb => Prog.meas (fun o => (_, tb, o)) M.Fd).K k.2) ((M.priorD K n m).K k.1 1) = 0
        rw [z, map_zero]]
      simp
    rw [e, smul_eq_zero, not_or] at z
    have d := d z.1
    have z := z.2
    rw [show (M.priorD K n m).out k.1 = ((M.find (M.priorD K n m)).out k).1 from rfl] at d z
    generalize (M.find (M.priorD K n m)).K k 1 = x
    generalize (M.find (M.priorD K n m)).out k = t at d z
    by_cases c : M.Co t.1 t.2.1 t.2.2
    swap; · exact le_trans (if_neg c).le (nn _ _)
    refine (if_pos c).trans_le ?_
    rw [← drop_wt, Prog.ex_bind, ← Prog.ex_cmul]
    exact Prog.ex_mono _ _ fun i => co _ _ _ z ⟨y, d.2, d.1⟩ c _
  rw [e, priorD_wt K hn w hm, norm_one, one_pow, one_mul, hash] at r
  rw [hashD]; linarith
variable (hc : ∀ u, M.ψ u ≠ 0 → K.can u → M.Cover 0 u)
  (co : ∀ u tb b, M.ψ u ≠ 0 → K.can u → M.Co u tb b → ∀ c, ‖c‖ ^ 2 ≤ 4 * (K.fin (u, tb, b)).pr K.win c) (ζ1 : ζ ≤ 1)
include hc co ζ1
theorem decider_bound_signed {a p : ℝ} (e : a * n = (4 * m ^ 2 - 1) / 3) (a1 : a ≤ 1 / 4) (p1 : p ≤ 1)
    (pb : p ≤ M.b K.sure) :
    a * ((1 - ζ) * (1 - 1.1 * a) * p) ≤ a * M.en (fun _ => True) + M.hashD K n m lb J := by
  have s0 : 0 ≤ M.σD K n := sq_nonneg _
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < a := by by_contra k; push Not at k; nlinarith
  have A := amp_try_scalar hm s0 (σD_le K hn w) hn e a1
  have e0 : 0 ≤ M.en fun _ => True := sum_nonneg fun u _ => by rw [if_pos trivial]; exact (o.fill u).pos.nonneg _
  refine le_trans ?_ ((runD K hn w hm o hc co).trans (add_le_add ?_ le_rfl))
  · have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_min p1 (pb.trans (bD_le K hn)))
      (show 0 ≤ a * (1 - 1.1 * a) by nlinarith)).trans A.1) (sub_nonneg.2 ζ1)
    linarith
  · split_ifs with z
    · positivity
    · have g : g1 m (M.σD K n) ≤ a * n := le_of_mul_le_mul_right (by linarith [A.2]) (s0.lt_of_ne' z)
      exact (mul_le_mul_of_nonneg_right g (by positivity)).trans_eq (by field_simp)
omit ζ1 in
/-- The decider bound, no key. -/
theorem decider_bound_nokey {ω0 Hash : ℝ} (hω : n ≤ 2 * ω0 * m ^ 2) (H0 : 0 ≤ Hash) (hH : M.hashD K n m lb J ≤ Hash)
    (c0 : 0 < 1 - ζ - 4 * Hash) :
    M.b K.sure ≤ max ω0 (M.en (fun _ => True) / (1 - ζ - 4 * Hash)) := by
  refine (bD_le K hn).trans ?_
  rcases le_total (n * M.σD K n) ω0 with l | l
  · exact l.trans (le_max_left _ _)
  refine le_trans ?_ (le_max_right _ _)
  have q := g1_low (m := m) (σD_le K hn w) (le_of_mul_le_mul_left (a := n) (by
    nlinarith [mul_le_mul_of_nonneg_right l (sq_nonneg (m : ℝ))]) hn)
  have r := runD K hn w hm o hc co
  rw [if_neg fun z => by rw [z] at q; norm_num at q] at r
  have g0 : 0 < g1 m (M.σD K n) := (g1_nonneg _ _).lt_of_ne fun z => by rw [← z] at q; norm_num at q
  rw [le_div_iff₀ c0, mul_assoc, ← le_div_iff₀' hn]
  refine le_of_mul_le_mul_left ?_ g0
  nlinarith [mul_le_mul_of_nonneg_left q H0]
end Eng

variable {σ : Sig}
variable (G) in
/-- The decider, and a program that gets the label and a witness and outputs a pair of strings. -/
structure Decider (M : Data σ) (An : Type) [Fintype An] where
  v : M.U → Reg An ℂ
  unit : ∀ u, ‖v u‖ ^ 2 = 1
  fl : M.U × An → Prop
  brk : M.U → M.Wit → Prog ℂ G (M.Msg × M.Msg)
  wt : ∀ u w c, (brk u w).wt c ≤ ‖c‖ ^ 2
  g0 : G
  g1 : ‖g0‖ = 1
/-- The flag is raised surely. -/
def Decider.sure {M : Data σ} {An : Type} [Fintype An] (D : Decider G M An) (u : M.U) : Prop := ∀ a, D.v u a ≠ 0 → D.fl (u, a)
namespace Inst
variable (I : Inst σ) {An : Type} [Fintype An] (D : Decider G I.M An)
theorem CoT_ex {u tb b} (c : I.M.CoT u tb b) : ∃ x, I.M.Coll I.M.h x ∧ ∃ p v l, tb p = some v ∧
    x = ((I.M.ch u.2.1 u.2.2).lk v l, (I.M.ch u.2.1 u.2.2).lk (I.M.val u.1 b p) l) :=
  let ⟨p, _, v, e, l, _, k⟩ := c; ⟨_, k, p, v, l, e, rfl⟩
/-- After Find: output a differing link if there is one, else run brk on the decoded witness. -/
def dc : Dc G I.M.U (Bx I.M.Pl I.M.Vv × σ.Bs) An (I.M.Msg × I.M.Msg) where
  v := D.v
  unit := D.unit
  fl := D.fl
  fin o := if c : I.M.CoT o.1 o.2.1 o.2.2 then Prog.one (I.CoT_ex c).choose (ket D.g0) else
    D.brk o.1 (I.M.dec o.1.2.2 (fun p => I.M.col (o.2.1 p)) (I.M.msg o.1.1 o.2.2) (I.M.coin o.1.1 o.2.2))
  wt o c := by
    split_ifs
    · simp [Prog.wt, ket_ap, norm_smul, D.g1]
    · exact D.wt _ _ _
  win := I.M.Coll I.M.h
/-- Where the flag can be raised, the label and any witness give a collision of h with chance at least 1/4. -/
def WD : Prop := ∀ u, pj (I.M.occ u) I.φ ≠ 0 → (∃ a, D.v u a ≠ 0 ∧ D.fl (u, a)) → ∀ w, I.M.Rel u.2.2 u.2.1 w →
  1 / 4 ≤ (D.brk u w).pr (I.M.Coll I.M.h) 1
variable {I D}
theorem WD.co {Φ : FPar} (w : I.WD D) (u tb b) (ne : (I.engK Φ).ψ u ≠ 0) (s : (I.dc D).can u) (c : (I.engK Φ).Co u tb b)
    (x : ℂ) : ‖x‖ ^ 2 ≤ 4 * ((I.dc D).fin (u, tb, b)).pr (I.dc D).win x := by
  by_cases d : I.M.CoT u tb b
  · simp only [dc, dif_pos d, Prog.pr, Prog.ex_one, if_pos (I.CoT_ex d).choose_spec.1, ket_ap, norm_smul, D.g1, mul_one]
    linarith [sq_nonneg ‖x‖]
  · have k := mul_le_mul_of_nonneg_left (w u ne s _ (c.resolve_left d).2.1) (sq_nonneg ‖x‖)
    simp only [dc, dif_neg d]
    generalize D.brk _ _ = p at k ⊢
    have e : p.pr (I.M.Coll I.M.h) x = ‖x‖ ^ 2 * p.pr (I.M.Coll I.M.h) 1 := by
      rw [Prog.pr, Prog.pr, ← Prog.ex_cmul]
      refine sum_congr rfl fun a _ => ?_
      rw [show p.K a x = x • p.K a 1 by rw [← map_smul, smul_eq_mul, mul_one]]
      simp only [norm_smul, mul_pow, mul_ite, mul_zero]
    linarith
end Inst

section keys
variable {Key An : Type} [Fintype Key] [Fintype An] (π : Key → ℝ) (I : Key → Inst σ)
  (D : ∀ k, Decider G (I k).M An) (Φ : FPar) (n lb m : ℕ)
/-- Bounds on the mean advantages of the games of Fill and of the finder. -/
structure AdvD (Cf X : ℝ) : Prop where
  fill : |∑ k, π k * (grid Φ.J lb (((I k).engK Φ).game (((I k).engK Φ).priorD ((I k).dc (D k)) n m))).diff 1| ≤ Cf
  find : ∑ k, π k * (((I k).engK Φ).findD ((I k).dc (D k)) n m).pr ((I k).M.Coll (I k).M.h) 1 ≤ X
variable {π I D Φ n lb m}
theorem AdvD.hash {Cf X : ℝ} (a : AdvD π I D Φ n lb m Cf X) :
    ∑ k, π k * ((I k).engK Φ).hashD ((I k).dc (D k)) n m lb Φ.J ≤ Φ.J / 2 * (lb * Cf) + 4 * X := by
  have b := mean_grid (J := Φ.J) (lb := lb) a.fill
  have c : ∑ k, π k * (((I k).engK Φ).findD ((I k).dc (D k)) n m).pr ((I k).dc (D k)).win 1 ≤ X := a.find
  simp only [Eng.hashD, grid_diff, mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum]
  linarith [b.1, b.2]
variable {cm : ℕ → ℝ} {r t : ℕ} (o : ∀ k, (I k).Ok cm Φ r n t lb 0) (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1) (n0 : 0 < n)
  {B Cd Ch Cf X : ℝ} (f1 : ∀ k, (I k).P.F1 (I k).φ ≤ B) (a : AdvIn π I cm r n Cd Ch) (nv : ∀ k u, (I k).M.valid u = ∅)
  (w : ∀ k, (I k).WD (D k)) (hm : 0 < m)
  (c : AdvD π I D Φ n lb m Cf X)
include o π0 π1 n0 f1 a nv w hm c
theorem decider_mean_signed {α : ℝ} (e : α = (4 * m ^ 2 - 1) / (3 * n)) (a1 : α ≤ 1 / 4) :
    (1 - Φ.ζ) * (1 - 1.1 * α) * ∑ k, π k * (I k).p (D k).sure
      ≤ B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch) + (Φ.J / 2 * (lb * Cf) + 4 * X) / α := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < α := e ▸ div_pos (by nlinarith) (by positivity)
  have k := sum_le_sum fun k (_ : k ∈ univ) => mul_le_mul_of_nonneg_left ((Eng.decider_bound_signed (M := (I k).engK Φ) ((I k).dc (D k)) n1 (o k).wt hm
    (o k).engK (fun u _ _ => (o k).coverK u) (w k).co (o k).fit.par.ζ1 (a := α) (p := (I k).p (D k).sure)
    (by rw [e]; field_simp) a1 (((pj_proj _).le _).trans_eq (o k).unit) (Ops.p_le (P := (I k).P) (Φ := Φ) _ _)).trans
    (add_le_add (mul_le_mul_of_nonneg_left ((o k).enK (nv k)) a0.le) le_rfl)) (π0 k)
  simp only [mul_add, sum_add_distrib, mul_left_comm (π _), ← mul_sum] at k
  rw [← sub_le_iff_le_add', le_div_iff₀' a0]
  linarith [mul_le_mul_of_nonneg_left (gam_mean o π0 π1 n0 f1 a) a0.le, c.hash]
theorem decider_mean_nokey [Unique Key] {ω0 : ℝ} (hω : n ≤ 2 * ω0 * m ^ 2) (c0 : 0 < 1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X)) :
    (I default).b (D default).sure
      ≤ max ω0 ((B + n * ∑ i ∈ range r, cm i * (Cd + i * Ch)) / (1 - Φ.ζ - 4 * (Φ.J / 2 * (lb * Cf) + 4 * X))) := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have g := gam_mean o π0 π1 n0 f1 a
  have h := c.hash
  have f := c.find
  rw [Fintype.sum_unique] at π1 g h f
  rw [π1, one_mul] at g h f
  have X0 : 0 ≤ X := le_trans (Prog.ex_nonneg _ _ fun _ _ => by split_ifs <;> positivity) f
  exact (Eng.decider_bound_nokey (M := (I default).engK Φ) ((I default).dc (D default)) n1 (o _).wt hm (o _).engK (fun u _ _ => (o _).coverK u) (w _).co hω
    (by linarith [(mean_grid (J := Φ.J) (lb := lb) c.fill).2]) h c0).trans (max_le_max le_rfl
      (div_le_div_of_nonneg_right (((o _).enK (nv _)).trans g) c0.le))
end keys

end QueryEngine
