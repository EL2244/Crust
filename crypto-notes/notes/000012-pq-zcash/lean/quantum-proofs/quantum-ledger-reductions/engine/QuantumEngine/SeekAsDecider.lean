import QuantumEngine.FlatEnergyTheorem
import QuantumEngine.TwoColumnInstance
/-! Seek as a decider; the corollary that adds a charge, beside the flat-energy theorem and beside the decider theorem; instances. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding hiding Flags
noncomputable section
namespace QueryEngine

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

open Classical
namespace Eng
variable {U Ω Pl Vv Str Dg O An Out : Type} [Fintype U] [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv]
  [Fintype Str] [Fintype O] [Fintype An] {M : Eng E F U Ω Pl Vv Str Dg O} (K : Dc G U (Bx Pl Vv × O) An Out) {n : ℝ} {m : ℕ}
  (hn : 0 < n) (w : ∑ u, ‖M.ψ u‖ ^ 2 ≤ n) (hm : 0 < m) {h : ℕ → Str → Dg} {lb J : ℕ} {ν ζ : ℝ} (o : M.Ok h lb J ν ζ)
include hn w hm o
/-- One key: (1 − ζ) s ≤ (s/σ) Γ/n + hash, s = g1 σ. -/
theorem runD' (hc : ∀ u, M.ψ u ≠ 0 → K.can u → M.Cover 0 u)
    (co : ∀ u tb b, M.ψ u ≠ 0 → K.can u → M.Co u tb b → ∀ c, ‖c‖ ^ 2 ≤ 4 * (K.fin (u, tb, b)).pr K.win c) :
    (1 - ζ) * (g1 m (M.σD K n) * M.σD K n)
      ≤ (if M.σD K n = 0 then 0 else g1 m (M.σD K n) * (M.en K.can / n)) + M.hashD K n m lb J := by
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
      ≤ if M.σD K n = 0 then 0 else g1 m (M.σD K n) * (M.en K.can / n) := by
    rw [priorD_ex K hn w hm _ hv, norm_one, one_pow, one_mul]
    split_ifs with z
    · rw [show Th (K.fl) (M.ΨD K n) = 0 by simpa [σD] using z]; simp
    refine mul_le_mul_of_nonneg_left ((sum_le_sum fun x _ => ?_).trans ((sumD (M := M) (n := n) K (fun u x => if K.can u then
      ev (M.s u).H x else 0) fun u a x => by rw [hv, mul_ite, mul_zero]).trans_le (le_of_eq ?_)))
      (g1_nonneg _ _)
    · rw [Th, blk_ap]; split_ifs with a b b
      exacts [le_rfl, by simp [ΨD, show K.v x.1 x.2 = 0 from by_contra fun z => b ⟨_, z, a⟩],
        by simpa using (o.fill _).pos.nonneg _, by simp]
    · simp only [Eng.en, sum_div, ite_div, zero_div]
      exact sum_congr rfl fun u _ => if_congr Iff.rfl ((ev_vsmul _ _ _).trans
        (by rw [inv_pow, Real.sq_sqrt hn.le, div_eq_inv_mul])) rfl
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
theorem decider_bound_signed' {a p : ℝ} (e : a * n = (4 * m ^ 2 - 1) / 3) (a1 : a ≤ 1 / 4) (p1 : p ≤ 1)
    (pb : p ≤ M.b K.sure) :
    a * ((1 - ζ) * (1 - 1.1 * a) * p) ≤ a * M.en K.can + M.hashD K n m lb J := by
  have s0 : 0 ≤ M.σD K n := sq_nonneg _
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < a := by by_contra k; push Not at k; nlinarith
  have A := amp_try_scalar hm s0 (σD_le K hn w) hn e a1
  have e0 : 0 ≤ M.en K.can := sum_nonneg fun u _ => by split_ifs; exacts [(o.fill u).pos.nonneg _, le_rfl]
  refine le_trans ?_ ((runD' K hn w hm o hc co).trans (add_le_add ?_ le_rfl))
  · have := mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (le_min p1 (pb.trans (bD_le K hn)))
      (show 0 ≤ a * (1 - 1.1 * a) by nlinarith)).trans A.1) (sub_nonneg.2 ζ1)
    linarith
  · split_ifs with z
    · positivity
    · have g : g1 m (M.σD K n) ≤ a * n := le_of_mul_le_mul_right (by linarith [A.2]) (s0.lt_of_ne' z)
      exact (mul_le_mul_of_nonneg_right g (by positivity)).trans_eq (by field_simp)
end Eng

variable {σ : Sig}
section seek
variable {M : Data σ} {Ky : Type} [Fintype Ky] [Nonempty Ky] (D : KeyD M Ky) {j m : ℕ} (hj : tq Ky j ^ 2 ≤ 1) (hm : 0 < m)
  (bk : M.U → M.Wit → M.Msg × M.Msg) (call : M.U → Ky → M.Msg)
/-- Seek raises the flag if the label is sound and no valid key came out.  Given a witness with a valid key, Seek' looks
for another key and the two calls are the pair; else the pair is bk. -/
def KeyD.seek : Decider ℂ M (Ky × Bool) where
  v u := dec (D.key u) j
  unit _ := dec_unit hj _
  fl x := D.sound x.1 ∧ ¬ (x.2.2 = true ∧ D.valid x.1 x.2.1)
  brk u w := if D.valid u (D.ky w) then (sec (fun k => D.key u k ∧ k ≠ D.ky w) m).bind fun k =>
    Prog.one (call u k, call u (D.ky w)) 1 else Prog.one (bk u w) 1
  wt u w c := by
    split_ifs
    · simpa only [Prog.wt, Prog.ex_bind, Prog.ex_one, Module.End.one_apply] using sec_le _ hm c
    · simp [Prog.wt]
  g0 := 1
  g1 := norm_one
theorem KeyD.seek_spec (P : Ops M) (φ : σ.Hs) : (∀ u, Inst.ΘK ⟨M, P, φ⟩ D u → (D.seek hj hm bk call).sure u) ∧
    (∀ u, (Inst.dc ⟨M, P, φ⟩ (D.seek hj hm bk call)).can u →
      Inst.ΘK ⟨M, P, φ⟩ D u ∨ D.sound u ∧ ∃ k k', D.key u k ∧ D.key u k' ∧ k ≠ k') ∧
    ((Fintype.card Ky : ℝ) ≤ 2 * m ^ 2 → (∀ u k k', D.key u k → D.key u k' → k ≠ k' → M.Coll M.h (call u k, call u k')) →
      (∀ u w, pj (M.occ u) φ ≠ 0 → D.sound u → M.Rel u.2.2 u.2.1 w → ¬ D.valid u (D.ky w) → M.Coll M.h (bk u w)) →
      Inst.WD ⟨M, P, φ⟩ (D.seek hj hm bk call)) := by
  have two : ∀ u a k, dec (D.key u) j a ≠ 0 → ¬ (a.2 = true ∧ D.valid u a.1) → D.valid u k → ∃ k', D.key u k' ∧ k' ≠ k :=
    fun u a k n f v => by
      by_contra q; push Not at q
      exact f (dec_exact hj (k := k) (fun k' => ⟨q k', fun e => e ▸ D.vk _ _ v⟩) a n ▸ ⟨rfl, v⟩)
  refine ⟨fun u t a _ => ⟨t.1, fun c => t.2 _ c.2⟩, fun u ⟨a, n, f⟩ => ?_, fun hm' c b u ne ⟨a, n, f⟩ w r => ?_⟩
  · refine (Classical.em _).imp (fun t => ⟨f.1, t⟩) fun t => ⟨f.1, ?_⟩
    push Not at t
    obtain ⟨k, v⟩ := t
    obtain ⟨k', x⟩ := two u a k n f.2 v
    exact ⟨k', k, x.1, D.vk _ _ v, x.2⟩
  · by_cases v : D.valid u (D.ky w)
    · refine le_trans (by simp) ((sec_pr (two u a _ n f.2 v) hm' 1).trans ?_)
      simp only [seek, if_pos v, Prog.pr, Prog.ex_bind, Prog.ex_one, Module.End.one_apply]
      refine Prog.ex_mono _ _ fun k => ?_
      split_ifs with x y
      exacts [le_rfl, absurd (c _ _ _ x.1 (D.vk _ _ v) x.2) y, sq_nonneg _, le_rfl]
    · simp only [seek, if_neg v, Prog.pr, Prog.ex_one, if_pos (b u w ne f.1 r v)]; norm_num
end seek

variable {Key An : Type} [Fintype Key] [Fintype An] {π : Key → ℝ} (π0 : ∀ k, 0 ≤ π k) (π1 : ∑ k, π k = 1)
include π0 π1
/-- The charged corollary beside the decider theorem: the charge is on labels where the flag cannot be raised. -/
theorem onceD {M : Key → Data σ} (S : ∀ κ, Std (M κ)) (φ : Key → σ.Hs) (N : ∀ κ, σ.Pt → (M κ).Lab → σ.Bs → Prop)
    (hw : ∀ κ, (M κ).Msg → (M κ).Dg) (Brk : ∀ κ, (M κ).U → σ.Bs → (M κ).Wit → (M κ).Msg × (M κ).Msg)
    {D : ∀ κ, Decider G (M κ) An} {Φ : FPar} {n lb m r t : ℕ} {cm : ℕ → ℝ} {e Ψ Cf X α e1 y' T' : ℝ} (s : ∀ κ, (S κ).Hyp e cm)
    (o : ∀ κ, Inst.Ok ⟨M κ, (S κ).ops, φ κ⟩ cm Φ r n t lb 0) (n0 : 0 < n) (g : ∑ κ, π κ * (S κ).ops.Gam (φ κ) ≤ Ψ)
    (nv : ∀ κ u, (M κ).valid u = ∅) (w : ∀ κ, Inst.WD ⟨M κ, (S κ).ops, φ κ⟩ (D κ)) (hm : 0 < m)
    (c : AdvD π (fun κ => ⟨M κ, (S κ).ops, φ κ⟩) D Φ n lb m Cf X) (hα : α = (4 * m ^ 2 - 1) / (3 * n)) (a1 : α ≤ 1 / 4)
    (e0 : 0 < e1) (he : e1 ≤ (1 - Φ.ζ) * (1 - 1.1 * α)) {ν' : Num} {bad' : ∀ κ, (M κ).U → Prop}
    (o' : ∀ κ, Inst.Ok ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩ ν'.cm ν'.Φ ν'.r ν'.n ν'.t ν'.lb ν'.η)
    (h' : SecondL π ν' y' (fun κ => ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩) bad') (t' : ν'.Tail Key y' T')
    (he' : 1.03 * e1 ≤ ν'.P.e1) :
    ∑ κ, π κ * Inst.p ⟨M κ, (S κ).ops, φ κ⟩ (D κ).sure + ∑ κ, π κ * Inst.p ⟨_, (S κ).once (N κ) (hw κ) (Brk κ), φ κ⟩
      (fun u => ¬ (Inst.dc ⟨M κ, (S κ).ops, φ κ⟩ (D κ)).can u)
      ≤ Ψ / e1 + (Φ.J / 2 * (lb * Cf) + 4 * X) / (α * ((1 - Φ.ζ) * (1 - 1.1 * α))) + T' := by
  have n1 : (0 : ℝ) < n := by exact_mod_cast n0
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < α := hα ▸ div_pos (by nlinarith) (by positivity)
  have z0 := e0.trans_le he
  refine (add_le_add le_rfl (h'.tail π0 π1 o' _ t')).trans ?_
  rw [← add_assoc]
  refine add_le_add (le_trans ?_ (add_le_add (div_le_div_of_nonneg_right g e0.le)
    (div_le_div_of_nonneg_right c.hash (by positivity)))) le_rfl
  simp only [sum_div, ← sum_add_distrib, mul_div_assoc, ← mul_add]
  refine sum_le_sum fun κ _ => mul_le_mul_of_nonneg_left ?_ (π0 κ)
  have k := Eng.decider_bound_signed' (M := Inst.engK ⟨M κ, (S κ).ops, φ κ⟩ Φ) (Inst.dc ⟨M κ, (S κ).ops, φ κ⟩ (D κ)) n1 (o κ).wt hm (o κ).engK
    (fun u _ _ => (o κ).coverK u) (w κ).co (o κ).fit.par.ζ1 (a := α) (p := Inst.p ⟨M κ, (S κ).ops, φ κ⟩ (D κ).sure)
    (by rw [hα]; field_simp) a1 (((pj_proj _).le _).trans_eq (o κ).unit) (Ops.p_le (P := (S κ).ops) (Φ := Φ) _ _)
  rw [← mul_assoc, ← le_div_iff₀' (by positivity), add_div, mul_div_mul_left _ _ a0.ne'] at k
  rw [← le_sub_iff_add_le, add_sub_right_comm]
  refine k.trans (add_le_add (le_sub_iff_add_le.2 ?_) le_rfl)
  simp only [Eng.en, Ops.Gam, sum_div]
  refine sum_add_distrib.ge.trans (sum_le_sum fun u _ => ?_)
  have p := ((o κ).ops.Fs_pos u).nonneg (pj ((M κ).occ u) (φ κ))
  by_cases d : (Inst.dc ⟨M κ, (S κ).ops, φ κ⟩ (D κ)).can u
  · rw [if_pos d, if_neg (not_not.2 d), zero_div, add_zero]
    exact div_le_div₀ p ((ev_add _ _ _).trans (by rw [(o κ).ops.Ezero u _ (nv κ u), zero_add]; rfl)).le e0 he
  · rw [if_neg d, if_pos d, zero_div, zero_add]
    exact (div_le_div₀ (by positivity) ((s κ).once_le (o κ).hyp u _) (by positivity) he').trans_eq
      (mul_div_mul_left _ _ (by norm_num))
set_option synthInstance.maxSize 1024
attribute [local irreducible] Nest.prj Nest.H Nest.J Nest.j Nest.form Eng.keptV
omit π0 π1 in
theorem One.part_add (I : One σ) (Θ : I.M.U → Prop) : I.part Θ + I.part (fun u => ¬ Θ u) = 1.002 * I.inst.P.Gam I.φ := by
  rw [One.part, One.part, ← sum_add_distrib, Ops.Gam, mul_sum]
  refine sum_congr rfl fun u _ => ?_
  by_cases d : Θ u
  · rw [if_pos d, if_neg (not_not.2 d), add_zero]
  · rw [if_neg d, if_pos d, zero_add]
/-- The charged corollary beside the flat-energy theorem. -/
theorem FlatD.once {ν ν' : NumU} {y y' T' Ψ : ℝ} {I : Key → One σ} {D : ∀ κ, Decider G (I κ).M An} (h : FlatD π ν y I D)
    (g : ∑ κ, π κ * (I κ).inst.P.Gam (I κ).φ ≤ Ψ) {C : ∀ κ, ChargeU (I κ)} {bad' : ∀ κ, (I κ).M.U → Prop}
    (h' : SecondU π ν' (fun κ => (C κ).one) bad') (t' : ν'.Tail Key y' T') (he : ν.Q.e ≤ ν'.Q.e) :
    ∑ κ, π κ * (I κ).inst.p (D κ).sure + ∑ κ, π κ * (C κ).one.inst.p (fun u => ¬ ((I κ).inst.dc (D κ)).can u)
      ≤ 1.002 * Ψ / ν.Q.e + ν.pk y + T' := by
  have g0 : ∀ κ u, 0 ≤ 1.002 * ev ((I κ).ops.Fs u) (pj ((I κ).M.occ u) (I κ).φ) := fun κ u =>
    mul_nonneg (by norm_num) (((h.ok κ).ops.Fs_pos u).nonneg _)
  refine (add_le_add (h.bound π0 π1) (h'.tail π0 π1 t' _ _ g0 fun κ u =>
    h'.lam κ ▸ ChargeU.start (h.ok κ) (h'.ok κ) u)).trans ?_
  rw [add_add_add_comm, add_assoc (1.002 * Ψ / _)]
  refine add_le_add (le_trans ?_ (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left g (by norm_num)) h.par.e0.le)) le_rfl
  rw [mul_sum, sum_div, sum_div, ← sum_add_distrib]
  refine sum_le_sum fun κ _ => ?_
  rw [mul_left_comm, ← (I κ).part_add ((I κ).inst.dc (D κ)).can, mul_div_assoc, mul_div_assoc, add_div, mul_add]
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (sum_nonneg fun u _ => by
    split_ifs; exacts [le_rfl, g0 κ u]) h.par.e0 he) (π0 κ))
omit π0 π1
namespace AnyHashToy
variable {W X Y K Rs Msg Dg : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [LinearOrder X] [Fintype Y]
  [DecidableEq Y] [Nonempty Y] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [Nonempty Rs]
  [Fintype Msg] [DecidableEq Msg] [Fintype Dg] [DecidableEq Dg] (out : W → Msg × Msg) {β : Bg}
def Uf (S : Sys K Rs Msg Dg k) {𝒯 : Two W X Y Dg (Vl K k Rs)} (f : 𝒯.Fl β.d) : Use 𝒯 (fun _ => ()) 0 β :=
  { U S out f with τ := fun _ _ => 1 / 2 ^ 20 }
def If (S : Sys K Rs Msg Dg k) {𝒯 : Two W X Y Dg (Vl K k Rs)} (f : 𝒯.Fl β.d) : One (sig2 W X Y Dg K Rs k) :=
  (Uf out S f).one (2 ^ 40) (1 / 2 ^ 10) 1 (fun _ _ => 2 ^ 20 + 1) fun _ _ => 2 ^ 19 + 1
/-- The flag is always raised; the pair is read off the two decoded columns. -/
def Df (S : Sys K Rs Msg Dg k) : Decider ℂ (M X Y S out) Unit :=
  ⟨fun _ => WithLp.toLp 2 fun _ => 1, fun _ => by simp [reg_norm], fun _ => True,
    fun u f => Prog.one ((f false).getD u.2.1, (f true).getD u.2.1) 1, fun _ _ _ => by simp [Prog.wt], 1, norm_one⟩
/-- For any keyed hashes with h_* uncut, any programs and any n ≥ 4: all hypotheses of the flat-energy theorem. -/
theorem flat (π : Key → ℝ) (S : Key → Sys K Rs Msg Dg k) (cw : ∀ κ d, (S κ).cw d = d) {𝒯 : Key → Two W X Y Dg (Vl K k Rs)}
    (f : ∀ κ, (𝒯 κ).Fl β.d) (B : ∀ κ, (f κ).Bud univ β.q β.qc β.Q) (rb : 1 ≤ β.rb) (st : ∀ κ, (𝒯 κ).q ≤ β.Qn)
    (hp : ∀ κ, ((S κ).ok.card : ℝ) ≤ β.p * Fintype.card (Vl K k Rs)) {n : ℕ} (hn : 4 ≤ n) :
    ∃ ν : NumU, ν.n = n ∧ ν.Q.e = 1 / 2 ∧ FlatD π ν n (fun κ => If out (S κ) (f κ)) (fun κ => Df out (S κ)) ∧ ∀ κ,
      (Uf out (S κ) (f κ)).Pay (If out (S κ) (f κ)).α (1.001 * β.p) (2 ^ 20 + 1) ∧
      (𝒯 κ).Pr ((S κ).acc out) ≤ (If out (S κ) (f κ)).inst.p (Df out (S κ)).sure := by
  obtain ⟨P, Q, hP, hQ, p1, p2, p3, q1, q2, q3, q4, q5, c⟩ := num_toy (ν := 2 ^ 41) (by norm_num)
  have n1 : (4 : ℝ) ≤ n := by exact_mod_cast hn
  have cv : (0 : ℝ) < Fintype.card (Vl K k Rs) := by exact_mod_cast Fintype.card_pos
  obtain ⟨Cf, Xc, hf, hx⟩ : ∃ Cf Xc, |∑ κ, π κ * (grid P.J 1 (((If out (S κ) (f κ)).engK 1).gameV P (((If out (S κ) (f κ)).engK 1).priorF
      ((If out (S κ) (f κ)).inst.dc (Df out (S κ))) P Q n))).diff 1| ≤ Cf ∧ ∑ κ, π κ * (((If out (S κ) (f κ)).engK 1).findF
      ((If out (S κ) (f κ)).inst.dc (Df out (S κ))) P Q n).pr ((If out (S κ) (f κ)).M.Coll (S κ).h) 1 ≤ Xc := ⟨_, _, le_rfl, le_rfl⟩
  refine ⟨⟨1, n, 1, 1, fun _ => 2 ^ 20 + 1, P, Q, 0, 0, Cf, Xc, 0, 0⟩, rfl, q1, ⟨fun κ =>
    { hyp := { hyp (S κ) out with count := fun b => ((hyp (S κ) out).count b).trans (show 1 ≤ n by omega) }
      unit := (𝒯 κ).comp.φ_norm
      diag := QueryEngine.LayerBudget.fw_diag _ β.hr β.hg
      ε0 := fun _ _ => one_half_pos.le
      ν0 := by show (0 : ℝ) < 2 ^ 40; norm_num
      e0 := by show (0 : ℝ) ≤ 1 / 2 ^ 10; norm_num
      lam := one_pos.le
      α1 := fun _ _ => by show (1 : ℝ) < 2 ^ 20 + 1; norm_num
      G := fun _ _ => by
        rw [if_neg fun h => h.2]
        show (1 : ℝ) + 2 ^ 40 * (1 / 2) / (2 ^ 20 + 1 - 1) + 0 ≤ 2 ^ 19 + 1; norm_num
      τ := fun _ _ => by show (2 : ℝ) ^ 19 + 1 + 1 ≤ 2 ^ 40 * (1 / 2 ^ 20); norm_num
      τ1 := fun _ _ => le_rfl
      cm0 := fun _ => by show (0 : ℝ) < 2 ^ 20 + 1; norm_num
      cm := fun _ _ => le_rfl
      read := False.elim
      none := fun _ _ => rfl
      par := hP
      floor := p2
      top := fun _ _ => by rw [p1]; show (2 : ℝ) ^ 40 + (2 ^ 19 + 1) + 1 / 2 ^ 10 + 2 ≤ _; norm_num
      places := by rw [p3]; show ((Fintype.card Bool : ℕ) : ℝ) ≤ 200; norm_num },
    fun _ => not_false, fun _ => q2.symm, fun κ u ne _ w r => ?_, show 0 < n by omega, hQ, by simp only [q3]; norm_num,
    lt_of_lt_of_le (by norm_num) c, q5.ge, le_rfl, by
      simp only [NumU.a, q4]; rw [div_le_iff₀ (by linarith)]; norm_num; linarith, hf, hx⟩,
    fun κ => ⟨⟨rfl, fun _ _ _ => mem_univ _, B κ, fun a => le_trans (by simp [Uf, U, M, filter_eq']) rb, st κ,
      ⟨_, fun _ _ => Subset.rfl, hp κ⟩, by have := β.p0; positivity, fun Z i => ?_, by norm_num, fun _ _ => le_rfl⟩, ?_⟩⟩
  · obtain ⟨b, -, hb⟩ := pj_support ne
    have := hW (S κ) out u b w hb.1 r (notMem_empty _)
    have k : ∀ (a : Msg × Msg) (q : Msg × Msg → Prop), q a → 1 / 4 ≤ (Prog.one a (1 : ℂ →ₗ[ℂ] ℂ)).pr q 1 := fun a q c => by
      simp only [Prog.pr, Prog.ex_one, if_pos c]; norm_num
    exact k _ _ ⟨this.1, (cw κ _).symm.trans (this.2.trans (cw κ _))⟩
  · have : dens ((Uf out (S κ) (f κ)).M.ok Z) i ≤ β.p := (div_le_iff₀ cv).2 (hp κ)
    show (2 ^ 20 + 1) * (1 / 2 ^ 20 * _) ≤ _
    linarith [β.p0]
  · rw [← (𝒯 κ).comp_pr]
    exact (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b c =>
      ⟨(_, (out b.1.1).1, ()), fun _ _ => trivial, ⟨⟨rfl, c⟩, rfl⟩, rfl⟩) _
end AnyHashToy

end QueryEngine
