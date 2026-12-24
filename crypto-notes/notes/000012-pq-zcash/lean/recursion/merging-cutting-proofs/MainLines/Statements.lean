import MainLines.Toy
import MainLines.Variants
import Extraction.SixRoundNode
import Extraction.NodeChecksLinear
/-!
# Main statements

M.space.PP is the product measure of the main extended run and all infinite tapes. Ev A is the event that A holds
for all long enough cuts of the tapes; MeanU f is the mean of the limit of f. Time is counted in draws.
-/
open Finset BigOperators Classical
namespace TapeTheorems.CompiledLine.MainStatementsModel
open Car Sys Space Main
variable {S : Sys} (M : Main S)

/-- The hypotheses on M. |Link| = 2^μ; N is N*; S.wb is w-bar. -/
structure Hyp (Q T : ℕ) (κ N : ℝ) : Prop where
  hQ : ∀ H, M.t.nq H ≤ Q
  QT : Q ≤ T
  hT : ∀ s, #(M.flds s) ≤ T
  hκ : M.law.P (fun H => ¬ M.Clash H ∧ ¬ M.Read H) ≤ κ
  hN : ∀ H, #(M.Need H) ≤ N
  Z0 : 0 < N * S.wb
  work : M.Work T N
variable {Q T : ℕ} {κ N : ℝ}

/-- The main theorem; m, mN, mL bound the three maxima. -/
theorem main_theorem_form (ok : S.OK) {Ψ} (wt : S.Weights Ψ) (h : Hyp M Q T κ N) :
    (∀ m, S.Max (S.Λ T (1 + Ψ) (S.F + Ψ)) m → M.fail ≤
      κ + 1.5 * Q * T / Fintype.card S.Link + T / S.W' + N * S.wb * T * (1 / S.W' + 1 / S.W) + Q * m) ∧
    (∀ mN, S.Max S.ΛN mN → M.TN ≤ Q * mN) ∧
    ∀ mL, S.Max S.ΛL mL → M.space.MeanU (fun ω tp => ∑ a ∈ M.Need ω.1, M.fillTime ω tp a) ≤ .ofReal (Q * mL) := by
  refine ⟨fun m hm => ?_, fun m hm => M.TN_le.trans (budget h.hQ (fun _ _ _ _ => (ΛNL0 _ _ _ _).1) hm),
    fun m hm => M.space.MeanU_le (fun _ _ => sum_nonneg fun _ _ => fillTime_nonneg _ _ _) fun n => (M.fill_cost ok n).trans
      (budget h.hQ (fun _ _ _ _ => (ΛNL0 _ _ _ _).2) hm)⟩
  linarith [M.fail_weights ok wt T.cast_nonneg h.Z0 h.work, M.not_open Q T h.hQ h.hT h.QT h.hκ, budget h.hQ (Λ0 ok T.cast_nonneg
    (P := 1 + Ψ) (G := S.F + Ψ) (fun _ _ _ => add_nonneg zero_le_one (wt.Ψ0 _ _ _)) fun _ _ _ => add_nonneg (F0 _ _ _) (wt.Ψ0 _ _ _)) hm]

/-- The main theorem in its simplest case, with N* = cb Q (need_card). -/
theorem simplest (ok : S.OK) {sz Nb cb ℓ k1 k2 r t F ε} (s : Simplest S sz Nb cb ℓ k1 k2 r t F ε) (h : Hyp M Q T κ (cb * Q)) :
    M.fail ≤ κ + 1.5 * Q * T / Fintype.card S.Link +
      cb * Q * (3 * ε + 324 * Nb ^ 2 / Fintype.card S.K) +
      12 * cb * S.wb * (ℓ + Nb * (k1 + 1) * (k2 + 1) * (F + 3) * (r + t + 3)) * (Q * T / S.W) := by
  refine ((main_theorem_form M ok (weights_of_sizes (by positivity) sz s.α s.wn s.rule) h).1 _ (s.max ok T.cast_nonneg)).trans ?_
  have u0 : 0 ≤ (T : ℝ) * S.W⁻¹ := div_nonneg T.cast_nonneg ok.W0.le
  have w3 := s.wb3
  have x1 : (1 : ℝ) ≤ cb * Q := by
    exact_mod_cast Nat.pos_of_ne_zero fun e : cb * Q = 0 => h.Z0.ne' (by rw [← Nat.cast_mul, e]; simp)
  have a6 : (6 : ℝ) ≤ Nb * ((k1 + 1) * (k2 + 1)) := by
    exact_mod_cast s.N6.trans (Nat.le_mul_of_pos_right _ (by positivity))
  have r3 : S.wb * 3 ≤ S.wb * (r + t + 3) := mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (by positivity)) (by linarith)
  have l0 := mul_nonneg (by linarith : 0 ≤ S.wb) (Nat.cast_nonneg (α := ℝ) ℓ)
  have y : 1 ≤ 11 * (S.wb * ℓ) + 12 * (Nb * ((k1 + 1) * (k2 + 1))) * (S.wb * (r + t + 3) - 1) - 2 * S.wb - 3 := by nlinarith
  have := mul_le_mul_of_nonneg_left (one_le_mul_of_one_le_of_one_le x1 y) u0
  simp only [s.full, div_eq_mul_inv]
  linarith
alias items_le := need_card
alias simplest_reader := simple_reader

/-- Variant: no declared integers. S.wn is w = 1/(1 - αΔ). -/
theorem no_integers (ok : S.OK) (h : Hyp M Q T κ N) {α Δ m : ℝ} (hα : ∀ id hd c, S.α id hd c ≤ α) (α0 : 0 ≤ α)
    (lt : α * Δ < 1) (hw : ∀ id hd c, S.wn id hd c = 1 / (1 - α * Δ))
    (hΔ : ∀ H, ∀ a' ∈ M.Need H, ∑ a ∈ M.Need H, ind (¬ S.leaf a.rc.id ∧ M.Below H a a') ≤ Δ)
    (hm : S.Max (S.Λ T S.wn (S.F * S.wn)) m) : M.fail ≤
      κ + 1.5 * Q * T / Fintype.card S.Link + T / S.W' + N * S.wb * T * (1 / S.W' + 1 / S.W) + Q * m := by
  have w := fun id hd c => zero_le_one.trans (ok.wn1 id hd c)
  linarith [M.fail_free ok hα α0 lt hw hΔ T.cast_nonneg h.Z0 h.work, M.not_open Q T h.hQ h.hT h.QT h.hκ,
    budget h.hQ (Λ0 ok T.cast_nonneg (G := S.F * S.wn) w fun _ _ _ => mul_nonneg (F0 _ _ _) (w _ _ _)) hm]

/-- Using witnesses: Win is any event on which the extractor followed by an algorithm solves a problem of work
factor Ws. The charges join Λ before the maximum. -/
theorem using_witnesses (ok : S.OK) {Ψ} (wt : S.Weights Ψ) (h : Hyp M Q T κ N) (Win) {Ws m : ℝ} (W0 : 0 < Ws)
    (hW : M.space.PP Win ≤ .ofReal (T / Ws) * M.space.MeanU fun ω tp =>
      2 + ∑ a ∈ M.Need ω.1, M.rc ω.1 a + ∑ a ∈ M.Need ω.1, M.fillTime ω tp a)
    (hm : S.Max (fun id hd c i => S.Λ T (1 + Ψ) (S.F + Ψ) id hd c i + T / Ws * (S.ΛN id hd c i + S.ΛL id hd c i)) m) :
    M.space.PP.real ((Ev M.Wins)ᶜ ∪ Win) ≤ κ + 1.5 * Q * T / Fintype.card S.Link + T / S.W' +
      N * S.wb * T * (1 / S.W' + 1 / S.W) + 2 * (T / Ws) + Q * m := by
  have u0 := div_nonneg T.cast_nonneg W0.le
  have t0 := fun (ω : M.X) tp => add_nonneg (add_nonneg zero_le_two (sum_nonneg fun a (_ : a ∈ M.Need ω.1) => rc_nonneg ω.1 a))
    (sum_nonneg fun a (_ : a ∈ M.Need ω.1) => fillTime_nonneg ω tp a)
  have a := ENNReal.toReal_le_of_le_ofReal (mul_nonneg u0 ((M.space.Mean_nonneg 0 t0).trans (M.using_time ok 0)))
    (hW.trans ((mul_le_mul' le_rfl (M.space.MeanU_le t0 (M.using_time ok))).trans_eq (ENNReal.ofReal_mul u0).symm))
  have b := budget h.hQ (fun _ _ _ _ => add_nonneg (Λ0 ok T.cast_nonneg (P := 1 + Ψ) (G := S.F + Ψ)
    (fun _ _ _ => add_nonneg zero_le_one (wt.Ψ0 _ _ _))
    (fun _ _ _ => add_nonneg (F0 _ _ _) (wt.Ψ0 _ _ _)) _ _ _ _) (mul_nonneg u0 (add_nonneg (ΛNL0 _ _ _ _).1 (ΛNL0 _ _ _ _).2))) hm
  rw [NN_add, NN_mul, NN_add] at b
  refine (MeasureTheory.measureReal_union_le _ _).trans ((add_le_add le_rfl a).trans ?_)
  linarith [M.fail_weights ok wt T.cast_nonneg h.Z0 h.work, M.not_open Q T h.hQ h.hT h.QT h.hκ]

/-- Non-vacuity: a node over a leaf, which is fresh (m = none) or simulated. All hypotheses hold; with probability 1 an object
is shown; on good runs the node is needed, and so is a fresh leaf; the bound tends to 0 as |Link|, |K| and W grow. -/
theorem toy {K Lk : Type} [Field K] [Fintype K] [Fintype Lk] [Nonempty Lk] (h2 : (2 : K) = 0) {W : ℝ} (W0 : 0 < W)
    (x : K) (l0 : Lk) (m : Option (K × K)) : (Toy.sys K Lk W).OK ∧ (Toy.sys K Lk W).Weights 0 ∧ Hyp (Toy.M W x l0 m) 5 5 0 5 ∧
    (Toy.M W x l0 m).law.P (fun H => (Toy.M W x l0 m).tops H ≠ []) = 1 ∧
    (∀ H, (Toy.M W x l0 m).tops H ≠ [] → (Toy.M W x l0 m).Open H →
      (∃ z ∈ (Toy.M W x l0 m).sims H, ∃ a, ((z.1.q 0, m), a) ∈ (Toy.M W x l0 m).L H) ∧
      ∀ id, (id = true → m = none) → ∃ a ∈ (Toy.M W x l0 m).Need H, a.rc.id = id) ∧
    (Toy.M W x l0 m).fail ≤ 37.5 / Fintype.card Lk + 270 / Fintype.card K + 4705 / W := by
  have h : Hyp (Toy.M W x l0 m) 5 5 0 5 := ⟨Toy.hQ W x l0 m, le_rfl, Toy.hT W x l0 m, (Law.P_mono _ fun _ h => h.2 trivial).trans
    (Law.P_false _).le, fun H => by exact_mod_cast need_card _ (Toy.hQ W x l0 m) (cb := 1) (fun _ => le_rfl) H, by norm_num,
    Toy.work W x l0 m W0⟩
  exact ⟨Toy.ok h2 W0, Toy.weights, h, (Toy.full W x l0 m).1, (Toy.full W x l0 m).2,
    ((main_theorem_form _ (Toy.ok h2 W0) Toy.weights h).1 _ (Toy.max W W0)).trans_eq (by push_cast; ring)⟩

/-- The extractor outputs a run of M, and the finders' weights are probabilities when N bounds the needed items. -/
theorem honest_model (ok : S.OK) (Z0 : 0 < N * S.wb) (hN : ∀ H, #(M.Need H) ≤ N) :
    (∀ f, M.space.μ.E (fun ω => f ω.1) = M.law.E f) ∧
    (∀ s f, M.law.E (fun H => ind (M.On s H) * f H) = M.reach s * (M.draw s).E f) ∧
    ∀ H, ∑ a ∈ M.Need H, a.w / (N * S.wb) ≤ 1 ∧ ∑ a ∈ M.Need H, a.wh / (N * S.wb) ≤ 1 :=
  ⟨fun f => by simp only [space, Law.E_ext, Law.E_const], M.draw_cond, fun H => M.pick_ok ok Z0 H (hN H)⟩

/-- For every occurrence: each live slot of a fresh occurrence, in any object and under any cut, is a
needed item with the same first query, type, header and content. -/
theorem every_slot {H o p c R} (op : M.Open H) (pl : Placed (M.tops H) o p) (fr : S.Fresh (M.L H) o.rc)
    (hc : o.content c = some R) :
    ∃ a ∈ M.Need H, a.rc.q 0 = o.rc.q 0 ∧ a.rc.id = o.rc.id ∧ a.rc.hd = o.rc.hd ∧ a.c = c ∧ a.R = R := by
  obtain ⟨a, ha, q, rfl⟩ := M.need_all H op.1 op.2 o p c pl fr (by simp [hc])
  exact ⟨a, ha, q, (Rec.of_q q).1, Sum.inl.inj (Qry.step.inj q).2.2.1, rfl, (same_slot ha pl q hc).1⟩

/-- Order: the probability; one preimage, answered before; q_1 fixes contents, on all runs through it, and
they are complete before it; fresh occurrences are sampled throughout. -/
theorem link_order_bound (hQ : ∀ H, M.t.nq H ≤ Q) (hT : ∀ s, #(M.flds s) ≤ T) (QT : Q ≤ T) :
    M.law.P M.Clash ≤ 1.5 * Q * T / Fintype.card S.Link ∧ ∀ H, ¬ M.Clash H →
      (∀ e ∈ M.t.log H, ∀ e' ∈ M.t.log H, (e.2.1 = e'.2.1 → e = e') ∧
        (S.Field e.2.1 (M.t.qry e'.1).1 → M.rank e.1 < M.rank e'.1)) ∧
      (∀ H' o o' p p' c R R' s, ¬ M.Clash H' → Placed (M.tops H) o p → Placed (M.tops H') o' p' → M.On s H → M.On s H' →
        (M.t.qry s).1 = o.rc.q 0 → o.rc.q 0 = o'.rc.q 0 → o.content c = some R → o'.content c = some R' → R = R') ∧
      ∀ r, S.Chain (M.L H) r → S.Fresh (M.L H) r → ∀ i ≤ S.last r.id, ((r.q i, none), (r.st i).lk, (r.st i).ρ) ∈ M.L H :=
  ⟨M.clash_prob Q T hQ hT QT, fun _ nc => ⟨fun _ h e' h' => ⟨link_inj nc h h', fun f => (back nc h ⟨e'.2, h'⟩ ⟨e'.2, h'⟩ f).2⟩,
    fun _ _ _ _ _ _ _ _ _ nc' a b c d e f g h => (content_eq nc nc' a b c d e f g h).1,
    fun _ c f i hi => M.mem_L.mpr (sampled nc c f i hi)⟩⟩
/-- The parent is needed, holds rec(u), and its first query is later. -/
alias parents := up_spec

/-- Budget. NN Λ is Σ_i N_i[Λ], over the sites that some run occupies. -/
theorem budgetQ (hQ : ∀ H, M.t.nq H ≤ Q) {Λ : Wt S} (Λ0 : ∀ id hd c i, 0 ≤ Λ id hd c i) {m : ℝ} (hm : S.Max Λ m) :
    M.NN Λ ≤ Q * m := budget hQ Λ0 hm

/-- Exchange, given E, for tapes of any length k. -/
theorem exchange_bound {Ω : Type} [Fintype Ω] (μ : Law Ω) (New : List Ω → Ω → Prop) (n k : ℕ)
    (few : ∀ l : List Ω, #{j ∈ range l.length | NewAt New l j} ≤ n) (cost : Ω → ℝ) (c0 : ∀ a, 0 ≤ cost a)
    (paid : Ω → List Ω → Finset ℕ) (rule : ∀ H l, ∀ j ∈ paid H l, j < l.length ∧ New (l.take j) H) :
    μ.E (fun H => μ.Ex k fun l => pay cost l (paid H l)) ≤ n * μ.E cost := exchange_cost μ New n k few cost c0 paid rule

/-- The reader as a law. D is the law of a draw, Lv the event that the site is occupied. -/
theorem reader_law {K Ω : Type} [Field K] [Fintype K] [Fintype Ω] (r : RP K) (D : Law Ω) (Lv : Ω → Prop) (pt : Ω → r.par.Cn)
    (ev : Ω → K) (h : r.par.OK) (uniform : ∀ c c', D.P (pt · = c) = D.P (pt · = c')) (W : r.par.Mat) :
    D.E (fun o => ind (Lv o ∧ ev o = FiniteLaws.Par.bil W (pt o)) * (r.read D Lv pt ev o).P (· ≠ W)) ≤
      r.α * D.P (fun o => Lv o ∧ ¬ ev o = FiniteLaws.Par.bil W (pt o)) + r.ζ ∧
    D.E (fun o => ind (Lv o) * r.draws D Lv pt ev o) ≤ r.n := ⟨r.read_err D Lv pt ev h uniform W, r.read_time D Lv pt ev⟩
/-- The loops of Read, cut after n trials, converge in law and mean time to the conditional laws used here. -/
alias loops := FiniteLaws.Comp.loop_limit

/-- For tapes cut at n: Bad; the times of the two finders; Dev and Col are wins up to the cut. -/
theorem cut_tape_bounds (ok : S.OK) (n : ℕ) :
    M.SS n (fun id hd c _ => S.w id hd c) (fun x ω tp => ind (M.bad x tp (M.chal x.1 ω.1))) ≤
      M.NN (fun id hd c i => S.w id hd c * S.ε id i) ∧
    M.SI n (fun ω tp a => a.w * M.devTime ω tp a) ≤
      M.NN (fun id hd c _ => S.w id hd c) + M.CC (fun id hd c => (S.last id + 2) * S.w id hd c) ∧
    M.SI n (fun ω tp a => a.wh * M.colTime ω tp a) ≤
      M.NN (fun id hd c i => ind (i = 0) * S.wh id hd c * S.ℓ id) + M.CC (fun id hd c => (S.t id + 2) * S.wh id hd c) ∧
    ∀ ω tp a, (∀ x, (tp x).length = n) → (M.Dev ω tp a → M.DevWin ω tp a ∨ n ≤ M.devTime ω tp a) ∧
      (M.Col ω tp a → M.ColWin ω tp a ∨ n ≤ M.colTime ω tp a) :=
  ⟨M.SS_le' n _ (fun id _ _ i => S.ε id i) _ (fun _ _ _ _ => w0 ok _ _ _) fun _ _ _ h => loc_bad ok h n, M.dev_cost ok n,
    M.col_cost ok n, fun _ _ _ l => ⟨dev_or l, col_or ok l⟩⟩
/-- Fill: on one run, in the mean, and the cost; the subtraction. -/
alias fill_step_run := fill_or
alias fill_step_mean := dirty_le
alias fill_step_cost := fill_cost
alias subtract_bound := subtract
alias subtraction := missed_le

/-- Operations: V on trees gives the field accepted; Cut keeps the record and acceptance; needed items exist. -/
alias trees := acc_placed
theorem cut_keeps (L : List (S.Ask × S.Ans)) {o o' : S.Occ} (h : Cut o o') : o'.rc = o.rc ∧ (Acc L o → Acc L o') :=
  ⟨h.rc, h.acc L⟩
alias need_rule := need_exists
/-- The weight condition from sizes, and from sizes and heights. -/
alias weights_sizes := weights_of_sizes
alias weights_heights := W_heights

open AllButCoins NodeRounds.Sys in
/-- One-slot soundness of the node. AllBut e P: P holds for all challenges but a share e; nesting is
round by round. The first round is the first-round bound of the multiplier. The rows W depend on (f, ρ1, g). -/
theorem node_one_slot_sound {F B K' K J I1 I2 A1 A2 T2 E σ Q : Type} [Field F] [Field B] [Field K'] [Field K] [Algebra F B]
    [Algebra F K] [Algebra B K'] [Fintype K'] [Fintype K] [Fintype J] [Fintype I1] [Fintype I2] [Nonempty I1] [Nonempty I2]
    [Fintype A1] [Fintype A2] [Fintype T2] [Fintype E] [Fintype σ] [Fintype Q]
    (S : TapeTheorems.NodeRounds.Sys F B K J (I1 × I2) A1 A2 T2 E σ Q) (h : S.OK) (r1 : 1 ≤ S.r) (f : I1 × I2 → S.Dom → B) :
    AllBut ((2 / Fintype.card K') ^ (S.r + 1) * (#S.Dom).choose (S.k + 2 * S.r + 1) / (S.Θ - S.r).choose (S.k + S.r))
      fun ρ1 : Fin (S.r + 1) → (I1 → K') × (I2 → K') => ∀ g, ∃ W, ∀ c Γ y, S.Sound f (psi ρ1) g W c Γ y :=
  (pinned h r1 f).mono fun _ p g => (sound h p g).imp fun _ w => w.1
/-- Honest provers pass; bin and the dual basis exist; the error locator. -/
alias node_complete := NodeRounds.Sys.complete
alias bin_exists := NodeRounds.bin_exists
alias dual_exists := NodeRounds.dual_exists
alias locator := NodeRounds.locator
/-- A type that runs the six rounds meets the fields B_small, N, cov and L of Sys.OK: the field N with i° = 2,
given that bit solutions have valid words. -/
alias six_bad_sets := Six.small
alias six_has_node := Six.hasN
alias six_cov := Six.cov
alias six_has_leaf := Six.hasL
/-- Closure: with the layout L.co, L.U (free of the content) and L.Γ, the word of every
bit solution parses to strings that pass the test, and passing strings extend to a solution. Runs are sponge runs. -/
alias check_closure := NodeRounds.Fits.closure
alias sponge_runs := NodeRounds.runs_unique
/-- The check as a test: the six checks on messages read from symbols, constants (tags,
padding, digests) and ties (path steps) are a hash-linear test with one form on bits and one vector a slot. -/
alias check_encoding := NodeRounds.Enc.check
end TapeTheorems.CompiledLine.MainStatementsModel
