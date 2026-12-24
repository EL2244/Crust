import Pingo.Engine.Main
import Pingo.Engine.Proof.Eager
import Pingo.Engine.Witness.Circuit
import Pingo.Engine.Witness.Honest
import Pingo.Coin.Proof.Mass
import Common.Tools.CoupledDist
/-! # The games can be played and can be won

On each row an honest run can pass at the design's sizes, in both worlds. A functionality with a wrong coin is told apart from
the engine, the watcher of `Quiet` can see a fault, and the premises on the length of the chain and on the form `256 K` of far cannot be dropped. -/
noncomputable section
namespace Pingo.Engine.Witness
open Common Finset Function Classical Setting Proof
open scoped ENNReal
variable {G : Setting}

/-! ## The rows -/

theorem row_small : ∀ r ∈ Coin.rows, (217 + r.nE + ∑ l ∈ Finset.Icc 1 12, carries r.active l) * 2 ^ 16 + 1 ≤ 8 ^ 9 ∧
    r.far = 256 * (r.far / 256) ∧ r.far / 256 < 32 ∧ 1 ≤ r.nE ∧ r.nE ≤ 21 := by decide

/-- **On each row, at the design's sizes and `2¹⁶` attempts,** an honest run can pass, and the two worlds lie within
`Q 2⁻²⁵² + Q² 2⁻⁵¹²`, with the cost of repeated bytes on top. -/
theorem rows_joined : ∀ r ∈ Coin.rows, ∃ (G : Setting) (p : G.Plan), G.Ok ∧ G.circ.Good ∧ Full G ∧ p.Fits ∧ G.T = r.T ∧ G.f = r.f ∧
    G.circ = coinCircuit G.T' r.nE r.far ∧ G.T' = r.active ∧ p.L.atts.length = 2 ^ 16 ∧ levels (count p.L) ≤ 9 ∧
    (∀ hid : G.Table, ∃ o ∈ (lawWith G.real.answer p.run (⟨hid, none, fun _ _ => .unused⟩, fun _ => none)).support,
      p.Passed (hid.mix p.known) o.1) ∧
    ∀ (α : Type) (A : Prog G.Call (Call.Ans G) α) (Q N : ℕ), A.Calls Call.hashes Q → A.Calls Call.draws N → N ≤ 2 ^ 128 →
      statDist (G.real.law A) ((G.ideal r.coinLaw).law A) ≤ Q / 2 ^ 252 + Q ^ 2 / 2 ^ 512 := fun r hr => by
  obtain ⟨G, ok, full, a, b, c, -, e, L, n, -⟩ := rows r hr
  obtain ⟨s, f1, f2, n1, n2⟩ := row_small r hr
  obtain ⟨g, -, -, pr⟩ := Engine.circuitClaim G.T' r.nE (r.far / 256) n2 f2
  rw [← f1, ← e] at g pr
  obtain ⟨p, fits, -, rfl⟩ := plan_fits full (Classical.arbitrary _) L fun k => by simp [k] at n
  have few : levels (count p.L) ≤ 9 := by
    rw [levels, Nat.clog_le_iff_le_pow (by norm_num), count_eq, pr n1, n, c]
    exact s
  exact ⟨G, p, ok, g, full, fits, a, b, e, c, n, few, some_pass ok g full.field p fits few, fun α A Q N q d m =>
    (Engine.realizesRows r hr G ok e α A Q N q d).trans (Engine.figure G Q N full.field full.nonce full.digest m)⟩

/-! ## The calls of an honest run -/
section Calls
variable {o : G.Call → Bool} {k : ℕ} (p : G.Plan)

theorem ask_calls {β : Type} (z : β) {f : Fin G.T → Prog G.Call (Call.Ans G) β} (h : ∀ j, (f j).Calls o k) :
    (p.ask z f).Calls o (G.T * k) := Prog.Calls.each fun j => Prog.Calls.ite (h j) trivial

theorem rounds_calls (h1 : ∀ z, (o (.hash z)).toNat ≤ k) (h2 : ∀ i ν e, (o (.reply i ν e)).toNat ≤ k) (ν) :
    ∀ n v y, (p.rounds ν n v y).Calls o (n * ((G.T + 1) * k))
  | 0, _, _ => trivial
  | n + 1, v, y => by
    refine Prog.Calls.bind_le (a := k) (b := G.T * k + n * ((G.T + 1) * k)) ?_ (fun a => ?_) (by ring_nf; rfl)
    · unfold advance
      split
      · trivial
      · exact ⟨h1 _, fun _ => trivial⟩
    · cases a with
      | none => trivial
      | some v' =>
        exact Prog.Calls.bind (ask_calls p _ fun j => ⟨h2 .., fun _ => trivial⟩) fun y' => rounds_calls h1 h2 ν n v' y'

theorem run_calls : p.run.Calls o (2 + 4 * G.T + last p.L * (G.T + 1)) := by
  have one : ∀ c, (o c).toNat ≤ 1 := fun c => Bool.toNat_le _
  have ask : ∀ {β} (z : β) (f : Fin G.T → Prog G.Call (Call.Ans G) β), (∀ j, (f j).Calls o 1) → (p.ask z f).Calls o (G.T * 1) :=
    fun z f h => ask_calls p z h
  refine Prog.Calls.bind_le (a := 1) (b := G.T * 1 + (1 + (G.T * 1 + (last p.L * ((G.T + 1) * 1) + (G.T * 1 + G.T * 1)))))
    (.call_one _) (fun _ => .bind (ask _ _ fun j => .call_one _) fun d => .bind (.call_one _) fun pid =>
      .bind (ask _ _ fun j => .call_one _) fun a =>
        .bind (rounds_calls p (fun _ => one _) (fun _ _ _ => one _) _ _ _ _) fun y => ?_) (by ring_nf; rfl)
  cases y with
  | none => trivial
  | some y => exact Prog.Calls.map (.bind (ask _ _ fun j => .call_one _) fun _ => ask _ _ fun j => .call_one _)
end Calls

/-- A bound on the calls of an honest run. -/
def Setting.Plan.calls (p : G.Plan) : ℕ := 2 + 4 * G.T + last p.L * (G.T + 1)

theorem real_mean {α : Type} (A : Prog G.Call (Call.Ans G) α) (g : α → ℝ≥0∞) : mean (G.real.law A) g =
    mean (unif G.Table) fun t => mean (lawWith G.real.answer A (⟨t, none, fun _ _ => .unused⟩, fun _ => none)) fun r => g r.1 := by
  rw [Env.mean_law]
  exact (mean_bind _ _ _).trans (mean_congr _ fun t _ => (mean_map _ _ _).trans (mean_pure _ _))

/-- **The honest run ends in a pass in the ideal world too.** -/
theorem ideal_passes (ok : G.Ok) (good : G.circ.Good) (p : G.Plan) (fits : p.Fits) :
    mean ((G.ideal G.circ.law).law p.run) (fun r => ind (¬ ∀ j, Honest p.L j → (r.2 j).isSome)) ≤
      15 * levels (count p.L) / Fintype.card G.F + .ofReal (G.bound (Setting.Plan.calls p) (Setting.Plan.calls p)) := by
  have c := Engine.realizesGeneral G ok good _ p.run _ _ (run_calls p) (run_calls p)
  rw [statDist_comm] at c
  refine ((Coupled.of_statDist c).mean_le' fun _ => ind_le_one _).trans (add_le_add_left ?_ _)
  rw [one_mul, real_mean]
  refine mean_le _ fun t _ => le_trans (mean_mono _ fun r _ => ?_) (Engine.passes G ok good p fits t)
  refine ind_mono fun h ⟨g, hg⟩ => h fun j hj => ?_
  rw [hg j hj]; rfl

/-- **On each row, with its parties and `f` corrupt signers in the pool,** an honest run can pass in the ideal world. -/
theorem rows_ideal : ∀ r ∈ Coin.rows, ∃ (G : Setting) (p : G.Plan), G.Ok ∧ Full G ∧ p.Fits ∧ G.T = r.T ∧ G.f = r.f ∧
    Fintype.card G.Party = r.N ∧ #{j | ¬ Honest p.L j} = r.f ∧ G.circ = coinCircuit G.T' r.nE r.far ∧ p.L.atts.length = 2 ^ 16 ∧
    ∃ o ∈ ((G.ideal r.coinLaw).law p.run).support, ∀ j, Honest p.L j → (o.2 j).isSome := fun r hr => by
  obtain ⟨G, ok, full, a, b, c, np, e, L, n, nc⟩ := rows r hr
  obtain ⟨s, f1, f2, n1, n2⟩ := row_small r hr
  obtain ⟨g, lw, -, pr⟩ := Engine.circuitClaim G.T' r.nE (r.far / 256) n2 f2
  rw [← f1, ← e] at g pr lw
  obtain ⟨p, fits, -, rfl⟩ := plan_fits full (Classical.arbitrary _) L fun k => by simp [k] at n
  have few : levels (count p.L) ≤ 9 := by
    rw [levels, Nat.clog_le_iff_le_pow (by norm_num), count_eq, pr n1, n, c]
    exact s
  refine ⟨G, p, ok, full, fits, a, b, np, nc, e, n, ?_⟩
  have lw' : G.circ.law = r.coinLaw := lw
  rw [← lw']
  by_contra no
  have one := le_mean ((G.ideal G.circ.law).law p.run) (c := 1)
    (g := fun o => ind (¬ ∀ j, Honest p.L j → (o.2 j).isSome)) fun o ho => (ind_pos fun k => no ⟨o, ho, k⟩).ge
  have := one.trans (ideal_passes ok g p fits)
  have hT : G.T ≤ 255 := by
    obtain ⟨⟨a', b', c', d'⟩, -⟩ := Coin.Proof.rowSizes.2 r hr
    omega
  have dp : G.circ.depth = 25 := by rw [e]; rfl
  have cl : Setting.Plan.calls p ≤ 2 ^ 14 := by
    unfold Setting.Plan.calls last
    rw [dp]
    have : (25 + levels (count p.L) + 1) * (G.T + 1) ≤ 35 * 256 := Nat.mul_le_mul (by omega) (by omega)
    omega
  have bd := Engine.figure G (Setting.Plan.calls p) (Setting.Plan.calls p) full.field full.nonce full.digest (cl.trans (by norm_num))
  have q : ((Setting.Plan.calls p : ℕ) : ℝ) ≤ 2 ^ 14 := by exact_mod_cast cl
  have q0 : (0 : ℝ) ≤ ((Setting.Plan.calls p : ℕ) : ℝ) := Nat.cast_nonneg _
  have bd2 : G.bound (Setting.Plan.calls p) (Setting.Plan.calls p) ≤ 1 / 4 := by
    refine bd.trans ?_
    have a1 : ((Setting.Plan.calls p : ℕ) : ℝ) / 2 ^ 252 ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]; refine q.trans ?_; norm_num
    have a2 : ((Setting.Plan.calls p : ℕ) : ℝ) ^ 2 / 2 ^ 512 ≤ 1 / 8 := by
      rw [div_le_iff₀ (by positivity)]
      refine (pow_le_pow_left₀ q0 q 2).trans ?_
      set_option exponentiation.threshold 600 in norm_num
    linarith
  have lv : 15 * (levels (count p.L) : ℝ≥0∞) / Fintype.card G.F ≤ .ofReal (1 / 4) := by
    rw [full.field, ENNReal.div_le_iff (by simp) (by simp)]
    have : (levels (count p.L) : ℝ≥0∞) ≤ 9 := by exact_mod_cast few
    refine (mul_le_mul_right this 15).trans ?_
    rw [show ((2 ^ 256 : ℕ) : ℝ≥0∞) = .ofReal (2 ^ 256) by rw [ENNReal.ofReal_pow (by norm_num)]; norm_num,
      ← ENNReal.ofReal_mul (by norm_num), show (15 * 9 : ℝ≥0∞) = .ofReal 135 by norm_num]
    exact ENNReal.ofReal_le_ofReal (by norm_num)
  have := this.trans (add_le_add lv (ENNReal.ofReal_le_ofReal bd2))
  rw [← ENNReal.ofReal_add (by norm_num) (by norm_num), ← ENNReal.ofReal_one, ENNReal.ofReal_le_ofReal_iff (by norm_num)] at this
  norm_num at this

/-! ## A wrong coin is told apart -/

theorem each_fixed {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {s : σ} {n : ℕ} {f : Fin n → Prog Q R β}
    {v : Fin n → β} (e : ∀ j, lawWith h (f j) s = .pure (v j, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => exact congrArg (fun y => PMF.pure (y, s)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, lawWith_seq, e 0, PMF.pure_bind, lawWith_seq, ih fun j => e j.succ, PMF.pure_bind]
    exact congrArg (fun y => PMF.pure (y, s)) (Fin.cons_self_tail v)

theorem kept_all {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {J : σ → Prop}
    (step : ∀ x, o x = false → ∀ s, J s → ∀ r ∈ (h x s).support, J r.2) {p : Prog Q R β} (hp : p.Calls o 0) {s : σ} (hs : J s) :
    ∀ r ∈ (lawWith h p s).support, J r.2 := by
  induction p generalizing s with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact hs
  | draw p k ih => intro r hr; obtain ⟨b, -, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (hp b) hs r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    have z : o x = false := by simpa using hp.1
    exact ih a.1 (by simpa [z] using hp.2 a.1) (step x z s hs a ha) r hr

theorem kept_by {Q σ β : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {o : Q → Bool} {J : σ → Prop}
    (step : ∀ x, o x = false → ∀ s, J s → ∀ r ∈ (h x s).support, J r.2) {p : Prog Q R β} {s : σ} {r}
    (hr : r ∈ (lawWith h p s).support) (hs : J s) (hp : p.Calls o 0) : J r.2 := kept_all step hp hs r hr

/-- The honest run, then the bits under its name. It says yes if an honest signer has passed and its masked coin of the attempt
`a` is not `c` under the masks. -/
def tester (p : G.Plan) (a : G.Att) (c : ℤ) : Prog G.Call (Call.Ans G) Prop := do
  let r ← p.run
  let b ← each _ fun n => call (Call.bits ((Fintype.equivFin G.Group).symm n) r.1)
  pure (∃ j y, r.2 j = some y ∧ ∀ β : G.Group → G.Bits, (∀ n, b n = some (β ((Fintype.equivFin G.Group).symm n))) →
    y.1 a ≠ Pool.masked ⟨p.L, fun _ => c, ∅, none⟩ β a)

theorem tester_calls {o : G.Call → Bool} (h : ∀ A pid, o (.bits A pid) = false) (p : G.Plan) (a c) :
    (tester p a c).Calls o (Setting.Plan.calls p) :=
  Prog.Calls.bind (b := 0) (run_calls p) fun _ => Prog.Calls.bind (b := 0) (a := _ * 0)
    (Prog.Calls.each fun _ => .call_zero (h ..) 0) fun _ => trivial

theorem ends_support {β : Type} {P : β → Prop} {p : Prog G.Hash (Hash.Ans G) β} {T}
    (h : EndsIn G.oracle.answer (fun _ => True) (fun a _ => P a) p T) : ∀ y ∈ (lawWith G.oracle.answer p T).support, P y.1 := by
  induction p generalizing T with
  | ret a => intro r hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | draw p k ih => intro r hr; obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih b (h b hb) r hr
  | ask x k ih => intro r hr; obtain ⟨a, ha, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr; exact ih a.1 (h a ha trivial) r hr

theorem real_keeps {hid k : G.Table} (c : G.Call) (s : G.Real × Tb G) (h : s.1.hid = hid ∧ s.1.known = some k) :
    ∀ r ∈ (rh G c s).support, r.2.1.hid = hid ∧ r.2.1.known = some k := fun r hr => by
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
  have : EndsIn G.oracle.answer (fun _ => True) (fun a _ => a.2.hid = hid ∧ a.2.known = some k) (engine c s.1) s.2 := by
    cases c with
    | hash z => exact fun _ _ _ => h
    | fix k' => exact ⟨h.1, by simp [h.2]⟩
    | draw i => exact EndsIn.bind (by unfold Runs.draw; split_ifs; exacts [fun _ _ => h, h])
    | start i ν x => simp only [engine]; split_ifs; split; exacts [h, fun _ _ _ => h, h]
    | reply i ν e =>
      simp only [engine]; split; split_ifs
      · refine EndsIn.bind ?_
        unfold advance; split
        · exact h
        · intro a _ _; simp only [Prog.bind, pure, EndsIn]; split <;> exact h
      exacts [h, h]
    | verdict i ν y => simp only [engine]; split; split_ifs; exacts [h, h, h, h]
    | result i ν => exact h
    | bits A pid => exact h
  exact ends_support this y hy

theorem tester_real (ok : G.Ok) (good : G.circ.Good) (p : G.Plan) (fits : p.Fits) {a : G.Att} (ha : a ∈ p.L.atts) {c : ℤ}
    (hc : ∀ r, ((G.circ.coin r : ℤ) : Coin.Score) ≠ c) :
    mean (G.real.law (tester p a c)) (fun y => ind (¬ y)) ≤ 15 * levels (count p.L) / Fintype.card G.F := by
  rw [real_mean]
  refine mean_le _ fun t _ => le_trans ?_ (Engine.passes G ok good p fits t)
  refine (mean_lawWith_seq (h := rh G) _ _ _ _).le.trans (mean_mono _ fun r hr => ?_)
  have st : r.2.1.hid = t ∧ r.2.1.known = some p.known := by
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
    refine lawWith_inv (h := rh G) real_keeps _ ?_ r hr
    obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
    obtain rfl := (PMF.mem_support_pure_iff _ _).1 hz
    exact ⟨rfl, rfl⟩
  rw [lawWith_seq, each_fixed (v := fun n => if r.2.1.runs.Passed r.1.1 then
    some (r.2.1.table.bits r.1.1 ((Fintype.equivFin G.Group).symm n)) else none) fun n =>
      (lawWith_call (h := rh G) (.bits _ _) r.2).trans ((real_answer _ r.2.1 r.2.2).trans (PMF.pure_map _ _)), PMF.pure_bind]
  refine (mean_pure _ _).le.trans (ind_mono fun no ⟨g, hg⟩ => no ?_)
  obtain ⟨j, -, -, hj, -⟩ := exists_two_honest ok p.L
  refine ⟨j, _, hg j hj, fun β hβ e => ?_⟩
  have : β = (t.mix p.known).bits r.1.1 := funext fun A => by
    have := hβ (Fintype.equivFin _ A)
    split_ifs at this
    simp only [Equiv.symm_apply_apply, Real.table, st.1, st.2, Option.getD_some] at this
    exact (Option.some.inj this).symm
  simp only [this, Pool.masked, if_pos ha, Coin.masked, add_left_inj] at e
  exact hc _ e

/-- No run has started. -/
def Unstarted (t : Both G) : Prop :=
  (∀ q, t.2.1.pools q = none) ∧ ∀ i ν, t.2.1.runs i ν = .unused ∨ t.2.1.runs i ν = .drawn
/-- All runs lie on the name `pid` of the input `x`, whose pool has the layout `L` and the coin `c`. -/
structure OnName (L : G.Lay) (c : ℤ) (x : G.Name) (pid : G.Dg) (t : Both G) : Prop where
  name : t.2.2 (.name x) = some pid
  pool : ∀ P, t.2.1.pools pid = some P → P.lay = L ∧ P.coins = fun _ => c
  live : ∀ i ν L' j v, t.2.1.runs i ν = .live L' j v → v.pid = pid
  passed : ∀ i ν q o, t.2.1.runs i ν = .passed q o → q = pid ∧ o.1 = Pool.masked ⟨L, fun _ => c, ∅, none⟩ (t.2.1.bits pid)

theorem set_cases {r : G.Runs} {i i' ν ν' y z} (h : r.set i ν y i' ν' = z) : y = z ∨ r i' ν' = z := by
  unfold Runs.set at h; split_ifs at h; exacts [.inl h, .inr h]

theorem onName_step {L c x pid list} (hx : G.parse x = some (L, list)) (y : G.Call)
    (hy : (match y with | .fix _ | .draw _ => true | .start _ _ x' => decide (x' ≠ x) | _ => false) = false) (t : Both G)
    (h : OnName L c x pid t) : ∀ r ∈ (host (fun _ => Subgaussian.pi fun _ => .pure c) y t).support, OnName L c x pid r.2 := by
  have stop : ∀ σ i ν, OnName L c x pid (σ, { t.2.1 with runs := t.2.1.runs.set i ν .stopped }, t.2.2) := fun σ i ν =>
    ⟨h.name, h.pool, fun _ _ _ _ _ k => (set_cases k).elim (fun k => by cases k) (h.live _ _ _ _ _),
      fun _ _ _ _ k => (set_cases k).elim (fun k => by cases k) (h.passed _ _ _ _)⟩
  intro r hr
  cases y with
  | fix k => cases hy
  | draw i => cases hy
  | hash z =>
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
    exact ⟨ro_extends hy _ _ h.name, h.pool, h.live, h.passed⟩
  | result i ν => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | bits A q => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | reply i ν e =>
    simp only [host] at hr
    split at hr
    · split_ifs at hr
      · obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        have := advance_extends hy _ _ h.name
        split at hr
        · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ⟨this, h.pool, h.live, h.passed⟩
        · obtain ⟨_, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr; exact ⟨this, h.pool, h.live, h.passed⟩
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | start i ν x' =>
    obtain rfl : x' = x := by simpa using hy
    simp only [host] at hr
    split_ifs at hr
    · split at hr
      · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact stop ..
      · next L' j e =>
        obtain ⟨l, e', -⟩ := opens_spec e
        obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj (e'.symm.trans hx))
        rw [ro_some _ h.name, PMF.pure_bind] at hr
        obtain ⟨P, hP, hr⟩ := (PMF.mem_support_bind_iff _ _ _).1 hr
        obtain ⟨o, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
        refine ⟨h.name, fun P' k => ?_, fun _ _ _ _ _ k => (set_cases k).elim (fun k => by cases k; rfl) (h.live _ _ _ _ _),
          fun _ _ _ _ k => (set_cases k).elim (fun k => by cases k) (h.passed _ _ _ _)⟩
        simp only [begun, update_self, Option.some.injEq] at k
        subst k
        unfold poolOf at hP
        split at hP
        · next Q e => obtain rfl := (PMF.mem_support_pure_iff _ _).1 hP; exact h.pool P e
        · obtain ⟨E, hE, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hP
          refine ⟨rfl, funext fun a => ?_⟩
          rw [PMF.mem_support_iff, Subgaussian.pi_apply, prod_ne_zero_iff] at hE
          exact (PMF.mem_support_pure_iff _ _).1 (hE a (mem_univ a))
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
  | verdict i ν y =>
    simp only [host] at hr
    split at hr
    · rename_i L' j' v' _
      by_cases lt : v'.len < last L'
      · rw [if_pos lt] at hr; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h
      rw [if_neg lt] at hr
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
      unfold judge
      split
      · next v e =>
        obtain rfl := h.live _ _ _ _ _ e
        split
        · next P g e' _ =>
          split_ifs
          · refine ⟨h.name, fun P' k => ?_, fun _ _ _ _ _ k => (set_cases k).elim (fun k => by cases k) (h.live _ _ _ _ _),
              fun _ _ _ _ k => (set_cases k).elim (fun k => ?_) (h.passed _ _ _ _)⟩
            · simp only [update_self, Option.some.injEq] at k
              subst k; exact h.pool P e'
            · cases k
              refine ⟨rfl, funext fun a => ?_⟩
              simp only [Pool.masked, (h.pool _ e').1, (h.pool _ e').2]
              rfl
          · exact stop ..
        · exact stop ..
      · exact ⟨h.name, h.pool, h.live, h.passed⟩
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact h

theorem tester_ideal (p : G.Plan) (fits : p.Fits) (a : G.Att) (c : ℤ) : mean ((G.ideal (.pure c)).law (tester p a c)) ind = 0 := by
  have bind : ∀ {α β} {q : Prog G.Call (Call.Ans G) α} {f : α → Prog G.Call (Call.Ans G) β} {t r},
      r ∈ (lawWith (host fun _ => Subgaussian.pi fun _ => .pure c) (q >>= f) t).support →
      ∃ y ∈ (lawWith (host fun _ => Subgaussian.pi fun _ => .pure c) q t).support,
        r ∈ (lawWith (host fun _ => Subgaussian.pi fun _ => .pure c) (f y.1) y.2).support := fun h => by
    rwa [lawWith_seq, PMF.mem_support_bind_iff] at h
  rw [ideal_mean]
  refine le_antisymm (mean_le _ fun b _ => mean_le _ fun r hr => (ind_neg ?_).le) zero_le
  obtain ⟨y, hy, hr⟩ := bind hr
  obtain ⟨t1, h1, hy⟩ := bind hy
  obtain ⟨t2, h2, hy⟩ := bind hy
  obtain ⟨t3, h3, hy⟩ := bind hy
  obtain ⟨t4, h4, hy⟩ := bind hy
  obtain ⟨t5, h5, hy⟩ := bind hy
  rw [lawWith_call] at h1 h3
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h1
  have u2 : Unstarted t2.2 := by
    refine kept_by (J := Unstarted) (o := fun | .draw _ => false | _ => true) (fun x hx t ht r hr => ?_) h2
      (And.intro (fun _ => rfl) fun _ _ => .inl rfl) (ask_calls (k := 0) p _ fun j => .call_zero rfl 0)
    cases x <;> try cases hx
    simp only [host] at hr
    split_ifs at hr
    · obtain ⟨ν, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨ht.1, fun i' ν' => ?_⟩
      dsimp only
      split_ifs
      · rcases set_cases (rfl : t.2.1.runs.set _ ν .drawn i' ν' = _) with k | k
        exacts [.inr k.symm, k ▸ ht.2 i' ν']
      · exact ht.2 i' ν'
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr; exact ht
  obtain ⟨z, hz, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h3
  have step := onName_step (c := c) (pid := z.1) (fits.1 fun j => (t2.1 j).getD (p.own j))
  have n3 : OnName p.L c _ z.1 (t2.2.1, t2.2.2.1, z.2) := ⟨ro_holds hz, fun P k => by simp [u2.1] at k,
    fun i ν _ _ _ k => by rcases u2.2 i ν with e | e <;> simp [e] at k, fun i ν _ _ k => by rcases u2.2 i ν with e | e <;> simp [e] at k⟩
  have n5 := kept_by step h5 (kept_by step h4 n3 (ask_calls (k := 0) p _ fun j => .call_zero (by simp) 0))
    (rounds_calls (k := 0) p (fun _ => le_rfl) (fun _ _ _ => le_rfl) _ _ _ _)
  have fin : y.1.1 = z.1 ∧ OnName p.L c (p.name fun j => (t2.1 j).getD (p.own j)) z.1 y.2 ∧
      ∀ j o, y.1.2 j = some o → ∃ i ν q, y.2.2.1.runs i ν = .passed q o := by
    rcases e : t5.1 with _ | w <;> simp only [e] at hy
    · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hy
      exact ⟨rfl, n5, fun _ _ k => by cases k⟩
    · rw [lawWith_map] at hy
      obtain ⟨t7, h7, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hy
      obtain ⟨t6, h6, h7⟩ := bind h7
      rw [Plan.ask, each_fixed (v := fun j => if Honest p.L j then (t6.2.2.1.runs _ _).output else none) fun j => by
        split_ifs; exacts [lawWith_call _ _ _, rfl]] at h7
      obtain rfl := (PMF.mem_support_pure_iff _ _).1 h7
      have n6 := kept_by step h6 n5 (ask_calls (k := 0) p _ fun j => .call_zero rfl 0)
      refine ⟨rfl, n6, fun j o k => ?_⟩
      dsimp only at k
      split_ifs at k
      generalize e : t6.2.2.1.runs _ _ = run at k
      cases run <;> cases k
      exact ⟨_, _, _, e⟩
  obtain ⟨t8, h8, hr⟩ := bind hr
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
  rw [each_fixed fun n => lawWith_call _ _ _] at h8
  obtain rfl := (PMF.mem_support_pure_iff _ _).1 h8
  rintro ⟨j, o, k, ne⟩
  obtain ⟨i, ν, q, e⟩ := fin.2.2 j o k
  obtain ⟨rfl, m⟩ := fin.2.1.passed _ _ _ _ e
  exact ne _ (fun n => by rw [fin.1]; exact if_pos ⟨i, ν, o, e⟩) (congrFun m a)

/-- **A wrong coin.** If the circuit's coin is never `c` modulo `2¹³` and the small terms sum to less than one, the engine does not
realize the functionality whose coin is always `c`. -/
theorem wrongCoin (ok : G.Ok) (good : G.circ.Good) (p : G.Plan) (fits : p.Fits) {a : G.Att} (ha : a ∈ p.L.atts) {c : ℤ}
    (hc : ∀ r, ((G.circ.coin r : ℤ) : Coin.Score) ≠ c)
    (small : 15 * levels (count p.L) / Fintype.card G.F + ENNReal.ofReal (G.bound (Setting.Plan.calls p) (Setting.Plan.calls p)) < 1) :
    ¬ G.Close (.pure c) := fun h => by
  have a1 := (Coupled.of_statDist (h _ (tester p a c) _ _ (tester_calls (fun _ _ => rfl) p a c)
    (tester_calls (fun _ _ => rfl) p a c))).mean_le' (F := ind) ind_le_one
  rw [tester_ideal p fits, mul_zero, zero_add] at a1
  have := add_le_add a1 (tester_real ok good p fits ha hc)
  rw [add_comm (ENNReal.ofReal _)] at this
  exact absurd small (not_lt.2 ((mean_ind_add_not (G.real.law (tester p a c)) id).symm.le.trans this))

/-! ## The watcher, the length of the chain and the form of far -/

/-- A world in which each start succeeds on one name that counts as passed. -/
def loud (pid : G.Dg) : Env G.Call (Call.Ans G) where
  σ := Unit
  start := .pure ()
  answer
    | .hash z, _ => (Hash.law G z).map (·, ())
    | .fix _, _ => .pure ((), ())
    | .draw _, _ => .pure (none, ())
    | .start .., _ => .pure (some (pid, .stop), ())
    | .reply .., _ => .pure (.stop, ())
    | .verdict .., _ => .pure ((), ())
    | .result .., _ => .pure (none, ())
    | .bits .., _ => .pure (some fun _ _ _ => false, ())

/-- Control: the watcher can see a fault. -/
theorem watcher_sees (pid : G.Dg) (i : G.Party) (ν : G.Nonce) (x : G.Name) :
    (loud pid).Pr (watched (call (Call.start i ν x))) = 1 := by
  simp [Env.Pr, Env.law, loud, watched, call, Prog.serve, watcher, hasPassed, lawWith, bind, Prog.bind, Functor.map, pure,
    PMF.pure_map, PMF.pure_bind]

/-- All replies can be true at once. -/
theorem all_true {T' : ℕ} (C : Circuit T') (hR : C.Reads) (x : In C.Fair T' → Bit) (μ : C.P → Bit) :
    ∃ e, ∀ p, e p = C.opened x μ e p := by
  have : ∀ n, ∃ e, ∀ p, C.round p ≤ n → e p = C.opened x μ e p := fun n => by
    induction n with
    | zero => exact ⟨0, fun p h => by have := (hR.2.2.2.1 p).1; omega⟩
    | succ n ih =>
      obtain ⟨e, he⟩ := ih
      refine ⟨fun p => if C.round p = n + 1 then C.opened x μ e p else e p, fun p h => ?_⟩
      have c : C.opened x μ (fun p => if C.round p = n + 1 then C.opened x μ e p else e p) p = C.opened x μ e p :=
        Proof.opened_congr fun q u => by
          have := hR.2.2.2.2 p q u
          rw [if_neg (by omega)]
      rw [c]
      by_cases k : C.round p = n + 1
      · exact if_pos k
      · exact (if_neg k).trans (he p (by omega))
  obtain ⟨e, he⟩ := this C.depth
  exact ⟨e, fun p => he p (hR.2.2.2.1 p).2⟩

theorem opened_coin {T' : ℕ} (C : Circuit T') (k : (C.Fair → Bit) → ℕ) (x : In C.Fair T' → Bit) (μ e : C.P → Bit) (p : C.P) :
    ({ C with coin := k } : Circuit T').opened x μ e p = C.opened x μ e p := by
  have s : ({ C with coin := k } : Circuit T').src x μ e = C.src x μ e := funext fun s => by cases s <;> rfl
  unfold Circuit.opened Circuit.form Circuit.linear Circuit.wire
  rw [s]
  rfl

/-- `Computes` fixes the coin modulo `2¹³`. -/
theorem pins {T' : ℕ} (C : Circuit T') (hR : C.Reads) (h : C.Computes) (k : (C.Fair → Bit) → ℕ)
    (h' : ({ C with coin := k } : Circuit T').Computes) (r : C.Fair → Bit) : (C.coin r : Coin.Score) = k r := by
  let x : In C.Fair T' → Bit := Sum.elim r 0
  obtain ⟨e, he⟩ := all_true C hR x 0
  have a := (h x 0 e fun p _ => he p).1 fun l => he _
  have b := (h' x 0 e fun p _ => (he p).trans (opened_coin C k x 0 e p).symm).1 fun l => (he _).trans (opened_coin C k x 0 e _).symm
  have := digit_injective (funext fun l => (a l).symm.trans (b l))
  exact add_right_cancel this

/-- Control: the places of the first row do not compute the coin with far 5,377. -/
theorem far_control : ¬ ({ coinCircuit 3 12 5376 with coin := fun r => Coin.coin 12 5377 (coinBits r) } : Circuit 3).Computes := fun h' => by
  have g := first_row.1
  have := pins (coinCircuit 3 12 5376) g.1 g.2.2 _ h' (fun _ => 1)
  have o : ¬ Coin.ones (coinBits (nE := 12) (fun _ => 1)).2 < 12 := by
    simp [coinBits, Coin.ones, Fin.tail]
  simp only [coinCircuit, Coin.coin, o, if_false, Nat.cast_add, add_left_inj] at this
  exact absurd this (by decide)

/-- Control: a chain of 22 bits breaks `Reads`, so the premise on its length is tight. -/
theorem chain22 : ¬ (coinCircuit 3 22 5376).Reads := fun h =>
  lt_irrefl 21 (h.2.2.2.2 (Place.d 8) (Place.q ⟨20, by decide⟩) (.inr (.inl (by
    show Src.shown _ ∈ Place.lin 5376 (Place.d 8)
    simp only [Place.lin]
    refine List.mem_append_left _ (List.mem_append_right _ ?_)
    simp only [eWire]
    rw [if_neg (by decide), if_neg (by decide)]
    refine List.mem_append_left _ (List.mem_flatMap.2 ⟨21, by decide, List.mem_append_right _ ?_⟩)
    simp [qWire]))))

/-- **On the first row a wrong coin is told apart,** at the design's sizes: the coin of this row is never 4,000. -/
theorem wrongCoin_row : ∃ G : Setting, G.Ok ∧ Full G ∧ G.circ = coinCircuit G.T' 12 5376 ∧ ¬ G.Close (.pure 4000) := by
  let G := setting 5 5 2 3 (by norm_num) (coinCircuit 3 12 5376) {0, 1}
  have ok : G.Ok := setting_ok _ _ _ (by norm_num) (by norm_num) (by norm_num) (by decide)
  have full : Full G := setting_full ..
  obtain ⟨p, fits, -, e⟩ := plan_fits full (Classical.arbitrary _)
    ⟨Fin.castLEEmb le_rfl, [(0 : Fin (2 ^ 16))], List.nodup_singleton _, fun _ => Fin.castLEEmb (by decide : 3 ≤ 5)⟩ (by simp)
  refine ⟨G, ok, full, rfl, wrongCoin ok first_row.1 p fits (a := (0 : Fin (2 ^ 16))) (by rw [e]; exact List.mem_singleton_self _)
    (fun r k => ?_) ?_⟩
  · have lt := Coin.Proof.digits_lt Coin.low Coin.high (coinBits (nE := 12) r).1
    have : (Coin.coin 12 5376 (coinBits r) : Coin.Score) = ((4000 : ℕ) : Coin.Score) := by exact_mod_cast k
    rw [ZMod.natCast_eq_natCast_iff', Coin.coin] at this
    split_ifs at this <;> omega
  · have lv : levels (count p.L) = 3 := by rw [count_eq, e, show G.circ.products.length = 252 from first_row.2.2]; decide
    have cl : Setting.Plan.calls p = 196 := by rw [Setting.Plan.calls, last, lv]; rfl
    refine lt_of_le_of_lt (add_le_add_right (ENNReal.ofReal_le_ofReal
      (Engine.figure G _ _ full.field full.nonce full.digest (by rw [cl]; norm_num))) _) ?_
    rw [lv, cl, full.field, show (15 * ((3 : ℕ) : ℝ≥0∞) / ((2 ^ 256 : ℕ) : ℝ≥0∞)) = .ofReal (45 / 2 ^ 256) by
      rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_pow (by norm_num)]; norm_num,
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.ofReal_lt_one]
    set_option exponentiation.threshold 600 in norm_num

end Pingo.Engine.Witness
