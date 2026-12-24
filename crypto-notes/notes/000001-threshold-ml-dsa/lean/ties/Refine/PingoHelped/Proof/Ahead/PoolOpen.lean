import Refine.PingoHelped.Proof.Ahead.Frame
import Refine.PingoHelped.Proof.Ahead.Powers
import Refine.PingoHelped.Proof.Steps.Roots.Open
/-! # Helpers ahead: the joint rounds -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
open ControlFlow
variable {Γ : Family} [glaze_helped.Ext] {key : glaze_helped.key.Key} {H : Holder Γ} {O : Outside} {live} (c : Ctx key H O live)
include c

theorem first_coins_spec {z} (hz : IsSizes z Γ H.Z) (pid : Digest) : pool.first_coins (partsOf key) pid z.series ⦃ r =>
    Holds r.val.val ((range H.Z.series).map (firstCoin H.rig (bytes pid.val))) ⦄ := by
  have n := hz.2.1; have := c.fine.1; have big := @usize_big
  unfold pool.first_coins pool.first_coins_loop
  simp only [zeroize.Zeroizing.new, bind_tc_ok]
  refine index_loop _ (fun k (v : zeroize.Zeroizing (alloc.vec.Vec field.Fe)) => Holds v.val.val ((range k).map (firstCoin H.rig (bytes pid.val)))) _ _ _ _
    (by simp) ⟨by simp [alloc.vec.Vec.with_capacity], rfl⟩ ?_ ?_
  · intro i it it' v hi e hv
    have vl : v.val.val.length = i.val := by simpa using hv.length
    simp only [pool.first_coins_loop.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    refine spec_bind (coin_spec (c.rigged hz) pid i) fun f hf => ?_
    step as ⟨v1, hv1⟩
    exact ⟨_, rfl, by rw [List.range_succ, List.map_append, hv1]; exact hv.snoc hf⟩
  · intro it it' v e hv
    simp only [pool.first_coins_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, n ▸ hv⟩

/-- A step of each engine, as the text writes it. -/
def coinStep (O : Outside) (x : Bytes) : engine.Engine ⊕ List ℕ × Bytes → P (Bytes × (engine.Engine ⊕ List ℕ × Bytes))
  | .inr v => pure ([], .inr v)
  | .inl e => do pure ((← sure' (← ends (O.step e x))).elim (fun v => (v.2, .inl v.1)) fun v => ([], .inr v))
def powerStep (H : Holder Γ) (y : Bytes) : Powers ⊕ List F → P (Bytes × (Powers ⊕ List F))
  | .inr v => pure ([], .inr v)
  | .inl e => do pure ((← sure' (stepPowers H.rig e y)).elim (fun v => (v.2, .inl v.1)) fun v => ([], .inr v))
omit [glaze_helped.Ext] c in
theorem advance_eq (last pid r a w) : H.advance O last (.engines pid r a w) = (do
    need (r = H.Z.rounds Γ ↔ last) .Refused
    let x ← take (H.Z.ofCoins Γ r).2
    let y ← take (H.Z.ofPowers Γ r).2
    done
    let a ← coinStep O x a
    let w ← powerStep H y w
    pure (a.1 ++ w.1, pid, r + 1, a.2, w.2)) := by
  cases a <;> cases w <;> simp only [Holder.advance, coinStep, powerStep, bind_assoc, pure_bind]

theorem coins_runs {now a} (h : CoinIs H live now a) (x : Slice U8) (s : Bytes) : Runs (pool.coins (partsOf key) now x (alloc.vec.Vec.new U8))
    (coinStep O (bytes x.val) a s).run fun r y => Res (fun u v => CoinIs H live u v.1.2 ∧ bytes r.2.val = v.1.1 ∧ r.2.length < 2 ^ 32 ∧ v.2 = s) r.1 y := by
  have big := @usize_big
  unfold pool.coins
  rcases now with e | q <;> rcases a with e' | a <;> first | exact h.elim | skip
  swap
  · exact Runs.ok ⟨h, rfl, by simp, rfl⟩
  obtain ⟨rfl, lv⟩ := h
  simp only [coinStep, run_bind, run_ends]
  have st := c.c.meets.step e _ x lv
  rcases hy : O.step e (bytes x.val) with _ | y <;> rw [hy] at st
  · rw [show engine.Engine.step_on e (partsOf key) x = div from st]; show _ = _; simp
  refine Runs.step (spec_mono st fun r hr => ?_)
  rcases r with (⟨e2, out⟩ | cs) | a <;> rcases y with a' | (y | y) <;> first | exact hr.elim | skip
  · obtain ⟨rfl, h2, h3⟩ := hr
    have b := c.brief.2 _ _ _ _ lv hy
    rw [← h2, bytes_length] at b
    have w := c.c.words.max
    rw [branch_ok, bind_tc_ok]
    refine Runs.some (y := Except.ok _) ?_
    step as ⟨o, ho⟩
    exact ⟨⟨rfl, h3⟩, by rw [ho]; simpa using h2, by rw [alloc.vec.Vec.length, ho]; simpa using b, rfl⟩
  · rw [branch_ok, bind_tc_ok]
    exact Runs.ok (y := Except.ok _) ⟨⟨hr.1, hr.2.1, by rw [← hr.1, nats_length]; exact hr.2.2⟩, rfl, by simp, rfl⟩
  · cases (show a = a' from hr)
    rw [branch_err, bind_tc_ok]
    simp only [residual_err, bind_tc_ok]
    exact Runs.ok (y := Except.error _) rfl

theorem power_runs {now w} (h : PowerIs H now w) (x : Slice U8) (out : alloc.vec.Vec U8) (ho : out.length < 2 ^ 32) (s : Bytes) :
    Runs (pool.power (partsOf key) now x out) (powerStep H (bytes x.val) w s).run
      fun r y => Res (fun u v => PowerIs H u v.1.2 ∧ bytes r.2.val = bytes out.val ++ v.1.1 ∧ v.2 = s) r.1 y := by
  have mx := c.c.words.max
  unfold pool.power
  rcases now with e | q <;> rcases w with e' | a <;> first | exact h.elim | skip
  swap
  · exact Runs.ok ⟨h, by simp, rfl⟩
  obtain ⟨ha, hl, hc⟩ := h
  simp only [powerStep, run_bind, run_sure]
  refine Runs.step (spec_mono (power_step (R := H.rig) c.c.words c.c.isKey.parts c.c.isKey.group.row.2.2 ha x) fun r hr => ?_)
  generalize stepPowers H.rig e' (bytes x.val) = y at hr
  rcases r with (⟨e2, m⟩ | cs) | a <;> rcases y with a' | (y | y) <;> first | exact hr.elim | skip
  · obtain ⟨h1, h2, h3, h4⟩ := hr
    rw [branch_ok, bind_tc_ok]
    refine Runs.some (y := Except.ok _) ?_
    have : out.val.length + (alloc.vec.Vec.deref m).val.length ≤ Usize.max := by rw [deref_val]; simp at ho h4; omega
    step as ⟨o, ho'⟩
    exact ⟨⟨h1, h3 ▸ hl, hc⟩, by rw [ho', bytes_append, deref_val, h2]; rfl, rfl⟩
  · rw [branch_ok, bind_tc_ok]
    exact Runs.ok (y := Except.ok _) ⟨⟨hr.1, by rw [hr.2, hl, if_pos hc]⟩, by simp, rfl⟩
  · cases (show a = a' from hr)
    rw [branch_err, bind_tc_ok]
    simp only [residual_err, bind_tc_ok]
    exact Runs.ok (y := Except.error _) rfl

variable {p s} (h : Stands key H O live p s)
include h
theorem signs_step : pool.Pool.signs p ⦃ r => (r = true ↔ Signs H.rig) ⦄ := by rw [signs_spec c h.1 h.2.1]; simp
theorem due_step : pool.Pool.roots_due p ⦃ r => (r = true ↔ ∃ pid a w, s = .engines pid (H.Z.rounds Γ) a w) ⦄ := by
  obtain ⟨hk, hz, this⟩ := h
  unfold pool.Pool.roots_due
  cases e : p.stage <;> rw [e] at this <;> cases s <;> first | exact this.elim | skip
  any_goals (simp only [spec_ok]; simp; done)
  simp only [arc_deref, bind_tc_ok, hk]
  refine spec_bind (rounds_spec c.c.words c.row hz).1 fun n hn => ?_
  have := this.2.1
  split <;> simp only [spec_ok] <;> simp <;> scalar_tac

theorem advance_runs (x : Slice U8) (last : Bool) : Runs (pool.Pool.advance p x last) (H.advance O last s (bytes x.val)).run fun r y =>
    r.2 = { p with stage := .Ended } ∧ Res (fun u v => bytes u.2.val = v.1.1 ∧ bytes u.1.pid.val = v.1.2.1 ∧ u.1.round.val = v.1.2.2.1 ∧ 1 ≤ v.1.2.2.1 ∧
      (last = false → v.1.2.2.1 ≤ H.Z.rounds Γ) ∧ CoinIs H live u.1.coins v.1.2.2.2.1 ∧ PowerIs H u.1.powers v.1.2.2.2.2) r.1 y := by
  have du := due_step c h
  obtain ⟨hk, hz, this⟩ := h
  have mx := c.c.words.max
  unfold pool.Pool.advance
  refine Runs.step (spec_mono du fun due hd => ?_)
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;>
    first | exact this.elim | exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩ | skip
  rename_i en pid n a w
  obtain ⟨rfl, rfl, n1, n2, ha, hw⟩ := this
  obtain ⟨⟨_, _, _, r64⟩, rs⟩ : (∃ m, Sizes.rounds p.z key.group.val.d = ok m ∧ m.val = H.Z.rounds Γ ∧ m.val < 64) ∧ _ :=
    ⟨spec_imp_exists (rounds_spec c.c.words c.row hz).1, (rounds_spec c.c.words c.row hz).2 en.round n1⟩
  have hd' : due = true ↔ en.round.val = H.Z.rounds Γ := hd.trans ⟨fun ⟨_, _, _, q⟩ => by injection q, fun q => ⟨_, _, _, by rw [q]⟩⟩
  rw [advance_eq, run_bind, run_need]
  by_cases q : en.round.val = H.Z.rounds Γ ↔ last = true
  swap
  · rw [if_neg q, if_pos (by rw [← hd'] at q; cases due <;> cases last <;> simp_all)]
    exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩
  rw [if_pos q, if_neg (by rw [← hd'] at q; cases due <;> cases last <;> simp_all)]
  simp only [arc_deref, bind_tc_ok, hk, parts_eq', Option.bind_eq_bind, Option.bind_some, run_bind]
  refine Runs.step ?_; step with reader_new_spec as ⟨r, _, l0⟩
  refine Runs.step (spec_mono rs.1 ?_)
  rintro ⟨i0, i⟩ ⟨hi, -⟩
  rw [← hi]
  simp only [uncurry_apply_pair]
  refine (take_reads l0 i).bind (fun u r2 _ s2 _ ⟨eu, _⟩ l2 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind]
  refine Runs.step (spec_mono rs.2 ?_)
  rintro ⟨j0, j⟩ ⟨hj, -⟩
  rw [← hj]
  simp only [uncurry_apply_pair]
  refine (take_reads l2 j).bind (fun v r4 _ s4 _ ⟨ev, _⟩ l4 _ => ?_) fun e r' _ => ?_
  swap
  · simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩
  subst eu ev
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind, run_done]
  refine Runs.step ?_; step with done_spec l4 as ⟨d, hd⟩
  subst hd
  split
  swap
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩
  simp only [branch_ok, bind_tc_ok, Option.bind_eq_bind, Option.bind_some]
  refine Runs.bind (coins_runs c ha u _) ?_
  rintro ⟨r6, out⟩ y - hy
  rcases r6 with a1 | e1 <;> rcases y with e2 | ⟨⟨m1, a2⟩, s'⟩ <;> first | exact hy.elim | skip
  swap
  · cases (show e1 = e2 from hy)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩
  obtain ⟨g1, g2, g3, rfl⟩ := hy
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, run_bind]
  refine Runs.bind (power_runs c hw v out g3 _) ?_
  rintro ⟨r7, out1⟩ y - hy
  rcases r7 with w1 | e1 <;> rcases y with e2 | ⟨⟨m2, w2⟩, s'⟩ <;> first | exact hy.elim | skip
  swap
  · cases (show e1 = e2 from hy)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok (y := Except.error _) ⟨rfl, rfl⟩
  obtain ⟨f1, f2, rfl⟩ := hy
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.some (y := Except.ok _) ?_
  step as ⟨k, hk'⟩
  refine ⟨by rw [← (show bytes out.val = m1 from g2)]; exact f2, rfl, hk', by simp, fun l => ?_, g1, f1⟩
  have : en.round.val ≠ H.Z.rounds Γ := fun e => by simp [q.1 e] at l
  show en.round.val + 1 ≤ _
  omega

theorem engines_step (x : Slice U8) : Runs (pool.Pool.engines p x) (Holder.pooling (H.engines O) (bytes x.val) s) (Gave (Stands key H O live)) := by
  unfold pool.Pool.engines Holder.pooling Holder.engines
  rw [run_bind, Option.map_eq_bind, Option.bind_eq_bind, Option.bind_assoc]
  refine Runs.bind (advance_runs c h x false) ?_
  rintro ⟨r, q⟩ y - ⟨rfl, hy⟩
  rcases r with ⟨e, out⟩ | a <;> rcases y with a' | y <;> first | exact hy.elim | skip
  · obtain ⟨g1, g2, g3, g4, g5, g6, g7⟩ := hy
    simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
    exact gave_ok (S := Stands key H O live) (q := { p with stage := .Engines e }) (s := .engines _ _ _ _) ⟨h.1, h.2.1, g2, g3, g4, g5 rfl, g6, g7⟩ out g1
  · cases (show a = a' from hy)
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]
    exact gave_err (S := Stands key H O live) (q := { p with stage := .Ended }) (s := .ended) ⟨h.1, h.2.1, trivial⟩ _

theorem start_step (x : Slice U8) : Runs (pool.Pool.start p x) (Holder.pooling (H.start O) (bytes x.val) s) (Gave (Stands key H O live)) := by
  obtain ⟨hk, hz, this⟩ := h
  have en : Stands key H O live { p with stage := .Ended } .ended := ⟨hk, hz, trivial⟩
  have m := c.c.words.max
  have f := c.c.facts
  have pl := c.place
  have jT := H.K.j.2
  have zT := hz.2.2.2.2.1
  unfold pool.Pool.start
  cases e : p.stage <;> simp only [core.mem.replace, uncurry_apply_pair] <;> rw [e] at this <;> cases s <;>
    first | exact this.elim | exact gave_err en _ | skip
  rename_i req fresh _ _
  obtain ⟨rfl, rfl, lr⟩ := this
  simp only [arc_deref, bind_tc_ok, hk, Holder.pooling, Holder.start, run_bind, run_get, run_need, Option.bind_eq_bind, Option.bind_some, bytes_length, parts_eq']
  refine Runs.step ?_; step as ⟨a, ha⟩
  refine Runs.step ?_; step as ⟨i, hi⟩
  by_cases q : x.val.length = 32 * Γ.row.T
  swap
  · rw [if_pos (by simp; scalar_tac), if_neg q]; exact gave_err en _
  rw [if_neg (by simp; scalar_tac), if_pos q]
  refine Runs.step ?_; step as ⟨i3, h3⟩
  refine Runs.step ?_; step as ⟨w, hw1, hw2⟩
  rw [Nm.full_index, bind_tc_ok, ne_of_eq _ (slice_eq w _), bind_tc_ok]
  have same : w.val = fresh.to_slice.val ↔ ((bytes x.val).drop (32 * H.K.j)).take 32 = bytes fresh.val := by
    rw [← bytes_drop, ← bytes_take, bytes_inj, hw1, h3, ha, pl, to_slice_val]; simp [List.slice]
  by_cases q2 : w.val = fresh.to_slice.val
  swap
  · simp only [q2, decide_false, Bool.not_false, if_true, if_neg (mt same.2 q2)]
    exact gave_err en _
  simp only [q2, decide_true, Bool.not_true, Bool.false_eq_true, if_false, if_pos (same.1 q2)]
  refine Runs.step (spec_mono (pool_spec c.c.laws key.group.val.kid (alloc.vec.Vec.deref req) x (by simp [Short] at lr ⊢; omega)
    (by simp [Short]; omega)) fun pid hp => ?_)
  rw [deref_val, c.c.isKey.group.names.1] at hp
  replace hp : bytes pid.val = poolName H.K.kid (bytes req.val) (bytes x.val) := hp
  refine Runs.step (spec_mono (sizes_spec c.c.words c.row hz).2.2.2.2.2.1 fun l hl => ?_)
  have st := c.c.meets.start pid l (by rw [hl.1, hl.2]; exact c.c.pos) (by rw [hl.1, hl.2]; exact c.c.most)
  rw [hl.1, hl.2, hp] at st
  simp only [run_bind, run_ends, Option.bind_some]
  rcases hy : O.start (poolName H.K.kid (bytes req.val) (bytes x.val)) (H.Z.series * H.Z.blocks) H.Z.attempts with _ | y <;> rw [hy] at st
  · rw [show engine.Engine.start_on (partsOf key) pid l = div from st]; show _ = _; simp
  refine Runs.step (spec_mono st ?_)
  rintro _ ⟨⟨e1, out⟩, rfl, h1, h2, h3⟩
  have b := c.brief.1 _ _ _ c.c.pos c.c.most _ hy
  dsimp only at h1 h2 h3
  rw [← h2, bytes_length] at b
  obtain ⟨_, -, r1, -⟩ := spec_imp_exists (rounds_spec c.c.words c.row hz).1
  have one : 1 ≤ H.Z.rounds Γ := by unfold Form.rounds Form.coinRounds; split <;> omega
  simp only [branch_ok, uncurry_apply_pair, zeroize.Zeroizing.new, bind_tc_ok, Option.map_some, Option.bind_some, run_pure]
  refine Runs.some ?_
  rcases hc : H.Z.coin with _ | _ <;> have zc := hz.1.trans hc
  · rw [if_neg (by simp [zc])]
    simp only [bind_tc_ok, uncurry_apply_pair, spec_ok, Bool.false_eq_true, if_false]
    rw [show ({ p.z with coin := false } : Sizes) = p.z by rw [← zc]]
    exact ⟨h2, hk, hz, hp, rfl, le_rfl, one, ⟨h1, h3⟩, ⟨by simp, rfl⟩, by simp [hc]⟩
  · rw [if_pos zc]
    simp only [bind_assoc]
    refine spec_bind (first_coins_spec c hz pid) fun z1 hz1 => ?_
    refine spec_bind (blind_spec (c.rigged hz) pid) fun lam hl' => ?_
    refine spec_bind (power_start (R := H.rig) c.c.words c.c.isKey.parts c.c.isKey.group.row.2.2 pid hl' z1 hz1 (by simpa using c.fine.1)) ?_
    rintro ⟨e2, more⟩ ⟨g1, g2, g3⟩
    simp only [uncurry_apply_pair, bind_assoc]
    have : out.val.length + (alloc.vec.Vec.deref more).val.length ≤ Usize.max := by rw [deref_val]; simp at g3; omega
    step as ⟨o, ho⟩
    rw [hp] at g1 g2
    rw [if_pos trivial]
    rw [show ({ p.z with coin := true } : Sizes) = p.z by rw [← zc]]
    exact ⟨by show bytes o.val = _; rw [ho, bytes_append, deref_val, h2, g2], hk, hz, hp, rfl, le_rfl, one, ⟨h1, h3⟩, g1,
      by simp [startPowers, sendPower, sendForms], hc⟩

end Refine.PingoHelped.Ahead
