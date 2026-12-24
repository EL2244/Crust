import Refine.Yedoma.Proof.Script.FollowAfter
import Refine.Yedoma.Proof.Script.FollowTop
import Refine.Yedoma.Proof.Script.ReadTop
import Refine.Yedoma.Proof.Script.ReadCount
/-! # The script follows its steps -/
noncomputable section
namespace Refine.Yedoma.Sign
set_option linter.unusedSectionVars false
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust yedoma Script Classical
open _root_.seed_engine.program (Wire Public Ring Dot View)
open Refine.SeedEngine (Words64 Matches)
variable [X : Engine] {c : sign.Script} {t : Script} {S : Type}

theorem shifts_follows (h64 : Words64) (hc : (Script.of c).Fine) (side : Usize) {u}
    (h : ((Script.of c).living side.val).forM (fun x => shift x.1 x.2) (.of c) = some (u, t)) :
    sign.Script.impl.shifts c side ⦃ c' => IsScript c' { t with stage := .shift side.val } ⦄ := by
  obtain ⟨all, el, hall⟩ := spec_imp_exists (living_follows c side hc.count)
  unfold sign.Script.impl.shifts
  simp only [el, bind_tc_ok]
  refine spec_bind (Pₘ := fun c' => IsScript c' t) ?_ (by rintro c1 rfl; exact (spec_ok _).2 rfl)
  rw [← hall] at h
  refine for_follows _ _ _ _ (by simp) h (fun _ => keeps_shift ..) ?_ fun it it' c' e => by simp [sign.Script.impl.shifts_loop.body, e]
  intro i it it' c' t' hi e hs run
  have hi' : i.val < all.val.length := by simpa using hi
  obtain ⟨a, b, hy⟩ : ∃ a b, all.val[i.val] = (a, b) := ⟨_, _, rfl⟩
  simp only [List.getElem_map, hy] at run
  simp only [sign.Script.impl.shifts_loop.body, e, vec_get _ _ hi', hy, bind_tc_ok, uncurry_apply_pair]
  exact spec_bind (shift_follows h64 (hs.fine hc) a b _ run) fun c2 h2 => (spec_ok _).2 ⟨_, rfl, h2⟩

theorem marks_follows (h64 : Words64) (hc : (Script.of c).Fine) (I : sign.Shown S) (x : S) (side : Usize) :
    Follows (sign.Script.marks I c side x) (marks (shownBy I x) side.val (.of c)) Eq IsScript := by
  intro b t h
  unfold marks at h; rw [get_bind] at h
  obtain ⟨all, el, hall⟩ := spec_imp_exists (living_follows c side hc.count)
  have every (c1 : sign.Script) (h1 : (Script.of c1).Fine) {u s}
      (h : ((Script.of c).living side.val).forM (fun y => mark (shownBy I x) y.1 y.2) (.of c1) = some (u, s)) :
      ∃ c2, sign.Script.mark_all I c1 (alloc.vec.Vec.deref all) x = ok c2 ∧ Script.of c2 = s ∧ s.Fine := by
    obtain ⟨c2, e, h2⟩ := spec_imp_exists (marks_all h64 h1 I x (alloc.vec.Vec.deref all) (by rw [← hall] at h; simpa [alloc.vec.Vec.deref] using h))
    exact ⟨c2, e, h2, (Keeps.forM (fun _ => keeps_mark ..) _ h).fine h1⟩
  have one : side = 1#usize ↔ side.val = 1 := ⟨congrArg UScalar.val, fun h => by scalar_tac⟩
  unfold sign.Script.marks
  simp only [single_word, el, one, bind_tc_ok]
  by_cases h1 : side.val = 1 <;> by_cases h2 : (Script.of c).single <;> by_cases h3 : c.p.flat = true
  all_goals
    simp only [h1, h2, show (Script.of c).p.flat = c.p.flat from rfl, h3, and_self, and_true, and_false, false_and, true_and, not_true,
      not_false_iff, if_true, if_false, pure_bind, Bool.false_eq_true, not_false_eq_true, not_true_eq_false] at h
    simp only [h1, h2, h3, if_true, if_false, decide_true, decide_false, bind_tc_ok, Bool.false_eq_true]
  · replace h := run_bind.1 h; obtain ⟨more, _, e, h⟩ := h
    obtain ⟨⟨_, c1⟩, e1, rfl, rfl⟩ := spec_imp_exists (begin_follows hc _ _ e)
    simp only [e1, bind_tc_ok, uncurry_apply_pair]
    split
    · next hm =>
      replace h := (if_neg (not_not.2 hm) ▸ h :)
      replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
      obtain ⟨c2, e3, rfl, -⟩ := every c1 ((keeps_begin e).fine hc) (h1 ▸ e2)
      cases h
      simp [e3, IsScript, Script.of, Stage.of, h1]
    · next hm => replace h := (if_pos hm ▸ h :); cases h; simp
  · replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
    obtain ⟨c2, e3, rfl, hp⟩ := every c hc (h1 ▸ e2)
    replace h := run_bind.1 h; obtain ⟨more, _, e, h⟩ := h
    obtain ⟨⟨_, c1⟩, e1, rfl, rfl⟩ := spec_imp_exists (begin_follows hp _ _ e)
    simp only [e3, e1, bind_tc_ok, uncurry_apply_pair]
    split
    · next hm =>
      replace h := (if_neg (not_not.2 hm) ▸ h :)
      cases h
      simp [IsScript, Script.of, Stage.of, h1]
    · next hm => replace h := (if_pos hm ▸ h :); cases h; simp
  · replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
    obtain ⟨c2, e3, rfl, hp⟩ := every c hc (h1 ▸ e2)
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    obtain ⟨c3, e4, rfl⟩ := spec_imp_exists (afterwards_follows hp 1#usize _ e)
    cases h
    simp [e3, e4, IsScript, Script.of, Stage.of, h1]
  · replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
    obtain ⟨c2, e3, rfl, hp⟩ := every c hc (h1 ▸ e2)
    cases h
    simp [e3, IsScript, Script.of, Stage.of, h1]
  all_goals
    replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
    obtain ⟨c2, e3, rfl, hp⟩ := every c hc e2
    cases h
    simp [e3, IsScript, Script.of, Stage.of]

theorem marked_follows (h64 : Words64) (hc : (Script.of c).Fine) (I : sign.Shown S) (x : S) (side : Usize) :
    Follows (sign.Script.marked I c side x) (marked (shownBy I x) side.val (.of c)) Eq IsScript := by
  intro b t h
  replace h := run_bind.1 h; obtain ⟨left, _, e, h⟩ := h
  unfold sign.Script.marked
  step as ⟨i, hi⟩
  have ei : i.val = min side.val 1 := by
    rw [hi]; by_cases h0 : side.val = 0
    · simp [h0]
    · have : 0 < side.val := by omega
      simp [this]; omega
  obtain ⟨⟨_, c1⟩, e1, rfl, rfl⟩ := spec_imp_exists (filter_follows I c i x hc.count _ _ (ei ▸ e))
  have h1 := (keeps_filter _ _ e).fine hc
  simp only [e1, bind_tc_ok, uncurry_apply_pair]
  split
  case isFalse hm => replace h := (if_pos hm ▸ h :); cases h; simp
  case isTrue hm =>
  replace h := (if_neg (not_not.2 hm) ▸ h :)
  split
  · next h0 =>
    subst h0
    replace h := (if_pos rfl ▸ h :)
    replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
    obtain ⟨c2, e3, rfl⟩ := spec_imp_exists (enter_follows h64 h1 1#usize _ e2)
    cases h
    simp [e3]
  next h0 =>
  replace h := (if_neg (fun e : side.val = 0 => h0 (by scalar_tac)) ▸ h :)
  rw [get_bind] at h
  simp only [single_word, bind_tc_ok, decide_eq_true_eq]
  split
  · next hs =>
    replace h := (if_pos hs ▸ h :)
    simp only [pure_bind, not_true, if_false] at h
    replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
    obtain ⟨c2, e3, rfl⟩ := spec_imp_exists (after_follows h64 h1 1#usize _ e2)
    cases h
    simp [e3]
  · next hs =>
    replace h := (if_neg hs ▸ h :)
    replace h := run_bind.1 h; obtain ⟨more, _, e2, h⟩ := h
    obtain ⟨⟨_, c2⟩, e3, rfl, rfl⟩ := spec_imp_exists (begin_follows h1 _ _ e2)
    beta_reduce at h
    simp only [e3, bind_tc_ok, uncurry_apply_pair]
    split
    · next hm =>
      replace h := (if_neg (not_not.2 hm) ▸ h :)
      replace h := run_bind.1 h; obtain ⟨_, _, e4, h⟩ := h
      obtain ⟨c3, e5, rfl⟩ := spec_imp_exists (after_follows h64 ((keeps_begin e2).fine h1) 1#usize _ e4)
      cases h
      simp [e5]
    · next hm => replace h := (if_pos hm ▸ h :); cases h; simp

theorem step_follows (h64 : Words64) (hc : (Script.of c).Fine) (I : sign.Shown S) (g : key.Group) (x : S)
    (ht : Residues Common.q 1536 (flat g.t.val)) :
    Follows (sign.Script.step I c g x) (step (shownBy I x) (flat g.t.val) (.of c)) Eq IsScript := by
  intro b t h
  unfold step at h; rw [get_bind] at h
  unfold sign.Script.step
  have hst : (Script.of c).stage = .of c.stage := rfl
  rw [hst] at h
  cases hk : c.stage <;> rw [hk] at h <;> simp only [Stage.of] at h
  · replace h := run_bind.1 h; obtain ⟨whole, _, e, h⟩ := h
    obtain ⟨⟨_, c1⟩, e1, rfl, rfl⟩ := spec_imp_exists (hash_follows h64 I c x hc.1 _ _ e)
    simp only [e1, bind_tc_ok, uncurry_apply_pair]
    split
    · next hw =>
      replace h := (if_pos hw ▸ h :)
      replace h := run_bind.1 h; obtain ⟨_, _, e2, h⟩ := h
      obtain ⟨c2, e3, rfl⟩ := spec_imp_exists (enter_follows h64 ((keeps_hash _ e).fine hc) 0#usize _ e2)
      cases h
      simpa [e3] using hw
    · next hw => replace h := (if_neg hw ▸ h :); cases h; simpa using hw
  · rw [get_bind] at h
    replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    cases h
    exact spec_bind (shifts_follows h64 hc _ e) fun c1 h1 => (spec_ok _).2 ⟨rfl, h1⟩
  · exact marks_follows h64 hc I x _ _ _ h
  · exact marked_follows h64 hc I x _ _ _ h
  · replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    cases h
    exact spec_bind (after_follows h64 hc _ _ e) fun c1 h1 => (spec_ok _).2 ⟨rfl, h1⟩
  · replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
    refine spec_bind (tallies_follows I c g x hc.1 ht _ e) ?_
    rintro c1 rfl
    rw [get_bind] at h
    have h1 := (keeps_tallies _ _ e).fine hc
    split <;> next hx => exact counted_follows h64 h1 _ (by simp [Script.of, hx, Tally.of]) 2#usize _ _ h
  · replace h := run_bind.1 h; obtain ⟨P, _, e, h⟩ := h
    obtain ⟨rfl, e1⟩ := banded_follows I c x hc.1 e
    exact spec_bind e1 fun goes hg => counted_follows h64 hc goes hg 3#usize _ _ h
  · cases h; simp

theorem spends_follows (hc : c.done.val ≤ 2 ^ 31) {b} (h : spends (.of c) = some (b, t)) : t = .of c ∧ sign.Script.spends c = ok b := by
  unfold spends at h; rw [get_bind] at h
  have key : ∃ first : Bool, (first = true ↔ ((Script.of c).stage = .mark 1 ∨ (Script.of c).stage = .check 1) ∧ ¬ (c.p.flat ∧ c.p.fixed)) ∧
      sign.Script.spends c = match c.check with
        | none => ok false
        | some x => if first then (do
            let i ← yedoma.seed_engine.program.runs.Program.verdict c.program x
            let j ← c.done + 1#usize
            ok (decide (i = j))) else ok false := by
    unfold sign.Script.spends
    have hst : (Script.of c).stage = .of c.stage := rfl
    rw [hst]
    refine ⟨decide _, decide_eq_true_iff, ?_⟩
    cases c.stage <;> cases c.p.flat <;> cases c.p.fixed <;> simp only [Stage.of] <;> (try split) <;> simp_all <;> rfl
  obtain ⟨first, hf, e⟩ := key
  rw [e]
  split at h
  · next h1 =>
    replace h := run_bind.1 h; obtain ⟨o, _, e1, h⟩ := h
    replace e1 := due_of e1; obtain ⟨rfl, e1⟩ := e1
    cases h
    obtain ⟨j, ej, hj⟩ := succ_word c.done hc
    obtain ⟨e1, rfl⟩ | ⟨x, v, e1, ev, rfl⟩ := e1
    · simp [e1]
    · refine ⟨rfl, ?_⟩
      simp only [e1, hf.2 h1, if_true, ev, ej, bind_tc_ok]
      congr 1
      refine decide_eq_decide.2 ⟨fun h => by rw [h, hj]; rfl, fun h => UScalar.eq_of_val_eq (by rw [hj]; exact Option.some.inj h)⟩
  · next h1 =>
    cases h
    have : first = false := Bool.eq_false_iff.2 (mt hf.1 h1)
    exact ⟨rfl, by subst this; split <;> rfl⟩

theorem grow_call {o} (h : on Build.grow (.of c) = some (o, t)) : ∃ r p, yedoma.seed_engine.program.runs.Program.grow c.program = ok (r, p) ∧
    o = outcome id r ∧ t = .of { c with program := p } := by
  obtain ⟨p, e, rfl⟩ := run_on.1 h
  obtain ⟨r, _, e1, e'⟩ := run_map.1 e
  cases e'
  exact ⟨r, _, (run_answers.1 e1).2, rfl, rfl⟩
theorem next_follows (h64 : Words64) (hc : (Script.of c).Plain) (I : sign.Shown S) (g : key.Group) (x : S)
    (ht : Residues Common.q 1536 (flat g.t.val)) : Follows (sign.Script.next I c g x) (Script.next (shownBy I x) (flat g.t.val) (.of c))
      (Matches (Flow.of · = ·)) IsScript := by
  intro o t h
  have hd : c.done.val < 2 ^ 31 := hc.2.2.1
  obtain ⟨j, ej, hj⟩ := succ_word c.done hd.le
  replace h := run_bind.1 h; obtain ⟨_, s0, e, h⟩ := h
  obtain rfl : s0 = .of { c with done := j, wants := .new _, spend := .new _, spend_gate := false } := by
    cases e; simp [Script.of, hj, nats]
  clear e
  have h0 : (Script.of { c with done := j, wants := .new _, spend := .new _, spend_gate := false }).Fine :=
    ⟨hc.1, hc.2.1, show j.val ≤ _ by omega, hc.2.2.2.1, hc.2.2.2.2⟩
  rw [get_bind] at h
  obtain ⟨b, eb, hb⟩ := spec_imp_exists (stage_eq c.stage .Release)
  replace hb := hb (.inr rfl)
  unfold sign.Script.next
  simp only [ej, alloc.vec.Vec.clear, eb, bind_tc_ok]
  split
  · next h1 => replace h := (if_pos (hb.1 h1) ▸ h :); cases h; exact (spec_ok _).2 ⟨rfl, rfl⟩
  next h1 =>
  replace h := (if_neg (mt hb.2 h1) ▸ h :)
  replace h := run_bind.1 h; obtain ⟨goes, _, e, h⟩ := h
  obtain ⟨⟨_, c1⟩, e1, rfl, rfl⟩ := spec_imp_exists (step_follows h64 h0 I g x ht _ _ e)
  have hd1 : c1.done.val ≤ 2 ^ 31 := ((keeps_step _ _ e).fine h0).2.2.1
  clear e
  simp only [e1, bind_tc_ok, uncurry_apply_pair]
  split
  case isFalse h2 => replace h := (if_pos h2 ▸ h :); cases h; exact (spec_ok _).2 ⟨rfl, rfl⟩
  case isTrue h2 =>
  replace h := (if_neg (not_not.2 h2) ▸ h :)
  replace h := run_bind.1 h; obtain ⟨more, _, e, h⟩ := h
  replace e := spends_follows hd1 e; obtain ⟨rfl, e2⟩ := e
  replace h := run_bind.1 h; obtain ⟨_, _, e, h⟩ := h
  cases e
  rw [get_bind] at h
  have grown (h : ((·.map (Flow.send ∘ some)) <$> on Build.grow : Grows _) (.of { c1 with spend_gate := c1.spend_gate || more }) = some (o, t)) :
      (do
        let (r, p) ← yedoma.seed_engine.program.runs.Program.grow c1.program
        let cf ← core.result.Result.Insts.CoreOpsTry.branch r
        match cf with
        | core.ops.control_flow.ControlFlow.Continue val =>
          ok (core.result.Result.Ok (sign.Flow.Send (some val)), { c1 with program := p, spend_gate := c1.spend_gate || more })
        | core.ops.control_flow.ControlFlow.Break residual =>
          let r1 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
            sign.Flow (core.convert.FromSame seed_engine.Abort) residual
          ok (r1, { c1 with program := p, spend_gate := c1.spend_gate || more })) ⦃ a s => Matches (Flow.of · = ·) a o ∧ IsScript s t ⦄ := by
    obtain ⟨_, _, e, h⟩ := run_map.1 h
    cases h
    replace e := grow_call e; obtain ⟨r, p, e, rfl, rfl⟩ := e
    dsimp only at e
    simp only [e, bind_tc_ok, uncurry_apply_pair]
    cases r <;> simp [core.result.Result.Insts.CoreOpsTry.branch, outcome, Matches, Except.map, Flow.of,
      core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  obtain ⟨_, e4, rfl⟩ := spec_imp_exists (core.option.Option.Insts.CoreCmpPartialEqOption.eq_spec
    seed_engine.program.Check.Insts.CoreCmpPartialEqCheck (fun _ _ => rfl) c1.check c.check)
  simp only [e2, alloc.vec.Vec.is_empty, e4, bind_tc_ok, decide_eq_true_eq, List.isEmpty_iff]
  by_cases h3 : c1.wants.val = [] ∧ c1.check = c.check
  · rw [if_pos h3.1, if_pos h3.2]
    rw [if_pos (by simpa [Script.of] using h3)] at h
    cases h
    exact (spec_ok _).2 ⟨rfl, rfl⟩
  · rw [if_neg (by simpa [Script.of] using h3)] at h
    split
    · rw [if_neg (by tauto)]; exact grown h
    · exact grown h

theorem gate_follows (c : sign.Script) (h : 0 < c.begun.val) : sign.Script.gate c ⦃ k => k.val = c.begun.val - 1 ⦄ := by
  obtain ⟨rl, erl, -⟩ := spec_imp_exists rules.2.2.2.2.1
  obtain ⟨_, eh, rfl⟩ := spec_imp_exists (holds_spec c.limits rl)
  simp only [sign.Script.gate, erl, eh, bind_tc_ok, if_true]
  step*

end Refine.Yedoma.Sign

theorem Refine.Yedoma.Sign.follows : Refine.Yedoma.Sign.ScriptFollows := fun h64 _ =>
  ⟨new_follows h64, fun r c => ⟨shown_run r, shown_relay c⟩, fun c => ⟨gate_follows c, fun _ I x =>
    ⟨opened_follows I c x, fun g hc ht => next_follows h64 hc I g x ht⟩⟩⟩
