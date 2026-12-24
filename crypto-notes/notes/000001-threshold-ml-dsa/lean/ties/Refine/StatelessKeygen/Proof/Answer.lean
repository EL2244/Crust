import Refine.StatelessKeygen.Proof.OnceSteps
import Refine.StatelessKeygen.Proof.PartyB3
import Refine.StatelessKeygen.Proof.PartyB5
import Refine.StatelessKeygen.Proof.ReadTop
import Refine.StatelessKeygen.Proof.Write
import Refine.StatelessKeygen.Proof.WriteReply
/-! # Steps, whole requests and answers -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives try_err branch_ok branch_err)

variable [Outside] {E : Setting} (law : Laws E.toCalls) {x : keygen.Party} {p : Party}
include law
theorem step_spec (h : Holds E x p) (s) (g : GoodStep s) : keygen.Party.step x s ⦃ r x' => Did E (E.step p (toStep s)) r x' ⦄ := by
  unfold keygen.Party.step
  cases s with
  | Start =>
    refine spec_bind (hello_make_spec law x.me x.disk.draw x.disk.sigma x.sk.deref x.ids x.purpose h.purpose.1 h.purpose.2.1 h.me_lt) fun y ey => ?_
    rw [vec_deref, h.own.2, h.sigma, h.me, h.draw] at ey
    rcases ey.cases with ⟨a, _, rfl, e, rfl, ga⟩ | ⟨a, rfl, e⟩
    · simp only [branch_ok, bind_tc_ok, toStep, Setting.step, e]; exact (spec_ok _).2 ⟨⟨rfl, ga⟩, h⟩
    · simp only [branch_err, try_err, bind_tc_ok, toStep, Setting.step, e]; exact (spec_ok _).2 (Did.refuse h _)
  | Hellos l =>
    refine spec_bind (deal_spec law h l.deref (by simpa using g.1) (by simpa using g.2)) ?_
    rintro ⟨y, x'⟩ ⟨ey, h'⟩
    rw [vec_deref] at ey h'
    rcases ey.cases with ⟨a, b, rfl, e, ga⟩ | ⟨a, rfl, e⟩
    · simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
      exact (spec_ok _).2 ⟨by show Gives _ (E.onHellos ..).1 _; rw [e]; exact ga, h'⟩
    · simp only [Std.uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
      exact (spec_ok _).2 ⟨by show Gives _ (E.onHellos ..).1 _; rw [e]; rfl, h'⟩
  | List L d f w =>
    simpa only [vec_deref, toStep, Setting.step] using accept_spec law h L d.deref f.deref w.deref g.1 (by simpa using g.2.1) (by simpa using g.2.2.1)
      (by simpa using g.2.2.2)
  | Forward L a => exact forward_spec law h L a g.1 g.2
  | Commit c o w => simpa only [vec_deref, toStep, Setting.step] using party_commit_spec law h c o w.deref g.1 g.2.1 (by simpa using g.2.2)
  | Prove o w => exact party_prove_spec law h o w g.1 g.2
  | Ends l =>
    simpa only [vec_deref, toStep, Setting.step] using party_ends_spec law h l.deref (by simpa using g.1) fun y hy =>
      have := g.2 y (by simpa using hy); ⟨this.1, this.2.1⟩
  | SignProof => exact party_sign_proof_spec law h
  | Cubes c l => simpa only [vec_deref, toStep, Setting.step] using party_cubes_spec law h c l.deref g.1 (by simpa using g.2.2)
  | Key o t => exact party_open_key_spec law h o t g.2
  | Final o t => exact party_finals_spec law h o t g.2
  | Tags P W =>
    refine spec_mono (tags_in_full_spec law x p h P W g.1 g.2) ?_
    rintro ⟨y, x'⟩ ⟨rfl, e, ey⟩
    exact ⟨ey, e.symm ▸ h⟩
  | Repair L d f r s c =>
    simpa only [vec_deref, toStep, Setting.step] using repair_spec law h L d.deref f.deref r s c g.1 (by simpa using g.2.1) (by simpa using g.2.2.1)
      g.2.2.2.1 g.2.2.2.2.1 g.2.2.2.2.2
  | PairWith a i => exact pair_with_spec law h a i g.1 g.2
  | Marks => exact spec_bind (marks_spec h) fun r er => (spec_ok _).2 ⟨er, h⟩
  | At => exact g.elim
  | Whole => exact g.elim

omit law [Outside] in
theorem yields_into {T : Type} (l : List T) : ∀ v : alloc.vec.into_iter.IntoIter T, alloc.vec.Vec.val v = l →
    Yields alloc.vec.into_iter.IteratorIntoIter.next v l := by
  induction l with
  | nil =>
    refine fun v h => .nil (s' := v) ?_
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rfl
    · rename_i z; cases z.symm.trans h
  | cons a l ih =>
    intro v h
    refine .cons (s' := alloc.vec.Vec.from l (by have := alloc.vec.Vec.property v; rw [h] at this; simp at this; omega)) ?_
      (ih _ (by simp))
    unfold alloc.vec.into_iter.IteratorIntoIter.next
    split
    · rename_i z; cases z.symm.trans h
    · rename_i z; obtain ⟨rfl, rfl⟩ := List.cons.inj (z.symm.trans h); rfl
theorem whole_spec (h : Holds E x p) (v : alloc.vec.Vec keygen.wire.Request) (g : ∀ s ∈ v.val, GoodStep s) :
    keygen.Party.whole x v ⦃ r x' => Did E (E.steps p (v.val.map toStep)) r x' ⦄ := by
  show (ok (v : alloc.vec.into_iter.IntoIter keygen.wire.Request) >>= fun it => keygen.Party.whole_loop it x (.Err .Malformed)) ⦃ _ ⦄
  rw [bind_tc_ok]
  unfold keygen.Party.whole_loop
  generalize ey : E.steps p (v.val.map toStep) = y
  refine yields_loop _ v.val (fun pre st => ∃ p' rest, v.val = pre ++ rest ∧ Holds E st.1 p' ∧ (rest = [] → Did E y st.2 st.1) ∧
    (rest ≠ [] → y = E.steps p' (rest.map toStep))) _ ?_ ?_ (yields_into v.val v rfl) [] _ rfl
    ⟨p, v.val, rfl, h, fun n => by rw [← ey, n]; exact Did.refuse h _, fun _ => ey.symm⟩
  · rintro it it' ⟨x1, r⟩ e ⟨p1, rest, er, -, d, -⟩
    simp only [keygen.Party.whole_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, d (by simpa using er)⟩
  rintro pre s l it it' ⟨x1, r⟩ ev e ⟨p1, rest, er, h1, -, d⟩
  obtain rfl : rest = s :: l := List.append_cancel_left (er.symm.trans ev)
  have d := d (by simp)
  have one : l = [] → y = E.step p1 (toStep s) := by rintro rfl; exact d
  have more : l ≠ [] → y = match E.step p1 (toStep s) with
      | (.ok r, p') => if r.GoesOn then E.steps p' (l.map toStep) else (.ok r, p')
      | y => y := by
    cases l with
    | nil => exact fun z => absurd rfl z
    | cons => exact fun _ => d
  simp only [keygen.Party.whole_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (step_spec law h1 s (g s (by simp [ev]))) ?_
  generalize E.step p1 (toStep s) = z at one more ⊢
  obtain ⟨z, p2⟩ := z
  rintro ⟨r, x2⟩ ⟨d, h2⟩
  rcases d.cases with ⟨a, b, rfl, rfl, rfl, ga⟩ | ⟨a, rfl, rfl⟩
  · simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok]
    refine spec_bind (goes_on_spec a) fun c hc => ?_
    by_cases k : c = true
    · rw [if_pos k]
      exact (spec_ok _).2 (.inl ⟨_, rfl, p2, l, by simp [ev], h2, fun n => one n ▸ ⟨⟨rfl, ga⟩, h2⟩,
        fun n => by rw [more n]; exact if_pos (hc.1 k)⟩)
    · rw [if_neg k]
      refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
      by_cases n : l = []
      · exact one n ▸ ⟨⟨rfl, ga⟩, h2⟩
      · rw [more n]; show Did E (if _ then _ else _) _ _; rw [if_neg (mt hc.2 k)]; exact ⟨⟨rfl, ga⟩, h2⟩
  · simp only [Std.uncurry_apply_pair, branch_err, try_err, bind_tc_ok]
    refine (spec_ok _).2 (.inr ⟨_, rfl, ?_⟩)
    by_cases n : l = []
    · exact one n ▸ ⟨rfl, h2⟩
    · rw [more n]; exact ⟨rfl, h2⟩

/-- A reply goes out after the digest of its request. -/
theorem named_spec (w : Words64) (rq : Slice U8) (hl : rq.val.length < 2 ^ 48) {y : Out Reply} (me : y.2.disk.me = p.disk.me)
    {m : Result (core.result.Result keygen.wire.Reply Abort × keygen.Party)} (hm : m ⦃ r x' => Did E y r x' ⦄) : (do
      let (r1, x1) ← m
      let cf ← core.result.Result.Insts.CoreOpsTry.branch r1
      match cf with
      | .Continue a =>
        let d ← keygen.wire.answers x1.purpose x1.me rq
        let v ← keygen.wire.Reply.named a d
        ok (core.result.Result.Ok v, x1)
      | .Break z =>
        let r2 ← core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual
          (alloc.vec.Vec U8) (core.convert.FromSame Abort) z
        ok (r2, x1)) ⦃ r x' => Gives r (y.1.map fun z => E.G "keygen-answers" (E.π ++ n4 p.disk.me ++ str8 (bytes rq.val)) ++
          z.bytes) (bytes ·.val = ·) ∧ Holds E x' y.2 ⦄ := by
  refine spec_bind hm ?_
  rintro ⟨r, x1⟩ ⟨d, h⟩
  rcases d.cases with ⟨a, b, rfl, e, rfl, ga⟩ | ⟨a, rfl, e⟩
  · simp only [Std.uncurry_apply_pair, branch_ok, bind_tc_ok, e]
    refine spec_bind (answers_spec law w x1.purpose x1.me (h.own.1 ▸ h.disk.2.me) rq hl) fun d ed => spec_bind (reply_named_spec a d ga) fun v ev =>
      (spec_ok _).2 ⟨?_, h⟩
    rw [ed, h.purpose.2.1, h.own.1, show x1.disk.me.val = p.disk.me from (congrArg Disk.me h.disk.1).trans me] at ev
    exact ev
  · simp only [Std.uncurry_apply_pair, branch_err, try_err, bind_tc_ok, e]
    exact (spec_ok _).2 ⟨rfl, h⟩
theorem answer_spec (w : Words64) (h : Holds E x p) (rq : Slice U8) (hl : rq.val.length < 2 ^ 48) :
    keygen.Party.answer x rq ⦃ r x' => let y := E.answer p (bytes rq.val)
      Gives r y.1 (bytes ·.val = ·) ∧ Holds E x' y.2 ⦄ := by
  unfold keygen.Party.answer Setting.answer
  refine spec_bind (request_decode_spec rq) fun y ey => ?_
  cases e : Request.read (bytes rq.val) with
  | none =>
    rw [e] at ey
    rcases ey.cases with ⟨_, _, _, z, _⟩ | ⟨a, rfl, z⟩ <;> cases z
    simp only [branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 ⟨rfl, h⟩
  | some b =>
    rw [e] at ey
    rcases ey.cases with ⟨a, _, rfl, z, rfl, g⟩ | ⟨a, rfl, z⟩ <;> cases z
    simp only [branch_ok, bind_tc_ok]
    have me (s) : (E.step p s).2.disk.me = p.disk.me := (Once.request E p (.one s)).1.head.2.2.2.1
    cases a
    case At v s =>
      refine spec_bind (on_view_spec law h s v g) fun y ey => ?_
      cases y with
      | Ok =>
        simp only [branch_ok, bind_tc_ok, toRequest, ey]
        exact named_spec law w rq hl (me _) (step_spec law h s g)
      | Err a =>
        simp only [branch_err, try_err, bind_tc_ok, toRequest, ey]
        exact (spec_ok _).2 ⟨rfl, h⟩
    case Whole l => exact named_spec law w rq hl (Once.request E p (.whole _)).1.head.2.2.2.1 (whole_spec law h l g.2)
    all_goals exact named_spec law w rq hl (me _) (step_spec law h _ g)
theorem finish_named_spec (w : Words64) (h : Holds E x p) (d : Slice U8) (hl : d.val.length < 2 ^ 48) :
    keygen.Party.finish_named x d ⦃ r x' => let y := E.finish p (bytes d.val)
      bytes r.1.val = E.G "keygen-answers" (E.π ++ n4 p.disk.me ++ str8 (bytes d.val)) ∧
        Gives r.2 y.1 (fun _ _ => True) ∧ Holds E x' y.2 ⦄ := by
  unfold keygen.Party.finish_named
  refine spec_bind (answers_spec law w x.purpose x.me h.me_lt d hl) fun a ea => spec_bind (finish_spec law h d) ?_
  rintro ⟨r, x'⟩ g
  rw [h.purpose.2.1, h.me] at ea
  exact (spec_ok _).2 ⟨ea, g⟩

end Refine.StatelessKeygen
