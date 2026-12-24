import Refine.StatelessKeygen.Proof.PartyAKeep
import Refine.StatelessKeygen.Proof.Rebuild
import Refine.StatelessKeygen.Proof.ReadTop
import Refine.Stateless.Proof.KeysDecode
/-! # The end on four replies, and the delivery -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives branch_ok branch_err try_err)
open Lists

variable {E : Setting} {x : keygen.Party} {p : Party}
theorem addFinals_mem {body : Bytes} {held : Sigs} (shown : Sigs) {i : ℕ} (h : i ∈ held.map (·.1)) :
    i ∈ (E.addFinals body held shown).map (·.1) := by
  unfold Setting.addFinals
  induction shown generalizing held with
  | nil => exact h
  | cons a l ih => rw [List.foldl_cons]; split; exacts [ih (by simp at h ⊢; exact .inl h), ih h]
/-- A new final state beside the same disk. -/
theorem Holds.withLast (h : Holds E x p) {l dn f} (hl : GoodLast l) (hd : IsFinal E p.disk dn f)
    (fit : RepliesFit (toLast l).replies) (dis : (toLast l).finals.Distinct) (hc : p.disk.commits ≠ none)
    (own : p.disk.me ∈ (toLast l).finals.map (·.1)) :
    Holds E { x with disk := { x.disk with last := some l }, done := some dn }
      { p with disk.last := some (toLast l), final := some f } :=
  { purpose := h.purpose, own := h.own, served := h.served
    disk := ⟨by rw [← h.disk.1]; rfl, ⟨h.disk.2.me, h.disk.2.named, h.disk.2.mark, h.disk.2.commits, by rintro _ ⟨⟩; exact hl⟩⟩
    view := h.view.imp fun _ _ z => z.frame rfl rfl rfl
    final := hd.frame rfl rfl rfl
    last := ⟨by simp, by rintro _ ⟨⟩; exact ⟨fit, dis⟩⟩
    signed := by rintro _ ⟨⟩; exact ⟨hc, own⟩ }
theorem Holds.lastOf (h : Holds E x p) : x.disk.last.map toLast = p.disk.last := by rw [← h.disk.1]; rfl
theorem IsFinal.body_length {d dn f} (h : IsFinal E d dn f) : dn.body.val.length = 128 := by
  have := congrArg List.length h.names.2.2.1
  simpa [Setting.body, Calls.finalBody, ← h.names.1] using this

variable [Outside] (law : Laws E.toCalls)
include law
/-- The party's final signature. -/
theorem sign_body {β : Type} (h : Holds E x p) {d dn f} (hd : IsFinal E d dn f) (me : Usize) (hm : me = x.me)
    (k : core.result.Result (alloc.vec.Vec U8) Abort → Result β) (post : β → Prop)
    (hk : ∀ r, Gives r (E.sig p.sk p.disk.me "final" (E.body f)) (fun a b => bytes a.val = b ∧ a.val.length = 3309) →
      k r ⦃ post ⦄) : (do
      let s ← lift (Array.to_slice (Array.make 5#usize [102#u8, 105#u8, 110#u8, 97#u8, 108#u8]))
      let r ← keygen.seeds.sign x.sk.deref x.ids x.purpose me s dn.body.deref
      k r) ⦃ post ⦄ := by
  subst hm
  step as ⟨s, es⟩
  step with sign_spec law x.sk.deref x.ids x.purpose x.me s dn.body.deref h.purpose.1 h.purpose.2.1 h.me_lt (by simp [es])
    (by rw [deref_val, hd.body_length]; norm_num) as ⟨r, er⟩
  have er := er "final" (by rw [es]; rfl)
  rw [deref_val, deref_val, h.own.2, h.me, hd.names.2.2.1] at er
  exact hk r er
theorem sign_final_spec (h : Holds E x p) (dn) {f : Final} (hd : IsFinal E p.disk dn f) (replies shown)
    (hr : GoodReplies replies.val) (fit : RepliesFit (vectors replies.val)) (hs : (toSigs shown).Fits)
    (hc : p.disk.commits ≠ none) :
    keygen.Party.sign_final x dn replies shown ⦃ r x' => Did E (E.ending p f (vectors replies.val) (toSigs shown)) r x' ⦄ := by
  unfold keygen.Party.sign_final
  have hf := h.final
  have split : (∃ old ∈ p.final, old.kd ≠ f.kd) ∧ (∃ o, x.done = some o ∧ o.kd ≠ dn.kd) ∨
      (¬ ∃ old ∈ p.final, old.kd ≠ f.kd) ∧ (x.done = none ∨ ∃ o, x.done = some o ∧ o.kd = dn.kd) := by
    cases ed : x.done <;> cases ef : p.final <;> rw [ed, ef] at hf <;> try exact hf.elim
    · exact .inr ⟨by simp, .inl rfl⟩
    · rename_i o g
      have e : o.kd = dn.kd ↔ g.kd = f.kd := by
        rw [← (show IsFinal E _ o g from hf).names.1, ← hd.names.1, bytes_inj, Array.eq_iff]
      by_cases c : o.kd = dn.kd
      exacts [.inr ⟨by simp [e.1 c], .inr ⟨o, rfl, c⟩⟩, .inl ⟨⟨g, rfl, mt e.2 c⟩, o, rfl, c⟩]
  rcases split with ⟨c, o, eo, ne⟩ | ⟨c, e⟩
  · simp only [eo, array_ne, bind_tc_ok, ne_eq, ne, not_false_eq_true, decide_true, if_true, Setting.ending, if_pos c]
    exact (spec_ok _).2 (.refuse h _)
  rcases e with eo | ⟨o, eo, ek⟩
  case' inl => simp only [eo]
  case' inr => simp only [eo, array_ne, ek, bind_tc_ok, ne_eq, not_true, decide_false, Bool.false_eq_true, if_false]
  all_goals
    refine sign_body law h hd _ rfl _ _ fun r er => ?_
    simp only [Setting.ending, if_neg c]
    generalize E.sig _ _ _ _ = S at *
    rcases r with s | a <;> rcases S with b | b <;> try exact er.elim
    swap
    · simp only [branch_err, try_err, bind_tc_ok]
      exact (spec_ok _).2 ⟨er, h⟩
    obtain ⟨rfl, ls⟩ := er
    simp only [branch_ok, bind_tc_ok, ct.open_slice, vec_clone, core.option.Option.as_mut, Std.uncurry_apply_pair]
    obtain ⟨l, el, gl, e1, e2, e3, e4⟩ : ∃ l, (x.disk.last = some l ∨ x.disk.last = none ∧ ∃ t, keys.no_key_tags = ok t ∧
          l = ⟨replies, alloc.slice.Slice.into_vec (Array.make 1#usize [(x.me, s)]).to_slice, t,
            Array.repeat 4#usize (Array.repeat 4#usize none), false⟩) ∧ GoodLast l ∧
        toLast l = p.disk.last.getD ⟨vectors replies.val, [(p.disk.me, bytes s.val)], fun _ _ => none, false⟩ ∧
        RepliesFit (toLast l).replies ∧ (toLast l).finals.Distinct ∧ p.disk.me ∈ (toLast l).finals.map (·.1) := by
      have lo := h.lastOf
      cases el : x.disk.last with
      | some l =>
        rw [el] at lo
        exact ⟨l, .inl rfl, h.disk.2.last l el, by rw [← lo]; rfl, (h.last.2 _ lo.symm).1, (h.last.2 _ lo.symm).2,
          (h.signed _ lo.symm).2⟩
      | none =>
        rw [el] at lo
        obtain ⟨t, et, ht⟩ := spec_imp_exists Stateless.Stored.no_key_tags_spec
        have m := h.me_lt
        have es : toSigs (alloc.slice.Slice.into_vec (Array.make 1#usize [(x.me, s)]).to_slice) = [(p.disk.me, bytes s.val)] := by
          rw [← h.me]; rfl
        have none' (W g : ℕ) (hW : W < 4) (hg : g < 4) : ((Array.repeat 4#usize (Array.repeat 4#usize
            (none : Option (Std.Array U8 64#usize)))).val[W]!).val[g]! = none := by
          interval_cases W <;> interval_cases g <;> rfl
        refine ⟨_, .inr ⟨rfl, t, et, rfl⟩, ⟨hr, ?_, fun W hW g hg => ?_⟩, ?_, fit, ?_, ?_⟩
        · rw [es, ← h.me]; simp [Sigs.Fits, m, ls]
        · exact (if_pos (none' W g hW hg)).symm ▸ ht W hW g hg
        · rw [← lo, toLast, es]
          simp only [Option.map_none, Option.getD_none, Last.mk.injEq, true_and, and_true]
          funext W g
          unfold toSets
          split
          · rename_i c; rw [none' W g c.1 c.2]; rfl
          · rfl
        · rw [toLast, es, ← h.me]; simp [Sigs.Distinct, m]
        · rw [toLast, es]; simp
    refine spec_bind (show _ ⦃ r => r = some l ⦄ from ?_) ?_
    · rcases el with el | ⟨el, t, et, rfl⟩ <;> simp [el, core.option.Option.is_none, lift, *]
    rintro _ rfl
    dsimp only
    obtain ⟨v, ev, f1, f2, f3⟩ := spec_imp_exists (add_finals_spec law x.ids x.purpose dn.body.deref l.finals shown h.purpose.1
      h.purpose.2.1 (by rw [deref_val, hd.body_length]; norm_num) gl.2.1 e3 hs)
    rw [deref_val, hd.names.2.2.1] at f1
    simp only [ev, bind_tc_ok]
    refine spec_bind (give_spec law _ dn hd (by exact h.me) (h.me ▸ h.me_lt)) ?_
    rintro g ⟨eg, gg⟩
    rw [spec_ok]
    have := h.withLast (l := { l with finals := v }) ⟨gl.1, f2, gl.2.2⟩ hd e2 f3 hc (by
      rw [toLast, f1]; exact addFinals_mem _ e4)
    refine ⟨⟨by rw [toReply, eg], ls, gg⟩, ?_⟩
    rw [← e1]
    convert this using 3
    rw [toLast, toLast, f1]
theorem finish_spec (h : Holds E x p) (d : Slice U8) : keygen.Party.finish x d ⦃ r x' => let y := E.finish p (bytes d.val)
    Gives r y.1 (fun _ _ => True) ∧ Holds E x' y.2 ⦄ := by
  unfold keygen.Party.finish Setting.finish
  step with delivery_decode_spec d as ⟨r, er⟩
  generalize Delivery.read.all (unstamped (bytes d.val)) = D at *
  rcases r with a | a <;> rcases D with _ | D <;> try exact er.elim
  swap
  · simp only [branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 ⟨er, h⟩
  obtain ⟨rfl, fs, fg⟩ := er
  simp only [branch_ok, bind_tc_ok, core.option.Option.as_ref, core.option.Option.as_mut, Std.uncurry_apply_pair]
  have hf := h.final; have lo := h.lastOf; have both := h.last.1
  cases ed : x.done <;> cases ef : p.final <;> rw [ed, ef] at hf <;> try exact hf.elim
  · cases el : x.disk.last <;> rw [el] at lo <;> rw [ef, ← lo] at both
    · refine (spec_ok _).2 ⟨rfl, ?_⟩
      change Holds E { x with disk := { x.disk with last := none }, done := none } p
      rw [← ed, ← el]; exact h
    · simp at both
  rename_i dn f
  have hf : IsFinal E p.disk dn f := hf
  cases el : x.disk.last <;> rw [el] at lo <;> rw [ef, ← lo] at both
  · simp at both
  rename_i l
  have gl := h.disk.2.last l el
  obtain ⟨fit, dis⟩ := h.last.2 _ lo.symm
  obtain ⟨hc, own⟩ := h.signed _ lo.symm
  rw [← lo]
  dsimp only
  step with add_finals_spec law x.ids x.purpose dn.body.deref l.finals a.finals h.purpose.1
    h.purpose.2.1 (by rw [deref_val, hf.body_length]; norm_num) gl.2.1 dis fs as ⟨v, f1, f2, f3⟩
  rw [deref_val, hf.names.2.2.1] at f1
  step with take_tags_spec law x.me dn.kd dn.pair a.given.deref l.tags l.sums p.disk f h.me h.me_lt hf.names.1 hf.pairs.1
    (by rw [deref_val]; exact fg.2) gl.2.2 as ⟨t, s, t1, t2⟩
  rw [deref_val] at t1
  step with Lists.quorum as ⟨n, en⟩
  have next (b : Bool) : Holds E { x with disk := { x.disk with last := some ⟨l.replies, v, t, s, b⟩ }, done := some dn }
      { p with
        disk.last := some ⟨vectors l.replies.val, E.addFinals (E.body f) (toSigs l.finals) (toSigs a.finals),
          E.takeTags p.disk f (a.given.val.map toGiven) (toSets l.tags l.sums), b⟩, final := some f } := by
    have := h.withLast (l := ⟨l.replies, v, t, s, b⟩) ⟨gl.1, f2, t2⟩ hf fit f3 hc (by rw [toLast, f1]; exact addFinals_mem _ own)
    rwa [toLast, f1, t1] at this
  have lv : v.val.length = (E.addFinals (E.body f) (toSigs l.finals) (toSigs a.finals)).length := by rw [← f1]; simp [toSigs]
  simp only [Option.map_some, toLast, toDelivery, ← lv]
  have c1 : v.len < n ↔ v.val.length < 3 := by constructor <;> intro <;> scalar_tac
  by_cases c : v.val.length < 3
  · rw [if_pos (c1.2 c), if_pos c]; exact (spec_ok _).2 ⟨rfl, next _⟩
  rw [if_neg (mt c1.1 c), if_neg c]
  by_cases c : a.last = true
  · rw [if_pos c, if_neg fun z => z.1 c]; exact (spec_ok _).2 ⟨trivial, next _⟩
  rw [if_neg c]
  step with absent_spec x.me t s h.me_lt t2 as ⟨b, eb⟩
  rw [t1, h.me] at eb
  by_cases c2 : b = true
  · rw [if_pos c2, if_pos ⟨c, eb.1 c2⟩]; exact (spec_ok _).2 ⟨rfl, next _⟩
  · rw [if_neg c2, if_neg fun z => c2 (eb.2 z.2)]; exact (spec_ok _).2 ⟨trivial, next _⟩

end Refine.StatelessKeygen
