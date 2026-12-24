import Refine.StatelessKeygen.Proof.PartyADeal
/-! # Lists and forwards -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives branch_ok branch_err try_err)
open Lists

variable [Outside] {E : Setting} {x : keygen.Party} {p : Party} (law : Laws E.toCalls)
include law
omit law [Outside] in
theorem viewOn_lambda (L b) : E.lambda (viewOn E p L b).list = E.lambda L := by
  unfold viewOn
  cases p.view with
  | none => rfl
  | some v => rw [Option.filter_some]; split <;> simp_all
omit law [Outside] in
theorem both_same {α : Type} {a b : Bool} (c : ¬ (a = true ∧ b = true)) (A T : α) :
    (if a = true then (if b = true then A else T) else T) = T := by split_ifs <;> simp_all
theorem accept_spec (h : Holds E x p) (L) (d : Slice _) (f : Slice _) (w : Slice _) (hL : (toList L).Fits)
    (hd : GoodDeals d.val) (hf : GoodForwards f.val) (hw : GoodWindows w.val) : keygen.Party.accept x L d f w ⦃ r x' =>
      Did E (E.onList p (toList L) (toDeals d.val) (f.val.map toForward) (w.val.map toWindow)) r x' ⦄ := by
  unfold keygen.Party.accept Setting.onList
  step with list_valid_spec law x.ids x.purpose L h.purpose.1 h.purpose.2.1 as ⟨b, eb⟩
  split
  swap
  · rename_i c; rw [if_pos (mt eb.2 c)]; exact (spec_ok _).2 (.refuse h _)
  rename_i c
  have hv := eb.1 c
  rw [if_neg (not_not.2 hv)]
  step as ⟨b1, e1⟩
  split
  swap
  · rename_i c; rw [if_pos (mt e1.2 c)]; exact (spec_ok _).2 (.refuse h _)
  rename_i c
  have fit := e1.1 c
  rw [if_neg (not_not.2 fit)]
  step with list_digest_spec law x.purpose L h.purpose.2.1 (by simpa [toList] using hL.1) as ⟨a, ea⟩
  step with elsewhere_spec law h a as ⟨b2, e2⟩
  rw [ea] at e2
  split
  · rename_i c; rw [if_pos (e2.1 c)]
    step with marks_spec h as ⟨r, er, gr⟩
    exact ⟨⟨er, gr⟩, h⟩
  rename_i c
  have here := mt e2.2 c
  rw [if_neg here]
  step with prior_bytes_spec h as ⟨v, ev, lv⟩
  step with party_gather_spec law h L d f v hL hv hd.2 hf.2 as ⟨g, hg⟩
  rw [ev] at hg
  generalize E.gather _ _ _ _ _ _ _ = F at *
  step as ⟨b3, e3⟩
  obtain ⟨b4, e4, h4⟩ := spec_imp_exists (banned_spec h)
  simp only [e4, bind_tc_ok]
  by_cases c : b3 = true ∧ b4 = true
  · rw [if_pos c.1, if_pos c.2, if_pos ⟨hg.stop.2 (e3.1 c.1), h4.1 c.2⟩]; exact (spec_ok _).2 (.refuse h _)
  rw [both_same c, if_neg fun z => c ⟨e3.2 (hg.stop.1 z.1), h4.2 z.2⟩]
  step with keep_spec law h hg as ⟨r, x1, h1, hr⟩
  rcases r with held | reply
  swap
  · rw [hr.1]; exact (spec_ok _).2 ⟨⟨rfl, hr.2⟩, h1⟩
  obtain ⟨rfl, stop⟩ := hr
  rw [stop]
  dsimp only
  step with take_list_spec law h1 L g.held hL hg.list hg.held.2 as ⟨x2, h2⟩
  rw [hg.held.1] at h2
  change _ ⦃ (r : _ × _) => Did E (Except.map (fun s => Reply.accept s ((E.rounds _ (viewOn E (p.keep F.parts) _ _) 0).points _ _)) _,
    { p.keep F.parts with view := some (viewOn E (p.keep F.parts) (toList L) F.held) }) r.1 r.2 ⦄
  have el := viewOn_lambda (E := E) (p := p.keep F.parts) (toList L) F.held
  generalize viewOn E (p.keep F.parts) (toList L) F.held = V at *
  obtain ⟨run, v', back, -, ev', hrun, -, er, -⟩ | ⟨_, no, -⟩ := run_cases law h2
  swap
  · have := no fun _ => (.error .Key, p)
    rw [Setting.onView] at this
    dsimp only at this
    rw [el] at this
    split at this
    exacts [(here ‹_›).elim, by cases this]
  obtain rfl : V = v' := Option.some.inj ev'
  have one : 0 < run.products.val.length := by rw [hrun.rounds.length_eq, first_length]; split <;> omega
  have r0 : IsRound run.products.val[0] (E.rounds p.disk.me V 0) := by
    have := List.forall₂_iff_get.1 hrun.rounds |>.2 0 one (by rw [first_length]; split <;> omega)
    simpa [first, Party.keep] using this
  simp only [er, branch_ok, bind_tc_ok]
  step as ⟨pr, epr⟩
  step with window_points_spec pr _ x2.me w 0#usize (epr ▸ r0) h2.me_lt fit hw.1 as ⟨r2, pts, er2, ep, gp⟩
  simp only [er2, branch_ok, bind_tc_ok]
  step as ⟨s1, es1⟩
  step as ⟨s2, es2⟩
  step with sign_spec law x2.sk.deref x2.ids x2.purpose x2.me s1 s2 h2.purpose.1 h2.purpose.2.1 h2.me_lt (by simp [es1]) (by simp [es2]) as ⟨r3, e3⟩
  have e3 := e3 "accept" (by rw [es1]; rfl)
  rw [deref_val, h2.own.2, h2.me, es2, to_slice_val, hrun.names.1, el] at e3
  rw [h2.me] at ep
  change Gives r3 (E.sig p.sk p.disk.me "accept" _) _ at e3
  change _ ⦃ (r : _ × _) => Did E (Except.map _ (E.sig p.sk p.disk.me "accept" _), _) r.1 r.2 ⦄
  generalize E.sig _ _ _ _ = S at *
  rcases r3 with a | a <;> rcases S with b | b <;> try exact e3.elim
  · simp only [branch_ok, bind_tc_ok]
    exact (spec_ok _).2 ⟨⟨by rw [← e3.1, toReply, ep]; rfl, e3.2, gp⟩, h2⟩
  · simp only [branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 ⟨e3, h2⟩
theorem forward_spec (h : Holds E x p) (L a) (hL : (toList L).Fits) (ha : (toHello a).Fits) :
    keygen.Party.forward x L a ⦃ r x' => Did E (E.onForward p (toList L) (toHello a)) r x' ⦄ := by
  unfold keygen.Party.forward Setting.onForward
  have big := usize_big
  step with list_valid_spec law x.ids x.purpose L h.purpose.1 h.purpose.2.1 as ⟨b, eb⟩
  split
  swap
  · rename_i c; rw [if_pos fun z => c (eb.2 z.1)]; exact (spec_ok _).2 (.refuse h _)
  rename_i c
  have hv := eb.1 c
  step with hello_valid_spec law a x.ids x.purpose h.purpose.1 h.purpose.2.1 ha as ⟨b1, e1⟩
  split
  swap
  · rename_i c; rw [if_pos fun z => c (e1.2 z.2)]; exact (spec_ok _).2 (.refuse h _)
  rename_i c
  rw [if_neg (not_not.2 ⟨hv, e1.1 c⟩)]
  step with list_digest_spec law x.purpose L h.purpose.2.1 (by simpa [toList] using hL.1) as ⟨l, el⟩
  step with elsewhere_spec law h l as ⟨b2, e2⟩
  rw [el] at e2
  split
  · rename_i c; rw [if_pos (e2.1 c)]
    step with marks_spec h as ⟨r, er, gr⟩
    exact ⟨⟨er, gr⟩, h⟩
  rename_i c
  rw [if_neg (mt e2.2 c)]
  step with prior_bytes_spec h as ⟨v, ev, lv⟩
  obtain ⟨v1, e, ev1⟩ : ∃ v1, (x.run = none ∧ v1 = v ∨ ∃ run, x.run = some run ∧ v.push run.held.bytes = ok v1) ∧
      v1.val.map toHeld = p.prior ++ (p.view.map (·.bytes)).toList := by
    have hw := h.view
    cases er : x.run <;> cases ew : p.view <;> rw [er, ew] at hw <;> try exact hw.elim
    · exact ⟨v, .inl ⟨rfl, rfl⟩, by simpa using ev⟩
    · rename_i run _
      obtain ⟨v1, e, h1⟩ := spec_imp_exists (alloc.vec.Vec.push_spec v run.held.bytes (by omega))
      exact ⟨v1, .inr ⟨run, rfl, e⟩, by simp [h1, ev, (show IsView E p _ _ from hw).list.2.2.1]⟩
  refine spec_bind (show _ ⦃ r => r = (x.run, v1) ⦄ from ?_) ?_
  · rcases e with ⟨er, rfl⟩ | ⟨run, er, e⟩ <;> simp [er, bytes_copy, *]
  rintro _ rfl
  simp only [Std.uncurry_apply_pair]
  step as ⟨s, es⟩
  step as ⟨s1, es1⟩
  have es : s.val = [] := List.eq_nil_of_length_eq_zero (by simp [es])
  have es1 : s1.val = [] := List.eq_nil_of_length_eq_zero (by simp [es1])
  step with party_gather_spec law h L s s1 v1 hL hv (by simp [es]) (by simp [es1]) as ⟨g, hg⟩
  rw [ev1, es, es1] at hg
  change IsFound _ _ _ _ (E.gather _ _ _ _ [] [] _) at hg
  generalize E.gather _ _ _ _ _ _ _ = F at *
  step as ⟨b3, e3⟩
  split
  swap
  · rename_i c; rw [if_pos (.inl fun z => c (e3.2 (hg.stop.1 z)))]; exact (spec_ok _).2 (.refuse h _)
  rename_i c
  have stop := hg.stop.2 (e3.1 c)
  split
  · rename_i c; rw [if_pos (.inr (by rw [← h.me, ← c]; rfl))]; exact (spec_ok _).2 (.refuse h _)
  rename_i c1
  have ne : a.from.val ≠ x.me.val := by simpa [UScalar.eq_equiv] using c1
  rw [if_neg (by rintro (z | z); exacts [z stop, ne (h.me ▸ z)])]
  step with serve_spec law h a ha as ⟨b4, x1, e4⟩
  split
  swap
  · rename_i c; rw [if_neg c] at e4
    obtain ⟨ep, rfl⟩ := e4
    rw [ep]; exact (spec_ok _).2 (.refuse h _)
  rename_i c2
  rw [if_pos c2] at e4
  obtain ⟨p1, ep, h1⟩ := e4
  have me : x1.me.val = x.me.val := by rw [h1.me, (serve_frame ep).1, h.me]
  have full : ∀ y ∈ shared (toList L) x1.me.val a.from.val, toHeld g.held.bytes y.1 y.2 ≠ none := fun y hy z => by
    have m := mem_shared.1 hy
    have : y ∈ lacking (toList L) p.disk.me F.held := List.mem_filter.2
      ⟨mem_needed.2 ⟨m.1, m.2.1, m.2.2.1, by rw [← h.me, ← me]; exact m.2.2.2.1⟩, by simpa [← hg.held.1] using z⟩
    rw [← hg.missing.1, (e3.1 c).2] at this
    cases this
  rw [ep]
  step with make_forward_spec law x1.me x1.disk.sigma x1.sk.deref x1.ids x1.purpose L g.held.bytes a h1.purpose.1 h1.purpose.2.1 h1.me_lt hL ha
    hg.held.2 (me ▸ ne) full as ⟨r, er⟩
  rw [deref_val, h1.own.2, h1.sigma, me, h.me, hg.held.1] at er
  rcases r with (_ | y) | y <;> simp only [branch_ok, branch_err, try_err, bind_tc_ok] <;> dsimp only at er
  · rw [er]; exact (spec_ok _).2 (.refuse h1 _)
  · rw [er.1]; exact (spec_ok _).2 ⟨⟨rfl, er.2⟩, h1⟩
  · rw [er]; exact (spec_ok _).2 (.refuse h1 _)

end Refine.StatelessKeygen
