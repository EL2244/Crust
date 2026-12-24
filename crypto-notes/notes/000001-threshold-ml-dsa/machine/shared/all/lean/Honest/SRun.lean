import Honest.SRunB
/-! The session follows the engine. -/
namespace Threshold.Moulin.Hon
open E2E hiding Head
open E2E.RO E2E.Hon Fields MM Spec Classical
open MM.Share (groups)
attribute [local instance] Lean.Grind.Semiring.natCast Lean.Grind.Ring.intCast
noncomputable section
variable {o : Ops} {U : Setup} {C : Crew}
theorem follows_zero (g : C.Good o U) (wd : C.hd.kind = .batch → (U.par C.hd).WordP 1 ((C.side o U).wd 1)) : Follows o U C 0 := by
  have ok := g.sound.1.1
  have lt : 0 < inner (U.par C.hd) := by unfold inner; split <;> omega
  have hi := hears_iff ok lt
  have fr := first_coordinator (o := o) (U := U) (C := C)
  have l0 : (U.par C.hd).lst 0 = none := by
    unfold Par.lst Par.lstP Par.k
    split
    · rfl
    · rw [if_neg (by decide)]
      split
      · rfl
      · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
  refine ⟨⟨Nat.le_refl _, first_rid g, fun i n => if_pos fun s => n ((hi i).1.2 s), fun i s => ?_⟩, fr.1, fr.2.1, rfl, fr.2.2, fun i s => ?_⟩
  · have s' := (hi i).1.1 s
    obtain ⟨a, ⟨hs, b⟩, -⟩ := first_state g s'.1
    have ft := text_fits g wd lt s' ((session o U C 1).P i)
    refine ⟨a, ?_, by unfold formAt; rw [if_pos lt]; exact ft⟩
    have k : (C.text o U 0 ((session o U C 1).P i) i).keys = [] := List.eq_nil_of_length_eq_zero (by rw [ft.1]; simp [runForm])
    have tg : (C.text o U 0 ((session o U C 1).P i) i).tags = [] := by
      simp only [Crew.text, s', not_true_eq_false, if_false, l0]
    have lk : (C.msg o U 0 i).encResps = [] := by have := ft.2.2.2.2.2.2.2.2.1; rw [text_m] at this; exact this
    have e : (U.par C.hd).send (view (alone (U.par C.hd) i).C zeroOm i (C.join o U i)) (C.key o U i) i [] = C.msg o U 0 i := by
      rw [send_blk ok (view_s g s'.1 rfl rfl) _ _ (.inr rfl)]
      exact (if_pos s').symm
    unfold Sent
    rw [if_pos rfl]
    refine ⟨hs.flatten, ?_⟩
    show outOf ((session o U C 1).out i) = _
    rw [b, e]
    simp only [outOf, lk, List.flatten_nil, List.append_nil, Text.enc, k, tg, text_m, List.nil_append]
    rfl
  · obtain ⟨-, -, a, b, c, d, e, z⟩ := first_state g s.1
    exact ⟨a, b, c, d, e, rfl, by rw [if_neg (fun n => n.2 rfl)]; exact z⟩
/-- The coordinator's next entries are those of the engine, before any test. -/
theorem coordinator_next (g : C.Good o U) {r : Nat} (hr : r < inner (U.par C.hd)) (f : Follows o U C r) :
    let s := (session o U C (r + 2)).rs
    s.cs = (C.play o U (r + 1)).cs ∧ s.h = strips (C.play o U (r + 1)).h ∧ s.rc = (session o U C 1).rs.rc ∧ s.rid = C.rid o U := by
  have lt := inner_lt g.sound.1.1
  have e : (session o U C (r + 2)).rs = C.next o U (r + 1) (C.texts o U r) := next_rs g (by omega) f.step
  simp only [e]
  exact ⟨by rw [next_cs hr f, comAt_self hr f g, play_cs], hist_eq hr f, f.rc, f.step.rid⟩
/-- One reply of the engine at a place that hears it: the step of the process is emit on the next transcript. -/
theorem run_at (g : C.Good o U) {r : Nat} (ps : C.PassAt o U r) (hr : r < inner (U.par C.hd)) (f : Follows o U C r) {j : Place}
    (hj : Hears (U.par C.hd) (r + 2) j) : let R := U.par C.hd; let P := (session o U C (r + 1)).P j; let s' := session o U C (r + 2)
    let ω := if (C.hd.kind = .batch ∨ (C.hd.kind = .keygen ∧ r = 21)) then C.blocks o U j else zeroOm
    let y := (alone R j).emit ω P.t (C.join o U j) j ((C.play o U (r + 1)).tr j); let th := s'.rs.th
    (s'.out j, s'.P j, s'.file j) = match y.1 with
      | .msg m => emit o U { P with th := th, ω := ω, t := y.2 } ({ m with seeds := [] },
          mkTags o P th ((y.2.tags.take (y.2.tags.length - P.t.tags.length)).map fun g : Tag => (g.nm, g.j, g.x)))
          (if m.seeds = [] then [] else (audOf R (C.play o U (r + 1)).cs).map fun c => P.seeds.getD c [])
      | .pass z cs v => passed o U { P with th := th, t := y.2, cs := some cs, out := z } cs v
      | _ => still P := by
  intro R P s' ω y th
  have ok := g.sound.1.1
  have lt := inner_lt ok
  have hm : r + 1 < rounds (U.par C.hd) := by omega
  have hp := ((hears_iff ok hr j).2.1 hj)
  have sd := (hears_iff ok hr j).1.1 hj.1
  have st : PartySlot o U C (r + 2) _ j P := (f.step.partySlot j hj.1).1
  obtain ⟨c1, c2, c3, c4, c5, c6, c7⟩ : P.cs = none ∧ P.t.join j = _ ∧ P.t.tr j = _ ∧ P.t.dead j = false ∧ P.rc = _ ∧ P.seeds = _ ∧ P.ω = _ :=
    f.eng j sd
  have len : (P.t.tr j).length = r := by rw [c3, play_trlen]
  have live : ¬ (P.t.dead j = true ∨ (U.par C.hd).stop j ≤ r) := by rw [c4]; intro h; rcases h with h | h; cases h; omega
  have plan : stepPlan U P = some (runPlan (U.par C.hd) j r (listed U C.hd (r + 2)).length) := by
    simp only [stepPlan, st.rid, c1, st.hd, st.me, st.round, len, live, if_false]
  have roots : (runPlan (U.par C.hd) j r (listed U C.hd (r + 2)).length).roots = decide (r + 1 - 1 = 1 ∧ (U.par C.hd).kind = .keygen) := by
    refine decide_eq_decide.2 ⟨fun h => ⟨h.1, ?_⟩, fun h => ⟨h.1, (by rw [h.2]; decide), fun p => by have := p.1; rw [h.2] at this; cases this⟩⟩
    cases k : (U.par C.hd).kind
    · rfl
    · exact absurd (pk_of ok k) h.2.2
    · exact absurd k h.2.1
  obtain ⟨n1, n2, n3⟩ := next_at g hm f.step hj plan roots (small_run ok ..) (got_fits g ps hr f hj)
  have nth : th = (C.next o U (r + 1) (C.texts o U r)).th := congrArg RS.th (next_rs g hm f.step)
  have rec' := receive_ok g hm f.step hj
  have op := out_parts hr f
  obtain ⟨w1, w2, w3, w4⟩ := word_facts g hr f P st.hd
  have ck := checks_eq g hr f hj
  have pv := prvOf_eq hr f hj
  have ax := comAt_self hr f g
  have rcs : (C.got o U (r + 1) (C.texts o U r) 0).2.2 = (C.got o U (r + 1) (C.texts o U r) j).2.2 := rfl
  have pv' : (C.got o U (r + 1) (C.texts o U r) j).1.x.prv = _ := pv
  have op' : (C.got o U (r + 1) (C.texts o U r) j).1.x.com.sum = _ ∧ (C.got o U (r + 1) (C.texts o U r) j).1.x.com.ents = _ ∧
    (C.got o U (r + 1) (C.texts o U r) j).1.x.com.word = _ := op
  unfold Crew.auxAt at ax
  rw [rcs] at ax
  generalize C.got o U (r + 1) (C.texts o U r) j = Y at *
  obtain ⟨⟨⟨⟨su, en, wo, au⟩, pr⟩, tg⟩, sm, rc⟩ := Y
  obtain ⟨rfl, rfl, rfl⟩ : su = _ ∧ en = _ ∧ wo = _ := op'
  obtain rfl : pr = _ := pv'
  have om : newOm o P (C.rid o U) th r (if (U.par C.hd).pk ∧ r = 1 then Word.salt (C.salt 1) else (C.comAt o U r).word) = ω := by
    show _ = if (C.hd.kind = .batch ∨ (C.hd.kind = .keygen ∧ r = 21)) then C.blocks o U j else zeroOm
    unfold Spec.newOm
    rw [st.hd, st.me, st.sv, c6, c7]
    cases k : C.hd.kind
    · by_cases z : r = 21
      · subst z; simp only [Crew.blocks, k, and_self, or_true, if_true]; rfl
      · rw [w4 (by rw [k]; decide)]; simp [z]
    · by_cases z : r = 0
      · rw [w3 k z]; simp [z, Crew.blocks, k]
      · simp only [z, and_false, if_false, reduceCtorEq, false_and, true_or, if_true, ne_eq, not_false_eq_true, and_self]
        split <;> rfl
    · rw [w4 (by rw [k]; decide)]; simp
  have rep : (⟨innerCom P r ⟨(C.comAt o U r).sum, (C.comAt o U r).ents, if (U.par C.hd).pk ∧ r = 1 then Word.salt (C.salt 1) else (C.comAt o U r).word, [rc]⟩
      (C.comAt o U r).word, { (C.repAt o U r j).prv with ok := okAt (U.par C.hd) r j }⟩ : Reply) = C.repAt o U r j := by
    have okk : (C.repAt o U r j).prv.ok = okAt (U.par C.hd) r j := by
      show okAt _ ((C.play o U (r + 1)).h.length - 1) j = _
      rw [play_hlen]; rfl
    rw [← okk]
    show (⟨_, (C.repAt o U r j).prv⟩ : Reply) = ⟨C.comAt o U r, (C.repAt o U r j).prv⟩
    rw [← ax]
    simp only [Spec.innerCom, c5, st.hd]
    rfl
  have pass := ps j hp.1 hp.2
  simp only [play_tr, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_eq (play_trlen r j)), play_trlen, Nat.sub_self,
    List.getElem?_cons_zero, Option.getD_some] at pass
  have vd : SR.verdict (U.par C.hd) j (P.t.tr j) ((U.par C.hd).send (view (alone (U.par C.hd) j).C ω j (C.join o U j)) (C.join o U j).key j (P.t.tr j)).ent
      (C.repAt o U r j) = .ok (C.repAt o U r j).com.ents := by
    have se : (U.par C.hd).send (view (alone (U.par C.hd) j).C ω j (C.join o U j)) (C.join o U j).key j (P.t.tr j) = _ := send_eq g hp.1 r _ _
    unfold SR.verdict
    rw [se, len, c3, if_neg (not_not_intro ⟨pass.1, pass.2.1⟩), no_false hj _ _ _ (play_trlen r j), play_com]
    exact if_pos pass.2.2
  have stp : (alone (U.par C.hd) j).step ω P.t (.reply j (C.repAt o U r j)) = y := by
    rw [SR.step_alone ω P.t (C.join o U j) _ c2 c4 (by rw [len]; exact hp.2), vd, c3]; rfl
  have cl : Clean ((((U.par C.hd).lst r).map (·.snd)).getD []) ⟨(C.comAt o U r).sum, (C.comAt o U r).ents,
      if (U.par C.hd).pk ∧ r = 1 then Word.salt (C.salt 1) else (C.comAt o U r).word, [rc]⟩ := clean_ok g hr f
  have trs : (y.2.tr j).map Reply.com = (C.play o U (r + 1)).cs := by
    rw [← play_com (r + 1) j]
    show ((Par.emit _ _ _ _ _ _).2.tr j).map _ = _
    unfold Par.emit
    simp only []
    split <;> simp only [E2E.upd, if_true]
  show (s'.out j, s'.P j, s'.file j) = _
  rw [show s'.out j = _ from n1, show s'.P j = _ from n2, show s'.file j = _ from n3, f.file j, Option.or_none]
  show reply o U P _ _ _ = _
  simp only [Spec.reply, st.rid, c1, Spec.run, st.hd, st.me, len, live, if_false]
  rw [show Spec.receive o U P _ _ _ _ = _ from rec' _, ← nth]
  simp only [w1, cl, and_self, not_true_eq_false, if_false, om, w2, show Spec.runChecks o (U.par C.hd) P r _ = _ from ck, rep, stp, trs]
  have two : (∃ m, y.1 = .msg m) ∨ ∃ z cs v, y.1 = .pass z cs v := by
    show (∃ m, (Par.emit _ _ _ _ _ _).1 = _) ∨ ∃ z cs v, (Par.emit _ _ _ _ _ _).1 = _
    unfold Par.emit
    simp only []
    split
    · exact .inr ⟨_, _, _, rfl⟩
    · exact .inl ⟨_, rfl⟩
  rcases two with ⟨m, e⟩ | ⟨z, cs, v, e⟩ <;> simp only [e]
  all_goals rfl
theorem stop_keeps {R : Par} {i : Place} (h : R.keeps i) : R.stop i = inner R := by
  unfold Par.stop inner
  split
  · next k => rw [if_neg (h.1.resolve_left fun n => n k)]
  · rw [if_neg h.2]
/-- A place that sends again emits the text of the engine. -/
theorem msg_at (g : C.Good o U) {r : Nat} (ps : C.PassAt o U r) (hr : r < inner (U.par C.hd)) (f : Follows o U C r) {j : Place}
    (hs : Sends (U.par C.hd) (r + 1) j) : let s' := session o U C (r + 2); ∃ P : SP,
    PartySlot o U C (r + 2) s'.rs.th j P ∧ P.cs = none ∧ P.t.join j = some (C.join o U j) ∧ P.t.tr j = (C.play o U (r + 1)).tr j ∧ P.t.dead j = false ∧
    P.rc = (session o U C 1).rs.rc ∧ P.seeds = C.seeds o U j ∧ P.ω = C.omAt o U r j ∧
    (s'.out j, s'.P j, s'.file j) = Spec.emit o U P ((C.text o U (r + 1) P j).m, (C.text o U (r + 1) P j).tags) (C.text o U (r + 1) P j).keys none := by
  intro s'
  have ok := g.sound.1.1
  have hj : Hears (U.par C.hd) (r + 2) j := ((hears_iff ok hr j).2).2 ⟨hs.1, by rcases hs.2 with a | a <;> omega⟩
  have st := (f.step.partySlot j hj.1).1
  obtain ⟨c1, c2, c3, c4, c5, c6, -⟩ := f.eng j ((hears_iff ok hr j).1.1 hj.1)
  have ra := run_at g ps hr f hj
  have no : ¬ (((C.play o U (r + 1)).tr j).length = (U.par C.hd).stop j ∧ (U.par C.hd).keeps j) := by
    rw [play_trlen]; intro h; rcases hs.2 with a | a; omega; exact a.2 h.2
  have se : (U.par C.hd).send (view (alone (U.par C.hd) j).C (C.omAt o U r j) j (C.join o U j)) (C.join o U j).key j ((C.play o U (r + 1)).tr j) =
      C.msg o U (r + 1) j := (send_eq g hs.1 r _ _).trans (if_pos hs).symm
  have em : (alone (U.par C.hd) j).emit (C.omAt o U r j) ((session o U C (r + 1)).P j).t (C.join o U j) j ((C.play o U (r + 1)).tr j) =
      (.msg (C.msg o U (r + 1) j), { ((session o U C (r + 1)).P j).t with
        tr := E2E.upd ((session o U C (r + 1)).P j).t.tr j ((C.play o U (r + 1)).tr j)
        tags := (U.par C.hd).newTags (C.join o U j) j ((C.play o U (r + 1)).tr j) (C.msg o U (r + 1) j) ++ ((session o U C (r + 1)).P j).t.tags }) := by
    unfold Par.emit
    simp only [SR.alone_stop, SR.alone_keeps, SR.alone_send, SR.alone_newTags, no, if_false, se]
  simp only [show (if (C.hd.kind = .batch ∨ (C.hd.kind = .keygen ∧ r = 21)) then C.blocks o U j else zeroOm) = C.omAt o U r j from rfl, em,
    List.length_append, Nat.add_sub_cancel, List.take_left'] at ra
  refine ⟨{ (session o U C (r + 1)).P j with th := s'.rs.th, ω := C.omAt o U r j, t := { ((session o U C (r + 1)).P j).t with
      tr := E2E.upd ((session o U C (r + 1)).P j).t.tr j ((C.play o U (r + 1)).tr j)
      tags := (U.par C.hd).newTags (C.join o U j) j ((C.play o U (r + 1)).tr j) (C.msg o U (r + 1) j) ++ ((session o U C (r + 1)).P j).t.tags } },
    { st with th := rfl }, c1, c2, if_pos rfl, c4, c5, c6, rfl, ra.trans ?_⟩
  simp only [Crew.text, hs, not_true_eq_false, if_false, c6, strip]
  congr 2
  unfold Par.newTags runForm
  rw [play_trlen]
  cases e : (U.par C.hd).lst (r + 1) with
  | none => rfl
  | some L =>
    obtain ⟨nm, snd, rcv, len⟩ := L
    cases nm with
    | none => rfl
    | some nm =>
      by_cases a : j ∈ snd
      · simp only [a, if_true, Crew.join, and_true, List.map_map]; rfl
      · simp only [a, if_false]; rfl
theorem follows_succ (g : C.Good o U) (wd : C.hd.kind = .batch → (U.par C.hd).WordP 1 ((C.side o U).wd 1)) {r : Nat} (ps : C.PassAt o U r)
    (hr : r + 1 < inner (U.par C.hd)) (f : Follows o U C r) : Follows o U C (r + 1) := by
  have ok := g.sound.1.1
  have h0 : r < inner (U.par C.hd) := by omega
  have hi := hears_iff ok hr
  obtain ⟨n1, n2, n3, n4⟩ := coordinator_next g h0 f
  have kb : (U.par C.hd).kind = .batch → (U.par C.hd).k = 10 := k_batch ok
  have key : ∀ j, Sends (U.par C.hd) (r + 1) j → let s' := session o U C (r + 2); let Q := s'.P j
      (PartySlot o U C (r + 3) s'.rs.th j Q ∧ Sent o U (r + 3) (s'.out j) Q (C.text o U (r + 1) Q j)) ∧ s'.file j = none ∧
      Q.cs = none ∧ Q.t.join j = some (C.join o U j) ∧ Q.t.tr j = (C.play o U (r + 1)).tr j ∧ Q.t.dead j = false ∧
      Q.rc = (session o U C 1).rs.rc ∧ Q.seeds = C.seeds o U j ∧ Q.ω = C.omAt o U r j := fun j hs => by
    obtain ⟨P, st, c1, c2, c3, c4, c5, c6, c7, e⟩ := msg_at g ps h0 f hs
    obtain ⟨a, b, c, d⟩ := emit_partySlot (by omega) kb st (C.text o U (r + 1) P j) none
    rw [← e] at a b c d
    intro s' Q
    have q : Q = { P with sk := Q.sk, round := r + 2 + 1 } := d
    have tx : C.text o U (r + 1) Q j = C.text o U (r + 1) P j := by rw [q]; rfl
    rw [tx]
    refine ⟨⟨a, b⟩, c, ?_⟩
    rw [q]
    exact ⟨c1, c2, c3, c4, c5, c6, c7⟩
  refine ⟨⟨by omega, n4, fun i n => if_pos fun s => n ((hi i).1.2 s), fun i s => ?_⟩, n1, n2, n3, fun i => ?_, fun i s => ?_⟩
  · have s' := (hi i).1.1 s
    refine ⟨(key i s').1.1, (key i s').1.2, ?_⟩
    unfold formAt
    rw [if_pos (show r + 1 + 1 + 1 - 2 < _ from hr)]
    exact text_fits g wd hr s' _
  · by_cases h : Hears (U.par C.hd) (r + 2) i
    · have p := (hears_iff ok h0 i).2.1 h
      refine (key i ⟨p.1, ?_⟩).2.1
      by_cases k : (U.par C.hd).keeps i
      · exact .inl (by rw [stop_keeps k]; exact hr)
      · have := p.2; by_cases z : r + 1 = (U.par C.hd).stop i
        · exact .inr ⟨z, k⟩
        · exact .inl (by omega)
    · exact (next_off (by omega) h).2.trans (f.file i)
  · obtain ⟨-, -, c1, c2, c3, c4, c5, c6, c7⟩ := key i s
    refine ⟨c1, c2, c3, c4, c5, c6, c7.trans ?_⟩
    unfold Crew.omAt
    by_cases b : C.hd.kind = .batch
    · rw [if_pos (.inl b), if_pos ⟨b, by omega⟩]
    · refine (if_neg ?_).trans (if_neg fun n => b n.1).symm
      rintro (n | ⟨k, z⟩)
      · exact b n
      · have := k_keygen (R := U.par C.hd) k
        unfold inner at hr
        rw [if_neg (by rw [show (U.par C.hd).kind = _ from k]; decide)] at hr
        omega
theorem done_of (g : C.Good o U) {r : Nat} (ps : C.PassAt o U r) (hr : r + 1 = inner (U.par C.hd)) (f : Follows o U C r) : Done o U C := by
  have ok := g.sound.1.1
  have h0 : r < inner (U.par C.hd) := by omega
  obtain ⟨n1, n2, -, n4⟩ := coordinator_next g h0 f
  refine ⟨by rw [← hr]; exact n4, by rw [← hr]; exact n1, by rw [← hr]; exact n2, fun j hj => ?_⟩
  have mem : j ∈ (U.par C.hd).places ∧ (U.par C.hd).keeps j := by
    unfold grp at hj
    split at hj
    · next k =>
      have := (ok.N_ok k).2.2.1 j hj
      have n : j ∉ (U.par C.hd).S := fun s => by have := ok.S_old j s; omega
      exact ⟨List.mem_append_right _ hj, .inr n, fun p => by have := p.1.1; rw [k] at this; cases this⟩
    · next k => exact ⟨List.mem_append_left _ hj, .inl k, fun p => p.2 hj⟩
  have sp := stop_keeps mem.2
  have he : Hears (U.par C.hd) (r + 2) j := ((hears_iff ok h0 j).2).2 ⟨mem.1, by omega⟩
  have st := (f.step.partySlot j he.1).1
  obtain ⟨-, -, -, -, -, -, c7⟩ := f.eng j ((hears_iff ok h0 j).1.1 he.1)
  have ra := run_at g ps h0 f he
  have yes : ((C.play o U (r + 1)).tr j).length = (U.par C.hd).stop j ∧ (U.par C.hd).keeps j := ⟨by rw [play_trlen]; omega, mem.2⟩
  have oe := out_blk (R := U.par C.hd) (omAt_s g mem.1 r) j ((C.play o U (r + 1)).tr j)
  have ce : ∀ z, (U.par C.hd).conv (view (alone (U.par C.hd) j).C (C.omAt o U r j) j (C.join o U j)) j z = (U.par C.hd).conv (vw (C.om o U) j) j z := fun z => by
    by_cases k : C.hd.kind = .keygen
    · have := k_keygen (R := U.par C.hd) k
      unfold inner at hr
      rw [if_neg (by rw [show (U.par C.hd).kind = _ from k]; decide)] at hr
      unfold Crew.omAt
      rw [if_pos (.inr ⟨k, by omega⟩), view_eq g mem.1]
    · unfold Par.conv
      rw [if_neg (show ¬ (U.par C.hd).kind = _ from k), if_neg (show ¬ (U.par C.hd).kind = _ from k)]
  have em : (alone (U.par C.hd) j).emit (C.omAt o U r j) ((session o U C (r + 1)).P j).t (C.join o U j) j ((C.play o U (r + 1)).tr j) =
      (.pass ((U.par C.hd).out (vw (C.om o U) j) j ((C.play o U (r + 1)).tr j)) (session o U C (r + 2)).rs.cs
        ((U.par C.hd).conv (vw (C.om o U) j) j ((U.par C.hd).out (vw (C.om o U) j) j ((C.play o U (r + 1)).tr j))),
       { ((session o U C (r + 1)).P j).t with tr := E2E.upd ((session o U C (r + 1)).P j).t.tr j ((C.play o U (r + 1)).tr j) }) := by
    unfold Par.emit
    simp only [SR.alone_stop, SR.alone_keeps, SR.alone_out, SR.alone_conv, yes, and_self, if_true, oe, ce, play_com, n1]
  simp only [show (if (C.hd.kind = .batch ∨ (C.hd.kind = .keygen ∧ r = 21)) then C.blocks o U j else zeroOm) = C.omAt o U r j from rfl, em] at ra
  simp only [← hr]
  refine ⟨_, ?_, ?_, ?_, fun b => ?_, ra⟩
  · exact { st with th := rfl }
  · rfl
  · rfl
  · have := k_batch ok b
    unfold inner at hr
    rw [if_neg (by rw [show (U.par C.hd).kind = _ from b]; decide)] at hr
    exact c7.trans (if_pos ⟨b, by omega⟩)
end
end Threshold.Moulin.Hon
