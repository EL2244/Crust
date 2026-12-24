import Refine.StatelessKeygen.Proof.PartyAEnd
/-! # Repair and pairing -/
noncomputable section
namespace Refine.StatelessKeygen
open Aeneas Aeneas.Std Result Common Rust Classical nunatak_stateless Aeneas.Std.WP ControlFlow
open Refine.Stateless (Brief Words64 str8 ascii Gives branch_ok branch_err try_err)
open Lists

variable [Outside] {E : Setting} {x : keygen.Party} {p : Party} (law : Laws E.toCalls)
include law
theorem repair_spec (h : Holds E x p) (L) (d : Slice _) (f : Slice _) (r s c) (hL : (toList L).Fits) (hd : GoodDeals d.val)
    (hf : GoodForwards f.val) (hr : GoodReplies r.val) (hs : (toSigs s).Fits) (hc : (toSigs c).Fits) :
    keygen.Party.repair x L d f r s c ⦃ y x' => Did E
      (E.onRepair p (toList L) (toDeals d.val) (f.val.map toForward) (vectors r.val) (toSigs s) (toSigs c)) y x' ⦄ := by
  unfold keygen.Party.repair Setting.onRepair
  have lo : ∀ v ∈ r.deref.val, Low v.val := fun v hv => (hr.2 v (deref_val r ▸ hv)).1
  step with list_valid_spec law x.ids x.purpose L h.purpose.1 h.purpose.2.1 as ⟨b, eb⟩
  by_cases c0 : b = true
  swap
  · rw [if_neg c0, if_pos (mt eb.2 c0)]; exact (spec_ok _).2 (.refuse h _)
  have hv := eb.1 c0
  rw [if_pos c0, if_neg (not_not.2 hv)]
  step with list_digest_spec law x.purpose L h.purpose.2.1 (by simpa [toList] using hL.1) as ⟨a, ea⟩
  step with ending_spec law x.purpose a r.deref h.purpose.2.1 lo as ⟨o, eo⟩
  rw [deref_val, ea] at eo
  by_cases fit : RepliesFit (vectors r.val)
  swap
  · rw [if_neg fit] at eo
    rw [eo, if_pos fit]; exact (spec_ok _).2 (.refuse h _)
  rw [if_pos fit] at eo
  obtain ⟨kd, body, rfl, -, e1, l1⟩ := eo
  rw [if_neg (not_not.2 fit)]
  simp only [Std.uncurry_apply_pair]
  step with elsewhere_spec law h a as ⟨b2, e2⟩
  rw [ea] at e2
  by_cases c2 : b2 = true
  · rw [if_pos c2, if_pos (e2.1 c2)]
    step with marks_spec h as ⟨r, er, gr⟩
    exact ⟨⟨er, gr⟩, h⟩
  rw [if_neg c2, if_neg (mt e2.2 c2)]
  step as ⟨s1, es1⟩
  step as ⟨s2, es2⟩
  step with Lists.commits as ⟨n, en⟩
  step with enough_spec law x.ids x.purpose c s1 s2 n h.purpose.1 h.purpose.2.1 (by simp [es1]) (by simp [es2]) as ⟨b3, e3⟩
  have e3 := e3 "commit" (by rw [es1]; rfl)
  rw [en, es2, to_slice_val, ea] at e3
  by_cases c3 : b3 = true
  swap
  · rw [if_neg c3, if_pos fun z => c3 (e3.2 z.1)]; exact (spec_ok _).2 (.refuse h _)
  rw [if_pos c3, Lists.faults]
  step as ⟨s3, es3⟩
  step as ⟨m, em⟩
  step with enough_spec law x.ids x.purpose s s3 body.deref m h.purpose.1 h.purpose.2.1 (by simp [es3])
    (by rw [deref_val, l1]; norm_num) as ⟨b4, e4⟩
  have e4 := e4 "final" (by rw [es3]; rfl)
  rw [show m.val = 2 by simpa using em, deref_val, e1] at e4
  by_cases c4 : b4 = true
  swap
  · rw [if_neg c4, if_pos fun z => c4 (e4.2 z.2)]; exact (spec_ok _).2 (.refuse h _)
  rw [if_pos c4, if_neg (not_not.2 ⟨e3.1 c3, e4.1 c4⟩)]
  step with prior_bytes_spec h as ⟨v, ev, lv⟩
  step with party_gather_spec law h L d f v hL hv hd.2 hf.2 as ⟨g, hg⟩
  rw [ev] at hg
  generalize E.gather _ _ _ _ _ _ _ = F at *
  step with keep_spec law h hg as ⟨k, x1, h1, hk⟩
  rcases k with held | reply
  swap
  · rw [hk.1]; exact (spec_ok _).2 ⟨⟨rfl, hk.2⟩, h1⟩
  obtain ⟨rfl, stop⟩ := hk
  rw [stop]
  dsimp only
  step with rebuild_spec law x1.disk L g.held.bytes r.deref h1.disk_purpose h1.disk.2.me hL hg.held.2 lo as ⟨y, ey⟩
  rw [deref_val, hg.held.1, h1.disk.1] at ey
  generalize E.derive _ _ _ = D at *
  generalize p.keep F.parts = p1 at *
  rcases y with dn | a <;> rcases D with b | fin <;> try exact ey.elim
  swap
  · simp only [branch_err, try_err, bind_tc_ok]
    exact (spec_ok _).2 ⟨ey, h1⟩
  simp only [branch_ok, bind_tc_ok, bytes_copy]
  obtain ⟨m, em, gm, e5⟩ : ∃ m, (x1.disk.committed = some m ∨ x1.disk.committed = none ∧ m = ⟨L, g.held.bytes, c⟩) ∧
      ((toList m.list).Fits ∧ GoodHeld m.bytes ∧ (toSigs m.commits).Fits) ∧
      p1.disk.commits.or (some (toList L, F.held, toSigs c)) = some (toList m.list, toHeld m.bytes, toSigs m.commits) := by
    rw [← h1.disk.1]
    cases em : x1.disk.committed with
    | some m => exact ⟨m, .inl rfl, h1.disk.2.commits m em, by simp [toDisk, em]⟩
    | none => exact ⟨_, .inr ⟨rfl, rfl⟩, ⟨hL, hg.held.2, hc⟩, by simp [toDisk, em, hg.held.1]⟩
  refine spec_bind (show _ ⦃ o => o = some m ⦄ from ?_) ?_
  · rcases em with em | ⟨em, rfl⟩ <;> simp [em, core.option.Option.is_none]
  rintro _ rfl
  rw [e5]
  have h2 : Holds E { x1 with disk := { x1.disk with committed := some m } }
      { p1 with disk.commits := some (toList m.list, toHeld m.bytes, toSigs m.commits) } :=
    { purpose := h1.purpose, own := h1.own, served := h1.served, last := h1.last
      disk := ⟨by rw [← h1.disk.1]; rfl,
        ⟨h1.disk.2.me, h1.disk.2.named, h1.disk.2.mark, by rintro _ ⟨⟩; exact gm, h1.disk.2.last⟩⟩
      view := h1.view.imp fun _ _ z => z.frame rfl rfl rfl fun _ => nofun
      final := h1.final.imp fun _ _ z => z.frame rfl rfl rfl
      signed := fun l hl => ⟨nofun, (h1.signed l hl).2⟩ }
  exact sign_final_spec law h2 dn (IsFinal.frame ey rfl rfl rfl) r s hr fit hs nofun
omit law [Outside] in
theorem keep_one (p : Party) {i : ℕ} (hi : i < 4) (ne : i ≠ p.disk.me) (y : Part) {s : Parts}
    (hs : s = fun l => if l = i then some y else none) : p.keep s = { p with disk.parts := p.disk.parts.keep i y } := by
  subst hs
  unfold Party.keep
  generalize p.disk.me = j at *
  have : ∀ (l : List ℕ) (t : Parts), l.Nodup → l.foldl (fun s n => (if n = i then some y else none).elim s (s.keep n)) t =
      if i ∈ l then t.keep i y else t := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro t nd
      rw [List.nodup_cons] at nd
      rw [List.foldl_cons, ih _ nd.2]
      by_cases c : a = i
      · subst c; simp [nd.1]
      · simp [c, Ne.symm c]
  have e := this (others j j) p.disk.parts (List.nodup_range.filter _)
  rw [if_pos (Take.mem_others.2 ⟨hi, ne, ne⟩)] at e
  simp only [e]
theorem pair_loop_spec (x : keygen.Party) {d dn f} (hd : IsFinal E d dn f) (a : keygen.seeds.Header) (me : Usize) (k)
    (hm : me.val = d.me) (h4 : me.val < 4) (ha : a.from.val < 4) (ne : a.from.val ≠ d.me)
    (hk : E.signingPair d f a.from.val = some (bytes k.val)) :
    keygen.Party.pair_with_loop a ⟨0#usize, params.PARTIES⟩ x.me x.ids x.purpose x.sk x.disk x.served x.run x.done me dn.kd
      dn.kd0 dn.body dn.pk dn.t0 dn.pieces dn.seeds dn.pair dn.names dn.cookie (.new _) k ⦃ g =>
      g.val.map toGiven = (others d.me a.from.val).filterMap (fun W => E.gives d f a.from.val W true) ∧ GoodGiven g.val ⦄ := by
  unfold keygen.Party.pair_with_loop
  have big := usize_big
  refine index_loop _ (fun n g => g.val.map toGiven = (Take.othersTo d.me a.from.val n).filterMap
    (fun W => E.gives d f a.from.val W true) ∧ g.val.length ≤ n ∧ ∀ y ∈ g.val, (toGiven y).Fits) _ _ _ _ (by simp [parties])
    ⟨rfl, by simp, by simp⟩ ?_ ?_
  · rintro i it it' g hi e ⟨h1, h2, h3⟩
    rw [parties] at hi
    simp only [keygen.Party.pair_with_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, Stateless.vec_wipe,
      Take.othersTo_succ, List.filterMap_append]
    by_cases c1 : i.val = d.me
    · rw [if_neg (by simp [UScalar.eq_equiv, c1, hm]), if_neg (by simp [c1])]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by omega, h3⟩
    rw [if_pos (by simp [UScalar.eq_equiv, c1, hm])]
    by_cases c2 : i.val = a.from.val
    · rw [if_neg (by simp [UScalar.eq_equiv, c2]), if_neg (by simp [c2])]
      exact (spec_ok _).2 ⟨_, rfl, by simpa using h1, by omega, h3⟩
    rw [if_pos (by simp [UScalar.eq_equiv, c2]), if_pos ⟨c1, c2⟩]
    step with key_tags_spec law x dn hd a.from i ha hi ne c1 as ⟨t, t1, t2, t3⟩
    step with give_one_spec law k dn.kd me a.from i true t.deref h4 ha hi (by rw [deref_val, t2])
      (by rw [deref_val]; exact t3) as ⟨y, y1, y2⟩
    step as ⟨g', eg⟩
    refine ⟨_, rfl, ?_, by simp [eg]; omega, fun u hu => ?_⟩
    · rw [eg, List.map_append, h1, List.map_singleton, y1, deref_val, t1, hm, hd.names.1]
      simp [Setting.gives, hk]
    · rcases List.mem_append.1 (eg ▸ hu) with hu | hu
      exacts [h3 u hu, List.mem_singleton.1 hu ▸ y2]
  · rintro it it' g e ⟨h1, h2, h3⟩
    rw [parties] at h1 h2
    simp only [keygen.Party.pair_with_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, h1, by omega, h3⟩
theorem pair_with_spec (h : Holds E x p) (a i) (ha : (toHeader a).Fits) (hi : (toItem i).Fits) :
    keygen.Party.pair_with x a i ⦃ r x' => Did E (E.onPairWith p (toHeader a) (toItem i)) r x' ⦄ := by
  unfold keygen.Party.pair_with Setting.onPairWith
  have hf := h.final
  cases ed : x.done <;> cases ef : p.final <;> rw [ed, ef] at hf <;> try exact hf.elim
  · simp only [core.option.Option.is_none, Option.isNone_none, if_true]
    exact (spec_ok _).2 (.refuse h _)
  rename_i dn0 f
  simp only [core.option.Option.is_none, Option.isNone_some, Bool.false_eq_true, if_false]
  step with open_body_spec law x.me x.disk.draw x.disk.sigma x.purpose x.ids a i h.purpose.1 h.purpose.2.1 ha hi as ⟨o, eo⟩
  rw [h.sigma, h.me, h.draw] at eo
  rcases o with _ | b | _
  · rw [eo]; exact (spec_ok _).2 (.refuse h _)
  swap
  · exact eo.elim
  obtain ⟨eo, ne, -⟩ := eo
  simp only [eo, Lists.deal_body, bind_tc_ok, Stateless.vec_wipe, Stateless.array_wipe, Option.filter_some, bytes_length,
    decide_eq_true_eq]
  by_cases c : b.val.length = 96
  swap
  · rw [if_pos (by simp [UScalar.eq_equiv, c]), if_neg c]; exact (spec_ok _).2 (.refuse h _)
  rw [if_neg (by simp [UScalar.eq_equiv, c]), if_pos c]
  have lt : a.from.val < 4 := ha.1
  step as ⟨s, back, es, eb⟩
  step as ⟨n, en⟩
  step as ⟨s1, es1, ls1⟩
  step as ⟨s2, es2⟩
  step as ⟨shown, e3⟩
  have part : bytes (back s2).val = (bytes b.val).drop 64 := by
    rw [eb, Take.from_slice_val' _ _ (by rw [es2]; simpa [en, c] using ls1), es2, es1, bytes_drop]
    congr 1
  have sh : toParts shown = fun l => if l = a.from.val then some ⟨a.draw.val, (bytes b.val).drop 64⟩ else none := by
    funext l
    by_cases c1 : l < 4
    · rw [toParts_at _ c1, e3]
      by_cases c2 : l = a.from.val
      · subst c2; simp [lt, toPart, part]
      · rw [if_neg c2]; interval_cases l <;> simp [Ne.symm c2, Array.repeat]
    · rw [if_neg (by omega), toParts, List.getElem?_eq_none (by simpa using c1)]; rfl
  step with take_parts_spec law h shown as ⟨x1, h1⟩
  rw [keep_one p lt ne _ sh] at h1
  obtain ⟨w, ew⟩ : ∃ w, keygen.disk.wipe_parts shown = ok w := by
    unfold keygen.disk.wipe_parts
    exact (spec_imp_exists (Nunatak.array_zeroize_spec _ shown)).imp fun _ z => z.1
  have hf1 := h1.final
  simp only [ew, bind_tc_ok, core.option.Option.as_ref]
  cases ed1 : x1.done <;> rw [ed1, ef] at hf1
  · exact hf1.elim
  rename_i dn
  have hf1 : IsFinal E _ dn f := hf1
  have me : x.me = x1.me := UScalar.eq_of_val_eq (h.me.trans h1.me.symm)
  dsimp only
  step as ⟨o2, e2⟩
  have pair : E.signingPair { p.disk with parts := p.disk.parts.keep a.from.val ⟨a.draw.val, (bytes b.val).drop 64⟩ } f
      a.from.val = o2.map (bytes ·.val) := by
    rw [← hf1.pairs.1, toKeys, e2, List.getElem?_eq_getElem (by simpa using lt)]; rfl
  generalize ey : E.sig p.sk p.disk.me "final" (E.body f) = S
  have close (g : alloc.vec.Vec keygen.wire.Given) (gg : GoodGiven g.val) (r : core.result.Result (alloc.vec.Vec U8) Abort)
      (er : Gives r S fun a b => bytes a.val = b ∧ a.val.length = 3309) :
      (∀ s, r = .Ok s → Gives (.Ok (keygen.wire.Reply.Final s g)) (S.map (Reply.final · (g.val.map toGiven)))
        fun a b => toReply a = b ∧ GoodReply a) ∧ ∀ e, r = .Err e →
        Gives (.Err e) (S.map (Reply.final · (g.val.map toGiven))) fun a b => toReply a = b ∧ GoodReply a := by
    rcases r with s | e <;> rcases S with y | y <;> try exact er.elim
    · exact ⟨by rintro _ ⟨⟩; exact ⟨by rw [← er.1]; rfl, er.2, gg⟩, nofun⟩
    · exact ⟨nofun, by rintro _ ⟨⟩; exact er⟩
  rw [ef] at h1
  cases o2 with
  | none =>
    refine sign_body law h1 hf1 _ me _ _ fun r er => ?_
    have eg : (alloc.vec.Vec.new keygen.wire.Given).val.map toGiven = (others p.disk.me a.from.val).filterMap fun W =>
        E.gives { p.disk with parts := p.disk.parts.keep a.from.val ⟨a.draw.val, (bytes b.val).drop 64⟩ } f a.from.val W true := by
      simp only [Setting.gives, pair]; simp
    have := close (.new _) (by simp [GoodGiven]) r (ey ▸ er)
    rw [eg] at this
    rcases r with s | e <;> simp only [branch_ok, branch_err, try_err, bind_tc_ok]
    exacts [(spec_ok _).2 ⟨this.1 s rfl, h1⟩, (spec_ok _).2 ⟨this.2 e rfl, h1⟩]
  | some k =>
    rw [← ed1]
    step with pair_loop_spec law x1 hf1 a x.me k h.me h.me_lt lt ne pair as ⟨g, eg, gg⟩
    refine sign_body law h1 hf1 _ me _ _ fun r er => ?_
    have := close g gg r (ey ▸ er)
    rw [eg] at this
    rcases r with s | e <;> simp only [branch_ok, branch_err, try_err, bind_tc_ok]
    exacts [(spec_ok _).2 ⟨this.1 s rfl, h1⟩, (spec_ok _).2 ⟨this.2 e rfl, h1⟩]

end Refine.StatelessKeygen
