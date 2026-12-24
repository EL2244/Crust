import Refine.Yedoma.Proof.Give.FollowReads
import Refine.Yedoma.Proof.Script.Keeps
/-! # give follows its step -/
namespace Refine.Yedoma.Proof.Give
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Refine.Yedoma.Sign
open Refine.SeedEngine (Words64)
open Common (q)

variable [X : Engine] (W : Words64) {k : key.Share} {m : Usize} {c : sign.Script} {pool : pool.Pool} {places : Slice (Usize × Usize)}
  {gate : Slice U32} {held : List Held} (hp : places.val.mapM (Held.at pool) = some held)
  (h : Supplied (.of k) m.val (.of c) held (nats gate.val))

/-- The part of V or z in slot r, for the present attempt. -/
noncomputable def whole (k : Share) (s : Script) (held : List Held) (gate : List ℕ) (r : ℕ) : List ℕ :=
  if s.stage = .low then values (lowPart k s.tries[s.current]! held[s.current]! gate r)
  else values (releasePart k s.tries[s.current]! held[s.current]! r)
/-- Each slot keeps nothing yet, or its part. -/
def Kept (k : Share) (s : Script) (held : List Held) (gate : List ℕ) (l : List (alloc.vec.Vec U32)) : Prop :=
  l.length = s.p.slots ∧ ∀ r (h : r < l.length), l[r].val = [] ∨ nats l[r].val = whole k s held gate r

omit X in
theorem cut_spec (v : alloc.vec.Vec U32) (first n : Usize) (hn : first.val + n.val ≤ v.val.length) {β : Type} (b : β) : (do
    let i ← first + n
    let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) v ⟨first, i⟩
    let o ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
    ok (o, b)) ⦃ o b' => nats o.val = ((nats v.val).drop first.val).take n.val ∧ b' = b ⦄ := by
  have := v.property
  step as ⟨i, hi⟩
  step as ⟨s, hs⟩
  step as ⟨o, ho⟩
  rw [show o.val = s.val by rw [ho]; rfl, hs, List.slice, hi]; simp [nats, List.map_take, List.map_drop]

/-- The cache: a part is formed once, kept, and cut. -/
theorem cached {K : Share} {S : Script} {g : List ℕ} (l : Slice (alloc.vec.Vec U32)) (hl : Kept K S held g l.val) (r first n : Usize)
    (hr : r.val < S.p.slots) (hn : first.val + n.val ≤ (whole K S held g r.val).length) (form : Result (alloc.vec.Vec U32))
    (hf : form ⦃ v => nats v.val = whole K S held g r.val ⦄) : (do
      let v ← Slice.index_usize l r
      let b ← alloc.vec.Vec.is_empty Global v
      if b then do
        let v1 ← form
        let (v2, back) ← Slice.index_mut_usize l r
        let l2 ← Slice.update (back v2) r v1
        let v3 ← Slice.index_usize l2 r
        let i ← first + n
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) v3 ⟨first, i⟩
        let o ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
        ok (o, l2)
      else do
        let v1 ← Slice.index_usize l r
        let i ← first + n
        let s ← alloc.vec.Vec.index (core.slice.index.SliceIndexRangeUsizeSlice U32) v1 ⟨first, i⟩
        let o ← alloc.slice.Slice.to_vec core.clone.CloneU32 s
        ok (o, l)) ⦃ o l' => nats o.val = ((whole K S held g r.val).drop first.val).take n.val ∧ Kept K S held g l'.val ⦄ := by
  have hr' : r.val < l.val.length := hl.1 ▸ hr
  step as ⟨v, hv⟩
  step as ⟨b, hb⟩
  split
  · step with hf as ⟨v1, h1⟩
    step as ⟨v2, back, h2, h3⟩
    subst h2 h3
    step as ⟨l2, h4⟩
    have e2 : l2.val = l.val.set r.val v1 := by simp [h4]
    step as ⟨v3, h5⟩
    have e3 : v3 = v1 := by rw [h5]; simp [e2]
    refine spec_mono (cut_spec v3 first n (by rw [e3]; rw [← h1] at hn; simpa [nats] using hn) l2) ?_
    rintro ⟨o, l'⟩ ⟨ho, rfl⟩
    refine ⟨by rw [ho, e3, h1], by rw [e2, List.length_set, hl.1], fun j hj => ?_⟩
    by_cases c : j = r.val
    · subst c; right; simpa [e2] using h1
    · simpa [e2, List.getElem_set_ne (Ne.symm c)] using hl.2 j (by simpa [e2] using hj)
  · step as ⟨v1, h1⟩
    have e : nats v1.val = whole K S held g r.val := by
      refine h1 ▸ (hl.2 _ hr').resolve_left fun c => ?_
      simp_all
    refine spec_mono (cut_spec v1 first n (by rw [← e] at hn; simpa [nats] using hn) l) ?_
    rintro ⟨o, l'⟩ ⟨ho, rfl⟩
    exact ⟨by rw [ho, e], hl⟩

include W hp h in
theorem residues_spec (hg : GroupSound k.group) (w : sign.Want) (hw : (Want.of w).Fair (.of c)) (hr : (Want.of w).ring ≠ .Bit)
    (l : Slice (alloc.vec.Vec U32)) (hl : Kept (.of k) (.of c) held (nats gate.val) l.val) :
    give.residues k c pool places gate w l ⦃ o l' => points (.of k) m.val (.of c) held (nats gate.val) (.of w) = .inr (nats o.val) ∧
      Kept (.of k) (.of c) held (nats gate.val) l'.val ⦄ := by
  have long : Residues q 2816 (nats k.long.val) := h.share.1.2.2.1
  have ys : ∀ x : Held, x.Fits (.of c.p) → Residues q 768 x.kept.y ∧ Residues q 512 x.fresh.y := fun x f => by
    have a := f.2.2.1.2.2.2.2.1
    have b := f.2.2.2.2.2.2.2.2.1
    rw [f.2.1] at a; rw [f.2.2.2.1] at b
    exact ⟨a, b⟩
  cases w with
  | Low a r first n =>
    obtain ⟨st, hb, ec, ha, hs, hn, ball, w1⟩ := hw
    obtain ⟨h1, h2, e1, e2, e3, -⟩ := at_attempt hp h ha
    have ew : whole (.of k) (.of c) held (nats gate.val) r.val =
        values (lowPart (.of k) (Script.of c).tries[a.val]! held[a.val]! (nats gate.val) r.val) := by rw [whole, if_pos st, ← ec]
    have := cached l hl r first n hs (by rw [ew, values, List.length_ofFn]; exact hn) (do
        let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try) c.tries a
        let p ← Slice.index_usize places a
        give.low k t pool p gate r) (by
      step as ⟨t, ht⟩
      step as ⟨p, ep⟩
      rw [ew, e1, ht, ep]; rw [e1] at ball w1
      exact low_spec k _ long ball hg e2 gate r (ys _ e3).1 (ys _ e3).2 w1 (h.items.2.2 hb))
    simp only [bind_assoc] at this
    refine spec_mono this ?_
    rintro ⟨o, l'⟩ ⟨a1, a2⟩
    exact ⟨by simp only [points, Want.of, a1, ew], a2⟩
  | Release a r first n =>
    obtain ⟨st, ec, ha, hs, hn, ball⟩ := hw
    obtain ⟨h1, h2, e1, e2, e3, -⟩ := at_attempt hp h ha
    have ew : whole (.of k) (.of c) held (nats gate.val) r.val =
        values (releasePart (.of k) (Script.of c).tries[a.val]! held[a.val]! r.val) := by rw [whole, if_neg (by rw [st]; decide), ← ec]
    have := cached l hl r first n hs (by rw [ew, values, List.length_ofFn]; exact hn) (do
        let t ← alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice sign.Try) c.tries a
        let p ← Slice.index_usize places a
        give.release k t pool p r) (by
      step as ⟨t, ht⟩
      step as ⟨p, ep⟩
      rw [ew, e1, ht, ep]; rw [e1] at ball
      exact release_spec k _ long ball e2 r (ys _ e3).1 (ys _ e3).2)
    simp only [bind_assoc] at this
    refine spec_mono this ?_
    rintro ⟨o, l'⟩ ⟨a1, a2⟩
    exact ⟨by simp only [points, Want.of, a1, ew], a2⟩
  | Band first n =>
    obtain ⟨hb, sure, doubt, ec, hn, -, hd⟩ := hw
    have lg : gate.val.length = 1536 := by simpa [nats] using (h.items.2.2 hb).1
    have ed : (Script.of c).doubts = doubt := by rw [Script.doubts, ec]
    unfold give.residues give.band
    cases e : c.count <;> simp only [Script.of, e, Tally.of, reduceCtorEq, Tally.band.injEq] at ec
    obtain ⟨-, rfl⟩ := ec
    rename_i d
    step with gather_spec gate d.deref first n (by simpa [nats] using hn) (by rw [deref_val, lg]; exact hd) as ⟨o, ho⟩
    exact ⟨by simp only [points, Want.of, ed, ho, deref_val], hl⟩
  | Top => simp [Want.of, Want.ring] at hr
  | Mark => simp [Want.of, Want.ring] at hr
  | _ =>
    unfold give.residues
    step with short_spec W hp h _ hw rfl as ⟨o, ho⟩
    exact ⟨ho, hl⟩

include W hp h in
theorem give_one_spec (hg : GroupSound k.group) (i : Usize) (hi : i.val < c.wants.val.length) (l : Slice (alloc.vec.Vec U32))
    (hl : Kept (.of k) (.of c) held (nats gate.val) l.val) (run t : X.Run)
    (e : (points (.of k) m.val (.of c) held (nats gate.val) (.of c.wants.val[i.val].2)).elim (Play.giveBits c.wants.val[i.val].1)
      (Play.giveResidues c.wants.val[i.val].1) run = some ((), t)) :
    give.give_one k m c pool places gate i l run ⦃ l' r => Kept (.of k) (.of c) held (nats gate.val) l'.val ∧ r = t ⦄ := by
  have fair : (Want.of c.wants.val[i.val].2).Fair (.of c) :=
    h.asks.2 (_, _) (List.mem_map.2 ⟨_, List.getElem_mem hi, rfl⟩)
  have shaped := (points_fit h fair).2
  unfold give.give_one
  step as ⟨w, what, hw⟩
  rw [← hw] at e fair shaped
  dsimp only at e fair shaped
  obtain ⟨o, eo, ho⟩ := spec_imp_exists (bits_spec W hp h what fair)
  simp only [eo, bind_tc_ok]
  cases ep : points (.of k) m.val (.of c) held (nats gate.val) (.of what) with
  | inl x =>
    rw [ep] at ho e
    obtain ⟨v, rfl, rfl⟩ := Option.map_eq_some_iff.1 ho
    rw [Sum.elim_inl, Play.giveBits] at e
    have := (run_changes.1 e).2
    rw [vec_of_val] at this
    simp only [yedoma.seed_engine.run.Run.give_bits, this, bind_tc_ok]
    exact (spec_ok _).2 ⟨hl, rfl⟩
  | inr x =>
    rw [ep] at ho e shaped
    obtain rfl := Option.map_eq_none_iff.1 ho
    step with residues_spec W hp h hg what fair (by rcases shaped.1 with q | q <;> simp [q]) l hl as ⟨v, l', a1, a2⟩
    obtain rfl := Sum.inr.inj (ep.symm.trans a1)
    rw [Sum.elim_inr, Play.giveResidues] at e
    have := (run_changes.1 e).2
    rw [words_of_nats, vec_of_val] at this
    simp only [yedoma.seed_engine.run.Run.give_residues, this, bind_tc_ok]
    exact (spec_ok _).2 ⟨a2, rfl⟩

omit X in
theorem clone_words (v : alloc.vec.Vec U32) : (core.clone.CloneallocvecVec core.clone.CloneU32).clone v = ok v := by
  obtain ⟨s', e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := core.clone.CloneU32.clone) (s := v.slice) fun _ _ => rfl)
  simp [alloc.vec.CloneVec.clone, e, ← h]
omit X in
theorem giveFollows : GiveFollows := by
  intro W X k m c pool places gate run held hg hp h t e
  rw [give, forM_as_fold] at e
  unfold give.give give.room give.give_loop
  simp only [bind_assoc, bind_tc_ok]
  obtain ⟨v, ev, hv, -⟩ := spec_imp_exists (alloc.vec.from_elem_spec (core.clone.CloneallocvecVec core.clone.CloneU32)
    (alloc.vec.Vec.new U32) k.group.profile.slots (clone_words _))
  simp only [ev, bind_tc_ok, zeroize.Zeroizing.new]
  refine list_follows _ _ _ (fun _ (x : X.Run × zeroize.Zeroizing (alloc.vec.Vec (alloc.vec.Vec U32))) _ u =>
    x.1 = u ∧ Kept (.of k) (.of c) held (nats gate.val) x.2.val.val) _ _ _ _ (by simp [Script.of]) e ⟨rfl, ?_, fun r hr => .inl ?_⟩ ?_ ?_
  · rw [hv, List.length_replicate]; exact congrArg Profile.slots (same_profile h)
  · simp [hv]
  · rintro i it it' ⟨x, z⟩ _ _ _ u - hi e ⟨rfl, hz⟩ hl run
    have hi : i.val < c.wants.val.length := by simpa using hi
    simp only [give.give_loop.body, e, bind_tc_ok, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with lend as ⟨s, back, s1, s2⟩
    step with give_one_spec W hp h hg i hi s (s1 ▸ hz) x u (by simpa [Script.of] using run) as ⟨l, r, a1, a2⟩
    exact ⟨_, rfl, a2, by rw [s2]; exact a1⟩
  · rintro it it' ⟨x, z⟩ last ⟨same, -⟩
    simp only [give.give_loop.body, last, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, same⟩

end Refine.Yedoma.Proof.Give
