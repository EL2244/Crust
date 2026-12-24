import Refine.MoulinHelped.Proof.Coordinator.IdentifyShown
import Refine.MoulinMajority.Proof.ReplayLoop
open Common MoulinHelped MoulinHelped.ByteBlame
/-! # The replay of all parties -/
noncomputable section
namespace Refine.Helped.Coordinator
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow moulin_core moulin_majority
open Refine.Helped hiding Parts Gives
open Moulin.Engine (nth)
variable {G : Setup} {X : Tables} {key : KeyInfo} {z : ℕ → Bytes} {i j : Party G} {parts : List Bytes} {h : ByteBlame.RoundLog G} {l : Link G} {w : Words G}
  {s : coordinator.Preparing prepare.Either} {p : Usize} {AtF AtR : Batcher → Here G → Course G → Prop}

/-- The replay x of party j has taken the first n replies and waits for the next. -/
def Standing (AtR : Batcher → Here G → Course G → Prop) (parts : List Bytes) (l : Link G) (h : ByteBlame.RoundLog G) (w : Words G) (j : Party G) (n : ℕ)
    (x : Batcher) : Prop := ∀ e, h[n]? = some e → ∃ H m k, AtR x H (.early k) ∧ stepsAfter l.task j (h.take n) = .send m k ∧
  Holds l.task parts j (nonceOf h j) (seedsOf l w j) (keyOf l w j) h n e.1 H ∧ (l.task.slots = 0 → n = 1 → H.l.last.entry j = 0)
/-- All disclosures meet their commitments, the audited seeds met theirs, and nothing collides. -/
structure Calm (X : Tables) (l : Link G) (h : ByteBlame.RoundLog G) (w : Words G) : Prop where
  (bound : ∀ j ∈ l.task.partyList, Bound X l h w j) (seeds : ∀ y ∈ h[3]?, h.length = 4 → falseSeeds X y.1 (h.take 3) y.2.1 = []) (no : ¬ Clash X l h w)
variable (F : Follows X .replay key l.task parts AtR) (c : Told X key z l.task i parts h) (N : Names' l.task l h) (L : Logged X key z l.task parts s h)
  (R : Replied l.task s h.dropLast)
include F c N L R
/-- One reply at the replay of party j, and the test of its next message. -/
theorem repeats_spec (hj : j ∈ l.task.partyList) (hp : p.val = placeOf l.task j) {n : Usize} (hn : n.val + 1 < h.length) {x : Batcher}
    (hx : Standing AtR parts l h w j n.val x) : identify.Preparing.repeats (X := X.ext) (either X) s x p n ⦃ r =>
      Standing AtR parts l h w j (n.val + 1) r.2 ∧ (Calm X l h w → (r.1 = true ↔ Meets X l h w j (n.val + 1))) ⦄ := by
  unfold identify.Preparing.repeats prepare.Prepare.impl.early channel.Channel.impl.fields
  have S := c.sound; have most := c.most
  have lk : Road.lockAt l.task ≤ 17 := by unfold Road.lockAt; split <;> omega
  obtain ⟨e, u⟩ : ∃ e, h[n.val]? = some e := ⟨_, List.getElem?_eq_getElem (by omega)⟩
  obtain ⟨e', u'⟩ : ∃ e, h[n.val + 1]? = some e := ⟨_, List.getElem?_eq_getElem hn⟩
  obtain ⟨H, m, k, a, fl, hold, deal⟩ := hx e u
  obtain ⟨lt, ro⟩ := forall₂_at R (n := n.val) (y := e) (by rw [List.getElem?_dropLast, if_pos (by omega), u])
  step as ⟨out, eo⟩
  rw [← eo] at ro
  obtain ⟨-, c1, c2⟩ := c.cuts u j
  have pv : out.private.val.map (bytes ·.val) = l.task.partyList.map e.2.2.1.own := by
    rw [ro.2, show l.task.partyList ++ l.task.receiverList = l.task.partyList from batch_parties c.batch]
  have ix : p.val = l.task.partyList.idxOf j := by rw [hp, placeOf, partyList, List.idxOf_append_of_mem hj]
  have lp : p.val < out.private.val.length := by
    rw [← List.length_map (bytes ·.val), pv, List.length_map, ix]; exact List.idxOf_lt_length_of_mem hj
  have pj : bytes out.private.val[p.val].val = e.2.2.1.own j := by
    have := congrArg (·[p.val]?) pv
    simpa [lp, ix, List.idxOf_lt_length_of_mem hj, ix ▸ lp] using this
  refine spec_bind (to_spec out p lp (by rw [← bytes_length, ro.1]; exact c1) (by rw [← bytes_length, pj]; omega) S.max) fun y hy => ?_
  rw [ro.1, pj] at hy
  obtain ⟨cut, hc, land, ns, next⟩ := c.step u u' hold deal
  obtain ⟨m', k', fl', nl, one⟩ := c.flies u' j
  have go : k e.2.2.2 e.2.2.2.list = .send m' k' := by
    rw [← fl', List.take_succ_eq_append_getElem (by omega), (List.getElem?_eq_some_iff.1 u).2, stepsAfter_snoc fl]
  have rd := F.round x H k y.deref _ _ cut a (by rw [Audit.deref_val]; exact hy) hc
  rw [land, go] at rd
  simp only [if_neg ns] at rd
  refine spec_bind rd ?_
  rintro ⟨r, x'⟩ ⟨H', T, rn, hr⟩
  erw [if_neg nl] at hr
  obtain ⟨v, rfl, ev, sz, a'⟩ := hr
  have hold' := (next H' T fun z => (rn (hold.count.trans z)).resolve_right (by simp)).sent m'
  obtain ⟨E, W, -⟩ := F.early _ _ _ a'
  have st : Standing AtR parts l h w j (n.val + 1) x' := fun y uy => by
    cases u'.symm.trans uy
    exact ⟨_, m', k', a', fl', hold', fun k0 n1 => congrFun (one k0 n1 _) j⟩
  have ok : RoundOk (H'.sent' m').l := roundOk_session (hold'.task ▸ S) hold'.attempts (.inl (hold'.task ▸ batch_new c.batch))
  obtain ⟨q, q1, q2, q3⟩ := sent_parted (X := X) (H := H'.sent' m') (b := m'.body (H'.sent' m').own) (n := n.val + 1) (by omega) hold'.count rfl sz
    (by rw [hold'.fields, hold'.task]; exact (before c.batch (by omega)).1)
  rw [hold'.party] at q1 q3
  refine spec_bind (message_spec ok (fields := x'.early.ch.fields.deref) (by rw [Audit.deref_val]; exact W.1.fields) (j := j)
    (hold'.task ▸ olds_party hj) (by rw [hold'.task]; exact hp) v.deref) fun o ho => ?_
  rw [Audit.deref_val, ev.trans q2.symm, partsH_iff.2 ⟨q1, rfl⟩] at ho
  obtain ⟨ct, rfl, hm⟩ := ho
  refine spec_bind (digest_spec X ok hm (by simpa [Audit.deref_val] using W.1.fields.length_eq)) fun d hd => ?_
  step as ⟨n1, e1⟩
  have ld : s.digests.val.length = h.length := by simpa using congrArg List.length L.digests
  step as ⟨row, er⟩
  have rw' : row.val.map (bytes ·.val) = l.task.partyList.map fun j => List.ofFn (digestOf X (untagged (e'.2.1 j))) := by
    have := congrArg (·[n.val + 1]?) L.digests
    simpa [er, e1, u', ld ▸ hn] using this
  refine spec_bind (row_at rw' hj hp) fun d' hd' => ?_
  rw [Rust.array_eq, bind_tc_ok]
  refine (spec_ok _).2 ⟨st, fun calm => ?_⟩
  rw [← c.met N u' (by omega) (mem_olds.1 hj) hold' E.toEarlyBut fl' (calm.bound j hj) (fun a => ?_) calm.no, decide_eq_true_iff, ← q3,
    ← List.ofFn_inj, ← hd, ← hd', bytes_inj]
  · exact ⟨congrArg _, Aeneas.Std.Array.ext _ _⟩
  · by_cases four : h.length = 4
    · exact calm.seeds e' (a ▸ u') four
    · exact (c.chron.next _ e' _ u' (List.getElem?_eq_getElem (by omega))).seeds a
variable (ht : BatchTaskIs s.task l.task parts)
include ht
/-- The replay names the parties whose messages fail the test in the first round in which one fails. -/
theorem replay_spec (xs : alloc.vec.Vec Batcher) (hx : List.Forall₂ (fun x j => Standing AtR parts l h w j 0 x) xs.val l.task.partyList) :
    identify.Preparing.replay (X := X.ext) (either X) s xs ⦃ r => Calm X l h w → ∃ n, (∀ j ∈ l.task.partyList, ∀ q < n, Meets X l h w j (q + 1)) ∧
      (n = h.length - 1 ∨ n < h.length - 1 ∧ ∃ j ∈ l.task.partyList, ¬ Meets X l h w j (n + 1)) ∧
      nats r.val = (l.task.partyList.filter fun j => n < h.length - 1 ∧ ¬ Meets X l h w j (n + 1)).map G.point ⦄ :=
  spec_mono (Refine.OneByOne.replay_spec (X := _) (N := h.length) (calm := Calm X l h w) (by simpa using R.length_eq) c.sound.olds_le
    (fun _ hp _ hn _ hx => repeats_spec F c N L R (olds_at hp).1 (olds_at hp).2 hn hx)
    (fun _ hp => ht.group.point_party (olds_party (olds_at hp).1) (olds_at hp).2) xs hx) fun _ h => h.2
omit F N R in
/-- The replays start on the nonces and the disclosures. -/
theorem starts_spec (S : Starts' X key l.task parts AtF AtR) (two : 2 ≤ h.length) {sh : alloc.vec.Vec (alloc.vec.Vec U8)}
    (hs : owned sh.val = l.task.partyList.map fun j => (w j).getD []) (sz : ∀ j ∈ l.task.partyList, Sized' l w j) :
    identify.Preparing.identify_loop2 (X := X.ext) (either X) ⟨0#usize, sh.len⟩ s.task.group.kind s.task.group.old s.task.group.new s.task.group.f
      s.task.group.new_f s.task.group.k s.task.group.holders s.task.group.joining s.task.attempts s.task.extra s.task.audits
      s.task.params s.task.sealed s.task.parts s.on s.follower s.strings s.nonces s.seeds s.commitments s.digests s.replies s.rounded s.desk
      s.due s.ended sh (alloc.vec.Vec.new _) ⦃ r => r.1 = s.on ∧ List.Forall₂ (fun x j => Standing AtR parts l h w j 0 x) r.2.val l.task.partyList ⦄ := by
  unfold identify.Preparing.identify_loop2
  have ol := c.sound.olds_le
  have ls : sh.len.val = l.task.partyList.length := by simpa [owned] using congrArg List.length hs
  obtain ⟨n0, -, -, n2⟩ := c.columns two
  refine index_loop _ (fun q (r : alloc.vec.Vec Batcher) => List.Forall₂ (fun x j => Standing AtR parts l h w j 0 x) r.val (l.task.partyList.take q))
    _ _ _ _ (by simp) .nil ?_ ?_
  · intro q it it' xs hq e J
    rw [ls] at hq
    obtain ⟨hj, ep⟩ := olds_at hq
    have lx : xs.val.length ≤ 128 := by rw [J.length_eq]; simp; omega
    rw [List.take_succ_eq_append_getElem hq]
    generalize l.task.partyList[q.val] = j at hj ep
    obtain ⟨s0, s1, s2, s3, s4⟩ := (sz j hj).split c.sound
    simp only [identify.Preparing.identify_loop2.body, e, bind_tc_ok]
    refine spec_bind (row_spec hs hj ep) fun d hd => spec_bind (seed_bytes_spec ht hj ep) fun n en => ?_
    have ld : d.deref.val.length = 64 * (many l j + (l.task.partners j).length) := by rw [Audit.deref_val, ← bytes_length, hd]; exact sz j hj
    step as ⟨a, b, _, _, ea, eb⟩
    rw [Audit.deref_val, en] at ea eb
    refine spec_bind (row_at (L.nonces.trans n0) hj ep) fun u hu => spec_bind (S.replay _ _ j q u.deref a b (seedsOf l w j) (keyOf l w j) ht L.onKey
      (mem_olds.1 hj) ep (by rw [Audit.deref_val, ← bytes_length, hu]; exact (n2 j hj).1) (by rw [ea, bytes_take, hd, s0]) s1 s2
      (by rw [eb, bytes_drop, hd, s3]) s4) fun x ⟨H, a1, a2, a3, a4, a5⟩ => ?_
    step as ⟨xs', ex⟩
    refine ⟨_, rfl, ex ▸ List.rel_append J (.cons (fun e u => ⟨H, _, _, a1, (after_nil _).trans (member_eq ..), ?_, fun _ => nofun⟩) .nil)⟩
    rw [Audit.deref_val, hu] at a2
    rw [c.chron.first e u]
    refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, a3, a4, a5⟩ <;> rw [a2] <;> rfl
  · intro it it' xs e J
    simp only [identify.Preparing.identify_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, rfl, by rwa [ls, List.take_length] at J⟩
end Refine.Helped.Coordinator
