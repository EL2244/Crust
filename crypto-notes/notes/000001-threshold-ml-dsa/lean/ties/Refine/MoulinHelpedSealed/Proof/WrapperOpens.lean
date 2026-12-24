import Refine.MoulinHelpedSealed.Proof.WrapperTask
import Refine.MoulinHelpedSealed.Proof.WrapperReply
import Refine.MoulinHelped.Proof.Committee.Batch
/-! # The wrapper: the first call, and the whole claim on batches -/
noncomputable section
namespace Refine.MoulinHelpedSealed
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinMajority MoulinHelped.Sealed.OnBytes Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped hiding inner
open Refine.Moulin
open MoulinHelped.Sessions (types holding Shares Room Memory)
open Refine.Helped (Tables Rest upper slice storedBytes Laid Formed part Here)
open Moulin.Proof.Box (Ora)
open Refine.Helped.Shut (Place InnerAt Shown shutAfter shutMessage shutView opened)
open Refine.Helped.Prep (sentL loadSent listedSent afterLoad afterListed keepOf passedAt poolAt lockAt)
open MoulinHelped.ByteBlame.Road.Sight (Alike Reads Outs)
open Aeneas.Std.WP
open Refine.HelpedLayer (Among Seated Waits Tested Wrapped Cuts onChannel digest closedBytes Leaves Octets)
variable {G : Setup} {V α : Type}
open Refine.Helped (taskParts ShareIs TaskIs)
theorem piece_flat (f : ℕ → Bytes) (h : ∀ p, (f p).length = 64) : ∀ n p, p < n → HelpedLayer.piece 64 p ((List.range n).flatMap f) = f p
  | n + 1, p, hp => by
    have l (m : ℕ) : ((List.range m).flatMap f).length = 64 * m := by
      simp only [List.length_flatMap, h, List.map_const', List.length_range, List.sum_replicate, smul_eq_mul]; omega
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton, HelpedLayer.piece]
    rcases Nat.lt_succ_iff_lt_or_eq.1 hp with c | rfl
    · rw [List.drop_append_of_le_length (by rw [l]; omega), List.take_append_of_le_length (by rw [List.length_drop, l]; omega)]
      exact piece_flat f h n p c
    · rw [List.drop_left' (l p), List.take_of_length_le (h p).le]
namespace Fixed
variable {F : Fixed G V} {ReadyAt : moulin_helped.deposit.Ready → (ℕ → Option (Option Going)) → Proc G → Prop} {S : Finset (Party G)} {key : KeyInfo} {K : Size} {v : Vals}
/-- The pair keys as the stored share lists them. -/
def listedKey (F : Fixed G V) (j : Party G) : Dig := if j = F.i then 0 else F.store.2.1 j
theorem record_key (g : F.Good) (hi : F.In F.i) {j} (hj : F.In j) : (record F.N F.i F.store key v).keys (G.point j) = List.ofFn (F.listedKey j) := by
  have inj := (g.suits.laid.ok.2 F.N.home).1.injOn
  simp only [record, listedKey]
  by_cases c : j = F.i
  · rw [if_pos (by rw [c]), if_pos c]; rfl
  · have : (G.members F.N.home).filter (G.point · = G.point j) = {j} := by
      ext k; simp only [mem_filter, mem_singleton]; exact ⟨fun ⟨m, q⟩ => inj m hj q, fun q => by subst q; exact ⟨hj, rfl⟩⟩
    rw [if_neg fun u => c (inj hj hi u), if_neg c, this, min_singleton]; rfl
theorem point_le (g : F.Good) {j} (hj : F.In j) : 1 ≤ G.point j ∧ G.point j ≤ #(G.members F.N.home) :=
  mem_Icc.1 (g.suits.laid.dense _ ▸ mem_image_of_mem _ hj)
theorem batched {R : HelpedLayer.Reading G} (hR : R.number = G.point) {c : group.Group} (h : Helped.GroupIs c (.batch S key K : MoulinHelped.Task G)) :
    HelpedLayer.Batched R c (S.sort (· ≤ ·)) ((Task.batch S key K : MoulinHelped.Task G).holders.sort (· ≤ ·)) := by
  have pl : Helped.partyList (.batch S key K : MoulinHelped.Task G) = S.sort (· ≤ ·) := by simp [Helped.partyList, Task.partyList, Task.receiverList, Task.receivers, Task.parties]
  refine ⟨⟨by simpa using (Finset.sortedLT_sort S).pairwise, by have := h.sound.size_le; rw [pl] at this; simpa using this, h.old, ⟨h.new, h.joining.trans (by
    simp [Task.receiverList, Task.receivers])⟩, fun _ _ => by rw [hR], nofun⟩, by rw [h.kind, Helped.kindOf]; split <;> nofun, ?_,
    (Finset.sortedLT_sort _).pairwise, fun z => by rw [holders_plain (h.k.symm.trans z)]; rfl⟩
  have := congrArg (List.map fun x => (S.sort (· ≤ ·))[x]?) h.holders
  rw [nats, List.map_map, Helped.placesOf, List.map_map] at this
  refine this.trans (List.map_congr_left fun j m => ?_)
  have := Helped.party_at (t := .batch S key K) (j := j) (by rw [pl]; exact (mem_sort _).2 (holders_in _ ((mem_sort _).1 m)))
  rwa [pl] at this
/-- The code on the task c of the model's task: it starts as the process does, or refuses a party outside the task. -/
theorem starts (g : F.Good) (I : Helped.Shut.InnerClaim G F.X) (m : (F.i, key, v) ∈ F.store.1) {share : committee.Share}
    (hs : ShareIs F.X share F.i key F.N.committee (record F.N F.i F.store key v)) {c : committee.Task}
    (hc : TaskIs c (.batch S key K : MoulinHelped.Task G) (taskParts F.X F.N.committee [] (F.N.name key) (.batch S key K : MoulinHelped.Task G)))
    {x : sealed.Source} {period : Fin (2 ^ 64)} {seed : Dig} (hx : HelpedLayer.SourceIs x F.store.2.2 (period, seed))
    (sh : F.i ∈ S → Sessions.share F.store.1 (.batch S key K) F.i = some v) :
    let u : Source := (period + 2 ^ 64 * (if K.slots = 0 then 2 else 4), seed)
    spec (sealed.party.Prepare.start_on (X := F.X.ext) (Helped.either F.X) share c x) fun r => if F.i ∈ S then ∃ s y, r = .Ok (s, y) ∧ bytes y.val = List.ofFn (F.asks (.nonce u)) ∧
      F.BatchAt s { t := .batch S key K, source := u, nonce := F.asks (.nonce u)
                    parts := taskParts F.X F.N.committee [] (F.N.name key) (.batch S key K : MoulinHelped.Task G) ++ [text "sealed"] } else r = .Err .Task := by
  intro u
  have hi : F.In F.i := (g.own _ m rfl).2
  have home : key.committee = F.N.home := g.home _ m
  have ok := hc.group.sound.task
  have sub : ∀ j ∈ S, F.In j := fun j hj => by have := ok.1 hj; rwa [show (Task.batch S key K : MoulinHelped.Task G).committee = F.N.home from home] at this
  obtain ⟨k, hk⟩ : ∃ k, k = if K.slots = 0 then 2 else 4 := ⟨_, rfl⟩
  have k256 : k < 256 := by rw [hk]; split <;> omega
  have eu : u = (period.val + 2 ^ 64 * k, seed) := by rw [hk]
  have C := claims g (F.reading [.ofNat 256 k, 0] (fun _ => []) (fun _ _ => []) []) F.i F.listedKey F.store.2.2
  have pur : [Fin.ofNat 256 k, 0] = [HelpedLayer.kindByte c.group.kind, 0] := by rw [hc.group.kind, hk, Helped.kindOf]; split <;> rfl
  have pt := point_le g hi
  obtain ⟨ek, eek, bek⟩ := spec_imp_exists ((hs.shared.2.1.indexed g.suits.laid).key_spec share.index (by rw [hs.index]; omega) (by rw [hs.index, home]; omega))
  rw [hs.index] at bek
  obtain ⟨c', ec', h1, h2⟩ := spec_imp_exists (C.layer.marks c (by
    have := congrArg List.length hc.bytes; have := hc.count.2; simp only [owned, List.length_map] at *; omega))
  obtain ⟨drawn, -, hd⟩ := spec_imp_exists (C.layer.draw x _ c.group.kind false ek hx bek pur)
  have hd' : bytes (show Octets from drawn).val = List.ofFn (F.asks (.nonce u)) ++ List.ofFn (F.secret u) := by
    rw [hd, eu]; exact read_drawn hi period.2 k256
  obtain ⟨q, eq, cq⟩ := spec_imp_exists (I.start share F.i key _ _ S K c c' drawn _ _ hs (if_pos rfl) hc (by rw [h1]) (h2.trans (by rw [hc.bytes]; rfl)) hd' (by simp) (by simp))
  obtain ⟨r, er, cr⟩ := spec_imp_exists ((C.batch _ (Helped.either F.X)).1.start share c x _ ek c' drawn q hx eek bek pur ec' hd eq)
  refine Eq.mpr (congrArg (spec · _) er) ((spec_ok _).2 ?_)
  split
  swap
  · next n => obtain rfl := (if_neg n).mp cq; exact cr
  next mem =>
  replace sh := sh mem
  obtain ⟨p, y, rfl, ey, n⟩ := (if_pos mem).mp cq
  obtain ⟨z, rfl, rfl, -, -⟩ := cr
  obtain ⟨-, am, rd, du, so⟩ := HelpedLayer.seats_claim (R := F.reading [.ofNat 256 k, 0] (fun _ => []) (fun _ _ => []) []) (keys := F.listedKey) _ _ share c x _ (S.sort (· ≤ ·)) _ ek z y (batched rfl hc.group)
    ⟨(mem_sort _).2 mem, hs.index, fun j hj e => (g.suits.laid.ok.2 _).1.injOn (sub j ((mem_sort _).1 hj)) hi e, fun j hj => by
      have := point_le g (sub j ((mem_sort _).1 hj))
      refine ⟨this.1, ?_⟩
      rw [show bytes (show Octets from share.pair_keys).val = _ from hs.keys, piece_flat _ (fun _ => record_sized ..) _ _ (by rw [home]; omega),
        Nat.sub_add_cancel this.1, record_key g hi (sub j ((mem_sort _).1 hj))]⟩ hx eek bek pur er
  refine ⟨z, y, rfl, ey, ⟨⟨F.listedKey, fun j _ c => if_neg c, seats am rfl⟩, rd, fun z => (z rfl).elim, du, so, by
      rw [I.keeps.1 _ _ _ _ _ eq, h2, hc.bytes]; exact Helped.Shut.lists_parts g.suits.laid.ok ok⟩, key, v, _, _, n,
    ⟨S, K, rfl⟩, ⟨ok, rfl, mem, by rw [sh]; rfl⟩, home, sh, rfl, rfl, fun j hj c => (if_neg c).trans ((record_key (key := key) (v := v) g hi (sub j hj)).trans (by rw [listedKey, if_neg c])), if_pos rfl, nofun, fun _ => rfl,
    rfl, fun _ => rfl, rfl, rfl, ?_, fun q hq => ?_, by simp, by have := hc.count.2; simp only [List.length_append, List.length_singleton]; omega, rfl⟩
  · have := period.2; show u.1 < _; rw [eu]; dsimp only; omega
  · rcases List.mem_append.1 hq with hq | hq
    · have := hc.short q hq; omega
    · rw [List.mem_singleton.1 hq]; decide
theorem batch_opens (g : F.Good) (I : Helped.Shut.InnerClaim G F.X) : F.Opens F.BatchAt ReadyAt := by
  intro d d' p task period seed hl mi
  have fr : d'.procs p = none ↔ d.procs p = none := by have := mi.2 p; generalize d.procs p = a at *; generalize d'.procs p = b at *; cases this <;> simp
  have no (h : opens F.N F.X F.i F.store d p task period seed = some ((.nothing, none), d)) (c : d'.procs p = none → ∀ S key K,
      (F.store.1.map (·.2.1)).find? (F.N.name · = part task 5) = some key → F.Takes task S key K → F.i ∈ S →
        F.store.1.find? (fun y => y.1 = F.i ∧ y.2.1 = key) = none) :
      ∃ w, opens F.N F.X F.i F.store d p task period seed = some w ∧ w.1 = (F.runs (d'.step F.i F.D F.store.1 (.inr (Hop.eval F.octet
        (F.N.order (F.store.1.map (·.2.1)) (.open p task period seed)))))).1 ∧ Mirrors F.BatchAt ReadyAt w.2 (F.runs (d'.step F.i F.D F.store.1 (.inr (Hop.eval F.octet
        (F.N.order (F.store.1.map (·.2.1)) (.open p task period seed)))))).2 := by rw [refuses d' p period seed c]; exact ⟨_, h, rfl, mi⟩
  rcases ep : d.procs p with _ | e
  swap; · exact no (by simp only [opens, ep]) fun c => by rw [fr.1 c] at ep; cases ep
  rcases ek : (F.store.1.map (·.2.1)).find? (F.N.name · = part task 5) with _ | key
  · exact no (by simp only [opens, ep, ek, Option.bind_none]) fun _ _ _ _ c => by rw [ek] at c; cases c
  rcases ev : F.store.1.find? (fun y => y.1 = F.i ∧ y.2.1 = key) with _ | ⟨j, key', v⟩
  · exact no (by simp only [opens, ep, ek, ev, Option.bind_some]) fun _ _ _ _ c _ _ => by rw [ek] at c; cases c; exact ev
  obtain ⟨rfl, rfl⟩ : j = F.i ∧ key' = key := by simpa using List.find?_some ev
  have m := List.mem_of_find?_eq_some ev
  obtain ⟨share, es, hs⟩ := loads G V F g _ v m
  have C := claims g (F.reading [] (fun _ => []) (fun _ _ => []) []) F.i F.listedKey F.store.2.2
  obtain ⟨x, ex, hx⟩ := spec_imp_exists (C.layer.source (arr _ seed) (arr _ F.store.2.2) ⟨BitVec.ofFin period⟩)
  rw [show digest (arr 64#usize seed) = seed from fixed_arr 64#usize _, show digest (arr 64#usize F.store.2.2) = F.store.2.2 from fixed_arr 64#usize _] at hx
  have hb := slice_bytes hl g.suits.wide
  obtain ⟨_, ew, hw⟩ := spec_imp_exists (Helped.Own.whole_spec share (Helped.Own.ShareIs.whole F.X g.suits.laid hs).2)
  obtain rfl := hw.2 (Helped.Own.ShareIs.whole F.X g.suits.laid hs).1
  have code {r} (q : moulin_helped.sealed.Prepare.start (X := F.X.ext) share (slice task) x = .ok r) : opens F.N F.X F.i F.store d p task period seed =
      match r with
      | .Ok (s, m) => if m.val.length ≠ 64 then none else ((decodeParts task).bind (F.N.task (F.store.1.map (·.2.1)))).map fun t =>
          ((.nonce (block 64 (bytes m.val) 0), none), { d with procs := update d.procs p (some ⟨t, none, 0, .batch s⟩) })
      | .Err _ => some ((.nothing, none), d) := by
    simp only [opens, ep, ek, ev, Option.bind_some]
    rw [after_ok es]; dsimp only; rw [after_ok ex, after_ok q]; rcases r with ⟨_, _⟩ | _ <;> rfl
  by_cases sf : encode [text "sealed"] <:+ task
  swap
  · have q : moulin_helped.sealed.Prepare.start (X := F.X.ext) share (slice task) x = .ok (.Err .Task) := by
      unfold moulin_helped.sealed.Prepare.start; rw [ew, HelpedLayer.task_err C.layer (by rwa [hb])]
      simp only [bind_tc_ok, HelpedLayer.alive, HelpedLayer.go_on, HelpedLayer.go_off, HelpedLayer.go_back]
    exact no (code q) fun _ _ _ _ _ t => (sf ⟨_, (t.2.trans (encode_append ..)).symm⟩).elim
  obtain ⟨inner, ei⟩ := sf
  have li : inner.length < 2 ^ 60 := by rw [← ei, List.length_append] at hl; omega
  have hn := slice_bytes li g.suits.wide
  obtain ⟨o, eo, yes, some'⟩ := spec_imp_exists (Helped.Own.read_batch_spec F.X g.suits.wide g.suits.laid hs.shared (slice inner))
  have q {r} (u : o.elim (.ok (.Err .Task)) (fun t => sealed.party.Prepare.start_on (X := F.X.ext) (Helped.either F.X) share t x) = .ok r) :
      moulin_helped.sealed.Prepare.start (X := F.X.ext) share (slice task) x = .ok r := by
    unfold moulin_helped.sealed.Prepare.start
    rw [ew, HelpedLayer.task_ok C.layer (inner := slice inner) (by rw [hb, hn, ei])]
    simp only [bind_tc_ok, HelpedLayer.alive, HelpedLayer.go_on, eo]
    cases o with
    | none => exact u
    | some t =>
      dsimp only [Option.elim] at u ⊢
      rw [u]; rcases r with ⟨_, _⟩ | _ <;> simp only [bind_tc_ok, Aeneas.Std.uncurry_apply_pair, HelpedLayer.go_on, HelpedLayer.go_off, HelpedLayer.go_back]
  rw [hn] at yes some'
  have back {S K} (t : F.Takes task S key' K) : inner = encode (taskParts F.X F.N.committee [] (F.N.name key') (.batch S key' K : MoulinHelped.Task G)) :=
    List.append_cancel_right (ei.trans (t.2.trans (encode_append ..)))
  cases o with
  | none => exact no (code (q rfl)) fun _ S _ K c t => by rw [ek] at c; cases c; obtain ⟨_, c, -⟩ := yes S K ⟨t.1, back t⟩; cases c
  | some c =>
    obtain ⟨S, K, ok, e⟩ := some' rfl
    obtain ⟨_, ⟨⟩, hc⟩ := yes S K ⟨ok, e⟩
    have t : F.Takes task S key' K := ⟨ok, by rw [encode_append, ← ei]; exact congrArg (· ++ _) e⟩
    obtain ⟨dc, tk, od⟩ := t.order g hl ek p period seed
    by_cases mem : F.i ∈ S
    · have sh : Sessions.share F.store.1 (.batch S key' K) F.i = some v := by
        simp only [Sessions.share, State.share]; rw [ev]; exact if_pos mem
      obtain ⟨r, er, cr⟩ := spec_imp_exists (starts g I m hs hc hx fun _ => sh)
      obtain ⟨s, y, rfl, ey, at'⟩ := (if_pos mem).mp cr
      dsimp only
      rw [code (q er), od, runs_start, if_pos ⟨fr.2 ep, ⟨ok, rfl, mem, by rw [sh]; rfl⟩, tk⟩]
      dsimp only
      rw [if_neg (not_not.2 (by rw [← bytes_length, ey, List.length_ofFn])), dc, Option.bind_some, tk]
      refine ⟨_, rfl, congrArg (fun u => (Word.nonce u, none)) (List.ofFn_injective ((ofFn_block (by rw [ey]; simp)).trans ey)), mi.1, fun p' => ?_⟩
      by_cases c : p' = p
      · subst c; simp only [update_self]; exact .some ⟨rfl, rfl, rfl, at'⟩
      · simp only [update_of_ne c]; exact mi.2 p'
    · obtain ⟨r, er, cr⟩ := spec_imp_exists (starts g I m hs hc hx fun c => (mem c).elim)
      obtain rfl := (if_neg mem).mp cr
      refine no (code (q er)) fun _ S' _ K' c t' mem' => ?_
      rw [ek] at c; cases c
      obtain ⟨dc', tk', -⟩ := t'.order g hl ek p period seed
      rw [← Option.some.inj (dc.symm.trans dc'), tk] at tk'
      cases tk'; exact (mem mem').elim
end Fixed
/-- Batches, from the claims on the inner batch and on replies. -/
theorem batchPart (I : Helped.Shut.Inner) (R : ∀ (G : Setup) (V : Type) (F : Fixed G V), F.Good → F.Replies) : BatchPart := fun G V F g ReadyAt rd => by
  have I := I G F.X g.suits.laid g.suits.wide
  refine ⟨F.BatchAt, Fixed.batch_opens g I, fun d p e s a y sh ep st S => ?_⟩
  obtain ⟨o, key, v, H, pl, n, h⟩ : F.BatchAt s a := by have := S.2.2.2; rwa [st] at this
  cases y with
  | reply y => exact Fixed.batch_reply g I S st o h (R G V F g) n sh rd
  | handed y => exact Fixed.batch_handed g S st o h sh
  | stop => exact Fixed.batch_stop g I S st o n h
  | sign k y => rw [Fixed.batch_sign h]; simp only [feeds, st]; exact Fixed.agrees_none h.stands.2.2.1 ep S
  | online k y => rw [Fixed.batch_online h]; simp only [feeds, st]; exact Fixed.agrees_none h.stands.2.2.1 ep S
end Refine.MoulinHelpedSealed
