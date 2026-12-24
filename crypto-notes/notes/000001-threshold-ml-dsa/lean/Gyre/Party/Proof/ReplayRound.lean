import Gyre.Party.Proof.NamingNotes
import Gyre.Party.Proof.ReplayInv
/-! # Naming: a round keeps the invariant of the replay -/
noncomputable section
namespace Gyre.Party.Naming
open Common Classical
open Gyre.Engine (Plan)
variable {w : World} {c d : Lead} {i : ℕ} {M : Plan Two} {a : Answers} {xs xs' : ℕ → Member} {A : ℕ → Member → Prop} {r : List (ℕ × Option Bytes)}

theorem arranged_heard {b} (h : (i, some b) ∈ arranged c r) : (i, some b) ∈ r := by
  obtain ⟨j, -, e⟩ := List.mem_map.1 h
  obtain ⟨e1, e2⟩ := Prod.mk.inj e
  obtain ⟨y, hy, e⟩ := List.exists_of_findSome?_eq_some (Option.filter_eq_some_iff.1 e2).1
  obtain ⟨y1, y2⟩ := List.mem_filter.1 hy
  rwa [← e1, ← show y.1 = j from of_decide_eq_true y2, ← show y.2 = _ from e]
theorem not_waits (hl : c.locked = false) : ¬ Waits c := fun q => by rw [q.2.1] at hl; cases hl
/-- An answer of an honest member is its reply to the last message. -/
theorem heard_last (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (hs : c.side ≠ .attest) (hl : c.locked = false)
    (hi : i ∈ c.members) (hC : i ∉ w.C) : w.Walk c i (xs i) (xs' i) ∧ ∀ b, (i, b) ∈ (c.sort w.O (arranged c r)).1 →
      (xs' i).seen = c.log.length ∧ w.Good c M i b ∧ w.At c M i (bare (xs' i)) ∧ ∃ u, w.Walk c i (xs i) u ∧ w.Hop c i u b true (xs' i) := by
  have s := sort_at (O := w.O) (c := c) (r := arranged c r) (arranged_fst c r ▸ h.shape.tidy.served) (i := i)
  rcases hr.honest i hC with ⟨e, n⟩ | ⟨b, hb, e, q⟩
  · exact ⟨e ▸ .stay rfl rfl, fun b hb => absurd (n b (arranged_heard (s.answer b hb).1)) (sorted_not_ended c _ _ hb)⟩
  obtain ⟨-, d1, d2, -, d3⟩ := delivered hw h hr.framed hi hC hs hb
  rw [← e] at d1 d2 d3
  refine ⟨d1, fun b hb => ?_⟩
  obtain ⟨s1, s2, s3⟩ := s.answer b hb
  obtain ⟨q1, q2⟩ := q b (arranged_heard s1)
  have := d3 b q1 q2 (not_waits hl)
  rw [World.Heard, s2, if_neg nofun] at this
  obtain ⟨rfl, -⟩ | ⟨t1, t2, t3⟩ := this
  · exact absurd ⟨by simp [length_word], rfl⟩ s3
  obtain ⟨S, p1, -, -, -, p2, -⟩ := d2
  refine ⟨t1, t3 (not_waits hl), p2 _ (t1 ▸ p1), t2.resolve_right fun ⟨m, _, _, _, e, _⟩ => ?_⟩
  have := (h.shape.node (.inl m)).gram
  rw [e, hl] at this; cases this
theorem sorted_notes (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (hs : c.side ≠ .attest) (hl : c.locked = false)
    (l : w.Logged c) (x : w.Extra c) (hi : i ∈ c.members) (hC : i ∉ w.C) (m : w.Mem c i (xs i)) (n : w.Notes c i (xs i).seen) :
    w.Mem c i (xs' i) ∧ ∀ k, 1 ≤ k → ∀ y ∈ recorded (c.sort w.O (arranged c r)).2 k i,
      w.Note c i (xs' i).seen k y ∨ k = 1 ∧ c.log.length = 2 ∧ ∃ b, (i, b) ∈ (c.sort w.O (arranged c r)).1 ∧ b.head? = some 11 := by
  have f := h.shape.tidy.toFirm
  obtain ⟨h1, h2⟩ := heard_last hw h hr hs hl hi hC
  obtain ⟨m1, m2⟩ := m.walk hw l f h.shape.task hr.framed hi hC h1
  refine ⟨m1, fun k hk y hy => ?_⟩
  rcases (sort_at (O := w.O) (c := c) (r := arranged c r) (arranged_fst c r ▸ f.served) (i := i)).notes k with q | ⟨q, b, hb, e⟩
  · exact .inl (n.mono m2 k hk y (q ▸ hy))
  obtain rfl : w.O.digest 24 b = y := Option.some.inj (e.symm.trans hy)
  obtain ⟨t1, t2, -, u, u1, u2⟩ := h2 b hb
  have uk : u.seen = k := by have := u2.2.1; omega
  refine (((m.walk hw l f h.shape.task hr.framed hi hC u1).1.hop hw l f h.shape.task hr.framed hi hC u2).2 rfl).symm.imp
    (fun s => ⟨by omega, fun e o => ?_, fun got k o => ⟨b, uk ▸ s got k o, rfl⟩⟩) fun s => ⟨by omega, by omega, b, hb, s.2⟩
  have := t2.2
  rw [x.three o (by omega)] at this
  exact congrArg _ this
theorem noted_later (n : Noted c d) : Later c d ∧ ∀ k, partsOf d k = partsOf c k :=
  later_of (by simpa [Function.comp_def] using congrArg (List.map fun t => (t.1, t.2.1)) n.log) (by rw [n.rest]) (by rw [n.rest]) (by rw [n.rest])
    (by rw [n.rest]) fun _ => by rw [n.rest]
theorem binds_sorted (h : w.Inv c xs M A) (m : ∀ i ∈ c.members, i ∉ w.C → w.Mem c i (xs i))
    (hb : ∀ j ∈ w.C, ∀ b, (j, some b) ∈ r → c.Bound w.O w.C xs j b) : let s := c.sort w.O (arranged c r)
    (∀ y ∈ s.1, y.1 ∈ w.C → w.Binds c y.1 y.2) ∧ ∀ k i, k + 1 < c.log.length → recorded s.2 k i = recorded c k i := by
  have s (i) := sort_at (O := w.O) (c := c) (r := arranged c r) (arranged_fst c r ▸ h.shape.tidy.served) (i := i)
  refine ⟨fun y hy jC z hz i hi hC => ?_, fun k i hk => ((s i).notes k).resolve_right fun q => by omega⟩
  obtain ⟨b1, b2, b3⟩ := hb _ jC _ (arranged_heard ((s y.1).answer y.2 hy).1) z hz i hi hC
  rw [(m i hi hC).fixed.spare] at b2 b3
  exact ⟨b1, b2, fun _ => b3⟩
section
variable (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (hl : c.locked = false) (l : w.Logged c) (x : w.Extra c)
  (m : ∀ i ∈ c.members, i ∉ w.C → w.Mem c i (xs i) ∧ w.Notes c i (xs i).seen)
include hw h hr hl l x m
theorem aside_tracks (hs : c.side = .none) (hv : c.vouched.1 + 1 = c.log.length)
    (hb : c.mode = .seeds → ∀ j ∈ w.C, ∀ b, (j, some b) ∈ r → c.Bound w.O w.C xs j b) :
    w.Tracks { (c.sort w.O (arranged c r)).2 with held := (c.sort w.O (arranged c r)).1, side := .attest } xs' := by
  have ns : c.side ≠ .attest := by rw [hs]; nofun
  have n := (sorted_by (O := w.O) c (arranged c r)).noted
  have s (i) := sort_at (O := w.O) (c := c) (r := arranged c r) (arranged_fst c r ▸ h.shape.tidy.served) (i := i)
  have bs := fun q => binds_sorted h (fun i hi hC => (m i hi hC).1) (hb q)
  have sn := fun i hi hC => sorted_notes hw h hr ns hl l x hi hC (m i hi hC).1 (m i hi hC).2
  generalize c.sort w.O (arranged c r) = y at n s bs sn
  obtain ⟨lt, p⟩ := noted_later n
  replace lt : Later c { y.2 with held := y.1, side := .attest } := { lt with }
  have len := n.length
  have e := n.rest
  refine .inr (.inr (.inr ⟨l.same lt p, ⟨by rw [e]; exact x.plan, by rw [e]; exact x.vouched, by rw [len, e]; exact x.three,
    by rw [len, e]; exact x.long, fun _ i hi => ?_, fun q _ z hz jC => ?_⟩, fun i hi hC => ?_⟩))
  · obtain ⟨s1, s2⟩ := (s i).lack hi
    rw [arranged_fst, Lead.served, hs] at s2
    have := (of_decide_eq_true (List.mem_filter.1 s2).2).2.2
    rw [Lead.place, lt.batch]
    exact s1.trans (by simpa using this)
  · replace q : c.mode = .seeds := by rw [e] at q; exact q
    have := x.long.2 q
    exact ((bs q).1 z hz jC).later lt this fun i => (bs q).2 2 i (by omega)
  replace hi : i ∈ c.members := lt.members ▸ hi
  obtain ⟨m1, m2⟩ := sn i hi hC
  have ms (k) (_ : k < (xs' i).seen) := msg_parts (c' := { y.2 with held := y.1, side := .attest }) (p k) lt.members i
  exact ⟨m1.later lt ms, fun k hk z hz => ((m2 k hk z hz).resolve_right fun q => x.vouched.1 (by omega)).later lt m1.seen.2 ms⟩
theorem attest_tracks (hs : c.side = .attest) (r') : w.Tracks (c.attested w.O r').2 xs' := by
  obtain ⟨-, -, -, -, -, -, -, t⟩ := h.shape.tidy.live h.shape.live
  obtain ⟨-, -, hv, -⟩ := t (by rw [hs]; nofun)
  unfold Lead.attested
  extract_lets good L y g mend
  obtain ⟨bk, e⟩ : ∃ book, y = { c with book } := List.foldlRecOn (motive := fun y : Lead => ∃ book, y = { c with book }) _ _ ⟨_, rfl⟩ fun z ⟨b, e⟩ _ _ => by
    subst e; split_ifs <;> exact ⟨_, rfl⟩
  split
  · exact .inl rfl
  dsimp only
  set c' : Lead := { y with side := .again, log := y.log.modify y.vouched.1 fun e => { e with own := e.own.mapIdx mend } }
  have lg : c'.log = c.log.modify c.vouched.1 fun e => { e with own := e.own.mapIdx mend } := by simp only [c', e]
  have ent (k) : c'.log[k]? = (c.log[k]?).map fun e => if c.vouched.1 = k then { e with own := e.own.mapIdx mend } else e := by
    rw [lg, List.getElem?_modify]; rfl
  have p (k) (hk : k ≠ c.vouched.1) : partsOf c' k = partsOf c k := by simp only [partsOf, ent, if_neg hk.symm, Option.map_id']
  have len : c'.log.length = c.log.length := by rw [lg, List.length_modify]
  have lt : Later c c' := ⟨by simp only [c', e], by simp only [c', e], by simp only [c', e], by simp only [c', e], len.ge, p 1 x.vouched.1.symm,
    fun _ => by simp only [c', e], fun _ o => p 3 (x.vouched.2 o).symm⟩
  have rc (k i) : recorded c' k i = recorded c k i := by
    rw [recorded, recorded, ent, Lead.place, lt.batch]
    cases c.log[k]? with
    | none => rfl
    | some e => simp only [Option.map_some, Option.bind_some]; split <;> rfl
  have back (k : ℕ) (e' : Entry) (he : c'.log[k]? = some e') : ∃ e : Entry, c.log[k]? = some e ∧ e.common = e'.common := by
    rw [ent] at he
    obtain ⟨e, h1, rfl⟩ := Option.map_eq_some_iff.1 he
    exact ⟨e, h1, by split <;> rfl⟩
  have ob : c'.objections = c.objections := by simp only [c', e]
  refine .inr (.inr (.inr ⟨l.later lt (fun e he => ?_) fun k e he q => ?_, ⟨by simp only [c', e]; exact x.plan, by simp only [c', e]; exact x.vouched,
    by rw [len]; simp only [c', e]; exact x.three, by rw [len]; simp only [c', e]; exact x.long,
    fun _ => by simp only [c', e]; exact x.lack (by rw [hs]; nofun), fun q _ z hz jC => ?_⟩, fun i hi hC => ?_⟩))
  · obtain ⟨k, hk⟩ := List.mem_iff_getElem?.1 he
    obtain ⟨e', h1, h2⟩ := back k e hk
    exact h2 ▸ l.kinds e' (List.mem_of_getElem? h1)
  · obtain ⟨e', h1, h2⟩ := back k e he
    obtain ⟨rfl, o, t⟩ := l.twelve k e' h1 (h2 ▸ q)
    obtain ⟨e'', h3, -, h4⟩ := parts_some (p 3 (x.vouched.2 o).symm) he
    cases h1.symm.trans h3
    unfold mine
    rw [← h2, ← h4, lt.members, ob]
    exact ⟨rfl, o, t⟩
  · replace q : c.mode = .seeds := by simpa only [c', e] using q
    exact (x.held q (by rw [hs]; nofun) z (by simpa only [c', e] using hz) jC).later lt (x.long.2 q) (rc 2)
  replace hi : i ∈ c.members := lt.members ▸ hi
  obtain ⟨m1, m2⟩ := m i hi hC
  obtain ⟨s1, s2⟩ : bare (xs' i) = bare (xs i) ∧ (xs' i).seen = (xs i).seen := by
    rcases hr.honest i hC with ⟨e, -⟩ | ⟨b, hb, e, -⟩ <;> rw [e]
    exacts [⟨rfl, rfl⟩, ⟨(attests h hs hb _).1, (attests h hs hb _).2.1⟩]
  have ms (k) (hk : k < (xs i).seen) : msg c' k i = msg c k i := by
    by_cases q : k = c.vouched.1
    swap; · exact msg_parts (p k q) lt.members i
    have nl : i ∉ c.lacking := fun li => by
      have := ((h.member i hi hC (x.lack (by rw [hs]; nofun) i li)).2.lacks (by rw [hs]; nofun) li).2.2.1 hs; omega
    rw [msg, msg, ent, lt.members]
    cases c.log[k]? with
    | none => rfl
    | some e' =>
      simp only [Option.map_some, if_pos q.symm, Option.elim_some, List.getD_eq_getElem?_getD, List.getElem?_mapIdx]
      cases e'.own[c.members.idxOf i]? with
      | none => rfl
      | some b => simp [mend, e, List.getD_eq_getElem?_getD, List.idxOf_lt_length_of_mem hi, nl]
  exact ⟨(m1.later lt ms).congr s1 s2, fun k hk z hz => s2 ▸ (m2 k hk z (rc k i ▸ hz)).later lt m1.seen.2 ms⟩
theorem handler_tracks (hs : c.side ≠ .attest) (hm : c.mode ≠ .dealing) (t : w.Takes d M a)
    (hd : let s := c.sort w.O (arranged c r)
      if c.side = .again then d = { s.2.name s.2.lacking with held := [], side := .none } ∧ a = s.2.held.merge s.1 fun x y => x.1 < y.1
      else d = s.2 ∧ a = s.1) (fair : (w.dispatch' d a).2.mode = .over ∨ (w.dispatch' d a).2.book.Fair w.C w.x) : w.Tracks (w.dispatch' d a).2 xs' := by
  have n := (sorted_by (O := w.O) c (arranged c r)).noted
  have sn := fun i hi hC => sorted_notes hw h hr hs hl l x hi hC (m i hi hC).1 (m i hi hC).2
  generalize c.sort w.O (arranged c r) = y at n sn hd
  obtain ⟨bk, he, e, sub⟩ : ∃ book held, d = { y.2 with book, held, side := .none } ∧ ∀ z ∈ y.1, z ∈ a := by
    dsimp only at hd
    split at hd <;> obtain ⟨rfl, rfl⟩ := hd
    exacts [⟨_, _, rfl, fun z hz => List.mem_merge.2 (.inr hz)⟩, ⟨_, _, by rw [← t.sorted.side], fun _ => id⟩]
  obtain ⟨lt, p⟩ := noted_later n
  replace lt : Later c d := e ▸ { lt with }
  replace p (k) : partsOf d k = partsOf c k := e ▸ p k
  have len : d.log.length = c.log.length := e ▸ n.length
  have md : d.mode = c.mode := by rw [e, n.rest]
  by_cases q : d.mode = .seeds
  · exact .inl (by unfold World.dispatch' Party.dispatch; rw [q]; rfl)
  have xd : w.Extra d := ⟨by rw [e, n.rest]; exact x.plan, by rw [e, n.rest]; exact x.vouched, by rw [len, e, n.rest]; exact x.three,
    by rw [len, md]; exact x.long, fun q => absurd t.sorted.side q, fun _ q => absurd t.sorted.side q⟩
  rcases dispatch_grows t (by rw [e, n.rest]; exact hl) (md ▸ hm) q xd.long.1 (fun r q => xd.plan (t.task ▸ r) (.inl q)) with g | g | g
  · exact .inl g
  · exact .inr (.inl g)
  refine fair.elim .inl fun fair => grown t (md ▸ hm) (md ▸ h.shape.live) (l.same lt p) xd g fair fun i hi hC => ?_
  obtain ⟨m1, m2⟩ := sn i (lt.members ▸ hi) hC
  have ms (k) (_ : k < (xs' i).seen) := msg_parts (p k) lt.members i
  exact ⟨m1.later lt ms, fun k hk z hz => (m2 k hk z (by rw [e] at hz; exact hz)).imp (·.later lt m1.seen.2 ms)
    fun ⟨q1, q2, b, hb, q3⟩ => ⟨q1, len ▸ q2, b, sub _ hb, q3⟩⟩
end
theorem dealt_tracks (hw : w.Fine) (h : w.Inv c xs M A) (hr : w.Round c xs r xs') (hm : c.mode = .dealing) (t : w.Takes d M a)
    (hd : d = (c.sort w.O (arranged c r)).2 ∧ a = (c.sort w.O (arranged c r)).1) (hs : (d.dealt w.O w.H w.E a).2.Straight w.O w.C) :
    w.Tracks (d.dealt w.O w.H w.E a).2 xs' := by
  have n : Noted c d := hd.1 ▸ (sorted_by (O := w.O) c (arranged c r)).noted
  have md : d.mode = .dealing := by rw [n.rest]; exact hm
  have cs : c.side ≠ .attest := by rw [((h.shape.tidy.live h.shape.live).2.2.2.1.1 hm).2]; nofun
  have heard (i hi hC b) (hb : (i, b) ∈ a) := (heard_last (i := i) hw h hr cs (h.shape.free (by rw [hm]; nofun)) hi hC).2 b (hd.2 ▸ hb)
  have eb : d.batch = c.batch := by rw [n.rest]
  have em : d.members = c.members := by rw [n.rest]
  have f := t.sorted.toFirm
  obtain ⟨w1, w2, w3, w4, w5, -⟩ := t.sorted.stage.1 md
  set g : Answers := a.filter fun x => d.Dealt w.O x.1 x.2 with eg
  set n' := (d.batch.len - 16) * (g.length - d.batch.f)
  set e := (dealers w.O w.E d a).round (d.task.program w.H w.E n' 0 0)
  set body := g.flatMap fun x => cut x.2 1 (d.batch.headerLen + sigBytes)
  set own := g.map fun l => (g.flatMap fun x => d.parcel x.1 x.2 l.1) ++ e.request.bytes
  by_cases q : g.length < d.task.who.T ∨ (d.task.kind = .sign ∧ d.task.fit n' = 0)
  · rw [show d.dealt w.O w.H w.E a = _ from if_pos q]; exact .inl rfl
  by_cases q' : e.request.active.length ≤ 2 * d.batch.f
  · rw [show d.dealt w.O w.H w.E a = _ from (if_neg q).trans (if_pos q')]; exact .inl rfl
  rw [show d.dealt w.O w.H w.E a = e.send (2 :: (putParties (g.map (·.1)) ++ body)) own .running from (if_neg q).trans (if_neg q')] at hs ⊢
  set c' := (e.send (2 :: (putParties (g.map (·.1)) ++ body)) own .running).2
  have D : c'.members = g.map (·.1) := rfl
  have lD : c'.members.length = g.length := List.length_map _
  obtain ⟨e0, he0, h0, -, hB⟩ := f.start
  have lg : d.log = [e0] := by
    obtain ⟨u, hu⟩ := List.length_eq_one_iff.1 w1
    rw [hu] at he0 ⊢; cases he0; rfl
  have lc : c'.log = [e0, ⟨2 :: (putParties (g.map (·.1)) ++ body), own, d.batch.listed.map fun _ => none⟩] := by
    show d.log ++ _ = _; rw [lg]; rfl
  have F : Fit w.O (w.cast d.batch) := fit_of hw (t.task ▸ f.valid) (t.task ▸ hB)
  have gm (y) (hy : y ∈ g) : y ∈ a ∧ d.Dealt w.O y.1 y.2 := ⟨(List.mem_filter.1 hy).1, of_decide_eq_true (List.mem_filter.1 hy).2⟩
  have am : Among c'.members d.members := t.sorted.ans.1.sub (List.filter_sublist.map _)
  have lis (i) (hi : i ∈ c'.members) : i ∈ d.batch.listed := f.members.2 i (am.2 i hi)
  have pl (y) (hy : y ∈ g) (i) (hi : i ∈ d.batch.listed) : (d.parcel y.1 y.2 i).length = d.batch.parcelLen y.1 i := by
    by_cases e : i = y.1
    · simp [Lead.parcel, Batch.parcelLen, e, cut]
    · exact ((gm y hy).2.2.2.2 i hi e).2.2.1
  have each {j} (hj : j ∈ c'.members) : ∃ k, ∃ hk : k < g.length, c'.members.idxOf j = k ∧ g[k].1 = j :=
    ⟨_, lD ▸ List.idxOf_lt_length_of_mem hj, rfl, (List.getElem_map _).symm.trans (List.getElem_idxOf (List.idxOf_lt_length_of_mem hj))⟩
  have eB : c'.batch = d.batch := rfl
  have eH : c'.headers = g.map (cut ·.2 1 d.batch.headerLen) := rfl
  have eS : c'.seals = g.map fun x => d.batch.listed.flatMap fun l => if l = x.1 then zeros sealBytes else (d.parcel x.1 x.2 l).take sealBytes := rfl
  have ob : c'.objections = [] := t.sorted.none (by omega)
  refine .inr (.inr (.inr ⟨⟨⟨_, by rw [lc]; rfl, body, rfl, ?_⟩, fun x hx => ?_, fun k x hx q => ?_, fun j hj hC => ?_, hs⟩,
    ⟨fun r _ => ?_, by rw [show c'.vouched.1 = 0 from w5]; simp, fun o => absurd ob o, ⟨nofun, nofun⟩, fun q => absurd t.sorted.side q,
      fun _ q => absurd t.sorted.side q⟩, fun i hi hC => ?_⟩))
  · rw [lD, eB]; exact length_flat fun y hy => by
      have := (gm y hy).2.2.1
      rw [Lead.parcelAt] at this
      simp only [cut, List.length_take, List.length_drop]; omega
  · rw [lc] at hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl
    · rw [h0]; exact ⟨by decide, fun _ => by decide⟩
    · exact ⟨by simp, fun _ => by simp⟩
  · have := List.mem_of_getElem? hx
    rw [lc] at this
    simp only [List.mem_cons, List.not_mem_nil, or_false] at this
    rcases this with rfl | rfl
    · rw [h0] at q; cases q
    · cases q
  · obtain ⟨k, hk, ek, rfl⟩ := each hj
    have gk := List.getElem_mem hk
    have gd := (t.good _ (gm _ gk).1 hC).2
    rw [md] at gd
    obtain ⟨-, σ, hσ, e1⟩ := gd
    obtain ⟨p1, -, -, p2⟩ := F.dealing (c := d) rfl (lis _ hj) hσ
    rw [← e1] at p1 p2
    rw [ek, eH, eS, eB, List.getD_eq_getElem _ _ (by simpa using hk), List.getD_eq_getElem _ _ (by simpa using hk), List.getElem_map,
      List.getElem_map]
    have tk (l) (hl : l ∈ d.batch.listed) (ne : l ≠ g[k].1) : (d.parcel g[k].1 g[k].2 l).take sealBytes = sealOf w.O (w.cast d.batch) g[k].1 l := by
      rw [p2 l hl, parcelOf, if_neg ne, List.append_assoc, List.take_left' (F.sealed hl)]
    refine ⟨p1, fun l hl ne => ?_, fun i hi ne => ?_⟩
    · have := cut_block (fun l => if l = g[k].1 then zeros sealBytes else (d.parcel g[k].1 g[k].2 l).take sealBytes) [] [] d.batch.listed
        (s := sealBytes) (fun l hl => by
          split
          · simp [zeros]
          · rw [tk l hl ‹_›]; exact F.sealed hl)
        (List.idxOf_lt_length_of_mem hl) (i := d.batch.listed.idxOf l * sealBytes) (zero_add _).symm
      rwa [List.nil_append, List.append_nil, List.getElem_idxOf, if_neg ne, tk l hl ne] at this
    · obtain ⟨k', hk', ek', rfl⟩ := each hi
      rw [Lead.brought, lc, ek, ek', eB]
      simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.elim_some]
      rw [List.getD_eq_getElem _ _ (by simpa [own] using hk'), List.getElem_map, ← p2 _ (lis _ hi)]
      refine cut_flatMap_at _ [] _ g hk ?_ (pl _ gk _ (lis _ hi)).symm
      rw [List.length_nil, zero_add, D, ← List.map_take, List.map_map]
      exact congrArg _ (List.map_congr_left fun y hy => (pl y (List.mem_of_mem_take hy) _ (lis _ hi)).symm)
  · obtain ⟨tg, et⟩ := Option.isSome_iff_exists.1 (f.valid.2.1.2 (t.task ▸ r))
    show ∃ K, d.task.program w.H w.E n' 0 0 = _
    unfold Task.program
    rw [show d.task.kind = _ from t.task ▸ r, et]
    cases d.task.sharing <;> exact ⟨_, rfl⟩
  obtain ⟨k, hk, -, ei⟩ := each hi
  obtain ⟨s1, -, s2, -⟩ := heard i (em ▸ am.2 i hi) hC g[k].2 (by rw [← ei]; exact (gm _ (List.getElem_mem hk)).1)
  rw [← n.length, w1] at s1
  rw [World.At, hm, ← eb] at s2
  obtain ⟨is, ph, sp⟩ := s2
  refine ⟨⟨⟨is.task, is.me, is.link, is.batch, is.spare, fun s q => nomatch ph.symm.trans q⟩, sp, by rw [s1, lc]; simp, fun got _ _ => ?_⟩,
    fun k hk y hy => ?_⟩
  · rw [s1]; exact ⟨.inl ⟨rfl, ⟨is.task.symm, is.me.symm, is.seed.symm, is.batch.symm⟩, _, _, ph, rfl⟩, rfl⟩
  · rw [recorded, lc] at hy
    obtain _ | _ | k := k
    · omega
    · simp only [List.getElem?_cons_succ, List.getElem?_cons_zero, Option.bind_some, List.getD_eq_getElem?_getD, List.getElem?_map] at hy
      cases q : d.batch.listed[c'.place i]? <;> simp [q] at hy
    · cases hy
end Gyre.Party.Naming
