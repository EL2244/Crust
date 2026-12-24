import Refine.Seed.Proof.Session.Posts
import Refine.Seed.Proof.Log

/-! # count.rs, read as functions of lists

The calls into deal.rs enter as premises, so the lemmas serve any frame. -/

namespace Refine.Seed.Session.Proof

open Aeneas Aeneas.Std Aeneas.Std.WP varve Refine.Seed Refine.Seed.Session Classical
open Refine.Seed.Proof Rust Result ControlFlow
open Refine.Seed.Log (Message bytesOf)
open Refine.Seed.Log.Proof (nats_bytes)

/-! ## Posts by sender -/

/-- What count.rs reads of the posts: they are few, their ranges lie in the delivery, and x holds each sender's post. -/
structure Came (ps : Slice log.Post) (b : Slice U8) (x : F → Option Message) : Prop where
  few : ps.val.length ≤ 256
  inside : ∀ p ∈ ps.val, Within b.val p.body ∧ ∀ s ∈ p.part, Within b.val s
  find : ∀ j : U16, j.val < 256 → log.by ps j ⦃ o => match o with
    | none => x j.val = none
    | some i => ∃ hi : i.val < ps.val.length, ps.val[i.val].sender = j ∧ x j.val = some (msgOf b.val ps.val[i.val]) ⦄

theorem Reads.came [varve.Ext] {H st run step keys b x} {ps : Slice log.Post} (h : Reads H st run step keys b ps.val x)
    (hn : st.n.val ≤ 128) : Came ps b x :=
  ⟨(h.length hn).trans (by omega), fun p hp => ⟨(h.within p hp).1, (h.within p hp).2.2⟩,
    fun j hj => h.by_spec hn ps rfl j (by omega)⟩

theorem cut_body {b : Slice U8} {s : log.Span} {x : Slice U8} (e : x.val = List.slice s.«from».val s.«to».val b.val) :
    nats x.val = spanOf b.val s := by rw [e, span_slice]

/-! ## Holding a dealer's post -/

/-- A held post as values, in the order of Holds: dealer, id, digests of the parts, sums, points, goods, complainers. -/
abbrev HeldV := ℕ × Dig × List Dig × List (List ℕ) × Option (List (List ℕ)) × ℕ × List ℕ
def sharesV (s : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16))) : List (List ℕ) := s.val.map (words ·.val)
def heldV (x : count.Held) : HeldV := (x.dealer.val, dig x.id, x.parts.val.map dig, x.sums.val.map words,
  x.shares.map (·.val.map (words ·.val)), x.passed.val, words x.complaints)

/-- Party j's post, if it names n parts and its body gives sums. -/
def holdV (n : ℕ) (sm : List ℕ → Option (List (List ℕ))) (x : F → Option Message) (j : ℕ) : Option HeldV :=
  (x j).bind fun y => if y.parts.length = n then (sm y.body).map fun s => (j, y.id, y.parts, s, none, 0, []) else none

theorem parts_clone (v : alloc.vec.Vec (Array U8 48#usize)) :
    alloc.vec.CloneVec.clone (core.clone.CloneArray 48#usize core.clone.CloneU8) v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := (core.clone.CloneArray 48#usize core.clone.CloneU8).clone)
    (s := v.slice) fun x _ => array_clone x)
  simp [alloc.vec.CloneVec.clone, e, ← h]

theorem hold_spec (fr : deal.Frame) (j : U16) (ps : Slice log.Post) (b : Slice U8) {xs : F → Option Message} (h : Came ps b xs)
    (hj : j.val < 256) (sm : List ℕ → Option (List (List ℕ)))
    (hsm : ∀ s : Slice U8, fr.sums s ⦃ r => r.map (·.val.map words) = sm (nats s.val) ⦄) :
    count.hold fr j ps b ⦃ o => o.map heldV = holdV fr.n.val sm xs j.val ⦄ := by
  unfold count.hold holdV
  apply spec_bind (h.find j hj)
  rintro (_ | i) ho
  · simp only at ho
    simp [ho]
  obtain ⟨hi, -, e⟩ := ho
  simp only [branch_some, bind_tc_ok, e, Option.bind_some, msgOf, List.length_map]
  step as ⟨p, hp⟩
  rw [← hp]
  obtain ⟨⟨w1, w2⟩, -⟩ := h.inside p (hp ▸ List.getElem_mem hi)
  split
  · rw [if_neg (by scalar_tac)]; simp
  rw [if_pos (by scalar_tac)]
  step as ⟨s, hs, _⟩
  apply spec_bind (hsm s)
  rintro (_ | v) hv
  · rw [← cut_body hs, ← hv]; simp
  · rw [← cut_body hs, ← hv]
    simp [parts_clone, heldV, words, nats]

theorem part_of_spec (ps : Slice log.Post) (b : Slice U8) {xs : F → Option Message} (h : Came ps b xs) (j : U16) (hj : j.val < 256) :
    count.part_of ps j ⦃ o => (∀ s ∈ o, Within b.val s) ∧
      o.map (fun s => spanOf b.val s) = (xs j.val).bind (·.part) ⦄ := by
  unfold count.part_of
  apply spec_bind (h.find j hj)
  rintro (_ | i) ho
  · simp only at ho
    simp [ho]
  obtain ⟨hi, -, e⟩ := ho
  simp only [branch_some, bind_tc_ok, e, Option.bind_some, msgOf]
  step as ⟨p, hp⟩
  rw [← hp]
  exact ⟨(h.inside p (hp ▸ List.getElem_mem hi)).2, rfl⟩

/-! ## The statement -/

def withShares (h : HeldV) (s : Option (List (List ℕ))) : HeldV := (h.1, h.2.1, h.2.2.1, h.2.2.2.1, s, h.2.2.2.2.2)
/-- Dealer j's held post and the verdict on it: the member's own post with its own points, nothing if no part came, and
else good or a complaint as rc gives points from the part or not. -/
def receivedV (n me : ℕ) (own : List (List ℕ)) (sm : List ℕ → Option (List (List ℕ)))
    (rc : HeldV → List ℕ → Option (List (List ℕ))) (x : F → Option Message) (j : ℕ) : Option (HeldV × ℕ) :=
  (holdV n sm x j).map fun h => if j = me then (withShares h (some own), 1) else
    match (x j).bind (·.part) with
    | none => (h, 0)
    | some p => (withShares h (rc h p), if (rc h p).isSome then 1 else 2)
/-- The 49 bytes of a statement on one dealer. -/
def entryV : Option (HeldV × ℕ) → List ℕ
  | none => 0 :: List.replicate 48 0
  | some (h, v) => v :: if v = 0 then List.replicate 48 0 else bytesOf h.2.1

theorem entryV_length (r : Option (HeldV × ℕ)) : (entryV r).length = 49 := by
  rcases r with _ | ⟨h, v⟩
  · simp [entryV]
  · simp only [entryV]; split <;> simp [bytesOf]

theorem holdV_some {n sm x j h} (e : holdV n sm x j = some h) : h.1 = j ∧ h.2.2.2.2 = (none, 0, []) := by
  unfold holdV at e
  obtain ⟨y, -, e⟩ := Option.bind_eq_some_iff.1 e
  split at e
  · obtain ⟨s, -, rfl⟩ := Option.map_eq_some_iff.1 e; exact ⟨rfl, rfl⟩
  · cases e

theorem receive_spec [varve.Ext] (fr : deal.Frame) (me : U16) (dk : Slice U8)
    (own : alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16))) (ps : Slice log.Post) (b : Slice U8)
    {xs : F → Option Message} (h : Came ps b xs) (hm : ∀ j ∈ fr.members.val, j.val < 256) (hn : fr.members.val.Nodup)
    (sm : List ℕ → Option (List (List ℕ))) (rc : HeldV → List ℕ → Option (List (List ℕ)))
    (hsm : ∀ s : Slice U8, fr.sums s ⦃ r => r.map (·.val.map words) = sm (nats s.val) ⦄)
    (hrc : ∀ (x : count.Held) (s : Slice U8), x.dealer ∈ fr.members.val → x.dealer ≠ me →
      holdV fr.n.val sm xs x.dealer.val = some (heldV x) →
      (xs x.dealer.val).bind (·.part) = some (nats s.val) →
      fr.receive x.dealer me x.parts.deref x.sums.deref dk s ⦃ r => r.map sharesV = rc (heldV x) (nats s.val) ⦄) :
    count.receive fr me dk own ps b ⦃ r =>
      let R := receivedV fr.n.val me.val (sharesV own) sm rc xs
      r.1.val.map heldV = (nats fr.members.val).filterMap (fun j => (R j).map (·.1)) ∧
      nats r.2.val = (nats fr.members.val).flatMap fun j => entryV (R j) ⦄ := by
  have hl : fr.members.val.length ≤ 256 := by
    have hn' : (fr.members.val.map (·.val)).Nodup := hn.map fun _ _ => UScalar.eq_of_val_eq
    have := (List.toFinset_card_of_nodup hn').symm.trans_le (Finset.card_le_card (t := Finset.range 256) fun x hx => by
      obtain ⟨p, hp, rfl⟩ := List.mem_map.1 (List.mem_toFinset.1 hx)
      exact Finset.mem_range.2 (hm p hp))
    simpa using this
  have big := usize_big
  unfold count.receive count.receive_loop
  dsimp only
  generalize hR : receivedV fr.n.val me.val (sharesV own) sm rc xs = R
  refine range_loop _ fr.members.val.length (fun k (s : alloc.vec.Vec count.Held × alloc.vec.Vec U8 ×
      Option (alloc.vec.Vec (zeroize.Zeroizing (alloc.vec.Vec U16)))) =>
    s.1.val.map heldV = ((nats fr.members.val).take k).filterMap (fun j => (R j).map (·.1)) ∧
    nats s.2.1.val = ((nats fr.members.val).take k).flatMap (fun j => entryV (R j)) ∧
    s.1.val.length ≤ k ∧ s.2.1.val.length = 49 * k ∧ (me ∉ fr.members.val.take k → s.2.2 = some own)) _ _ _
    (by simp) (by simp) ⟨by simp, by simp [nats], by simp, by simp, fun _ => rfl⟩ ?_ ?_
  · rintro k it it' ⟨held, stm, ow⟩ hk e ⟨h1, h2, h3, h4, h5⟩
    dsimp only at h1 h2 h3 h4 h5 ⊢
    unfold count.receive_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    have jm : j ∈ fr.members.val := hj ▸ List.getElem_mem hk
    apply spec_bind (hold_spec fr j ps b h (hm j jm) sm hsm)
    intro o ho
    have tk : (nats fr.members.val).take (k.val + 1) = (nats fr.members.val).take k.val ++ [j.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [nats] using hk)]; simp [nats, hj]
    have tk' : fr.members.val.take (k.val + 1) = fr.members.val.take k.val ++ [j] := by
      rw [List.take_add_one, List.getElem?_eq_getElem hk, hj]; rfl
    apply spec_bind (Pₘ := fun z => z.2.2.1 = it' ∧ z.1.val.map heldV = held.val.map heldV ++ ((R j.val).map (·.1)).toList ∧
      z.2.2.2.1.val :: nats z.2.2.2.2.val = entryV (R j.val) ∧ z.1.val.length ≤ k.val + 1 ∧ (j ≠ me → z.2.1 = ow))
    · cases o with
      | none =>
        have : R j.val = none := by rw [← hR, receivedV, ← ho]; rfl
        simp only [spec_ok, this, entryV, count.NOTHING]
        exact ⟨trivial, by simp, by simp [nats], by omega, fun _ => trivial⟩
      | some x =>
        obtain ⟨d, -⟩ := holdV_some ho.symm
        have d : x.dealer = j := UScalar.eq_of_val_eq d
        dsimp only
        apply spec_bind (Pₘ := fun z => z.2.1 = it' ∧ R j.val = some (heldV { x with shares := z.2.2.2 }, z.2.2.1.val) ∧
          (j ≠ me → z.1 = ow))
        · split
          · rename_i c
            rw [d] at c
            have : ow = some own := h5 fun hx => by
              have := List.nodup_append.1 (tk' ▸ hn.sublist (List.take_sublist (k.val + 1) _))
              exact this.2.2 me hx j (by simp) c.symm
            subst this
            simp only [spec_ok, count.GOOD]
            refine ⟨trivial, ?_, fun n => absurd c n⟩
            rw [← hR, receivedV, ← ho, Option.map_some, Option.map_some, if_pos (by rw [c])]; rfl
          · rename_i c
            apply spec_bind (part_of_spec ps b h x.dealer (d ▸ hm j jm))
            rintro (_ | s) ⟨w, hp⟩
            · simp only [bind_tc_ok, count.NOTHING]
              refine ⟨rfl, ?_, fun _ => rfl⟩
              rw [← hR, receivedV, ← ho, Option.map_some, Option.map_some, if_neg (fun e => c (d.trans (UScalar.eq_of_val_eq e))), ← d, ← hp]
              rfl
            · obtain ⟨w1, w2⟩ := w s rfl
              dsimp only
              step as ⟨t, ht, _⟩
              have hp' : (xs x.dealer.val).bind (·.part) = some (nats t.val) := by
                rw [← hp, cut_body ht]; rfl
              apply spec_bind (hrc x t (d ▸ jm) c (by rw [d, ← ho]; rfl) hp')
              intro o5 h5
              have : R j.val = some (heldV { x with shares := o5 }, if o5.isSome then 1 else 2) := by
                rw [← hR, receivedV, ← ho, Option.map_some, Option.map_some, if_neg (fun e => c (d.trans (UScalar.eq_of_val_eq e))), ← d, hp']
                dsimp only
                rw [← h5]
                cases o5 <;> rfl
              cases o5 <;> simp [this, count.GOOD, count.COMPLAINT]
        rintro ⟨o2, r, v, sh⟩ ⟨rfl, e2, e3⟩
        dsimp only at e2 e3 ⊢
        apply spec_bind (Pₘ := fun a => nats a.val = if v.val = 0 then List.replicate 48 0 else bytesOf (dig x.id))
        · unfold count.NOTHING
          split
          · rw [if_neg (by scalar_tac), bytesOf_dig]; simp
          · rw [if_pos (by scalar_tac)]; simp [nats]
        intro a ha
        step as ⟨hv, hhv⟩
        rw [e2, hhv, ha]
        exact ⟨by simp, rfl, by simp; omega, e3⟩
    rintro ⟨hd, o1, it2, v, a⟩ ⟨rfl, e1, e2, e3, e4⟩
    dsimp only at e1 e2 e3 e4 ⊢
    step as ⟨s1, hs1⟩
    simp only [lift, bind_tc_ok]
    apply spec_bind (extend_spec s1 _ (by rw [hs1, to_slice_val]; simp; omega))
    intro s2 hs2
    refine ⟨_, rfl, ?_, ?_, e3, ?_, fun n => ?_⟩
    · rw [e1, h1, tk, List.filterMap_append, List.filterMap_cons]; cases R j.val <;> rfl
    · rw [hs2, hs1, tk, List.flatMap_append, ← h2, to_slice_val, List.flatMap_singleton, ← e2]; simp [nats]
    · rw [hs2, hs1, to_slice_val]; simp; omega
    · rw [tk', List.mem_append, not_or] at n
      exact (e4 fun c => n.2 (by simp [c])).trans (h5 n.1)
  · rintro it ⟨held, stm, ow⟩ e ⟨h1, h2, -⟩
    unfold count.receive_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats])] at h1 h2
    exact ⟨_, rfl, h1, h2⟩

/-! ## The tally -/

/-- What a statement of M entries says on the entry at place a, if it names the post id. -/
def saidV (M : ℕ) (s : List ℕ) (a : ℕ) (id : Dig) : ℕ :=
  if s.length = 49 * M ∧ digIn s (49 * a + 1) = id then s.getD (49 * a) 0 else 0

theorem verdict_spec (fr : deal.Frame) (s : Slice U8) (a : Usize) (id : Array U8 48#usize)
    (ha : a.val < fr.members.length) (hl : fr.members.length ≤ 256) :
    count.verdict fr s a id ⦃ v => v.val = saidV fr.members.length (nats s.val) a.val (dig id) ⦄ := by
  have hD : wire.DIGEST.val = 48 := by unfold wire.DIGEST; rfl
  have big := usize_big
  unfold count.verdict saidV count.NOTHING
  step as ⟨i1, h1⟩
  step as ⟨i3, h3⟩
  have e3 : i3.val = 49 * fr.members.length := by rw [h3, h1, hD]; simp
  split
  swap
  · rw [if_neg (fun h => by have := h.1; rw [Rust.nats_length] at this; scalar_tac)]; simp
  have ls : s.val.length = 49 * fr.members.length := by scalar_tac
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have e6 : i6.val = 49 * a.val + 1 := by rw [h6, h5, h4, hD]
  step as ⟨d, hd⟩
  have ed : dig d = digIn (nats s.val) (49 * a.val + 1) := by
    rw [← e6]; exact Log.Proof.dig_at d s.val i6.val hd (by omega)
  simp only [array_eq, bind_tc_ok, decide_eq_true_eq, Rust.nats_length, ← ed, Log.Proof.dig_inj]
  split
  · step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    have e8 : i8.val = 49 * a.val := by rw [h8, h7, hD]
    step as ⟨v, hv⟩
    rw [if_pos ⟨ls, ‹_›⟩, ← e8, Log.Proof.nats_getD _ _ (by omega), hv]
  · rw [if_neg fun h => ‹¬_› h.2]; simp

/-- The members whose post says v on the entry at place a, in the order of the posts. -/
def sayers (members : List U16) (ps : List log.Post) (b : List U8) (a : ℕ) (id : Dig) (v : ℕ) : List ℕ :=
  (ps.filter fun p => p.sender ∈ members ∧ saidV members.length (msgOf b p).body a id = v).map (·.sender.val)
/-- A held post after the tally: the goods are counted, and complainers other than the dealer are added. -/
def talliedV (members : List U16) (ps : List log.Post) (b : List U8) (h : HeldV) : HeldV :=
  match (nats members).idxOf? h.1 with
  | none => h
  | some a => (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1 + (sayers members ps b a h.2.1 1).length,
      h.2.2.2.2.2.2 ++ (sayers members ps b a h.2.1 2).filter (· ≠ h.1))

theorem sayers_concat (members : List U16) (ps : List log.Post) (p : log.Post) (b : List U8) (a : ℕ) (id : Dig) (v : ℕ) :
    sayers members (ps ++ [p]) b a id v = sayers members ps b a id v ++
      if p.sender ∈ members ∧ saidV members.length (msgOf b p).body a id = v then [p.sender.val] else [] := by
  unfold sayers
  rw [List.filter_append, List.map_append]
  split <;> simp_all

theorem tally_one_spec (fr : deal.Frame) (x : count.Held) (ps : Slice log.Post) (b : Slice U8) {xs : F → Option Message} (h : Came ps b xs)
    (hl : fr.members.length ≤ 256) (h1 : x.passed.val ≤ 2 ^ 16) (h2 : x.complaints.length ≤ 2 ^ 16) :
    count.tally_one fr x ps b ⦃ y => heldV y = talliedV fr.members.val ps.val b.val (heldV x) ⦄ := by
  have big := usize_big
  have hp := h.few
  unfold count.tally_one talliedV
  apply spec_bind (Trees.place_spec _ x.dealer)
  intro o ho
  rw [Rust.deref_val, ← Log.Proof.idxOf_nats] at ho
  rw [show (heldV x).1 = x.dealer.val from rfl, ← ho]
  rcases o with _ | a
  · simp
  have ha : a.val < fr.members.length := by
    obtain ⟨ha, -⟩ := List.idxOf?_eq_some_iff.1 ho.symm
    simpa [nats] using ha
  dsimp only [Option.map_some]
  apply spec_bind (Pₘ := fun r => r.1.val = x.passed.val + (sayers fr.members.val ps.val b.val a.val (dig x.id) 1).length ∧
    words r.2 = words x.complaints ++ (sayers fr.members.val ps.val b.val a.val (dig x.id) 2).filter (· ≠ x.dealer.val))
  · unfold count.tally_one_loop
    refine range_loop _ ps.val.length (fun k (r : Usize × alloc.vec.Vec U16) =>
      r.1.val = x.passed.val + (sayers fr.members.val (ps.val.take k) b.val a.val (dig x.id) 1).length ∧
      words r.2 = words x.complaints ++ (sayers fr.members.val (ps.val.take k) b.val a.val (dig x.id) 2).filter
        (· ≠ x.dealer.val) ∧ r.1.val ≤ 2 ^ 16 + k ∧ r.2.val.length ≤ 2 ^ 16 + k) _ _ _
      (by simp) (by simp) ⟨by simp [sayers], by simp [sayers], by simpa using h1, by simpa using h2⟩ ?_ ?_
    · rintro k it it' ⟨n, c⟩ hk e ⟨i1, i2, i3, i4⟩
      dsimp only at i1 i2 i3 i4 ⊢
      unfold count.tally_one_loop.body
      simp only [e, bind_tc_ok]
      step as ⟨p, hp⟩
      step as ⟨q, hq⟩
      obtain rfl : q = p := hq.trans hp.symm
      obtain ⟨⟨w1, w2⟩, -⟩ := h.inside q (hp ▸ List.getElem_mem hk)
      step as ⟨s, hs, _⟩
      apply spec_bind (verdict_spec fr s a x.id ha hl)
      intro v hv
      rw [cut_body hs] at hv
      step as ⟨p, hp2⟩
      obtain rfl : p = q := hp2.trans hp.symm
      apply spec_bind (Trees.place_spec _ p.sender)
      intro o1 ho1
      have mem : o1.isSome ↔ p.sender ∈ fr.members.val := by
        rw [← List.isSome_idxOf?, ← Rust.deref_val fr.members, ← ho1]; simp
      rw [List.take_add_one, List.getElem?_eq_getElem hk, ← hp, Option.toList_some, sayers_concat, sayers_concat,
        show saidV fr.members.val.length (msgOf b.val p).body a.val (dig x.id) = v.val from hv.symm]
      unfold count.GOOD count.COMPLAINT
      by_cases c : p.sender ∈ fr.members.val
      swap
      · have : o1.isSome = false := by simpa using mt mem.1 c
        simp [this, c, i1, i2]
        omega
      have : o1.isSome = true := mem.2 c
      simp only [this, c, if_true, true_and]
      apply spec_bind (Pₘ := fun z => z.2 = it' ∧ z.1.val = n.val + if v.val = 1 then 1 else 0)
      · split
        · step as ⟨m, hm⟩
          rw [if_pos (by scalar_tac)]; exact hm
        · rw [if_neg (by scalar_tac)]; simp
      rintro ⟨m, it2⟩ ⟨rfl, hm⟩
      dsimp only at hm ⊢
      have g : m.val = x.passed.val + (sayers fr.members.val (ps.val.take k.val) b.val a.val (dig x.id) 1 ++
          if v.val = 1 then [p.sender.val] else []).length := by
        rw [hm, i1, List.length_append]; split <;> simp [Nat.add_assoc]
      have g2 : m.val ≤ 2 ^ 16 + (k.val + 1) := by rw [hm]; split <;> omega
      split
      · step as ⟨q, hq⟩
        obtain rfl : q = p := hq.trans hp.symm
        rw [if_pos (show v.val = 2 by scalar_tac), List.filter_append]
        split
        · step as ⟨p, hp3⟩
          obtain rfl : p = q := hp3.trans hp.symm
          step as ⟨c1, hc1⟩
          refine ⟨_, rfl, g, ?_, g2, by rw [hc1]; simp; omega⟩
          rw [List.filter_cons_of_pos (by simp; scalar_tac), ← List.append_assoc, ← i2]
          simp [words, nats, hc1]
        · simp only [spec_ok]
          refine ⟨_, rfl, g, ?_, g2, by dsimp only; omega⟩
          rw [List.filter_cons_of_neg (by simp; scalar_tac)]; simpa using i2
      · rw [if_neg (show ¬ v.val = 2 by scalar_tac)]
        refine (spec_ok _).2 ⟨_, rfl, g, by simpa using i2, g2, by dsimp only; omega⟩
    · rintro it ⟨n, c⟩ e ⟨i1, i2, -⟩
      unfold count.tally_one_loop.body
      simp only [e, bind_tc_ok]
      rw [List.take_length] at i1 i2
      exact ⟨_, rfl, i1, i2⟩
  rintro ⟨n, c⟩ ⟨e1, e2⟩
  dsimp only at e1 e2
  show (ok _ : Result count.Held) ⦃ _ ⦄
  simp only [spec_ok, heldV]
  rw [e1, e2]

theorem tally_spec (fr : deal.Frame) (held : Slice count.Held) (ps : Slice log.Post) (b : Slice U8) {xs : F → Option Message} (h : Came ps b xs)
    (hl : fr.members.length ≤ 256) (hh : ∀ x ∈ held.val, x.passed.val ≤ 2 ^ 16 ∧ x.complaints.length ≤ 2 ^ 16) :
    count.tally fr held ps b ⦃ r => r.2.val.map heldV = (held.val.map heldV).map (talliedV fr.members.val ps.val b.val) ∧
      (r.1 = true ↔ ∃ y ∈ r.2.val.map heldV, y.2.2.2.2.2.2 ≠ []) ⦄ := by
  unfold count.tally count.tally_loop
  generalize hT : talliedV fr.members.val ps.val b.val = T
  refine range_loop _ held.val.length (fun k (r : Slice count.Held × Bool) => r.1.val.length = held.val.length ∧
    r.1.val.drop k = held.val.drop k ∧ (r.1.val.take k).map heldV = ((held.val.take k).map heldV).map T ∧
    (r.2 = true ↔ ∃ y ∈ (r.1.val.take k).map heldV, y.2.2.2.2.2.2 ≠ [])) _ _ _
    (by simp) (by simp) ⟨rfl, rfl, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, any⟩ hk e ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4 ⊢
    unfold count.tally_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, back, hx, hback⟩
    have ex : x = held.val[k.val] := by
      have := List.getElem_of_eq i2 (i := 0) (by simp; omega)
      simpa [hx] using this
    apply spec_bind (tally_one_spec fr x ps b h hl (hh x (ex ▸ List.getElem_mem hk)).1 (hh x (ex ▸ List.getElem_mem hk)).2)
    intro y hy
    rw [hT] at hy
    have v1 : (back y).val = s.val.set k.val y := by rw [hback]; simp
    have t1 : (back y).val.take (k.val + 1) = s.val.take k.val ++ [y] := by
      rw [v1, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega)]; rfl
    have j1 : (back y).val.length = held.val.length := by rw [v1, List.length_set, i1]
    have j2 : (back y).val.drop (k.val + 1) = held.val.drop (k.val + 1) := by
      rw [v1, List.drop_set_of_lt (by omega), ← List.drop_drop, ← List.drop_drop, i2]
    have j3 : ((back y).val.take (k.val + 1)).map heldV = ((held.val.take (k.val + 1)).map heldV).map T := by
      rw [t1, List.take_add_one, List.getElem?_eq_getElem hk, ← ex, List.map_append, i3]; simp [hy]
    split
    · simp only [spec_ok]
      refine ⟨_, rfl, j1, j2, j3, iff_of_true rfl ?_⟩
      obtain ⟨z, hz, c⟩ := i4.1 ‹_›
      exact ⟨z, by rw [t1, List.map_append]; exact List.mem_append_left _ hz, c⟩
    · step as ⟨z, hz⟩
      have ez : z = y := by rw [hz]; simp [v1]
      subst ez
      step as ⟨c, hc⟩
      refine ⟨_, rfl, j1, j2, j3, ?_⟩
      have := mt i4.2 ‹_›
      rw [t1, List.map_append]
      simp only [List.mem_append, or_and_right, exists_or, this, false_or]
      simp [hc, heldV, words, nats]
  · rintro it ⟨s, any⟩ e ⟨i1, -, i3, i4⟩
    unfold count.tally_loop.body
    simp only [e, bind_tc_ok]
    dsimp only at i1 i3 i4
    rw [List.take_length, ← i1, List.take_length] at i3
    rw [← i1, List.take_length] at i4
    exact ⟨_, rfl, i3, i4⟩

/-! ## Answers -/

/-- The answers to the complainers cs, from the parts and the coins of each capsule. -/
def answersV (coins : ℕ → Key) (parts : List (List ℕ)) (cs : List ℕ) : List ℕ :=
  cs.flatMap fun j => j :: (keyBytes (coins j) ++ Log.frame ((parts.getD (j - 1) []).drop 1568))

theorem answer_all_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (cs : Slice U16) (d : deal.Dealt)
    (seed : source.Source) (out : alloc.vec.Vec U8) (L : ℕ) (ho : seed.owner.val < 256)
    (hc : ∀ j ∈ cs.val, 1 ≤ j.val ∧ j.val < 256 ∧ ∃ p ∈ d.parts.val[j.val - 1]?, 1568 ≤ p.length ∧ p.length ≤ L)
    (hL : out.length + cs.length * (37 + L) ≤ Usize.max) :
    count.answer_all cs d seed out ⦃ r => r.length ≤ out.length + cs.length * (37 + L) ∧ nats r.val = nats out.val ++
      answersV (H.drawKey (key seed.seed.val) seed.owner.val (dig seed.context) 1) (d.parts.val.map octets) (nats cs.val) ⦄ := by
  have hC : wire.CAPSULE.val = 1568 := by unfold wire.CAPSULE; rfl
  unfold count.answer_all count.answer_all_loop
  generalize hK : H.drawKey (key seed.seed.val) seed.owner.val (dig seed.context) 1 = K
  refine range_loop _ cs.val.length (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ out.val.length + k * (37 + L) ∧
    nats r.val = nats out.val ++ answersV K (d.parts.val.map octets) ((nats cs.val).take k)) _ _ _
    (by simp) (by simp) ⟨by simp, by simp [answersV]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨i1, i2⟩
    unfold count.answer_all_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨j, hj⟩
    obtain ⟨j1, j2, p, hp, p1, p2⟩ := hc j (hj ▸ List.getElem_mem hk)
    have hcast : (UScalar.cast .Usize j).val = j.val := by simp
    step as ⟨i, hi⟩
    rw [hcast] at hi
    obtain ⟨hlt, hp⟩ := List.getElem?_eq_some_iff.1 hp
    step as ⟨v, hv⟩
    have ev : v = p := by rw [hv, ← hp]; congr 1
    subst ev
    step as ⟨rest, hrest, hrl⟩
    have room : r.val.length + 37 + L ≤ Usize.max := by
      have : (k.val + 1) * (37 + L) ≤ cs.length * (37 + L) := Nat.mul_le_mul_right _ hk
      have : out.length = out.val.length := rfl
      nlinarith
    have lr : rest.val.length ≤ L := by have : v.val.length ≤ L := p2; rw [hrest]; simp; omega
    step as ⟨o1, ho1⟩
    unfold deal.coins
    apply spec_bind (source_key_spec H hH seed _ j ho)
    intro z hz
    step as ⟨a, ha⟩
    apply spec_bind (Pₘ := fun s => s.val = a.val) (by
      simp [core.array.Array.index, core.ops.index.IndexSlice, core.slice.index.Slice.index, core.slice.index.SliceIndexRangeFullSlice.index])
    intro s es
    apply spec_bind (extend_spec o1 s (by rw [ho1, es]; simp; omega))
    intro o2 ho2
    have hle := u32_to_le (UScalar.cast .U32 rest.len)
    have h4 : (core.num.U32.to_le_bytes (UScalar.cast .U32 rest.len)).val.length = 4 := by simp
    apply spec_bind (extend_spec o2 _ (by rw [to_slice_val, h4, ho2, ho1, es]; simp; omega))
    intro o3 ho3
    rw [to_slice_val] at ho3
    apply spec_bind (extend_spec o3 _ (by rw [ho3, List.length_append, h4, ho2, ho1, es]; simp; omega))
    intro o4 ho4
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [ho4, ho3, List.length_append, List.length_append, h4, ho2, ho1, es]; simp; nlinarith
    · have f : Log.frame (nats rest.val) = nats (core.num.U32.to_le_bytes (UScalar.cast .U32 rest.len)).val ++ nats rest.val := by
        rw [nats_bytes (core.num.U32.to_le_bytes _).val, hle, UScalar.cast_val_eq, Log.frame, Rust.nats_length]
        congr 1
        have hb : rest.length = rest.val.length := rfl
        simp only [le, List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil,
          Fin.val_ofNat, Slice.len_val, UScalarTy.numBits, List.cons.injEq, and_true]
        omega
      have g : ((d.parts.val.map octets).getD (j.val - 1) []).drop 1568 = nats rest.val := by
        rw [List.getD_eq_getElem _ _ (by simpa using hlt), List.getElem_map, hp, hrest, hC]; simp [octets, nats]
      rw [List.take_add_one, List.getElem?_eq_getElem (by simpa [nats] using hk), answersV, List.flatMap_append,
        ← answersV, ← List.append_assoc, ← i2, ho4, ho3, ho2, ho1, es, ha]
      have ej : (nats cs.val)[k.val]'(by simpa [nats] using hk) = j.val := by simp [nats, hj]
      simp only [ej, Option.toList_some, List.flatMap_singleton, g, f, Log.Proof.nats_append, ← keyBytes_key, hz, ← hK]
      simp [nats, cast8' j j2]
  · rintro it r e ⟨i1, i2⟩
    unfold count.answer_all_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [nats])] at i2
    exact ⟨_, rfl, i1, i2⟩

theorem answer_spec [varve.Ext] (H : Calls) (hH : CallsAre H) (f : Usize) (me : U16) (held : Slice count.Held)
    (d : deal.Dealt) (seed : source.Source) (L : ℕ) (ho : seed.owner.val < 256)
    (hc : ∀ x ∈ held.val, x.dealer = me → x.complaints.length ≤ f.val → ∀ j ∈ x.complaints.val,
      1 ≤ j.val ∧ j.val < 256 ∧ ∃ p ∈ d.parts.val[j.val - 1]?, 1568 ≤ p.length ∧ p.length ≤ L)
    (hL : held.length * (f.val * (37 + L)) ≤ Usize.max) :
    count.answer f me held d seed ⦃ r => r.val.length ≤ held.length * (f.val * (37 + L)) ∧ nats r.val = (held.val.map heldV).flatMap fun h =>
      if h.1 = me.val ∧ h.2.2.2.2.2.2.length ≤ f.val then
        answersV (H.drawKey (key seed.seed.val) seed.owner.val (dig seed.context) 1) (d.parts.val.map octets) h.2.2.2.2.2.2
      else [] ⦄ := by
  unfold count.answer count.answer_loop
  generalize hK : answersV (H.drawKey (key seed.seed.val) seed.owner.val (dig seed.context) 1) (d.parts.val.map octets) = A
  refine range_loop _ held.val.length (fun k (r : alloc.vec.Vec U8) => r.val.length ≤ k * (f.val * (37 + L)) ∧
    nats r.val = ((held.val.take k).map heldV).flatMap fun h =>
      if h.1 = me.val ∧ h.2.2.2.2.2.2.length ≤ f.val then A h.2.2.2.2.2.2 else []) _ _ _
    (by simp) (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨i1, i2⟩
    unfold count.answer_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk, ← hx, List.map_append, List.flatMap_append, ← i2]
    have lc : (heldV x).2.2.2.2.2.2.length = x.complaints.length := by simp [heldV, words, nats]
    have up : k.val * (f.val * (37 + L)) ≤ (k.val + 1) * (f.val * (37 + L)) := Nat.mul_le_mul_right _ (by omega)
    simp only [Option.toList_some, List.map_cons, List.map_nil, List.flatMap_singleton, lc, show (heldV x).1 = x.dealer.val from rfl]
    split
    · rename_i c
      step as ⟨y, hy⟩
      obtain rfl : y = x := hy.trans hx.symm
      split
      · step as ⟨x, hx2⟩
        obtain rfl : x = y := hx2.trans hx.symm
        have c2 : x.complaints.length ≤ f.val := by scalar_tac
        have room : r.length + x.complaints.deref.length * (37 + L) ≤ (k.val + 1) * (f.val * (37 + L)) := by
          have : x.complaints.deref.length * (37 + L) ≤ f.val * (37 + L) :=
            Nat.mul_le_mul_right _ (by show x.complaints.deref.val.length ≤ _; rwa [Rust.deref_val])
          have : r.length = r.val.length := rfl
          nlinarith
        apply spec_bind (answer_all_spec H hH _ d seed r L ho
          (by rw [Rust.deref_val]; exact hc x (hx ▸ List.getElem_mem hk) c c2)
          (room.trans ((Nat.mul_le_mul_right _ hk).trans hL)))
        rintro o ⟨o1, o2⟩
        refine ⟨_, rfl, o1.trans room, ?_⟩
        rw [o2, hK, if_pos ⟨by rw [c], c2⟩, Rust.deref_val]; rfl
      · simp only [spec_ok]
        exact ⟨_, rfl, i1.trans up, by rw [if_neg (fun h => by have := h.2; scalar_tac)]; simp⟩
    · simp only [spec_ok]
      exact ⟨_, rfl, i1.trans up, by rw [if_neg (fun h => by have := h.1; scalar_tac)]; simp⟩
  · rintro it r e ⟨i1, i2⟩
    unfold count.answer_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_length] at i2
    exact ⟨_, rfl, i1, i2⟩

theorem lengthAt_lt {b : List ℕ} (h : ∀ x ∈ b, x < 256) (a : ℕ) : Log.lengthAt b a < 2 ^ 32 := by
  have g : ∀ k, b.getD k 0 < 256 := fun k => by
    rw [List.getD_eq_getElem?_getD]
    rcases e : b[k]? with _ | x
    exacts [by simp, h x (List.mem_of_getElem? e)]
  have := g a; have := g (a + 1); have := g (a + 2); have := g (a + 3)
  unfold Log.lengthAt; omega

theorem find_spec (b : Slice U8) (j : U16) :
    count.find b j ⦃ o => (∀ s ∈ o, s.«from».val + 36 ≤ s.«to».val ∧ s.«to».val ≤ b.length ∧ s.«to».val < s.«from».val + 36 + 2 ^ 32) ∧
      o.map (fun s => (keyIn (nats b.val) s.«from».val, Log.within (nats b.val) (s.«from».val + 36, s.«to».val))) =
        answerTo (nats b.val) j.val 0 ⦄ := by
  unfold count.find count.find_loop
  refine loop.spec_decr_nat (fun a => b.val.length - a.val)
    (fun a => a.val ≤ b.val.length ∧ answerTo (nats b.val) j.val a.val = answerTo (nats b.val) j.val 0) _ _ _ ?_ ⟨by simp, rfl⟩
  rintro a ⟨a1, a2⟩
  unfold count.find_loop.body
  have hl : b.length = b.val.length := rfl
  rw [answerTo, Rust.nats_length] at a2
  step as ⟨i1, h1⟩
  split
  swap
  · simp only [spec_ok]
    exact ⟨by simp, by rw [← a2, if_neg (fun h => by have := h.1; scalar_tac)]; rfl⟩
  step as ⟨i2, h2⟩
  step as ⟨len, hlen⟩
  rw [h2] at hlen
  have short : len.val < 2 ^ 32 := hlen ▸ lengthAt_lt (nats_lt _) _
  rw [← hlen] at a2
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  split
  · simp only [spec_ok]
    exact ⟨by simp, by rw [← a2, if_neg (fun h => by have := h.2; scalar_tac)]; rfl⟩
  rw [if_pos ⟨by scalar_tac, by scalar_tac⟩] at a2
  step as ⟨i6, h6⟩
  rw [Log.Proof.nats_getD _ _ (by scalar_tac), ← h6] at a2
  simp only [lift, bind_tc_ok]
  have hc : (UScalar.cast .U16 i6).val = i6.val := by simp
  split
  · step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    step as ⟨i10, h10⟩
    rw [if_pos (by scalar_tac)] at a2
    refine ⟨fun s hs => by cases hs; dsimp only; scalar_tac, ?_⟩
    rw [← a2, Option.map_some, Log.Proof.within_eq]
    dsimp only
    rw [h8, h10, h9, show a.val + 37 + len.val - (a.val + 1 + 36) = len.val by omega]
  · step as ⟨i8, h8⟩
    step as ⟨a', ha'⟩
    rw [if_neg (by scalar_tac)] at a2
    exact ⟨by scalar_tac, by rw [← a2, ha', h8, ← Nat.add_assoc], by scalar_tac⟩

theorem key_in (a : Array U8 32#usize) (l : List U8) (k : ℕ) (h : a.val = (l.drop k).take 32) (hk : k + 32 ≤ l.length) :
    key a = keyIn (nats l) k := by
  funext i
  have hi := i.isLt
  apply Fin.ext
  simp only [key, keyIn, byte, Fin.val_ofNat]
  rw [getElem!_pos a.val i.val (by simp), Log.Proof.nats_getD _ _ (by omega), Nat.mod_eq_of_lt (by scalar_tac)]
  simp [h]

/-- ro says whether an answer's coins and rest reopen the part. -/
theorem reopened_spec [varve.Ext] (fr : deal.Frame) (x : count.Held) (j : U16) (b : Slice U8) (ro : Key → List ℕ → Bool)
    (hro : ∀ c (s : Slice U8), s.val.length < 2 ^ 32 →
      fr.reopen x.dealer j x.parts.deref x.sums.deref c s ⦃ r => r.isSome = ro (key c) (nats s.val) ⦄) :
    count.reopened fr x j b ⦃ r => r.isSome = (answerTo (nats b.val) j.val 0).any fun y => ro y.1 y.2 ⦄ := by
  unfold count.reopened
  apply spec_bind (find_spec b j)
  rintro (_ | s) ⟨h1, h2⟩
  · rw [← h2]; simp
  obtain ⟨w1, w2, w3⟩ := h1 s rfl
  simp only [branch_some, bind_tc_ok]
  step as ⟨a, ha⟩
  step as ⟨i, hi⟩
  step as ⟨t, ht, _⟩
  refine spec_mono (hro a t (by scalar_tac)) fun r hr => ?_
  rw [hr, ← h2, key_in a b.val _ ha (by scalar_tac), ht, Log.Proof.nats_slice, hi]; rfl

/-- A held post after its dealer's answers: the complaints that ro does not close stay. -/
def settledV (ro : HeldV → ℕ → Key → List ℕ → Bool) (x : F → Option Message) (h : HeldV) : HeldV :=
  match x h.1 with
  | none => h
  | some y => (h.1, h.2.1, h.2.2.1, h.2.2.2.1, h.2.2.2.2.1, h.2.2.2.2.2.1,
      h.2.2.2.2.2.2.filter fun j => !(answerTo y.body j 0).any fun a => ro h j a.1 a.2)

theorem settle_one_spec [varve.Ext] (fr : deal.Frame) (x : count.Held) (b : Slice U8) (ro : ℕ → Key → List ℕ → Bool)
    (hro : ∀ j ∈ x.complaints.val, ∀ c (s : Slice U8), s.val.length < 2 ^ 32 →
      fr.reopen x.dealer j x.parts.deref x.sums.deref c s ⦃ r => r.isSome = ro j.val (key c) (nats s.val) ⦄) :
    count.settle_one fr x b ⦃ y => ∃ c, y = { x with complaints := c } ∧
      words c = (words x.complaints).filter fun j => !(answerTo (nats b.val) j 0).any fun a => ro j a.1 a.2 ⦄ := by
  unfold count.settle_one
  apply spec_bind (Pₘ := fun c => words c = (words x.complaints).filter fun j =>
    !(answerTo (nats b.val) j 0).any fun a => ro j a.1 a.2)
  swap
  · intro c hc; exact (spec_ok _).2 ⟨c, rfl, hc⟩
  unfold count.settle_one_loop
  have hmax : x.complaints.val.length ≤ Usize.max := x.complaints.slice.property
  refine range_loop _ x.complaints.val.length (fun k (r : alloc.vec.Vec U16) => r.val.length ≤ k ∧
    words r = ((words x.complaints).take k).filter fun j => !(answerTo (nats b.val) j 0).any fun a => ro j a.1 a.2) _ _ _
    (by simp) (by simp) ⟨by simp, by simp [words, nats]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨i1, i2⟩
    unfold count.settle_one_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨j, hj⟩
    apply spec_bind (reopened_spec fr x j b (ro j.val) (hro j (hj ▸ List.getElem_mem hk)))
    intro o ho
    have ej : (words x.complaints)[k.val]? = some j.val := by simp [words, nats, hj, hk]
    rw [List.take_add_one, ej, Option.toList_some, List.filter_append, ← i2, List.filter_cons, ← ho]
    cases o with
    | none =>
      simp only [Option.isNone_none, if_true]
      step as ⟨j2, hj2⟩
      step as ⟨r1, hr1⟩
      exact ⟨_, rfl, by rw [hr1]; simp; omega, by simp [words, nats, hr1, hj2, hj]⟩
    | some _ => simp; omega
  · rintro it r e ⟨i1, i2⟩
    unfold count.settle_one_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_of_length_le (by simp [words, nats])] at i2
    exact ⟨_, rfl, i2⟩

theorem settle_spec [varve.Ext] (fr : deal.Frame) (held : Slice count.Held) (ps : Slice log.Post) (b : Slice U8)
    {xs : F → Option Message} (h : Came ps b xs) (hd : ∀ x ∈ held.val, x.dealer.val < 256) (ro : HeldV → ℕ → Key → List ℕ → Bool)
    (hro : ∀ x ∈ held.val, ∀ j ∈ x.complaints.val, ∀ c (s : Slice U8), s.val.length < 2 ^ 32 →
      fr.reopen x.dealer j x.parts.deref x.sums.deref c s ⦃ r => r.isSome = ro (heldV x) j.val (key c) (nats s.val) ⦄) :
    count.settle fr held ps b ⦃ r => r.val.map heldV = (held.val.map heldV).map (settledV ro xs) ⦄ := by
  unfold count.settle count.settle_loop
  generalize hT : settledV ro xs = T
  refine range_loop _ held.val.length (fun k (r : Slice count.Held) => r.val.length = held.val.length ∧
    r.val.drop k = held.val.drop k ∧ (r.val.take k).map heldV = ((held.val.take k).map heldV).map T) _ _ _
    (by simp) (by simp) ⟨rfl, rfl, by simp⟩ ?_ ?_
  · rintro k it it' s hk e ⟨i1, i2, i3⟩
    unfold count.settle_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    have ex : x = held.val[k.val] := by
      have := List.getElem_of_eq i2 (i := 0) (by simp; omega)
      simpa [hx] using this
    have xm : x ∈ held.val := ex ▸ List.getElem_mem hk
    have j2 : s.val.drop (k.val + 1) = held.val.drop (k.val + 1) := by rw [← List.drop_drop, ← List.drop_drop, i2]
    apply spec_bind (h.find x.dealer (hd x xm))
    rintro (_ | i) ho
    · simp only [spec_ok] at ho ⊢
      refine ⟨_, rfl, i1, j2, ?_⟩
      have : T (heldV x) = heldV x := by rw [← hT, settledV, show (heldV x).1 = x.dealer.val from rfl, ho]
      rw [List.take_add_one, List.take_add_one, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem (by omega), ← hx,
        ← ex, List.map_append, i3]
      simp [this]
    obtain ⟨hi, -, em⟩ := ho
    dsimp only
    step as ⟨x1, back, hx1, hback⟩
    obtain rfl : x1 = x := hx1.trans hx.symm
    step as ⟨p, hp⟩
    step as ⟨q, hq⟩
    obtain rfl : q = p := hq.trans hp.symm
    obtain ⟨⟨w1, w2⟩, -⟩ := h.inside q (hp ▸ List.getElem_mem hi)
    step as ⟨t, ht, _⟩
    apply spec_bind (settle_one_spec fr x1 t (ro (heldV x1)) (hro x1 xm))
    rintro y ⟨c, rfl, hc⟩
    have hy : T (heldV x1) = heldV { x1 with complaints := c } := by
      rw [← hT, settledV, show (heldV x1).1 = x1.dealer.val from rfl, em]
      simp only [heldV, hc, msgOf, ← hp, cut_body ht]
    generalize ({ x1 with complaints := c } : count.Held) = y at hy ⊢
    have v1 : (back y).val = s.val.set k.val y := by rw [hback]; simp
    refine ⟨_, rfl, by rw [v1, List.length_set, i1], by rw [v1, List.drop_set_of_lt (by omega), j2], ?_⟩
    rw [v1, List.take_add_one, List.take_set_of_le le_rfl, List.getElem?_set_self (by omega), List.take_add_one,
      List.getElem?_eq_getElem hk, ← ex, List.map_append, i3]
    simp [hy]
  · rintro it s e ⟨i1, -, i3⟩
    unfold count.settle_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_length, ← i1, List.take_length] at i3
    exact ⟨_, rfl, i3⟩

/-! ## The posts that count -/

theorem counted_spec (held : alloc.vec.Vec count.Held) (need : Usize) :
    count.counted held need ⦃ r => r.val = held.val.filter fun x => need.val ≤ x.passed.val ∧ x.complaints.val = [] ⦄ := by
  unfold count.counted
  simp only [wraps, bind_tc_ok, uncurry_apply_pair]
  have hmax : held.val.length ≤ Usize.max := held.slice.property
  generalize hs : (alloc.vec.Vec.mk (core.slice.Slice.reverse held.slice)) = rest
  have e0 : rest.val = held.val.reverse := by rw [← hs]; simp [core.slice.Slice.reverse]
  unfold count.counted_loop
  refine loop.spec_decr_nat (fun z => z.1.val.length) (fun z => ∃ done, held.val = done ++ z.1.val.reverse ∧
    z.2.val = done.filter fun x => need.val ≤ x.passed.val ∧ x.complaints.val = []) _ _ _ ?_ ⟨[], by simp [e0], rfl⟩
  rintro ⟨rest, out⟩ ⟨dn, i1, i2⟩
  dsimp only at i1 i2 ⊢
  unfold count.counted_loop.body
  step as ⟨o, r1, ho, hr⟩
  rcases List.eq_nil_or_concat rest.val with c | ⟨l, x, c⟩
  · simp only [c, List.getLast?_nil] at ho
    subst ho
    simp only [spec_ok]
    rw [i2, i1, c]; simp
  rw [List.concat_eq_append] at c
  rw [c, List.getLast?_concat] at ho
  rw [c, List.dropLast_concat] at hr
  subst ho
  have i3 : held.val = (dn ++ [x]) ++ r1.val.reverse := by rw [i1, c, hr]; simp
  have lt : r1.val.length < rest.val.length := by rw [c, hr]; simp
  have lo : out.val.length < Usize.max := by
    have := congrArg List.length i3
    simp only [List.length_append, List.length_singleton] at this
    have := List.length_filter_le (fun x : count.Held => decide (need.val ≤ x.passed.val ∧ x.complaints.val = [])) dn
    rw [i2]; omega
  dsimp only
  split
  · step as ⟨b, hb⟩
    split
    · step as ⟨o1, ho1⟩
      refine ⟨⟨_, i3, ?_⟩, lt⟩
      rw [List.filter_append, ← i2, ho1, List.filter_cons_of_pos (by simp_all)]; rfl
    · refine ret ⟨⟨_, i3, ?_⟩, lt⟩
      rw [List.filter_append, ← i2, List.filter_cons_of_neg (by simp_all)]; simp
  · refine ret ⟨⟨_, i3, ?_⟩, lt⟩
    rw [List.filter_append, ← i2, List.filter_cons_of_neg (by simp; scalar_tac)]; simp

theorem digest_spec [varve.Ext] {H : Calls} (hH : CallsAre H) (run : Std.Array U8 48#usize) (c : Slice count.Held)
    (hl : c.val.length ≤ 256) (hd : ∀ x ∈ c.val, x.dealer.val < 256) :
    count.digest run c ⦃ d => dig d = H.counted (dig run) ((c.val.map heldV).flatMap fun h => h.1 :: bytesOf h.2.1) ⦄ := by
  have big := usize_big
  unfold count.digest
  apply spec_bind (Pₘ := fun l => nats l.val = (c.val.map heldV).flatMap fun h => h.1 :: bytesOf h.2.1)
  swap
  · intro l hl; rw [← hl, ← Rust.deref_val l]; exact CallsAre.counted_is hH _ _
  unfold count.digest_loop
  refine range_loop _ c.val.length (fun k (r : alloc.vec.Vec U8) => r.val.length = 49 * k ∧
    nats r.val = ((c.val.take k).map heldV).flatMap fun h => h.1 :: bytesOf h.2.1) _ _ _
    (by simp) (by simp) ⟨by simp, by simp [nats]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨i1, i2⟩
    unfold count.digest_loop.body
    simp only [e, bind_tc_ok, lift]
    step as ⟨x, hx⟩
    step as ⟨l1, h1⟩
    step as ⟨y, hy⟩
    obtain rfl : y = x := hy.trans hx.symm
    apply spec_bind (extend_spec l1 _ (by rw [h1, to_slice_val]; simp; omega))
    intro l2 h2
    rw [to_slice_val] at h2
    refine ⟨_, rfl, by rw [h2, h1]; simp; omega, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk, ← hx, List.map_append, List.flatMap_append, ← i2, h2, h1]
    simp [heldV, bytesOf_dig, nats, cast8' _ (hd y (hx ▸ List.getElem_mem hk))]
  · rintro it r e ⟨-, i2⟩
    unfold count.digest_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_length] at i2
    exact ⟨_, rfl, i2⟩

theorem dealers_of_spec (c : Slice count.Held) :
    session.dealers_of c ⦃ r => words r = (c.val.map heldV).map (·.1) ⦄ := by
  have hmax : c.val.length ≤ Usize.max := c.property
  unfold session.dealers_of session.dealers_of_loop
  refine range_loop _ c.val.length (fun k (r : alloc.vec.Vec U16) => r.val.length = k ∧
    words r = ((c.val.take k).map heldV).map (·.1)) _ _ _ (by simp) (by simp) ⟨by simp, by simp [words, nats]⟩ ?_ ?_
  · rintro k it it' r hk e ⟨i1, i2⟩
    unfold session.dealers_of_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, hx⟩
    step as ⟨l1, h1⟩
    refine ⟨_, rfl, by rw [h1]; simp; omega, ?_⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk, ← hx, List.map_append, List.map_append, ← i2]
    simp [words, nats, h1, heldV]
  · rintro it r e ⟨-, i2⟩
    unfold session.dealers_of_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_length] at i2
    exact ⟨_, rfl, i2⟩

theorem points_of_spec (c : Slice count.Held) (hs : ∀ x ∈ c.val, ∀ s ∈ x.shares, s.val ≠ []) :
    session.points_of c ⦃ r => r.1.val.map words = (c.val.map heldV).filterMap fun h => h.2.2.2.2.1.map (·.headD []) ⦄ := by
  have hmax : c.val.length ≤ Usize.max := c.property
  unfold session.points_of session.points_of_loop
  refine range_loop _ c.val.length (fun k (r : Slice count.Held × alloc.vec.Vec (alloc.vec.Vec U16)) =>
    r.1.val.length = c.val.length ∧ r.1.val.drop k = c.val.drop k ∧ r.2.val.length ≤ k ∧
    r.2.val.map words = ((c.val.take k).map heldV).filterMap fun h => h.2.2.2.2.1.map (·.headD [])) _ _ _
    (by simp) (by simp) ⟨rfl, rfl, by simp, by simp⟩ ?_ ?_
  · rintro k it it' ⟨s, pts⟩ hk e ⟨i1, i2, i3, i4⟩
    dsimp only at i1 i2 i3 i4 ⊢
    unfold session.points_of_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨x, back, hx, hback⟩
    have ex : x = c.val[k.val] := by
      have := List.getElem_of_eq i2 (i := 0) (by simp; omega)
      simpa [hx] using this
    have j : ∀ y, (back y).val.length = c.val.length ∧ (back y).val.drop (k.val + 1) = c.val.drop (k.val + 1) := fun y => by
      have v1 : (back y).val = s.val.set k.val y := by rw [hback]; simp
      rw [v1, List.length_set, i1, List.drop_set_of_lt (by omega), ← List.drop_drop, ← List.drop_drop, i2]
      exact ⟨rfl, rfl⟩
    rw [List.take_add_one, List.getElem?_eq_getElem hk, ← ex, List.map_append, List.filterMap_append, ← i4]
    have hx' := hs x (ex ▸ List.getElem_mem hk)
    simp only [wraps, bind_tc_ok, uncurry_apply_pair]
    rcases hsh : x.shares with _ | sh
    · exact ret ⟨_, rfl, (j _).1, (j _).2, by dsimp only; omega, by simp [heldV, hsh]⟩
    have ne : 0 < sh.val.length := List.length_pos_iff.2 (hx' sh hsh)
    dsimp only
    step as ⟨z, bk, hz, _⟩
    step as ⟨p1, hp1⟩
    refine ⟨_, rfl, (j _).1, (j _).2, by rw [hp1]; simp; omega, ?_⟩
    obtain ⟨a, t, ea⟩ := List.exists_cons_of_length_pos ne
    simp [heldV, hsh, hp1, hz, ea]
  · rintro it ⟨s, pts⟩ e ⟨-, -, -, i4⟩
    unfold session.points_of_loop.body
    simp only [e, bind_tc_ok]
    rw [List.take_length] at i4
    exact ⟨_, rfl, i4⟩

end Refine.Seed.Session.Proof
