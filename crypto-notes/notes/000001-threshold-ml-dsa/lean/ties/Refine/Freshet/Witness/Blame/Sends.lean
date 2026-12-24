import Refine.Freshet.Witness.Blame.Facing
import Refine.Freshet.Witness.Blame.Settle
/-! # The reply and the showing of an honest sender -/
noncomputable section
namespace Refine.Freshet.Prepare.Blame
open Common Rust Spec Classical Honest
open Refine.RangeKeys (cut_length pack_length)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Honest (cut_flatMap length_flatMap)
open Refine.RangeKeys.Spec (Vals cut pack packedLen numbers)
open Refine.Nilas (byteList)
open Sharing
variable {O : Oracles} {g : Group} {y : Drawn} {out : Deal} {c : Checking} {x : Dealt} {req : Bytes} {replies : List Bytes} {j : Judging}
  {s : Spared}

theorem at_idxOf {L : List ℕ} {a : ℕ} (h : a ∈ L) : L[L.idxOf a]! = a := by
  rw [getElem!_pos L _ (List.idxOf_lt_length_of_mem h), List.getElem_idxOf]
/-- What the coordinator holds after round 6. -/
structure Read (O : Oracles) (g : Group) (c : Checking) (req : Bytes) (replies : List Bytes) (j : Judging) : Prop where
  dealers : j.counted.dealers = g.s.parties.filter fun i => c.fronts[i - 1]! ≠ []
  quorum : g.s.t ≤ j.counted.dealers.length
  dealt : ∃ N, j.counted.dealt = { c with named := N }
  sorted : j.counted.sorted = sortAll O g c.shape j.counted.deal j.counted.dealers
  deal : ∃ salt : Bytes, salt.length = 32 ∧ req = salt ++ byteList j.counted.dealers ∧ j.counted.deal =
    dealDig O c.sid req (j.counted.dealers.flatMap fun i => headerDig O c.sid i (c.fronts[i - 1]!.take g.headerLen))
  senders : let len := c.shape.opened * j.counted.dealers.length; let v := vectors g replies (len + 2 * j.counted.dealers.length)
    j.senders = v.1 ∧ j.sums = v.2.map (·.drop len)
theorem read_of (h : Opens O g c req replies j) : Read O g c req replies j := by
  obtain ⟨salt, k, seed, j₀, more, len, e₁, e₂, rfl⟩ := h
  unfold Checking.count at e₁
  dsimp only at e₁
  split at e₁ <;> cases e₁
  unfold Counted.spares at e₂
  dsimp only at e₂
  split at e₂ <;> cases e₂
  exact ⟨rfl, Nat.le_of_not_lt ‹_›, ⟨_, rfl⟩, rfl, ⟨salt, len, rfl, rfl⟩, rfl, rfl⟩
theorem Read.mem (h : Read O g c req replies j) {i : ℕ} : i ∈ j.counted.dealers ↔ i ∈ g.s.parties ∧ c.fronts[i - 1]! ≠ [] := by
  rw [h.dealers, List.mem_filter, decide_eq_true_iff]
theorem Read.rising (h : Read O g c req replies j) : g.s.Rising j.counted.dealers :=
  ⟨h.dealers ▸ (parties_rising g.s).1.filter _, fun _ m => mem_parties.1 (h.mem.1 m).1⟩
theorem Read.lots (h : Read O g c req replies j) {i : ℕ} (hi : i ∈ j.counted.dealers) :
    j.counted.sorted[i - 1]! = sort O g c.shape j.counted.deal i := by
  rw [h.sorted, Laying.sortAll_get _ (fun _ m => (h.mem.1 m).1) hi]

theorem unzip_at {α : Type} [Inhabited α] (φ : ℕ → Option α) {L : List ℕ} {l : ℕ} (hl : l ∈ L) {a : α} (e : φ l = some a) :
    let v := (L.filterMap fun l => (φ l).map (l, ·)).unzip; l ∈ v.1 ∧ v.2[v.1.idxOf l]! = a ∧ v.1.length = v.2.length := by
  induction L with
  | nil => cases hl
  | cons b L ih =>
    by_cases n : b = l
    · subst n; simp [e]
    have := ih ((List.mem_cons.1 hl).resolve_left (Ne.symm n))
    rw [List.filterMap_cons]
    cases φ b with
    | none => exact this
    | some d => simpa [List.idxOf_cons_ne _ n] using ⟨.inr (by simpa using this.1), by simpa using this.2.1⟩
theorem vectors_at {l count : ℕ} (hl : l ∈ g.s.parties) {v : Vals} (len : v.length = count) (pos : 0 < count)
    (e : replies[l - 1]! = pack v) : let z := vectors g replies count; l ∈ z.1 ∧ z.2[z.1.idxOf l]! = v ∧ z.1.length = z.2.length := by
  have le : l ≤ replies.length := by_contra fun n => by
    have := congrArg List.length e
    rw [getElem!_neg replies _ (by have := mem_parties.1 hl; omega), pack_length, len, packedLen] at this
    change 0 = _ at this
    omega
  have := unzip_at (fun l => if l ≤ replies.length then (readVals replies[l - 1]! count).toOption else none) hl
    (a := v) (by rw [if_pos le, e, readVals_pack len]; rfl)
  simpa only [vectors, apply_ite (Option.map _), Option.map_none] using this

/-- The showing for one dealer. -/
def showing (O : Oracles) (g : Group) (sh : Shape) (k : Bytes) (high : Vals) (spare : List ℕ) : Bytes :=
  leaves O g sh k high ++ spare.flatMap (salted O g k high)
section
variable {sh : Shape} {t : Sorted} (ok : t.Ok g sh) {high : Vals} (len : high.length = sh.high g) (k : Bytes)
include ok len
theorem salted_len : ∀ a ∈ t.spare, (salted O g k high a).length = 32 + g.s.shareLen := fun a ha => by
  have := lot_room (spare_lt ok a ha)
  rw [salted, List.length_append, bytesG_length, pack_length, cut_length, len, min_eq_left (by omega), packedLen, Setting.width,
    Setting.shareLen]
  omega
omit ok len in
theorem leaves_len : (leaves O g sh k high).length = 48 * sh.lots g := flat_length fun _ _ => bytesG_length ..
theorem showing_len : (showing O g sh k high t.spare).length = sh.showingLen g := by
  rw [showing, List.length_append, leaves_len, length_flatMap (salted_len ok len k), ok.2.1, Shape.showingLen]
theorem shown_showing : shown O g sh (k.take 66) (root O (leaves O g sh k high)) t.spare (showing O g sh k high t.spare) =
    some (gather g high t.spare) := by
  have part : ∀ m < t.spare.length, cut (showing O g sh k high t.spare) (48 * sh.lots g + (32 + g.s.shareLen) * m) (32 + g.s.shareLen) =
      salted O g k high t.spare[m]! := fun m hm => by
    rw [showing, ← cut_drop, List.drop_left' (leaves_len ..), cut_flatMap (salted_len ok len k) hm]
  have read : ∀ m < t.spare.length, readVals ((salted O g k high t.spare[m]!).drop 32) g.s.width =
      .ok (cut high (g.s.width * t.spare[m]!) g.s.width) := fun m hm => by
    have := lot_room (spare_lt ok _ (Laying.pick_mem hm))
    rw [salted, List.drop_left' (bytesG_length ..), readVals_pack (by rw [cut_length, len]; omega)]
  have leafs : ∀ m < t.spare.length, leaf O (k.take 66) (salted O g k high t.spare[m]!) =
      cut (showing O g sh k high t.spare) (48 * t.spare[m]!) 48 := fun m hm => by
    have ha := spare_lt ok _ (Laying.pick_mem hm)
    rw [showing, Refine.RangeKeys.Honest.cut_left _ _ (by rw [leaves_len]; omega), leaves,
      flat_cut (m := 48) (fun _ _ => by rw [leaf, bytesG_length]) ha]
  simp only [shown]
  rw [if_pos ⟨by rw [showing, List.take_left' (leaves_len ..)], fun m hm =>
    ⟨by rw [part m hm, leafs m hm], by rw [part m hm, read m hm]; rfl⟩⟩, gather, ← flat_places t.spare]
  exact congrArg some (List.flatMap_congr fun m hm => by rw [part m (List.mem_range.1 hm), read m (List.mem_range.1 hm)]; rfl)
end
theorem opens_len {sh : Shape} {t : Sorted} (ok : t.Ok g sh) {low : Vals} (len : low.length = sh.low g) :
    (seedsOf low t.spare ++ seedsOf (low.drop (sh.openingsAt g)) (t.spare.take (sh.keys * sh.spareKeys))).length = sh.opened := by
  obtain ⟨r1, r2, r3, -⟩ := spare_room ok
  rw [List.length_append, seedsOf, seedsOf, length_flatMap (m := 17) fun a ha => by have := r1 a ha; rw [cut_length, len]; omega,
    length_flatMap (m := 17) fun a ha => by have := r2 a ha; rw [cut_length, List.length_drop, len]; omega, r3, ok.2.1, Shape.opened]
  omega
theorem spot_len (sh : Shape) (deal : Bytes) (i : ℕ) (v : Vals) : (spotSums O g sh deal i v).length = 2 := by simp [spotSums]

/-- What an honest sender holds and has sent. -/
structure Sent (O : Oracles) (g : Group) (c : Checking) (j : Judging) (l : ℕ) (s : Spared) : Prop where
  (on : s.earlier.session.on g = .ok ()) (shape : s.earlier.session.shape = c.shape) (counted : s.earlier.counted = j.counted.dealers)
  (sorted : s.sorted = j.counted.sorted) (sender : l ∈ j.senders)
  gave : ∀ k < j.counted.dealers.length, Gave O g j k l s.earlier.held.high[j.counted.dealers[k]! - 1]!
  rooted : ∀ i ∈ j.counted.dealers, let h := s.earlier.held; h.high[i - 1]!.length = c.shape.high g ∧
    h.sieves[i - 1]!.take 66 = pair c.sid i l ∧
    root O (leaves O g c.shape h.sieves[i - 1]! h.high[i - 1]!) = cut c.fronts[i - 1]! (g.rootsAt + 48 * (l - 1)) 48
theorem sent_of (hs : g.s.Ok) (h : Inv O g y out c x) (r : Read O g c req replies j) (e : Sends O g x req replies s) :
    Sent O g c j (me y) s := by
  obtain ⟨e, a, tags, reply, columns, e₁, e₂, e₃⟩ := e
  obtain ⟨salt, sl, rfl, deal⟩ := r.deal
  obtain ⟨-, -, e₁⟩ := Laying.bind_ok e₁
  rw [List.drop_left' sl, Greet.numbers_list fun i hi => (r.rising.2 i hi).2.trans hs.2] at e₁
  dsimp only at e₁
  split_ifs at e₁ with c₁ c₂
  have good : ∀ i ∈ j.counted.dealers, x.verdicts[i - 1]! = 0 := fun i hi => by_contra fun n =>
    c₂ (.inr (.inr ⟨i, hi, h.empty i (r.mem.1 hi).1 n⟩))
  have fits : c.shape.Fits g := h.ok.1
  have held : ∀ i ∈ j.counted.dealers, (x.held.high[i - 1]!.length = c.shape.high g ∧ x.held.sieves[i - 1]!.take 66 = pair c.sid i (me y) ∧
      root O (leaves O g c.shape x.held.sieves[i - 1]! x.held.high[i - 1]!) = cut c.fronts[i - 1]! (g.rootsAt + 48 * (me y - 1)) 48) ∧
      x.held.headers[i - 1]! = headerDig O c.sid i (c.fronts[i - 1]!.take g.headerLen) := fun i hi => by
    obtain ⟨hp, ne⟩ := r.mem.1 hi
    by_cases n : i = me y
    · subst n
      obtain ⟨-, o1, o2, o3⟩ := h.own
      rw [o1, o2, o3, (h.mine ne).1, h.front.root _ hp, h.front.header, Drawn.rootFor, if_neg fun c => c.2 rfl, sieve_take h.seat.long,
        h.seat.shape, h.seat.sid]
      exact ⟨⟨(points_length (lots_of h.seat.drew).ok ..).2, rfl, rfl⟩, rfl⟩
    · obtain ⟨a, b, d⟩ := h.holds i hp n (good i hi)
      exact ⟨⟨a, b, (d ne).1⟩, (d ne).2⟩
  obtain rfl : e = ⟨x.session, x.held, j.counted.dealers, j.counted.deal⟩ := by
    rw [← (Prod.mk.inj (Except.ok.inj e₁)).1, deal, List.flatMap_congr fun i hi => (held i hi).2.symm, h.seat.sid, ← h.session]; rfl
  obtain ⟨-, -, e₂⟩ := Laying.bind_ok e₂
  obtain ⟨-, -, e₂⟩ := Laying.bind_ok e₂
  have sh : x.session.shape = c.shape := by rw [h.session, h.seat.shape]
  dsimp only at e₂
  rw [sh, ← r.sorted] at e₂
  obtain ⟨rfl, e₄⟩ := Prod.mk.inj (Except.ok.inj e₂)
  have ok {i} (hi : i ∈ j.counted.dealers) : j.counted.sorted[i - 1]!.Ok g c.shape := r.lots hi ▸ sort_ok fits hs ..
  have l1 := length_flatMap (L := j.counted.dealers) fun i hi => opens_len (ok hi) (h.low i (r.mem.1 hi).1 (good i hi))
  have q := r.quorum
  obtain ⟨v1, v2, v3⟩ := vectors_at (replies := replies) h.mem
    (count := c.shape.opened * j.counted.dealers.length + 2 * j.counted.dealers.length)
    (e := (congrArg (replies[·.me - 1]!) h.session).symm.trans (e₃.trans (Prod.mk.inj e₄).1.symm))
    (by rw [List.length_append, l1, length_flatMap fun i _ => spot_len ..]) (by have := hs.sizes; omega)
  obtain ⟨N, dealt⟩ := r.dealt
  refine ⟨h.on, sh, rfl, rfl, r.senders.1 ▸ v1, fun k hk => ?_, fun i hi => (held i hi).1⟩
  rw [Gave, r.senders.1, r.senders.2, Refine.RangeKeys.Honest.map_at _ (v3 ▸ List.idxOf_lt_length_of_mem v1), v2, List.drop_left' l1,
    cut_flatMap (fun i _ => spot_len ..) hk, dealt]

theorem Sent.shows (hs : g.s.Ok) (fits : c.shape.Fits g) (r : Read O g c req replies j) {l : ℕ} (h : Sent O g c j l s) {D : List ℕ}
    (sub : D.Sublist j.counted.dealers) : let n := c.shape.showingLen g; ∃ w, s.show O g (byteList D) = .ok w ∧ w.length = n * D.length ∧
      ∀ m < D.length, j.Stands O g (j.counted.dealers.idxOf D[m]!) l (cut w (n * m) n) := by
  have ok {i} (hi : i ∈ j.counted.dealers) : j.counted.sorted[i - 1]!.Ok g c.shape := r.lots hi ▸ sort_ok fits hs ..
  let part i := showing O g c.shape s.earlier.held.sieves[i - 1]! s.earlier.held.high[i - 1]! j.counted.sorted[i - 1]!.spare
  have len : ∀ i ∈ D, (part i).length = c.shape.showingLen g := fun i hi =>
    showing_len (ok (sub.subset hi)) (h.rooted i (sub.subset hi)).1 _
  have rise : g.s.Rising D := ⟨r.rising.1.sublist sub, fun p hp => r.rising.2 p (sub.subset hp)⟩
  refine ⟨D.flatMap part, ?_, length_flatMap len, fun m hm => ⟨h.sender, ?_⟩⟩
  · simp only [Spared.show, Greet.numbers_list fun i hi => (rise.2 i hi).2.trans hs.2, h.on, bind, Except.bind, pure, Except.pure]
    rw [if_neg (not_or.2 ⟨not_not.2 rise, not_not.2 (h.counted ▸ sub.subset)⟩), h.shape, h.sorted]
    rfl
  · have hi := sub.subset (Laying.pick_mem hm)
    obtain ⟨a, b, d⟩ := h.rooted _ hi
    have gave := h.gave _ (List.idxOf_lt_length_of_mem hi)
    obtain ⟨N, dealt⟩ := r.dealt
    rw [Gave, at_idxOf hi] at gave
    rw [cut_flatMap len hm, at_idxOf hi, gave, dealt]
    exact ⟨_, by rw [← b, ← d]; exact shown_showing (ok hi) a _, rfl⟩

theorem settled (hs : g.s.Ok) (hL : Lengths O.toRange) (ok : j.Ok g) {es : List Examined} (he : es.map (·.dealer) = j.counted.dealers)
    (l : ℕ) (D : List ℕ) (w : Bytes) : Settled O g j es l D w (j.settle O g es l D w) := by
  have nd := rising_nodup ok.1.2.1
  refine ⟨?_, fun hl hD len k hk m hm => settle_false (he ▸ nd) hl hD len hk hm, fun k hk => settle_keeps (he ▸ nd) hk,
    fun k hk => settle_spares (he ▸ nd) hk⟩
  rintro y out c x req replies s f o e rfl sub
  have h := inv hs hL f
  have r := read_of o
  obtain ⟨w', a, len, b⟩ := (sent_of hs h r e).shows hs h.ok.1 r sub
  obtain ⟨N, dealt⟩ := r.dealt
  have sh : j.counted.dealt.shape = c.shape := by rw [dealt]
  refine ⟨w', a, b, fun e => e ▸ settle_true h.mem (nd.sublist sub) (by rw [sh, len]) fun k hk m hm p => ?_⟩
  have lt : k < j.counted.dealers.length := by rwa [← he, List.length_map]
  have : j.counted.dealers.idxOf D[m]! = k := by
    rw [← p, ← Refine.RangeKeys.Honest.map_at (·.dealer) hk, he, getElem!_pos _ k lt, nd.idxOf_getElem]
  rw [sh, ← this]
  exact b m hm

end Refine.Freshet.Prepare.Blame
