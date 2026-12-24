import Refine.Freshet.Witness.Blame.UnnamedParts
/-! # The rows, the result and the list of an honest party after the count -/
noncomputable section
namespace Refine.Freshet.Prepare.Unnamed
open Common Rust Spec Classical Honest Blame
open Refine.RangeKeys (cut_length range_map_get)
open Refine.RangeKeys.Code (Lengths)
open Refine.RangeKeys.Honest (Curve cut_flatMap length_flatMap)
open Refine.RangeKeys.Spec (Vals cut pack packedLen seedBytes)
open Refine.Nilas (byteList bodyBytes)
open Sharing
variable {O : Oracles} {g : Group} {y : Drawn} {out : Deal} {d : ℕ → ℕ → Vals} {c : Checking} {x : Dealt} {req salt : Bytes}
  {replies : List Bytes} {k : Counted}

theorem judge_free (hs : g.s.Ok) (hL : Lengths O.toRange) (f : Facing O g y out c x) (free : me y ∉ c.named) {l : ℕ} {b : Bytes}
    (fair : Hears O g y out c x l b) : me y ∉ (c.judge O g l b).named := by
  have h := inv hs hL f
  unfold Hears at fair
  split at fair
  · obtain ⟨v, -, names⟩ := (judged hs hL l b).convicts y out x f ‹_› fair
    intro m
    refine ((names _).1 m).elim free fun e => ?_
    rw [← ‹l = me y›, v] at e
    exact absurd e.2.1 (by decide)
  have n : l ≠ me y := ‹_›
  obtain ⟨-, keep⟩ := judge_keeps (O := O) (g := g) (c := c) (l := l) (b := b) (mem_parties.1 h.mem).1 fun seed pc s ⟨key, fits, bad⟩ => by
    obtain ⟨-, hl, -, ne, j, len, named⟩ := fits
    obtain ⟨pr, dg⟩ := h.seat.present l hl n j
    rw [(h.mine ne).1] at named bad
    obtain ⟨rfl, dec⟩ := fair seed pc s len (key.symm.trans dg) (key ▸ named)
    obtain ⟨x₀, e⟩ : ∃ x₀, y.«seal» O g = .ok (x₀, out) := by
      clear * - f
      induction f with
      | starts _ _ _ _ _ s => exact ⟨_, s⟩
      | _ => assumption
    rw [h.seat.shape, h.seat.sid, (passes O g y x₀ out l seed hL h.seat.drew e pr dec).2.2.2] at bad
    exact bad rfl
  exact fun m => (keep m).elim free n.symm

theorem noted_ok (h : k.Ok g) (S : List ℕ) : (k.noted S).Ok g := by
  have nd : ∀ (S L : List ℕ), L.Nodup → (S.foldl note L).Nodup := fun S => by
    induction S with
    | nil => exact fun _ h => h
    | cons a S ih => exact fun _ h => ih _ (note_nodup h)
  obtain ⟨⟨h1, h2, h3, h4, h5, h6, h7, h8⟩, rest⟩ := h
  exact ⟨⟨h1, h2, h3, h4, h5, h6, nd _ _ h7, h8⟩, rest⟩
theorem noted_twice (k : Counted) (S T : List ℕ) : (k.noted S).noted T = k.noted (S ++ T) := by
  simp only [Counted.noted, List.foldl_append]
theorem row_none {ρ : Round} {l : ℕ} (e : ρ.replies[l - 1]! = []) (pos : 0 < ρ.count) : ρ.row l = none := by
  rw [Round.row, e, readVals, Refine.RangeKeys.Spec.unpack, if_neg fun a => by
    have := a.1; simp only [List.length_nil, packedLen] at this; omega]
  rfl
theorem not_liar {ρ : Round} {l : ℕ} (e : ρ.row l = none ∨ ρ.row l = some (ρ.right l)) : l ∉ ρ.liars g := fun m => by
  obtain ⟨v, hv, n⟩ := of_decide_eq_true (List.mem_filter.1 m).2
  rcases e with e | e <;> rw [e] at hv <;> cases hv
  exact n rfl

/-- The count, beside an honest party that is not named. -/
structure Counts (O : Oracles) (g : Group) (y : Drawn) (out : Deal) (d : ℕ → ℕ → Vals) (x : Dealt) (req : Bytes) (c : Checking)
    (salt : Bytes) (k : Counted) : Prop where
  (hs : g.s.Ok) (hL : Lengths O.toRange) (face : Facing O g y out c x) (free : me y ∉ c.named) (len : salt.length = 32)
  (count : c.count O g salt = .ok (k, req)) (points : Points g y d x k.dealers)
namespace Counts
variable (h : Counts O g y out d x req c salt k)
include h
theorem inv : Inv O g y out c x := Blame.inv h.hs h.hL h.face
theorem ok : k.Ok g := (count_facts h.hs h.inv.ok h.count).1
theorem dealt : k.dealt = c := (count_facts h.hs h.inv.ok h.count).2.1
theorem sorted {i : ℕ} (hi : i ∈ k.dealers) : k.sorted[i - 1]!.Ok g c.shape := h.dealt ▸ h.ok.2.2.2.2.2 i hi
theorem curve {i : ℕ} (hi : i ∈ k.dealers) : Curve g.s.f (c.shape.low g) (d i) := by
  have := onCurve_iff.1 (h.points.2 i hi).1
  rwa [h.inv.session, ← h.inv.seat.shape] at this
theorem zero : d (me y) 0 = y.dealing.low[0]! := by rw [h.points.1, low_zero h.inv.seat.drew]
theorem piece {i : ℕ} (hi : i ∈ k.dealers) : let sh := c.shape; let spare := k.sorted[i - 1]!.spare
    Curve g.s.f sh.opened fun l => seedsOf (d i l) spare ++ seedsOf ((d i l).drop (sh.openingsAt g)) (spare.take (sh.keys * sh.spareKeys)) := by
  intro sh spare
  have ok := h.sorted hi
  obtain ⟨r1, r2, r3, -⟩ := spare_room ok
  have a := Curve.flatMap (L := spare) (r := fun a l => cut (d i l) (17 * a) 17) fun a ha => (h.curve hi).cut (r1 a ha)
  have b := Curve.flatMap (L := spare.take (sh.keys * sh.spareKeys))
    (r := fun a l => cut (d i l) (sh.openingsAt g + 17 * a) 17) fun a ha => (h.curve hi).cut (r2 a ha)
  have e := a.append b
  rw [r3, ok.2.1, ← Nat.mul_add] at e
  simp only [seedsOf, cut_drop]
  exact e
theorem spare_curve : Curve g.s.f (k.dealt.shape.opened * k.dealers.length) (spareRow g d k) := by
  unfold spareRow
  rw [h.dealt]
  exact Curve.flatMap fun i hi => h.piece hi
theorem row_six {s : Spared} (a : Sends O g x req replies s) (seed : Bytes) :
    (sixth O k replies seed (spareRow g d k)).row (me y) = some (spareRow g d k (me y)) := by
  obtain ⟨-, -, full, sums, len, e⟩ := spared_of h.hs h.inv h.len h.count a
  have same : spareRow g (fun i _ => x.held.low[i - 1]!) k 0 = spareRow g d k (me y) :=
    List.flatMap_congr fun i hi => by simp only [(h.points.2 i hi).2 (full i hi)]
  have l := h.spare_curve.1 (me y)
  simp only [Round.row, sixth]
  rw [e, same, readVals_pack (by rw [List.length_append, l, len])]
  exact congrArg some (List.take_left' l)
theorem free_six (seed : Bytes) (a : replies[me y - 1]! = [] ∨ ∃ s, Sends O g x req replies s) :
    me y ∉ (sixth O k replies seed (spareRow g d k)).liars g :=
  not_liar (a.imp (fun e => row_none e (by have := h.ok.2.2.1; have := h.hs.sizes; show 0 < _ + 2 * _; omega)) fun ⟨_, a⟩ => h.row_six a seed)

variable {p : Planned} (so : p.counted.sorted = k.sorted) (sh : p.counted.dealt.shape = c.shape) (ok : p.plan.Ok g c.shape k.dealers)
include so sh ok
theorem key_parts : let K := p.plan.makers; let o i κ l := cut (d i l) (c.shape.openingsAt g + 17 * k.sorted[i - 1]!.keys[κ]!) 17
    (∀ κ < c.shape.keys, ∀ i ∈ K, k.sorted[i - 1]!.keys[κ]! < c.shape.keyLots ∧ Curve g.s.f 17 (o i κ)) ∧
    (∀ i ∈ p.plan.passing, Curve g.s.f 17 fun l => cut (d i l) (c.shape.masterAt g) 17) ∧
    Curve g.s.f (17 * (p.plan.sums.length * K.length)) (fun l => (List.range c.shape.keys).flatMap fun κ => K.flatMap (o · κ l)) ∧
    ∀ l, keyRow g d p l = ((List.range c.shape.keys).flatMap fun κ => K.flatMap (o · κ l)) ++
      p.plan.passing.flatMap fun i => cut (d i l) (c.shape.masterAt g) 17 := by
  intro K o
  obtain ⟨-, -, -, k3, k4, ks⟩ := ok
  have one : ∀ κ < c.shape.keys, ∀ i ∈ K, k.sorted[i - 1]!.keys[κ]! < c.shape.keyLots ∧ Curve g.s.f 17 (o i κ) := fun κ hκ i hi => by
    have t := h.sorted (k4 (k3 hi))
    have := t.2.2.2.1 _ (Laying.pick_mem (t.1.symm ▸ hκ))
    exact ⟨this, (h.curve (k4 (k3 hi))).cut (by unfold Shape.low Shape.locksAt Shape.masterAt; omega)⟩
  have c1 := Curve.flatMap (L := List.range c.shape.keys) (r := fun κ l => K.flatMap (o · κ l)) fun κ hκ =>
    Curve.flatMap (L := K) (r := fun i l => o i κ l) fun i hi => (one κ (List.mem_range.1 hκ) i hi).2
  rw [List.length_range, show 17 * K.length * c.shape.keys = 17 * (p.plan.sums.length * K.length) by rw [ks]; ring] at c1
  exact ⟨one, fun i hi => (h.curve (k4 hi)).cut (by unfold Shape.low Shape.locksAt; omega), c1, fun l => by simp only [keyRow, so, sh, K, o]⟩
theorem key_curve : Curve g.s.f (17 * (p.plan.sums.length * p.plan.makers.length + p.plan.passing.length)) (keyRow g d p) := by
  obtain ⟨-, b, a, e⟩ := h.key_parts so sh ok
  rw [Nat.mul_add, funext e]
  exact a.append (Curve.flatMap b)
theorem row_eight {plan : Bytes} (pl : plan = p.plan.sums.flatMap bodyBytes ++ byteList p.plan.makers ++ byteList p.plan.passing)
    (a : Answers O g x req plan replies) (seed : Bytes) : (eighth O p replies seed (keyRow g d p)).row (me y) = some (keyRow g d p (me y)) := by
  obtain ⟨full, e⟩ := answer_of h.hs h.inv h.len h.count so sh ok pl a
  have held : ∀ i ∈ p.plan.passing, x.held.low[i - 1]! = d i (me y) := fun i hi =>
    (h.points.2 i (ok.2.2.2.2.1 hi)).2 (full i (ok.2.2.2.2.1 hi))
  have same : keyRow g (fun i _ => x.held.low[i - 1]!) p 0 = keyRow g d p (me y) := congrArg₂ (· ++ ·)
    (List.flatMap_congr fun κ _ => List.flatMap_congr fun i hi => by simp only [held i (ok.2.2.2.1 hi)])
    (List.flatMap_congr fun i hi => by simp only [held i hi])
  have l := (h.key_curve so sh ok).1 (me y)
  simp only [Round.row, eighth]
  rw [e, same, readVals_pack l]
  exact congrArg some (List.take_of_length_le l.le)
/-- The kept key lots of the party open to their digests. -/
theorem good_lot (dealt : ∃ N, p.counted = k.noted N) : ¬ BadLot O g p (keyRow g d p 0) (me y) := by
  rintro ⟨z, hz, ei, bad⟩
  obtain ⟨one, -, a, e⟩ := h.key_parts so sh ok
  obtain ⟨N, dealt⟩ := dealt
  have pos : 0 < p.plan.makers.length := by rw [ok.1]; omega
  have hκ : z / p.plan.makers.length < c.shape.keys := (Nat.div_lt_iff_lt_mul pos).2 (ok.2.2.2.2.2 ▸ hz)
  have hm := Nat.mod_lt z pos
  have mem : me y ∈ p.plan.makers := ei ▸ Laying.pick_mem hm
  have hi := ok.2.2.2.2.1 (ok.2.2.2.1 mem)
  have L := lots_of h.inv.seat.drew
  rw [← h.inv.seat.shape] at L
  have lt := (one _ hκ _ mem).1
  have rows : ∀ κ ∈ List.range c.shape.keys, (p.plan.makers.flatMap fun i =>
      cut (d i 0) (c.shape.openingsAt g + 17 * k.sorted[i - 1]!.keys[κ]!) 17).length = 17 * p.plan.makers.length := fun κ hκ =>
    length_flatMap fun i hi => (one κ (List.mem_range.1 hκ) i hi).2.1 0
  have at' : cut (keyRow g d p 0) (17 * z) 17 = (lotOf O g y k.sorted[me y - 1]!.keys[z / p.plan.makers.length]!).vals := by
    have split : 17 * z = 17 * p.plan.makers.length * (z / p.plan.makers.length) + 17 * (z % p.plan.makers.length) := by
      rw [Nat.mul_assoc, ← Nat.mul_add, Nat.div_add_mod]
    rw [e, Refine.RangeKeys.Honest.cut_front _ _ (by rw [a.1]; omega), split, cut_piece rows (by rwa [List.length_range]) (by omega),
      show (List.range c.shape.keys)[z / p.plan.makers.length]! = z / p.plan.makers.length by simp [hκ],
      cut_flatMap (fun i hi => (one _ hκ i hi).2.1 0) hm, ei]
    beta_reduce
    rw [h.zero, L.vals _ lt]
  have fr := (h.inv.mine (h.dealt ▸ h.ok.2.2.2.1 _ hi)).1
  refine bad ?_
  rw [so, at', dealt, show (k.noted N).digests g (me y) = y.dealing.digests by
    rw [← h.inv.front.digests, ← fr, ← h.dealt]; rfl, L.digests _ lt, show (k.noted N).dealt.sid = y.joined.session.sid by
      rw [← h.inv.seat.sid, ← h.dealt]; rfl, lotOf, form, if_pos (h.inv.seat.shape ▸ lt)]
/-- The list of the party fits the openings of its spare nonce lots. -/
theorem good_list (dealt : ∃ N, p.counted = k.noted N) (mem : me y ∈ p.plan.passing) (ops : p.openings[me y - 1]! =
    k.sorted[me y - 1]!.spare.flatMap fun a => if a < c.shape.keyLots then [] else (lotOf O g y a).op) :
    Lists O g p (keyRow g d p 0) (me y) := by
  obtain ⟨-, b, a, e⟩ := h.key_parts so sh ok
  obtain ⟨N, dealt⟩ := dealt
  have hi := ok.2.2.2.2.1 mem
  obtain ⟨-, t1, -, -, t2, t3⟩ := h.sorted hi
  have bk : p.counted.dealt.backs[me y - 1]! = y.dealing.back := by
    rw [← h.inv.front.back.1, ← (h.inv.mine (h.dealt ▸ h.ok.2.2.2.1 _ hi)).2, ← h.dealt, dealt]; rfl
  have sid : p.counted.dealt.sid = y.joined.session.sid := by rw [← h.inv.seat.sid, ← h.dealt, dealt]; rfl
  have ls := listed_of h.inv.seat.drew
  dsimp only at ls
  rw [← h.inv.seat.shape] at ls
  unfold Lists
  dsimp only
  rw [e, Nat.mul_add, cut, ← List.drop_drop, List.drop_left' (a.1 0), ← cut, cut_flatMap (fun i hi => (b i hi).1 0)
    (List.idxOf_lt_length_of_mem mem), Blame.at_idxOf mem]
  beta_reduce
  rw [h.zero, ops, so, sh, t1, Shape.spares, Nat.add_sub_cancel]
  conv_rhs => rw [← List.take_append_drop (c.shape.keys * c.shape.spareKeys) k.sorted[me y - 1]!.spare, List.flatMap_append,
    List.flatMap_eq_nil_iff.2 fun z hz => if_pos (t2 z hz), List.nil_append]
  refine List.flatMap_congr fun z hz => ?_
  obtain ⟨c1, c2⟩ := t3 z (List.mem_append_left _ hz)
  rw [if_neg (not_lt.2 c1), Counted.opening, bk, sh, sid, ls z c1 c2]
  exact Greet.listed_twice _ _ _ _ _ (op_length ..)
end Counts

end Refine.Freshet.Prepare.Unnamed
