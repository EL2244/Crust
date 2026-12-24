import Gyre.Party.Many.Proof.DeliverStartLists
/-! # The dealing on bytes is the typed dealing -/
noncomputable section
namespace Gyre.Party.Many
variable [Bridge.Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest spread)
open Gyre.Party.Bridge (wd bytesOf keyOf digestBytes length_digestBytes length_bytesOf xor_bytesOf bytesOf_keyOf length_rows)
open Gyre.Records.Typed (In Hellos Head Parcel roll roll_mem)
variable {p : Setup} {κ : Fixed} {K : ℕ}
/-- What a dealing reads: the committee, the dealer, the list, the objections against the dealer, the name of the batch, the rows, the links,
and the drawn keys and coins. -/
structure Deck (p : Setup) (κ : Fixed) (K : ℕ) where
  (com : Reshare.Committee p) (j : Party p) (M : Hellos p (primitives p κ K)) (objects : Party p → Bool) (sid : Digest) (r : ℕ)
  (links : Party p → (primitives p κ K).kem.CT × Key) (k coins : Party p → Key)
variable {gt : (x : In p (primitives p κ K)) → x.Out}
namespace Deck
variable (gt) (a : Deck p κ K)
abbrev list : Members p := Records.Typed.listed a.M
abbrev num (l : Party p) : ℕ := Records.Typed.num a.com l
def link (l : Party p) : (primitives p κ K).kem.CT × Key :=
  match a.M l, a.objects l with | some m, true => (primitives p κ K).wrap m.2 (a.coins l) | _, _ => a.links l
def kappa (l : Party p) : Digest := if (a.M l).isSome then gt (.kappa (a.k l) a.sid (a.num a.j) (a.num l)) else 0
def stream (l : Party p) : Rows p Fq := if (a.M l).isSome then spread a.r (gt (.stream (a.k l) a.sid (a.num a.j) (a.num l))) else 0
def poly : Rows p (Poly p) := fun t => Records.through a.com a.list a.j (a.stream gt · t)
def parcel (l : Party p) : Option (Parcel (primitives p κ K)) := if (a.M l).isSome ∧ l ≠ a.j then
  some ⟨(a.link l).1, a.k l + gt (.mask (a.objects l) (a.link l).2 (a.link l).1 a.sid (a.num a.j) (a.num l) (a.kappa gt l)), a.kappa gt l,
    if l ∈ Records.seeded a.com a.list a.j then [] else Keyed.Typed.flat a.r fun t => a.com.at (a.poly gt t) l - a.stream gt l t⟩ else none
def digests : List Digest := (roll a.com a.list).map fun l => gt (.hash (.parcel (a.parcel gt l)))
def gamma : Ext Fq := gt (.coin (gt (.hash (.gamma a.sid (a.num a.j) (a.digests gt)))))
def head : Head p := ⟨a.digests gt, Records.Typed.values a.com a.list a.j (header a.r (a.poly gt) (a.gamma gt)).sigma⟩
theorem trimmed : trim a.r (a.poly gt) = a.poly gt := by
  funext t
  unfold trim
  split_ifs with q
  · refine ((congrArg _ (funext fun l => ?_)).trans (Records.through_zero _ _ a.j)).symm
    simp only [Deck.stream, spread]
    split_ifs
    · simp only [spread]; rw [if_neg (by omega), if_neg (by omega)]
    · rfl
  · rfl
end Deck
variable (gt) in
/-- The oracles on bytes read the typed table on the inputs of a dealing. -/
structure Reads (O : Oracles) : Prop where
  digest : ∀ x k b, raw κ K wd (.hash x) = some (.digest, byte k :: b) → Fits κ K (In.hash x) → b.length + 1 < 2 ^ 64 →
    O.digest k b = digestBytes (gt (.hash x))
  challenge : ∀ d, O.challenge (digestBytes d) = gt (.coin d)
  kappa : ∀ k sid i l, i < 256 → l < 256 → O.keyName (bytesOf k) (digestBytes sid) i l = digestBytes (gt (.kappa k sid i l))
  mask : ∀ f k sid i l y (ct : Bytes), i < 256 → l < 256 → ct.length = kemBytes →
    O.keyMask f (bytesOf k) (digestBytes sid) i l (digestBytes y) ct = bytesOf (gt (.mask f k ct sid i l y))
  points : ∀ k sid i l, i < 256 → l < 256 → O.points (bytesOf k) (digestBytes sid) i l = nth (gt (.stream k sid i l))
variable (gt) in
/-- A batch on bytes, the oracles of its dealer, and the typed dealing that they stand for. -/
structure Matches (O : Oracles) (B : Batch) (c : Committee) (seed link : Bytes) (a : Deck p κ K) : Prop where
  reads : Reads gt O
  ok : a.com.Ok
  member : ∀ l, (a.M l).isSome → l ∈ a.com.members ∧ a.num l < 256
  sid : B.sid = digestBytes a.sid
  listed : B.listed = (roll a.com a.list).map (num a.com) ∧ (a.M a.j).isSome ∧ a.com.f + 2 ≤ #{i | (a.list i).isSome} ∧ B.listed.length < 256
  size : B.f = a.com.f ∧ B.len = a.r + 16 ∧ a.r ≤ p.rows ∧ a.r ≤ 2 ^ 30
  key : ∀ l, (a.M l).isSome → O.dealtKey seed B.sid (a.num a.j) (a.num l) = bytesOf (a.k l)
  objects : ∀ l, (a.num l, a.num a.j) ∈ B.objections ↔ a.objects l
  wrap : ∀ l, (a.M l).isSome → l ≠ a.j → ∃ ct s : Bytes, (if a.objects l then O.encapsulate (B.spare.getD (B.listed.idxOf (a.num l)) [])
    (O.spareCoins seed B.sid (a.num a.j) (a.num l)) else linkTo O link (c.linkKey (a.num l))) = some (ct, s) ∧ ct.length = kemBytes ∧ s.length = 32 ∧
    a.link l = (ct, keyOf s)
namespace Matches
variable {O : Oracles} {B : Batch} {c : Committee} {seed link : Bytes} {a : Deck p κ K} (h : Matches gt O B c seed link a)
include h
theorem mem (l) (hl : (a.list l).isSome) : l ∈ a.com.members := (h.member l (by simpa [Records.Typed.listed] using hl)).1
theorem own : (a.list a.j).isSome := by simpa [Records.Typed.listed] using h.listed.2.1
theorem stream {l} (hl : (a.M l).isSome) : B.stream O (O.dealtKey seed B.sid (a.num a.j) (a.num l)) (a.num a.j) (a.num l) =
    (List.range (a.r + 16)).map (nth (gt (.stream (a.k l) a.sid (a.num a.j) (a.num l)))) := by
  rw [Batch.stream, h.key l hl, h.sid, h.reads.points _ _ _ _ (h.member _ h.listed.2.1).2 (h.member l hl).2, h.size.2.1]
theorem seeded : B.seeded (a.num a.j) = (Records.Typed.readers a.com a.list a.j).map (num a.com) :=
  Deal.seeded_readers h.ok h.mem h.listed.1 h.size.1 h.own h.listed.2.2.1
theorem poly : (fun t => Records.through a.com a.list a.j fun l => embed a.r
    (B.stream O (O.dealtKey seed B.sid (a.num a.j) (num a.com l)) (a.num a.j) (num a.com l)) t) = a.poly gt :=
  funext fun t => Records.through_congr fun l hl => by
    have hl : (a.M l).isSome := by simpa [Records.Typed.listed] using Records.seeded_listed hl
    rw [h.stream hl, embed_stream h.size.2.2.1, Deck.stream, if_pos hl]
theorem points (l : Party p) : Party.through (B.seeded (a.num a.j)) ((B.seeded (a.num a.j)).map fun l =>
    B.stream O (O.dealtKey seed B.sid (a.num a.j) l) (a.num a.j) l) (a.num l) B.len = extract a.r fun t => a.com.at (a.poly gt t) l := by
  rw [h.seeded, h.size.2.1, Deal.through_flat h.ok h.mem (by have := h.listed.2.2.1; omega) h.size.2.2.1, ← h.poly]
theorem sealed {l} (hl : (a.M l).isSome) (ne : l ≠ a.j) : (if (a.num l, a.num a.j) ∈ B.objections then B.fresh O seed (a.num a.j) (a.num l)
    else B.seal O false seed (a.num a.j) (a.num l) (linkTo O link (c.linkKey (a.num l)))) = (show Bytes from (a.link l).1) ++
      bytesOf (a.k l + gt (.mask (a.objects l) (a.link l).2 (a.link l).1 a.sid (a.num a.j) (a.num l) (a.kappa gt l))) ∧
    (show Bytes from (a.link l).1).length = kemBytes := by
  obtain ⟨ct, s, e, l₁, l₂, q⟩ := h.wrap l hl ne
  have n₁ := (h.member _ h.listed.2.1).2; have n₂ := (h.member l hl).2
  have : ∀ f, B.seal O f seed (a.num a.j) (a.num l) (some (ct, s)) =
      ct ++ bytesOf (a.k l + gt (.mask f (keyOf s) ct a.sid (a.num a.j) (a.num l) (a.kappa gt l))) := fun f => by
    rw [Batch.seal, h.key l hl, h.sid, h.reads.kappa _ _ _ _ n₁ n₂, ← xor_bytesOf, Deck.kappa, if_pos hl, ← h.reads.mask _ _ _ _ _ _ _ n₁ n₂ l₁,
      bytesOf_keyOf l₂]
  rw [q]
  refine ⟨?_, l₁⟩
  simp only [h.objects]
  cases o : a.objects l <;> simp only [o, Bool.false_eq_true, if_false, if_true] at e ⊢
  · rw [e, this]
  · rw [Batch.fresh, e, this]
theorem parcels : (B.deal O (a.num a.j) seed (B.seals O c (a.num a.j) seed link)).parcels =
    (roll a.com a.list).map fun l => ((a.parcel gt l).map (parcelBytes κ K)).getD [] := by
  have zip : ∀ (L : List ℕ) (f : ℕ → Bytes), L.zip (L.map f) = L.map fun l => (l, f l) := fun L f => by induction L <;> simp [*]
  simp only [Batch.deal, Batch.seals, zip, List.map_map]
  conv_lhs => enter [2]; rw [h.listed.1]
  rw [List.map_map]
  refine List.map_congr_left fun l hl => ?_
  have hm := h.mem l (roll_mem.1 hl)
  have hl : (a.M l).isSome := by simpa [Records.Typed.listed] using roll_mem.1 hl
  simp only [Function.comp_apply, Deal.num_inj h.ok hm (h.mem _ h.own), Deck.parcel, hl, true_and]
  by_cases q : l = a.j
  · simp [q]
  rw [if_neg q, if_neg q, if_pos q, (h.sealed hl q).1, h.points, h.stream hl, h.key l hl, h.sid,
    h.reads.kappa _ _ _ _ (h.member _ h.listed.2.1).2 (h.member l hl).2]
  simp only [Option.map_some, Option.getD_some, parcelBytes, Deck.kappa, hl, if_true]
  congr 1
  rw [if_congr (Deal.seeded_iff h.ok h.mem h.listed.1 h.size.1 h.own h.listed.2.2.1 hm) rfl rfl]
  split_ifs
  · rfl
  · rw [← extract_embed (p := p) h.size.2.2.1 (v := (List.range (a.r + 16)).map _) (by simp), embed_stream h.size.2.2.1, extract_sub,
      Deck.stream, if_pos hl]; rfl
theorem digests : (B.deal O (a.num a.j) seed (B.seals O c (a.num a.j) seed link)).parcels.flatMap (O.digest 16) =
    ((a.digests gt).map digestBytes).flatten := by
  rw [h.parcels, List.flatMap_def, Deck.digests, List.map_map, List.map_map]
  refine congrArg _ (List.map_congr_left fun l hl => ?_)
  have := h.size.2.2.2
  have some' : ∀ e : Parcel (primitives p κ K), (show Bytes from e.ct).length = kemBytes → e.item.length ≤ 2 ^ 31 →
      O.digest 16 (parcelBytes κ K e) = digestBytes (gt (.hash (.parcel (some e)))) := fun ⟨ct, k, y, item⟩ l₁ l₂ =>
    h.reads.digest _ _ _ rfl l₁ (by
      show ((show Bytes from ct) ++ bytesOf k ++ digestBytes y ++ pack item).length + 1 < _
      rw [List.length_append, List.length_append, List.length_append, l₁, pack_length, length_bytesOf, length_digestBytes, packedLen, kemBytes]
      dsimp only at l₂; omega)
  simp only [Function.comp_apply, Deck.parcel]
  by_cases q : (a.M l).isSome ∧ l ≠ a.j
  · rw [if_pos q]
    refine some' _ (h.sealed q.1 q.2).2 ?_
    dsimp only
    split_ifs
    · simp
    · rw [typed_flat, length_extract]; omega
  · rw [if_neg q]; exact h.reads.digest _ _ _ rfl trivial (by simp)
theorem length_digests : (a.digests gt).length = B.listed.length := by rw [h.listed.1, Deck.digests, List.length_map, List.length_map]
theorem header : (B.deal O (a.num a.j) seed (B.seals O c (a.num a.j) seed link)).header = (a.head gt).lines a.com := by
  have many : a.com.f + 1 ≤ #{i | (a.list i).isSome} := by have := h.listed.2.2.1; omega
  have few : (a.digests gt).length < 256 := h.length_digests ▸ h.listed.2.2.2
  have len : ((a.digests gt).map digestBytes).flatten.length = 64 * B.listed.length := by
    rw [length_rows (n := 64) (by simp), List.length_map, h.length_digests, mul_comm]
  have γ : B.gamma O (a.num a.j) ((a.digests gt).map digestBytes).flatten = a.gamma gt := by
    rw [Batch.gamma, List.take_of_length_le len.le, Batch.named, h.sid, h.reads.digest (.gamma a.sid (a.num a.j) (a.digests gt)) 15
      (digestBytes a.sid ++ byte (a.num a.j) :: ((a.digests gt).map digestBytes).flatten) rfl ⟨(h.member _ h.listed.2.1).2, few⟩ (by
        rw [List.length_append, List.length_cons, len, ← h.length_digests, length_digestBytes]; omega), h.reads.challenge]
    rfl
  show (B.deal O (a.num a.j) seed (B.seals O c (a.num a.j) seed link)).parcels.flatMap (O.digest 16) ++ pack (List.flatMap (fun s => List.ofFn (Party.total
    (B.gamma O (a.num a.j) ((B.deal O (a.num a.j) seed (B.seals O c (a.num a.j) seed link)).parcels.flatMap (O.digest 16))) s)) _) = _
  rw [h.digests, γ, Head.lines, Deck.head, Deal.typed_values h.ok many, List.flatMap_def, h.seeded,
    ← Deal.header_values h.ok h.mem h.size.2.2.1 (fun l => by rw [Batch.stream, List.length_map, List.length_range, h.size.2.1]), h.poly]
end Matches
end Gyre.Party.Many
