import Gyre.Party.Bridge.Proof.DeliverStartTyped
import Gyre.Keyed.Proof.TypedAlgebra
/-! # The dealing on bytes is the typed dealing -/
noncomputable section
namespace Gyre.Party.Bridge
variable [Width]
open Common Gyre.Circuit Gyre.Engine Classical Finset
open Gyre.Keyed (Key Digest Primitives Seeds Service Book)
open Gyre.Keyed.Typed (In Node Code Record Sent drive Use)
variable {p : Setup} {κ : Fixed} {α β : Type} {gt : (x : In p (prims κ)) → x.Out} {gp : Table} {z : Seeds p.N (prims κ)}
  {H : Bytes → Out} {E : Rho → Mat} {Ends : Rho → Prop} {sign : Seed → Seed32} {w : World p κ}
  {v : Drawn.Vault p} {c : Committee} {c₀ : Record p (prims κ)} {wl : Drawn.Wallet p}
open Gyre.Keyed.Typed (Hellos Head Parcel)
theorem embed_stream {r : ℕ} (hr : r ≤ p.rows) (y : Gyre.Keyed.Long) :
    Party.embed (p := p) r ((List.range (r + 16)).map (nth y)) = Gyre.Keyed.spread r y := by
  funext t
  have := t.isLt
  unfold Party.embed Gyre.Keyed.spread
  split_ifs <;> first | rfl | omega | (rw [List.getD_eq_getElem _ _ (by simp; omega)]; simp)
theorem extract_sub (r : ℕ) (a b : Rows p Fq) : List.zipWith (· - ·) (extract r a) (extract r b) = extract r fun t => a t - b t := by
  have : ∀ k, nth (fun t => a t - b t) k = nth a k - nth b k := fun k => by unfold nth; split_ifs <;> simp
  simp only [extract, List.zipWith_append (by simp : ((List.range r).map (nth a)).length = ((List.range r).map (nth b)).length),
    List.zipWith_map, List.zipWith_self, funext this]
variable (gt gp) in
/-- A batch on bytes, the oracles of its dealer, and the typed dealing that they stand for. -/
structure Matches (O : Oracles) (B : Batch) (c : Committee) (seed link : Bytes) (a : Deck p κ) : Prop where
  oracles : O.digest = (seen κ gt gp).digest ∧ O.challenge = (seen κ gt gp).challenge ∧ O.keyName = (seen κ gt gp).keyName ∧
    O.keyMask = (seen κ gt gp).keyMask ∧ O.points = (seen κ gt gp).points
  sid : B.sid = digestBytes a.sid
  listed : B.listed = Party.rising (listed (Gyre.Keyed.Typed.listed a.M)) ∧ (a.M a.j).isSome ∧ p.f + 2 ≤ #(listed (Gyre.Keyed.Typed.listed a.M))
  size : B.f = p.f ∧ B.len = a.r + 16 ∧ a.r ≤ p.rows ∧ a.r ≤ 2 ^ 30
  key : ∀ l, O.dealtKey seed B.sid (num a.j) (num l) = bytesOf (a.k l)
  objects : ∀ l, (num l, num a.j) ∈ B.objections ↔ a.objects l
  wrap : ∀ l, (a.M l).isSome → ∃ ct s : Bytes, (if a.objects l then O.encapsulate (B.spare.getD (B.listed.idxOf (num l)) [])
    (O.spareCoins seed B.sid (num a.j) (num l)) else linkTo O link (c.linkKey (num l))) = some (ct, s) ∧ ct.length = kemBytes ∧ s.length = 32 ∧
    a.link l = (ct, keyOf s)
namespace Matches
variable {O : Oracles} {B : Batch} {seed link : Bytes} {a : Deck p κ} (ok : p.Ok) (h : Matches gt gp O B c seed link a)
include ok h
theorem stream (l) : B.stream O (O.dealtKey seed B.sid (num a.j) (num l)) (num a.j) (num l) =
    (List.range (a.r + 16)).map (nth (gt (.stream (a.k l) a.sid a.j l))) := by
  rw [Batch.stream, h.key, h.oracles.2.2.2.2, h.sid, seen_points (by have := ok.1; omega), h.size.2.1]
theorem points (l : Party p) : Party.through (B.seeded (num a.j)) ((B.seeded (num a.j)).map fun l =>
    B.stream O (O.dealtKey seed B.sid (num a.j) l) (num a.j) l) (num l) B.len = extract a.r fun t => (a.poly gt t).at l := by
  erw [seeded_readers h.listed.1 h.size.1 (by simpa [Gyre.Keyed.Typed.listed] using h.listed.2.1) h.listed.2.2, h.size.2.1,
    through_flat ok.1 (by have := h.listed.2.2; omega) h.size.2.2.1]
  refine congrArg (extract a.r) (funext fun t => congrArg (Engine.Poly.at · l) (congrArg _ (funext fun j => ?_)))
  erw [h.stream ok, embed_stream h.size.2.2.1]; rfl
theorem sealed {l} (hl : (a.M l).isSome) : (if (num l, num a.j) ∈ B.objections then B.fresh O seed (num a.j) (num l)
    else B.seal O false seed (num a.j) (num l) (linkTo O link (c.linkKey (num l)))) = (show Bytes from (a.link l).1) ++
      bytesOf (a.k l + gt (.mask (a.objects l) (a.link l).2 (a.link l).1 a.sid a.j l (a.kappa gt l))) ∧ (show Bytes from (a.link l).1).length = kemBytes := by
  have N : p.N < 256 := by have := ok.1; omega
  obtain ⟨ct, s, e, l₁, l₂, q⟩ := h.wrap l hl
  have : ∀ f, B.seal O f seed (num a.j) (num l) (some (ct, s)) = ct ++ bytesOf (a.k l + gt (.mask f (keyOf s) ct a.sid a.j l (a.kappa gt l))) := fun f => by
    rw [Batch.seal, h.key, h.oracles.2.2.1, h.oracles.2.2.2.1, h.sid, seen_kappa N, ← xor_bytesOf, ← seen_mask (gp := gp) N _ _ _ _ _ _ l₁, bytesOf_keyOf l₂]
    rfl
  rw [q]
  refine ⟨?_, l₁⟩
  simp only [h.objects]
  cases o : a.objects l <;> simp only [o, Bool.false_eq_true, if_false, if_true] at e ⊢
  · rw [e, this]
  · rw [Batch.fresh, e, this]
theorem roll : B.listed = (Gyre.Keyed.Typed.roll (Gyre.Keyed.Typed.listed a.M)).map num := h.listed.1.trans (rising_listed _)
theorem parcels : (B.deal O (num a.j) seed (B.seals O c (num a.j) seed link)).parcels =
    (Gyre.Keyed.Typed.roll (Gyre.Keyed.Typed.listed a.M)).map fun l => ((a.parcel gt l).map (parcelBytes κ)).getD [] := by
  have N : p.N < 256 := by have := ok.1; omega
  have zip : ∀ (L : List ℕ) (f : ℕ → Bytes), L.zip (L.map f) = L.map fun l => (l, f l) := fun L f => by induction L <;> simp [*]
  simp only [Batch.deal, Batch.seals, zip, List.map_map]
  conv_lhs => enter [2]; rw [h.roll ok]
  rw [List.map_map]
  refine List.map_congr_left fun l hl => ?_
  have hl : (a.M l).isSome := by simpa [Gyre.Keyed.Typed.roll, Gyre.Keyed.Typed.listed] using hl
  simp only [Function.comp_apply, num_inj, Deck.parcel, hl, true_and]
  by_cases q : l = a.j
  · simp [q]
  rw [if_neg q, if_neg q, if_pos q, (h.sealed ok hl).1, h.points ok, h.stream ok, h.key, h.oracles.2.2.1, h.sid, seen_kappa N]
  simp only [Option.map_some, Option.getD_some, parcelBytes]
  congr 1
  erw [if_congr (seeded_iff h.listed.1 h.size.1 (by simpa [Gyre.Keyed.Typed.listed] using h.listed.2.1) h.listed.2.2 l) rfl rfl]
  split_ifs with s₁ s₂ s₂
  · rfl
  · exact absurd s₁ s₂
  · exact absurd s₂ s₁
  · rw [← extract_embed (p := p) h.size.2.2.1 (v := (List.range (a.r + 16)).map _) (by simp), embed_stream h.size.2.2.1, extract_sub]; rfl
theorem digests : (B.deal O (num a.j) seed (B.seals O c (num a.j) seed link)).parcels.flatMap (O.digest 16) =
    ((a.digests gt).map digestBytes).flatten := by
  have N : p.N < 256 := by have := ok.1; omega
  rw [h.parcels ok, List.flatMap_def, Deck.digests, List.map_map, List.map_map, h.oracles.1]
  refine congrArg _ (List.map_congr_left fun l hl => ?_)
  have hl : (a.M l).isSome := by simpa [Gyre.Keyed.Typed.roll, Gyre.Keyed.Typed.listed] using hl
  have len := (h.sealed ok hl).2
  have := h.size.2.2.2
  have some' : ∀ e : Parcel (prims κ), (show Bytes from e.ct).length = kemBytes → e.item.length ≤ 2 ^ 31 →
      (seen κ gt gp).digest 16 (parcelBytes κ e) = digestBytes (gt (.hash (.parcel (some e)))) := fun ⟨ct, k, y, item⟩ l₁ l₂ =>
    seen_digest N rfl l₁ (by
      show ((show Bytes from ct) ++ bytesOf k ++ digestBytes y ++ pack item).length + 1 < _
      rw [List.length_append, List.length_append, List.length_append, l₁, pack_length, length_bytesOf, length_digestBytes, packedLen, kemBytes]
      dsimp only at l₂; omega)
  simp only [Function.comp_apply, Deck.parcel]
  by_cases q : (a.M l).isSome ∧ l ≠ a.j
  · rw [if_pos q]
    refine some' _ len ?_
    dsimp only
    split_ifs
    · simp
    · rw [typed_flat, length_extract]; omega
  · rw [if_neg q]; exact seen_digest N rfl trivial (by simp)
theorem length_digests : (a.digests gt).length = B.listed.length := by rw [h.roll ok, Deck.digests, List.length_map, List.length_map]
theorem header : (B.deal O (num a.j) seed (B.seals O c (num a.j) seed link)).header = Head.bytes (a.head gt) := by
  have N : p.N < 256 := by have := ok.1; omega
  have many : p.f + 1 ≤ #(Party.listed (Gyre.Keyed.Typed.listed a.M)) := by have := h.listed.2.2; omega
  have few : (a.digests gt).length < 256 := by
    rw [h.length_digests ok, h.listed.1, length_rising]; exact (card_le_univ _).trans_lt (by simpa using N)
  have len : ((a.digests gt).map digestBytes).flatten.length = 64 * B.listed.length := by
    rw [length_rows (n := 64) (by simp), List.length_map, h.length_digests ok, mul_comm]
  have γ : B.gamma O (num a.j) ((a.digests gt).map digestBytes).flatten = a.gamma gt := by
    rw [Batch.gamma, List.take_of_length_le len.le, Batch.named, h.oracles.1, h.oracles.2.1, h.sid,
      seen_digest N (x := .gamma a.sid a.j (a.digests gt)) (b := digestBytes a.sid ++ byte (num a.j) :: ((a.digests gt).map digestBytes).flatten) rfl few (by
        rw [List.length_append, List.length_cons, len, ← h.length_digests ok, length_digestBytes]; omega), seen_challenge N]
    rfl
  show (B.deal O (num a.j) seed (B.seals O c (num a.j) seed link)).parcels.flatMap (O.digest 16) ++ pack (List.flatMap (fun s => List.ofFn (Party.total
    (B.gamma O (num a.j) ((B.deal O (num a.j) seed (B.seals O c (num a.j) seed link)).parcels.flatMap (O.digest 16))) s)) _) = _
  rw [h.digests ok, γ, Head.bytes, Deck.head, typed_values many, List.flatMap_def]
  erw [seeded_readers h.listed.1 h.size.1 (by simpa [Gyre.Keyed.Typed.listed] using h.listed.2.1) h.listed.2.2,
    ← header_values ok.1 many h.size.2.2.1 (fun l => by rw [Batch.stream, List.length_map, List.length_range, h.size.2.1])]
  refine congrArg (fun y => _ ++ pack (values _ (Engine.header a.r y _).sigma).flatten) (funext fun t => congrArg _ (funext fun j => ?_))
  erw [h.stream ok, embed_stream h.size.2.2.1]; rfl
end Matches
theorem Deck.trimmed (a : Deck p κ) : trim a.r (a.poly gt) = a.poly gt := by
  funext t
  unfold trim
  split_ifs with q
  · refine ((congrArg _ (funext fun l => ?_)).trans (Gyre.Keyed.Typed.through_zero _ a.j)).symm
    simp only [Deck.stream, Gyre.Keyed.spread]
    rw [if_neg (by omega), if_neg (by omega)]
  · rfl
end Gyre.Party.Bridge
