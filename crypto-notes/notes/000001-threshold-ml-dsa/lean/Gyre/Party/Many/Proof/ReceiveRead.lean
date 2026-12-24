import Gyre.Party.Many.Proof.ReceiveBytes
import Gyre.Party.Bridge.Proof.DeliverTestBytes
/-! # What a newcomer reads from each giver, on bytes and as typed values -/
noncomputable section
namespace Gyre.Party.Many
open Common Gyre.Circuit Classical Finset
open Gyre.Engine (Setup Party)
open Gyre.Keyed (Key Digest Long)
open Gyre.Party.Bridge (Width wd Sizes bytesOf keyOf digestOf digestBytes length_digestBytes digestBytes_inj)
open Gyre.Records.Typed (In Gift Gifts)
variable {p : Setup} {κ : Fixed} {K : ℕ} [Width] (gt : (x : In p (primitives p κ K)) → x.Out)

/-- The gifts whose signature and digest at place k hold. -/
def passing (ok : Party p → Digest → Bytes → Prop) (who : Reshare.Committee p) (k : ℕ) (task sid V : Digest) (gifts : Gifts p (primitives p κ K))
    (i : Party p) : Option (List Digest × Gift (primitives p κ K)) := (gifts i).elim none fun g =>
  if i ∈ who.members ∧ ok i (gt (.hash (.given task sid V g.1))) g.2.1 ∧ g.1[k]? = some (gt (.hash (.gift g.2.2))) then some (g.1, g.2.2) else none
/-- Their values less the pads of newcomer number j. -/
def unpadded (dk : Bytes) (who : Reshare.Committee p) (j : ℕ) (sid V : Digest) (good : Party p → Option (List Digest × Gift (primitives p κ K)))
    (i : Party p) : Option (List Fq) := (good i).elim none fun g =>
  some (List.ofFn fun k => g.2.2 k - nth (gt (.give ((primitives p κ K).opens dk g.2.1) g.2.1 sid V (num who i) j) : Long) k)
/-- The oracles that a newcomer calls read the typed table. -/
structure Opens (O : Oracles) : Prop where
  digest : ∀ {x k b}, raw κ K wd (.hash x) = some (.digest, byte k :: b) → Fits κ K (In.hash x) → b.length + 1 < 2 ^ 64 →
    O.digest k b = digestBytes (gt (.hash x))
  pad : ∀ k sid V {i j} {ct : Bytes}, i < 256 → j < 256 → ct.length = kemBytes →
    O.givePad (bytesOf k) (digestBytes sid) i j (digestBytes V) ct = nth (gt (.give k ct sid V i j))
  decaps : O.decapsulate = κ.decapsulate
variable {gt} {O : Oracles} {b link : Bytes} {x : Task} {who : Reshare.Committee p} {n j : ℕ} {givers : List ℕ} {task : Digest}
  {ok : Party p → Digest → Bytes → Prop}

theorem digest_iff {u : Bytes} (h : u.length = 64) {e : Digest} : digestBytes e = u ↔ digestOf u = e :=
  ⟨fun q => digestBytes_inj.1 ((digest_whole h).trans q.symm), fun q => q ▸ digest_whole h⟩
theorem read_eq (sz : Sizes κ) (hO : Opens gt O) (seed : (O.linkKemSeed link).length = 64) (name : x.name O = digestBytes task)
    (hok : ∀ i ∈ who.members, ∀ d σ, ok i d σ ↔ x.who.signed O (num who i) "gyre/given" (digestBytes d) σ)
    (zero : ∀ i ∉ who.members, num who i = 0) (hg : ∀ i ∈ givers, 0 < i ∧ i < 256) (hj : 1 ≤ j ∧ j ≤ n) (hn : n ≤ 128) (long : 128 ≤ b.length)
    (len : b.length = 129 + givers.length * (1 + giftSize n)) (i : Party p) :
    unpadded gt (O.linkKemSeed link) who j (digestOf (b.take 64)) (digestOf (cut b 64 64))
      (passing gt ok who (j - 1) task (digestOf (b.take 64)) (digestOf (cut b 64 64)) (giftsIn κ K who n givers b)) i =
      if num who i ∈ givers then unwrap O x n j link (num who i) b (giftAt n givers (num who i)) else none := by
  unfold unpadded passing giftsIn
  dsimp only
  split_ifs with hi
  swap; · rfl
  have mem : i ∈ who.members := by_contra fun h => by have := (hg _ hi).1; rw [zero i h] at this; omega
  have le := giftAt_le len hi
  have s₁ : digestBytes (digestOf (b.take 64)) = b.take 64 := digest_whole (by rw [List.length_take]; omega)
  have s₂ : digestBytes (digestOf (cut b 64 64)) = cut b 64 64 := digest_whole (cut_fits (by omega))
  unfold unwrap
  change Option.elim (Option.elim (Option.map _ (unpack (cut b (giftAt n givers (num who i) + 64 * n + sigBytes) _) _ _)) _ _) _ _ = _
  change _ + (64 * n + sigBytes + kemBytes + packedLen 1280) ≤ _ at le
  simp only [show 129 + givers.length + givers.idxOf (num who i) * (64 * n + sigBytes + kemBytes + packedLen 1280) =
    giftAt n givers (num who i) from rfl]
  generalize giftAt n givers (num who i) = k at le ⊢
  have lw : (cut b (k + 64 * n + sigBytes) (kemBytes + packedLen 1280)).length = kemBytes + packedLen 1280 := cut_fits (by omega)
  generalize cut b (k + 64 * n + sigBytes) (kemBytes + packedLen 1280) = w at lw ⊢
  rcases e : unpack w kemBytes 1280 with _ | v
  · split <;> rfl
  have ct : (w.take kemBytes).length = kemBytes := by rw [List.length_take, lw]; omega
  have d₁ := hO.digest (x := .gift (w.take kemBytes, fun c => v.getD c 0)) (k := 23) (b := w) (by
    simp only [raw, giftBytes]; exact congrArg (fun u => some (Label.digest, byte 23 :: u)) (parcel_parts lw e)) ct
    (by rw [lw]; norm_num [kemBytes, packedLen])
  have d₂ := hO.digest (x := .given task (digestOf (b.take 64)) (digestOf (cut b 64 64))
    ((List.range n).map fun l => digestOf (cut b (k + 64 * l) 64))) (k := 22) (b := x.name O ++ b.take 128 ++ cut b k (64 * n)) (by
      simp only [raw, s₁, s₂, cut_digests (show k + 64 * n ≤ b.length by omega), name, take_halves, List.append_assoc, List.cons_append]) trivial
    (by rw [List.length_append, List.length_append, name, length_digestBytes, List.length_take, cut_fits (by omega)]; omega)
  obtain ⟨s, hs, ls⟩ := sz.decap _ _ seed ct
  have opens : (primitives p κ K).opens (O.linkKemSeed link) (w.take kemBytes) = keyOf s := by
    simp only [primitives, Bridge.prims, Option.mem_def.1 hs, Option.getD_some]
  have pad := hO.pad (keyOf s) (digestOf (b.take 64)) (digestOf (cut b 64 64)) (hg _ hi).2 (show j < 256 by omega) ct
  rw [Bridge.Test.bytes_key ls, s₁, s₂] at pad
  have at' : ((List.range n).map fun l => digestOf (cut b (k + 64 * l) 64))[j - 1]? = some (digestOf (cut b (k + 64 * (j - 1)) 64)) := by
    rw [List.getElem?_map, List.getElem?_range (by omega)]; rfl
  simp only [Option.map_some, Option.elim_some, Gave, giveText, d₁, d₂, hok i mem, mem, true_and, at', Option.some.injEq,
    digest_iff (cut_fits (show k + 64 * (j - 1) + 64 ≤ b.length by omega)), hO.decaps, Option.mem_def.1 hs, and_comm (a := _ = _)]
  split_ifs
  · rw [← opens] at pad
    simp only [Option.elim_some, Option.bind_eq_bind, Option.bind_some, pad]
    refine congrArg some (List.ext_getElem (by rw [List.length_ofFn, List.length_mapIdx, (unpack_some e).1]) fun c h h' => ?_)
    rw [List.getElem_ofFn, List.getElem_mapIdx, List.getD_eq_getElem _ _ (by simpa using h')]
  · rfl
/-- The gifts that open on bytes are the list of what the typed newcomer reads. -/
theorem lists_of (okc : who.Ok) (nd : givers.Nodup) (onto : ∀ i ∈ givers, ∃ l ∈ who.members, num who l = i)
    (hg : ∀ i ∈ givers, 0 < i) (zero : ∀ i ∉ who.members, num who i = 0) {got : Party p → Option (List Fq)}
    (h : ∀ i, got i = if num who i ∈ givers then unwrap O x n j link (num who i) b (giftAt n givers (num who i)) else none) :
    Lists who got (opening O x n j link givers b) := by
  refine ⟨nd.sublist opening_sub, fun a => mem_opening.trans ⟨fun ⟨ha, e⟩ => ?_, fun ⟨i, _, e, q⟩ => ?_⟩, fun i hi => by_contra fun c => ?_⟩
  · obtain ⟨l, hl, q⟩ := onto _ ha
    exact ⟨l, hl, q, by rw [h, q, if_pos ha, e]⟩
  · rw [h, e] at q
    exact Option.ite_none_right_eq_some.1 q
  · rw [h, zero i c, if_neg fun q => lt_irrefl _ (hg _ q)] at hi; cases hi
end Gyre.Party.Many
