import Refine.GlazeJoined.Proof.Sent
import Refine.GlazeJoined.Proof.Setup
import Refine.GlazeJoined.Proof.Roots
import Refine.GlazeJoined.Proof.Relation.Sums
import Refine.GlazeJoined.Proof.Relation.Rows
/-! # The steps that prover and verifier share -/
noncomputable section
namespace Refine.GlazeJoined
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_joined Classical Finset
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open Glaze.Argument (Rows After At InterpIs Fps used eval)
open glaze_proof.field (Fp)
open Rel
attribute [local irreducible] Glaze.Runs

theorem well_formed_spec (s : relation.Statement) : relation.well_formed s ⦃ b => b = true ↔ (input s).Formed ⦄ :=
  well_formed_spec' s
theorem bits_at_spec {l L} (h : LayoutIs l L) : relation.bits_at l ⦃ r => r.val = L.bits ⦄ :=
  bits_at_spec' h
theorem end_spec {l L} (h : LayoutIs l L) : relation.end l ⦃ r => r.val = 833 ⦄ :=
  end_spec' h
theorem leaf_place_spec (i : Usize) (h : i.val < 267) : relation.leaf_place i ⦃ r => r.val = leafPlaces[i.val]! ∧ r.val < 533 ⦄ :=
  leaf_place_spec' i h
theorem later_place_spec (i : Usize) (h : i.val < 133) : relation.later_place i ⦃ r => r.val = laterPlaces[i.val]! ∧ r.val < 533 ⦄ :=
  later_place_spec' i h
theorem first_bit_spec (k : Usize) (h : k.val ≤ 9) :
    relation.first_bit k ⦃ r => r.val = [0, 17, 80, 93, 106, 123, 140, 162, 182, 215][k.val]! ⦄ :=
  first_bit_spec' k h
theorem leaf_digest_spec {l L} (h : LayoutIs l L) (c : Slice U8) (hc : c.length < 2 ^ 30) (a : U64) (salt : Std.Array U8 32#usize) (v : Slice Fp)
    (V : List F) (hv : Holds v.val V) : relation.leaf_digest l c a salt v ⦃ d => Padded d (leafDigest cshake L (bytes c.val) a.val (bytes salt.val) V) ⦄ :=
  leaf_digest_spec' h c hc a salt v V hv
theorem opening_spec {s L} (hs : InputOk s L) (hf : (input s).Formed) {m M} (hm : HeadIs m L (input s).context M) :
    relation.opening s m ⦃ t => After t.x "glaze-joined/proof" (opening cshake L (input s) M) ⦄ :=
  opening_spec' hs hf hm
theorem with_mask_spec {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) (v : Slice Fp) (V : List F) (hv : Holds v.val V) :
    relation.with_mask t v ⦃ t' s => After t'.x l (withMask T V) ∧ Gives s (Glaze.Argument.challenges cshake l (withMask T V) "matrix") 0 ⦄ :=
  with_mask_spec' t ht v V hv
theorem absorb_later_spec {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) {m L ctx M} (hm : SentIs m L ctx M) :
    relation.absorb_later t m ⦃ t' => After t'.x l (T ++ Glaze.Argument.taggedF "z" (residues M.z) ++ Glaze.Argument.taggedF "later" M.later ++
      Glaze.Argument.tagged "bits" (M.flips.flatMap (le 1))) ⦄ :=
  absorb_later_spec' t ht hm
theorem matrix_runs (_w64 : Words64) {l L} (h : LayoutIs l L) {T} (s : mldsa.keccak.Stream)
    (hs : Gives s (Glaze.Argument.challenges cshake "glaze-joined/proof" T "matrix") 0) :
    Runs (short.matrix l.test s) (testMatrix cshake L T) fun r y => ints r.1.val = y :=
  matrix_runs' h s hs
theorem testMatrix_good {H L T G} (h : testMatrix H L T = some G) : G.length = L.rows * 257 ∧ ∀ x ∈ G, |x| ≤ 190 :=
  testMatrix_good' h
theorem squares_spec (x : Slice I64) (h : Glaze.sq (ints x.val) < 2 ^ 63) : short.squares x ⦃ r => r.val = Glaze.sq (ints x.val) ⦄ :=
  squares_spec' x h
theorem offsets_spec {l L} (h : LayoutIs l L) {m ctx M} (hm : SentIs m L ctx M) :
    relation.offsets l m ⦃ d => Holds d.val.val ((List.range (17 * L.block.rows)).map M.offsets) ⦄ :=
  offsets_spec' h hm
theorem sums_runs (_w64 : Words64) {s L su} (hs : InputOk s L) (hf : (input s).Formed) (hu : SetupIs su L.block L.pairs) (g : Slice I16)
    (hg : g.length = L.rows * 257) {m ctx M} (hm : SentIs m L ctx M) {l T} (t : glaze_proof.hash.Transcript) (ht : After t.x l T) :
    Runs (relation.sums su s g m t) (combinations cshake L.block (laws L (input s) (ints g.val) M) l T) fun r y => SumsAre r.val y L.block L.pairs :=
  sums_runs' hs hf hu g hg hm t ht
theorem key_opening_spec {su S pairs} (hu : SetupIs su S pairs) (c : Slice U8) (hc : c.length < 2 ^ 30) (d : Digest) (x : Bytes)
    (hd : Padded d x ∧ x.length = S.hash) (binding : Digest) (U : Upsilon) (hU : RowWords U) (t : Fours) (ht : Words t.val) :
    keyblock.opening su c d binding U t ⦃ r => After r.x "glaze-joined/key-proof" (keyOpening (bytes c.val) x (bytes binding.val) (rowsOf U) (fourOf t)) ⦄ :=
  key_opening_spec' hu c hc d x hd binding U hU t ht
theorem places_spec (t : Usize) (h : t.val < 128) : keyblock.places t ⦃ r => (r.1.val, r.2.1.val, r.2.2.val) = ((reach t.val).1, (reach t.val).2.1, ((reach t.val).2.2 : ℤ)) ⦄ :=
  places_spec' t h
theorem key_end_spec {l L} (h : LayoutIs l L) : keyblock.end l ⦃ r => r.val = 1292 ⦄ :=
  key_end_spec' h
theorem key_sums_runs (_w64 : Words64) {su S} (hu : SetupIs su S keyPairs) (hS : S.rows = 76) (U : Upsilon) (hU : RowWords U) (t : Fours) (ht : Words t.val)
    {l T} (tr : glaze_proof.hash.Transcript) (h : After tr.x l T) :
    Runs (keyblock.sums su U t tr) (combinations cshake S (keyLaws (rowsOf U) (fourOf t)) l T) fun r y => SumsAre r.val y S keyPairs :=
  key_sums_runs' hu hS U hU t ht tr h

end Refine.GlazeJoined
