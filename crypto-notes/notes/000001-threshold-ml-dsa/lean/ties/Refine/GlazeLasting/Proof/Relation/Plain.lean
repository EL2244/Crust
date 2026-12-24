import Refine.GlazeLasting.Proof.Relation.Offsets
import Refine.GlazeLasting.Proof.Argue.Plain.Setup
/-! # The plain layout -/
noncomputable section
namespace Refine.GlazeLasting.Rel
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical Finset ControlFlow
open Common (Bytes)
open Mldsa (Gives read)
open Glaze (F Four Flow Runs Words64 Holds Canon cshake fp fourOf ip text strs stream digest two eight)
open glaze_proof.field (Fp)
open Glaze.Argument hiding bits Checks climb combined digest Digest distinct entry HashersIs laterPlaces layer LayoutIs leafDigest leafPlaces leafValues offsets Opens part Placed point SetupIs Shaped ShapeIs turned verify
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Rel Argue Merged GlazeLasting.Relation
attribute [local irreducible] Glaze.Runs

theorem plain_lay {p} (h : Plain.SizesAre p plain) : Lay p plain :=
  ⟨.inl ⟨rfl, rfl⟩, h.width, h.rows, ⟨h.hash, rfl⟩, Plain.cap_bytes_spec rfl h, fun c hc root x hr test V hv => Plain.block_digest_spec rfl h c hc root x hr test V hv⟩
theorem plain_ready {su} (h : Plain.SetupIs su plain (pairs 84)) : Ready su plain :=
  ⟨plain_lay h.p, by decide, spec_mono (Plain.sum_new h) fun _ x => ⟨x.lin, x.quad, x.target⟩, fun t ht n => Plain.combinations_runs h t ht n⟩
theorem plain_sums {r y} (h : y.length = plain.mixes ∧ List.Forall₂ (SumOn 25 plain.rows) r y) : Plain.SumsAre r y plain (pairs 84) :=
  ⟨h.1, h.2.imp fun _ _ x => ⟨x.1, x.2.1, x.2.2⟩⟩
theorem plain_setup {p} (h : Plain.SizesAre p plain) : relation.setup p ⦃ su => Plain.SetupIs su plain (pairs 84) ∧ su.p = p ⦄ :=
  setup_pairs (plain_lay h) fun v e => by
    replace e : pairsOf v.val = pairs 84 := e
    have := Plain.setup_new' p plain rfl h v (by rw [show v.length = (pairsOf v.val).length by simp [pairsOf], e]; decide)
    rwa [e] at this
theorem plain_is : Plain.SizesAre relation.PLAIN plain := by
  unfold relation.PLAIN glaze_joined.form.NARROW glaze_joined.form.NARROW_BLOCK
  constructor <;> first | rfl | simp [plain]
theorem plain_most : relation.most relation.PLAIN ⦃ r => r.val = 23547 + 200 * 48 ⦄ := by
  unfold relation.most relation.FRONT
  have := usize_big
  have a : plain.fixedBits = 165536 ∧ plain.mostNodes = 200 := by decide +kernel
  have hh : relation.PLAIN.digest.val = 48 := plain_is.hash
  simp only [if_true, bind_assoc_eq]
  step with Plain.fixed_bits_spec rfl plain_is as ⟨i, hi⟩
  step with sent_bits as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨f, hf⟩
  step with Plain.most_nodes_spec rfl plain_is as ⟨n, hn⟩
  have : n.val * relation.PLAIN.digest.val = 200 * 48 := by rw [hn, a.2, hh]
  step as ⟨k, hk⟩
  step as ⟨r, hr⟩
  rw [hr, hk, hf, h2, hi, h1, a.1, this]

end Refine.GlazeLasting.Rel
