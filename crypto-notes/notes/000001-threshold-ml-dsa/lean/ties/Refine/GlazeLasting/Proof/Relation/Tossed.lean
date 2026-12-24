import Refine.GlazeLasting.Proof.Relation.Offsets
import Refine.GlazeJoined.Proof.Base.Trees
import Refine.GlazeLasting.Proof.Argue.Tossed.Setup
/-! # The tossed layout -/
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

theorem tossed_lay {p} (h : Tossed.SizesAre p tossed) : Lay p tossed :=
  ⟨.inr ⟨rfl, rfl⟩, h.width, h.rows, ⟨h.hash, rfl⟩, Tossed.cap_bytes_spec rfl h, fun c hc root x hr test V hv => Tossed.block_digest_spec rfl h c hc root x hr test V hv⟩
theorem tossed_ready {su} (h : Tossed.SetupIs su tossed (pairs 81)) : Ready su tossed :=
  ⟨tossed_lay h.p, by decide, spec_mono (Tossed.sum_new h) fun _ x => ⟨x.lin, x.quad, x.target⟩, fun t ht n => Tossed.combinations_runs h t ht n⟩
theorem tossed_sums {r y} (h : y.length = tossed.mixes ∧ List.Forall₂ (SumOn 26 tossed.rows) r y) : Tossed.SumsAre r y tossed (pairs 81) :=
  ⟨h.1, h.2.imp fun _ _ x => ⟨x.1, x.2.1, x.2.2⟩⟩
theorem tossed_setup {p} (h : Tossed.SizesAre p tossed) : relation.setup p ⦃ su => Tossed.SetupIs su tossed (pairs 81) ∧ su.p = p ⦄ :=
  setup_pairs (tossed_lay h) fun v e => by
    replace e : pairsOf v.val = pairs 81 := e
    have := Tossed.setup_new' p tossed rfl h v (by rw [show v.length = (pairsOf v.val).length by simp [pairsOf], e]; decide)
    rwa [e] at this
theorem tossed_is : Tossed.SizesAre relation.TOSSED tossed := by
  unfold relation.TOSSED relation.PLAIN glaze_joined.form.NARROW glaze_joined.form.NARROW_BLOCK
  constructor <;> first | rfl | simp [tossed]
theorem p_eq : relation.tossed.P = relation.TOSSED := by unfold relation.tossed.P; rfl
theorem p_is : Tossed.SizesAre relation.tossed.P tossed := p_eq ▸ tossed_is
theorem tossed_numbers : tossed.degree = 85 ∧ tossed.columns = 102 ∧ tossed.span = 45 ∧ tossed.mostNodes = 104 ∧ tossed.lines = 93 := by decide +kernel
theorem first_spec : relation.tossed.FIRST ⦃ r => r.val = 8772 ⦄ := by
  unfold relation.tossed.FIRST relation.tossed.AT_POINT
  have := usize_big
  obtain ⟨n1, n2, -⟩ := tossed_numbers
  have a : relation.tossed.P.combinations.val = 5 := p_is.mixes
  have b : relation.tossed.P.layers.val = 3 := p_is.layers
  have c : relation.tossed.P.positions.val = 11 := p_is.positions
  have d : relation.tossed.P.points.val = 5 := p_is.points
  simp only [bind_assoc_eq]
  step with Tossed.degree_spec rfl p_is as ⟨i, hi⟩
  have : relation.tossed.P.combinations.val * i.val = 425 := by rw [a, hi, n1]
  step as ⟨i1, h1⟩
  step with Tossed.columns_spec rfl p_is as ⟨j, hj⟩
  step as ⟨j1, e1⟩
  have : relation.tossed.P.layers.val * relation.tossed.P.positions.val = 33 := by rw [b, c]
  step as ⟨j2, e2⟩
  step as ⟨i2, h2⟩
  have : relation.tossed.P.points.val * i2.val = 650 := by rw [d]; omega
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step with sent_bits as ⟨i6, h6⟩
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨r, hr⟩
  rw [hr, show i8.val = 70171 by omega]
theorem first_eq : relation.tossed.FIRST = ok 8772#usize := by
  obtain ⟨r, e, h⟩ := spec_imp_exists first_spec
  rw [e, UScalar.eq_of_val_eq (i := r) (j := 8772#usize) h]
theorem test_size : (do let i ← relation.tossed.P.test_length; relation.tossed.P.tests * i : Result Usize) ⦃ r => r.val = 540 ⦄ := by
  have := usize_big
  step with Tossed.test_length_spec rfl p_is as ⟨i, hi⟩
  have : relation.tossed.P.tests.val * i.val = 540 := by rw [p_is.tests, hi, tossed_numbers.2.2.1]; rfl
  step as ⟨r, hr⟩
  omega
theorem tossed_most : relation.most relation.tossed.P ⦃ r => r.val = 21453 ⦄ := by
  unfold relation.most relation.tossed.SECOND
  have := usize_big
  have w : relation.tossed.P.width.val = 26 := p_is.width
  have w' : relation.PLAIN.width.val = 25 := by unfold relation.PLAIN; rfl
  rw [if_neg (by scalar_tac), first_eq]
  simp only [bind_assoc_eq, bind_tc_ok]
  step with Tossed.test_length_spec rfl p_is as ⟨i, hi⟩
  have : relation.tossed.P.tests.val * i.val = 540 := by rw [p_is.tests, hi, tossed_numbers.2.2.1]; rfl
  step as ⟨i1, h1⟩
  have : relation.tossed.P.positions.val * relation.tossed.P.layers.val = 33 := by rw [p_is.positions, p_is.layers]; rfl
  step as ⟨i2, h2⟩
  have : i2.val * relation.tossed.P.width.val = 858 := by rw [w]; omega
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨i5, h5⟩
  step as ⟨i6, h6⟩
  have : i6.val = 7689 := by rw [h6, show i5.val = 61512 by omega]
  step as ⟨f, hf⟩
  step with Tossed.most_nodes_spec rfl p_is as ⟨n, hn⟩
  have : n.val * relation.tossed.P.digest.val = 104 * 48 := by rw [hn, tossed_numbers.2.2.2.1, p_is.hash]; rfl
  step as ⟨k, hk⟩
  step as ⟨r, hr⟩
  omega
theorem string_spec (s : relation.Statement) (d : Digest) (x : Bytes) (hd : Short d x) (first : Slice U8) :
    relation.tossed.string s d first ⦃ r => Short r (firstString cshake (input s) x (bytes first.val)) ⦄ := by
  unfold relation.tossed.string
  have hh : relation.tossed.P.digest.val = 48 := p_is.hash
  step as ⟨s0, e0⟩
  step with labelled_after s0 "glaze-lasting/first" (by rw [e0]; decide) (by decide) (by rw [e0]; simp) as ⟨y, hy⟩
  step as ⟨s1, e1⟩
  step with after_string y s1 hy (by rw [e1]; simp) as ⟨x1, h1⟩
  step as ⟨u, u1, u2⟩
  step with after_absorb x1 u h1 as ⟨x2, h2⟩
  step as ⟨s3, e3⟩
  step with after_absorb x2 s3 h2 as ⟨x3, h3⟩
  step with after_absorb x3 first h3 as ⟨x4, h4⟩
  step with after_finish x4 h4 as ⟨t, ht⟩
  rw [head_of u1, hh, ← hd.2, used_padded hd.1, List.nil_append, e1, e3, to_slice_val, to_slice_val] at ht
  step as ⟨o, back, o1, o2, o3⟩
  step with Mldsa.squeeze_spec t o ht as ⟨t', z, g1, g2, g3⟩
  have lz : z.val.length = 48 := by scalar_tac
  refine ⟨?_, read_length ..⟩
  rw [Padded, o3, setSlice_zero _ _ (by simp; omega), bytes_append, g2, lz, zeros_drop, firstString, short, read_length]
  congr 2 <;> scalar_tac

end Refine.GlazeLasting.Rel
