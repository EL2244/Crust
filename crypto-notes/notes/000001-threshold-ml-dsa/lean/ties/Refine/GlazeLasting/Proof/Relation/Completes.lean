import Refine.GlazeLasting.Proof.Relation.Begun
import Refine.GlazeLasting.Proof.Relation.Verify
import Refine.GlazeLasting.Proof.Argue.Plain.Whole.Check
import Refine.GlazeLasting.Statement.Complete
/-! # The plain verifier accepts an honest proof -/
noncomputable section
namespace Refine.GlazeLasting.Prover
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange many sample)
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Prover GlazeJoined.Whole Argue Merged GlazeLasting.Relation

attribute [local irreducible] readEntries readF readB check testMatrix Merged.combined opening closing in
theorem verify_at (H s B) : verify H s B = if ¬ s.Formed ∨ 23547 + 200 * 48 < B.length then some none else
    let (m, i) := Rel.readPlain B (some 0)
    if narrow.bound < Glaze.sq m.z then some none else (do
    let G ← testMatrix H (withMask (opening H plain s m) m.masked)
    let γ ← Merged.combined H plain s G m
    let r ← check H plain s.context (pairs 84) m.root m.test (offsets 25 m) γ label (closing H plain s m) B i
    pure (if ∃ x ∈ r, Ended B x.2 then some (opened H plain s m) else none)) := by
  unfold verify Rel.readPlain; rfl
theorem bind_at {α β : Type} {x : Soft α} {f : α → Soft β} {s a s'} (h : x s = (a, s')) : (x >>= f) s = f a s' := by
  simp only [bind, StateT.bind, h]
attribute [local irreducible] Merged.combined trials sealing masks opening closing laws testMatrix begun finish check capOf combinations in
theorem completes : GlazeLasting.Relation.Completes := by
  intro H b s d cap first x l k r fresh π hc hl hk ha hat hp
  obtain ⟨_ | ⟨c, m, g⟩, hb, hp⟩ := Option.bind_eq_some_iff.1 hp
  · cases hp
  obtain ⟨_ | u, hu, hp⟩ := Option.map_eq_some_iff.1 hp
  · cases hp
  obtain rfl : bitsToBytes (bytesToBits m.root ++ bitsF m.test ++ entryBits m ++ u) = π := by simpa using hp
  obtain ⟨formed, ctx, mask, i, y, G, hm, sealed, held, lw, ⟨e1, e2⟩, hG, hγ, bound, long, e4, e3, met⟩ := begun_facts (.inl ⟨rfl, rfl⟩) ha hb
  simp only [commitBlock, Merged.sealed, hm, sealed, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq,
    Prod.mk.injEq] at hc
  obtain ⟨c', hc, rfl, rfl⟩ := hc
  obtain ⟨γ, -, q⟩ := Option.map_eq_some_iff.1 hc
  have cp : c'.cap = capOf H plain b.context y.1 := by rw [← q]; rfl
  obtain rfl : c' = c := by rw [cp, hc] at held; exact Option.some.inj held
  have sl : c'.sealed = y.1 := by rw [← q]; rfl
  have own : Own H plain b.context c' γ := by rw [Own, sl, q]
  obtain ⟨z1, z2⟩ := Plain.Whole.own_sizes own
  replace z1 : m.root.length = 48 := e1 ▸ z1
  replace z2 : m.test.length = 952 := by rw [e2, z2]; decide +kernel
  generalize hY : bytesToBits m.root ++ bitsF m.test ++ entryBits m ++ u = Y
  have told := says_all Y 0 0 (by omega)
  simp only [zeros, List.replicate_zero, List.append_nil] at told
  have told' := told
  rw [← hY] at told'
  obtain ⟨t123, t4⟩ := told'.split; obtain ⟨t12, t3⟩ := t123.split; obtain ⟨t1, t2⟩ := t12.split
  rw [hY] at t1 t2 t3 t4
  have r1 := t1.readB z1.symm; have r2 := t2.readF z2.symm; have r3 := read_entries m t3 long
  have lY : Y.length = 8 * 48 + 44 * 952 + 22839 + u.length := by rw [← hY]; simp only [List.length_append, bytes_bits, bitsF_length, z1, z2, long.bits]
  simp only [List.length_append, bytes_bits, bitsF_length, z1, z2, long.bits, zero_add] at r1 r2 r3 t4
  obtain ⟨n, hn, ck, len⟩ := Plain.Whole.check_finish rfl (sl ▸ Plain.Whole.sealing_good rfl sealed lw) (by rw [sl]; exact hc) (Rel.spots (.inl ⟨rfl, rfl⟩)).inside
    (fun j _ => met j) hu t4
  have a : plain.fixedBits = 165536 ∧ plain.mostNodes = 200 ∧ plain.tests * plain.span = 952 ∧ plain.hash = 48 := by decide +kernel
  rw [a.1, a.2.2.1, a.2.2.2] at len
  have en := ended Y 0 (8 * 48 + 44 * 952 + 22839 + u.length) lY.le (by rw [lY, add_zero])
  simp only [zeros, List.replicate_zero, List.append_nil] at en
  have rd : Rel.readPlain (bitsToBytes Y) (some 0) = (m, some (8 * 48 + 44 * 952 + 22839)) := by
    rw [Rel.readPlain, bind_at r1, bind_at r2, r3]
  rw [verify_at, if_neg (by rw [bytes_len, not_or, not_not]; exact ⟨formed, by omega⟩)]
  simp only [rd, not_lt.2 bound, if_false, hG, hγ, e1, e2, ctx, ck, Option.bind_eq_bind, Option.bind_some, Option.pure_def, leaf_at hl hm hk]
  rw [if_pos ⟨_, rfl, en⟩, opened, ctx, e1, e2, e4, e3, hat]; rfl

end Refine.GlazeLasting.Prover
