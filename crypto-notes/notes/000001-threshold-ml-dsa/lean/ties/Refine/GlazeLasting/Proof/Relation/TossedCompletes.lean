import Refine.GlazeLasting.Proof.Relation.Begun
import Refine.GlazeLasting.Proof.Argue.Tossed.Whole.Check
import Refine.GlazeLasting.Statement.Complete
/-! # The tossed verifier accepts both parts of an honest proof -/
noncomputable section
namespace Refine.GlazeLasting.Prover
open Classical Finset Rust
open Common (Bytes)
open Fips204 (integerToBits bytesToBits bitsToBytes bitsToInteger)
open Glaze (F Hash Flow)
open Glaze.Argument (eval lagrange many sample)
open GlazeJoined hiding Sizes blockDigest testChallenge treeLeaf treeNode combinations points positions point wanted whole solved combined leafValues check Sealed sealing grown Held onCap reopen commit finish Input laws opening closing leafDigest testMatrix trials verify Block Leaf masks commitBlock salt less leaves witness prove input blockOf leafOf InputOk LeafOk failOf Verifies Proves Placed
open GlazeJoined.Prover GlazeJoined.Whole Argue Merged GlazeLasting.Relation

attribute [local irreducible] Merged.combined trials sealing masks opening closing laws testMatrix begun front back Argue.checkFront checkBack capOf combinations in
theorem tossedCompletes : TossedCompletes := by
  intro H b s root cap γ d first x l k r fresh y P hr hd hl hk ha hat hp hP
  obtain ⟨_ | ⟨c, m, g⟩, hb, hp⟩ := Option.bind_eq_some_iff.1 hp
  · cases hp
  obtain ⟨_ | ⟨u, T⟩, hu, hp⟩ := Option.map_eq_some_iff.1 hp
  · cases hp
  obtain rfl : (⟨c, s.context, bitsToBytes (entryBits m ++ u), firstString H s (c.digest H tossed s.context) (bitsToBytes (entryBits m ++ u))⟩ : Part) = y := by
    simpa using hp
  obtain ⟨formed, ctx, mask, i, z, G, hm, sealed, held, lw, ⟨e1, e2⟩, hG, hγ, bound, long, e4, e3, met⟩ := begun_facts (.inr ⟨rfl, rfl⟩) ha hb
  simp only [rootBlock, digestUnder, Merged.sealed, hm, sealed, Option.bind_eq_bind, Option.bind_some, Option.pure_def, Option.map_some, Option.some.injEq,
    Prod.mk.injEq] at hr hd held
  obtain ⟨rfl, rfl⟩ := hr
  subst hd
  have sl : c.sealed = z.1 := by rw [← held]; rfl
  have own : Own H tossed b.context c γ := by rw [Own, sl, held]
  have rt : rootOf H tossed (capOf H tossed b.context z.1) = c.root := by rw [← held]; rfl
  have ts : z.1.test tossed γ = c.test := by rw [← held]; rfl
  have good : Good tossed c.sealed ((byPlace 26 mask).getD · 0) := sl ▸ Tossed.Whole.sealing_good rfl sealed lw
  have z2 : c.test.length = 540 := by rw [(Tossed.Whole.own_sizes own).2]; decide +kernel
  rw [rt, ts]
  generalize hA : entryBits m ++ u = A
  generalize hB : bitsF c.test ++ back H tossed s.context c P = B
  have tA := says_all A 0 0 (by omega); have tB := says_all B 0 0 (by omega)
  simp only [zeros, List.replicate_zero, List.append_nil] at tA tB
  have tA' := tA; have tB' := tB
  rw [← hA] at tA'; rw [← hB] at tB'
  obtain ⟨a1, a2⟩ := tA'.split; obtain ⟨b1, b2⟩ := tB'.split
  rw [hA] at a1 a2; rw [hB] at b1 b2
  have r1 := read_entries m a1 long; have r2 := b1.readF z2.symm
  obtain ⟨E, gE, cf, lu⟩ := Tossed.Whole.front_checks rfl good (Rel.spots (.inr ⟨rfl, rfl⟩)).inside (fun j _ => met j) hu a2
  rw [ctx] at b2
  have cb := (Tossed.Whole.back_checks rfl good.sized own gE hP b2).1
  have lA : A.length = 70171 := by rw [← hA, List.length_append, long.bits, lu]; decide +kernel
  have eA := ended A 0 (0 + (entryBits m).length + u.length) (by rw [← hA]; simp) (by rw [← hA]; simp)
  have eB := ended B 0 (0 + (bitsF c.test).length + (back H tossed b.context c P).length) (by rw [← hB, ctx]; simp) (by rw [← hB, ctx]; simp)
  simp only [zeros, List.replicate_zero, List.append_nil] at eA eB
  have l8 : (bitsToBytes A).length = 8772 := by rw [bytes_len, lA]
  rw [e1, e2] at r1
  unfold verifyTossed Part.opened
  simp only [hB]
  rw [if_neg (by rw [List.length_append, l8, not_or, not_not]; exact ⟨formed, by omega⟩), List.take_left' l8, List.drop_left' l8]
  simp only [r1, r2, not_lt.2 bound, if_false, hG, hγ, ctx, cf, cb, Option.bind_eq_bind, Option.bind_some, Option.pure_def, leaf_at hl hm hk]
  rw [if_pos ⟨_, rfl, eA, eB⟩, opened, ctx, e1, e2, e4, e3, hat]; rfl

end Refine.GlazeLasting.Prover
