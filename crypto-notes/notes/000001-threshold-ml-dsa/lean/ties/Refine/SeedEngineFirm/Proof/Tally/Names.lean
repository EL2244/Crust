import Refine.SeedEngineFirm.Statement.Tally
import Refine.SeedEngineFirm.Proof.Base
import Refine.SeedEngine.Proof.Plan.Calls
/-! # Births, names, commits and roots -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Proof Classical
open Common (Bytes)
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit members

theorem births_holds : Births := by
  intro W
  have hm := Reader.usize_max W
  have enc : ∀ b : firm.tally.Birth, b.body.val.length < 2 ^ 60 → firm.tally.Birth.encode b ⦃ r => bytes r.val = birthBytes b ⦄ := fun b hb => by
    unfold firm.tally.Birth.encode
    simp only [Std.lift, bind_tc_ok, to_vec_eq]
    refine spec_bind (extend_spec _ _ (by simp; omega)) fun o1 h1 => spec_bind (extend_spec _ _ (by simp [h1]; omega)) fun o2 h2 =>
      spec_mono (extend_spec _ _ (by simp [h2, h1]; omega)) fun o3 h3 => ?_
    simp [h3, h2, h1, birthBytes, u32_to_le]
  refine ⟨fun r held hs => ?_, fun b hb => ⟨enc b hb, ?_⟩, fun kid setup x => ?_⟩
  · unfold firm.tally.Birth.of
    simp only [Std.lift, bind_tc_ok, vec_clone]
    step with digest_spec "seed-engine/firm-held" _ ⟨by decide, by decide +kernel⟩ as ⟨a, ha⟩
    step with flatten_spec r.salts.deref (by simp; omega) as ⟨s, hs⟩
    step with digest_spec "seed-engine/firm-salts" _ ⟨by decide, by decide +kernel⟩ as ⟨c, hc⟩
    simp_all [joined, Rust.parts]
  · unfold firm.tally.Birth.rid
    simp only [Std.lift, bind_tc_ok]
    step with enc b hb as ⟨v, hv⟩
    exact spec_mono (digest_spec _ _ ⟨by decide, by decide +kernel⟩) fun r hr => by simpa [joined, Rust.parts, hv, birthName] using hr
  · unfold firm.tally.Birth.decode
    dsimp only
    split
    · exact (spec_ok _).2 ⟨rfl, by scalar_tac⟩
    have hx : 132 ≤ x.val.length := by scalar_tac
    simp only [Std.lift, bind_tc_ok, Array.to_slice_mut, to_vec_eq]
    step as ⟨s1, h1, l1⟩
    step as ⟨t1, k1⟩
    step as ⟨s2, h2, l2⟩
    step as ⟨t2, k2⟩
    step as ⟨b0, e0⟩
    step as ⟨b1, e1⟩
    step as ⟨b2, e2⟩
    step as ⟨b3, e3⟩
    step as ⟨s3, h3, _⟩
    have e : bytes (Array.make 4#usize [b0, b1, b2, b3]).val = (bytes x.val).take 4 := by
      rw [e0, e1, e2, e3, ← bytes_take, Array.make_val]
      exact congrArg bytes (List.ext_getElem (by simp; omega) fun i h1 h2 => by simp at h1; interval_cases i <;> simp)
    simp only [birthBytes, u32_from_le, e, vec_mk_val]
    rw [Array.from_slice_val _ _ (by simp [k1] at l1 ⊢; omega), Array.from_slice_val _ _ (by simp [k2] at l2 ⊢; omega), k1, k2, slice_bytes h1,
      slice_bytes h2, h3, bytes_drop, le_number _ (by simp; omega)]
    conv_rhs => rw [← List.take_append_drop 4 (bytes x.val), ← List.take_append_drop 64 (List.drop 4 _), List.drop_drop,
      ← List.take_append_drop 64 (List.drop (4 + 64) _), List.drop_drop]
    simp

theorem commit_digest_spec (nm g : Array U8 64#usize) (a : Usize) (x : Slice U8) :
    firm.tally.commit nm g a x ⦃ r => bytes r.val = commitOf (bytes nm.val) (bytes g.val) a.val (bytes x.val) ⦄ := by
  unfold firm.tally.commit
  simp only [Std.lift, bind_tc_ok]
  exact spec_mono (digest_spec _ _ ⟨by decide, by decide +kernel⟩) fun r hr => by simpa [joined, Rust.parts, commitOf, ← low_byte] using hr
theorem root_spec (W : Words64) (nm g : Array U8 64#usize) (l : Slice (Array U8 64#usize)) (h : l.val.length < 2 ^ 32) :
    firm.tally.root nm g l ⦃ r => bytes r.val = rootOf (bytes nm.val) (bytes g.val) (l.val.map (bytes ·.val)) ⦄ := by
  unfold firm.tally.root
  have hm := Reader.usize_max W
  simp only [Std.lift, bind_tc_ok]
  step with flatten_spec l (by simp; omega) as ⟨s, hs⟩
  exact spec_mono (digest_spec _ _ ⟨by decide, by decide +kernel⟩) fun r hr => by simpa [joined, Rust.parts, rootOf, hs] using hr
theorem listed_length (U : ℕ) : (listed U).length = (members U).card := by
  rw [members, listed, Finset.card_def, Finset.filter_val, Finset.range_val, Multiset.range, Multiset.filter_coe, Multiset.coe_card]; simp

theorem commitCalls_holds : CommitCalls := by
  refine fun W => ⟨by simp [firm.tally.JOIN], fun nm g a c x => ⟨?_, commit_digest_spec nm g a x, ?_, root_spec W nm g, fun P entries h => ?_⟩⟩
  · unfold firm.tally.name
    simp only [Std.lift, bind_tc_ok]
    exact spec_mono (digest_spec _ _ ⟨by decide, by decide +kernel⟩) fun r hr => by
      rw [hr, tallyName, ← low_two a, ← low_two c, ← u16_to_le, ← u16_to_le]; simp [joined, Rust.parts]
  · unfold firm.tally.lock
    simp only [Std.lift, bind_tc_ok]
    exact spec_mono (digest_spec _ _ ⟨by decide, by decide +kernel⟩) fun r hr => by simpa [joined, Rust.parts, lockOf, ← low_byte] using hr
  unfold firm.tally.root_of firm.tally.root_of_loop
  step as ⟨l, hl⟩
  have ll : l.val.length = (members P.val).card := by rw [← nats_length, hl, listed_length]
  have le : (members P.val).card ≤ 32 := (Finset.card_filter_le ..).trans (by simp)
  refine spec_bind (list_loop _ (bytes ·.val) (fun i => commitOf (bytes nm.val) (bytes g.val) (listed P.val)[i]! (bytes (entries.val[i]!).val))
    (fun _ => True) _ _ rfl ?_ ?_) fun v ⟨hv, _⟩ => ?_
  · intro i it it' y hi e hy
    have hi' : i.val < entries.val.length := by simpa using hi
    simp only [firm.tally.root_of_loop.body, e, bind_tc_ok]
    step as ⟨j, hj⟩
    step as ⟨u, hu⟩
    step with commit_digest_spec nm g j u.deref as ⟨d, hd⟩
    step as ⟨z, hz⟩
    exact ⟨_, d, rfl, hz, by rw [hd, ← hl, hj, hu, deref_val, getElem!_pos entries.val _ hi', getElem!_pos (nats l.val) _ (by simp; omega)]; simp [nats]⟩
  · intro it it' y e
    simp [firm.tally.root_of_loop.body, e]
  · have lv : v.val.length = entries.val.length := by simpa using congrArg List.length hv
    refine spec_mono (root_spec W nm g v.deref (by simp; omega)) fun r hr => ?_
    rw [hr, deref_val, hv]
    congr 1
    have := listed_length P.val
    exact List.ext_getElem (by simp; omega) fun i h1 h2 => by
      simp only [List.length_map, List.length_range, Slice.len_val, Slice.length] at h1
      rw [List.getElem_map, List.getElem_range, List.getElem_zipWith, getElem!_pos entries.val i h1, getElem!_pos (listed P.val) i (by omega)]

end Refine.SeedEngineFirm.Proof
