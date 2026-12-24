import Refine.SeedEngineFirm.Statement.Audit
import Refine.SeedEngineFirm.Proof.Loops
import Refine.SeedEngine.Proof.Plan.Calls
/-! # The name of an audit -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Common (Bytes)
namespace Audit

abbrev Attempt := Array U8 64#usize × U16 × Array U8 64#usize
def key (a : Attempt) : Array U8 64#usize × U16 := (a.1, a.2.1)
theorem repeats_spec (l : Slice Attempt) (i : Usize) (hi : i.val < l.val.length) :
    firm.audit.repeats l i ⦃ b => (b = true ↔ key l.val[i.val] ∈ (l.val.take i.val).map key) ⦄ := by
  unfold firm.audit.repeats firm.audit.repeats_loop
  refine index_loop _ (fun k (b : Bool) => b = true ↔ key l.val[i.val] ∈ (l.val.take k).map key) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro k it it' b hk e h
    have hk : k.val < l.val.length := by omega
    obtain ⟨x, ex, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
    obtain ⟨y, ey, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l i hi)
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.mem_append, ← h]
    simp only [firm.audit.repeats_loop.body, e, ex, ey, bind_tc_ok, uncurry_apply_pair]
    generalize l.val[k.val] = x, l.val[i.val] = y
    obtain ⟨a, b, c⟩ := x
    obtain ⟨a', b', c'⟩ := y
    simp only [uncurry_apply_pair]
    step with Pair.Insts.CoreCmpPartialEqPair.eq_spec (Array.Insts.CoreCmpPartialEqArray 64#usize core.cmp.PartialEqU8)
      core.cmp.PartialEqU16 (a, b) (a', b') _ (decide (b = b')) (array_eq a a') (by simp) as ⟨r, hr⟩
    exact ⟨_, rfl, by simp only [hr, key, Bool.or_eq_true, Bool.and_eq_true, decide_eq_true_eq, List.map_singleton, List.mem_singleton, Prod.mk.injEq,
      eq_comm (a := a'), eq_comm (a := b')]⟩
  · intro it it' b e h
    simp only [firm.audit.repeats_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩
def entry (a : Attempt) : Bytes := bytes a.1.val ++ le 2 a.2.1.val ++ bytes a.2.2.val
theorem listed_spec (W : Words64) (l : Slice Attempt) (n : Usize) (good : Bool) (h : n.val ≤ l.val.length) (h5 : n.val ≤ 5) :
    firm.audit.listed l n good ⦃ b r => bytes b.val = (l.val.take n.val).flatMap entry ∧ (r = true ↔ good = true ∧ ((l.val.take n.val).map key).Nodup) ⦄ := by
  have := umax W
  have : firm.audit.MOST.val = 5 := by simp [firm.audit.MOST]
  unfold firm.audit.listed firm.audit.listed_loop
  step as ⟨c, hc⟩
  refine index_loop _ (fun k (s : Bool × alloc.vec.Vec U8) => s.2.val.length = 130 * k ∧ bytes s.2.val = (l.val.take k).flatMap entry ∧
    (s.1 = true ↔ good = true ∧ ((l.val.take k).map key).Nodup)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' ⟨g, b⟩ hk e ⟨k1, k2, k3⟩
    have hk : k.val < l.val.length := by omega
    obtain ⟨x, ex, rfl⟩ := spec_imp_exists (Slice.index_usize_spec l k hk)
    dsimp only at k1 k2 k3
    simp only [firm.audit.listed_loop.body, e, ex, lift, bind_tc_ok, uncurry_apply_pair]
    step with repeats_spec l k hk as ⟨r, hr⟩
    rw [List.take_succ_eq_append_getElem hk, List.map_append, List.flatMap_append, List.nodup_append, ← k2]
    generalize l.val[k.val] = x at *
    obtain ⟨a, u, z⟩ := x
    simp only [uncurry_apply_pair]
    step as ⟨b2, h2⟩
    have : b2.val.length = 130 * k.val + 64 := by simp [h2, k1]
    step as ⟨b3, h3⟩
    have : b3.val.length = 130 * k.val + 66 := by simp [h3, this]
    step as ⟨b4, h4⟩
    refine ⟨_, rfl, by simp [h4, this]; omega, by simp [h4, h3, h2, entry, u16_to_le], ?_⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq, k3, hr, List.map_singleton, List.nodup_singleton, List.mem_singleton, forall_eq, true_and, and_assoc]
    exact and_congr_right' (and_congr_right' ⟨fun h y m c => h (c ▸ m), fun h m => h _ m rfl⟩)
  · rintro it it' ⟨g, b⟩ e ⟨-, k⟩
    simp only [firm.audit.listed_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k⟩

end Audit
open Audit

theorem namesAudit_holds : NamesAudit := by
  intro W kid l
  have five : firm.audit.MOST.val = 5 := by simp [firm.audit.MOST]
  have nodup : ((l.val.map fun a => (bytes a.1.val, a.2.1.val, bytes a.2.2.val)).map fun a => (a.1, a.2.1)).Nodup ↔ (l.val.map key).Nodup := by
    rw [List.map_map, ← List.nodup_map_iff (f := fun a : Array U8 64#usize × U16 => (bytes a.1.val, a.2.val)) (l := l.val.map key) fun a b e => by
      obtain ⟨e1, e2⟩ := Prod.mk.inj e
      exact Prod.ext (Std.Array.ext _ _ (bytes_inj.1 e1)) (UScalar.eq_of_val_eq e2), List.map_map]
    rfl
  unfold firm.audit.name auditName
  step as ⟨b, hb⟩
  refine spec_bind (Pₘ := fun g => g = true ↔ l.val ≠ [] ∧ l.val.length ≤ 5) (by split <;> simp_all) fun g hg => ?_
  refine spec_bind (Pₘ := fun (n : Usize) => n.val = if g then l.val.length else 0) (by split <;> simp_all) fun n hn => ?_
  step with listed_spec W l n g (by split at hn <;> omega) (by split at hn <;> simp_all) as ⟨z, r, hz, hr⟩
  simp only [lift, bind_tc_ok]
  step with digest_spec "seed-engine/firm-audit" _ ⟨by decide, by decide⟩ as ⟨d, hd⟩
  simp only [nodup, ne_eq, List.map_eq_nil_iff, List.length_map, ← and_assoc, ← hg]
  split
  · obtain ⟨rfl, k⟩ := hr.1 ‹_›
    rw [hn, if_pos rfl, List.take_length] at hz k
    rw [if_pos ⟨rfl, k⟩]
    refine (spec_ok _).2 (hd.trans (congrArg _ ?_))
    have : (UScalar.cast .U8 l.len).val = l.val.length := by have := (hg.1 rfl).2; rw [UScalar.cast_val_eq]; simp; omega
    rw [← this, le_one, List.flatMap_map]
    refine Eq.trans ?_ (congrArg _ hz)
    simp [SeedEngine.joined, Rust.parts]
  · rw [if_neg fun c => ‹¬ _› (hr.2 ⟨c.1, by rw [hn, if_pos c.1, List.take_length]; exact c.2⟩)]
    exact (spec_ok _).2 rfl

end Refine.SeedEngineFirm.Proof
