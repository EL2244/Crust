import Refine.MoulinMajorityFull.Proof.BatchEarlyLaws
import Refine.MoulinMajorityFull.Proof.BatchEarlyPure
import Refine.MoulinMajorityFull.Proof.BatchEarlySplit
import Refine.MoulinMajorityFull.Proof.WireRounds
open Moulin
open moulin_majority_full.dist
noncomputable section
namespace Refine.MoulinMajorityFull.Batch
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority
variable {G : Setup} {Self : Type} {t : MoulinMajority.Task G}

def startOf (sz : dealt.Sizes) (pts0 : dealt.Points) (pt : Bool → ℕ → Fp) : Prog :=
  if (pts0.plain : alloc.vec.Vec field.Fp).val = [] then Prog.start true pt sz.signs.val (sizesDealt sz)
  else Prog.start false (Prog.ptsOf ((pts0.plain : alloc.vec.Vec field.Fp).val.take (sizesDealt sz false) ++
    (pts0.kept : alloc.vec.Vec field.Fp).val.take sz.kept.val) (sizesDealt sz)) sz.signs.val (sizesDealt sz)
theorem start_is {sz : dealt.Sizes} {pts0 pts : dealt.Points} {c : program.Program} (hc : SizesMade sz pts0 c pts) (pt : Bool → ℕ → Fp) :
    Prog.Is c (startOf sz pts0 pt) := by
  unfold startOf
  split
  · next e => exact (hc.1 e).1 pt
  · next e => exact (hc.2 e).1
def afterTakes (M : Prog) (k : ℕ) : Prog := ((M.take true k).2.take true 2816).2
theorem three_ready {S key} {K : ℕ} {sz : dealt.Sizes} (hs : SizesIs sz (Task.batch (G := G) S key K).plan) (pts0 pt) :
    let M := startOf sz pts0 pt
    M.taken true = 0 ∧ M.taken true + 5632 * K + 2816 ≤ M.dealt true ∧ (afterTakes M (5632 * K)).landed = (afterTakes M (5632 * K)).values.length ∧
      (afterTakes M (5632 * K)).waiting = (Task.batch (G := G) S key K).plan.signs := by
  obtain ⟨a, -, k, -⟩ := hs
  have : 5632 * K + 2816 ≤ sz.kept.val := by rw [k]; simp only [Task.plan]; omega
  rw [← a]
  unfold startOf
  split <;> simp [afterTakes, Prog.take, Prog.start, Prog.waiting, Prog.count, sizesDealt, this]

variable [X : MoulinMajority.Rust.Ext]
theorem round3_spec (I : batch.Preparing Self) (cls : params.Params) (tries : Usize) (hub : Option batch.CoordinatorPart) (key : Option fips.PublicKey)
    {count : Usize} {word : wire.Field} {pts : dealt.Points} {c : program.Program} {ld : link.received.Received} {x : Self}
    {a2 nu : Std.Array U8 64#usize} {o1 v6} {M : Prog} {cr} (crw : I.openOpenerInst.prepRunningInst.quorum x = ok cr) (crIs : QuorumIs cr.val t)
    (hk : t.slots = 0) (rid : I.openOpenerInst.prepRunningInst.rid x = ok a2)
    (common : link.received.Received.common ld 3#usize = ok (Std.Array.to_slice nu)) (lk : I.openOpenerInst.prepRunningInst.link x = ok o1)
    (field : batch.field_of o1 { params := cls, f := fOf t, rid := a2, first_salt := nu } pts count = ok v6) (hc : count.val = 5632 * t.attempts)
    (hw : FieldIs t 2 true word (.word 64)) (thin : word.other_entry.val.length ≤ 4) (hM : Prog.Is c M)
    (room : M.taken true + count.val + 2816 ≤ M.dealt true) :
    ∃ cx m c3 more data v7, earlyAfterDeal I cls tries hub key count word (.Ok (pts, c, ld)) x =
        (do let (r2, x2, c4) ← prep.reveal_beside I.openOpenerInst.prepRunningInst x c3 more data
            earlyAfterThree I cls (fOf t) tries hub key a2 nu cx m pts r2 x2 c4) ∧
      batch.fresh_of hub 1#usize = ok v7 ∧ data.val = [alloc.vec.Vec.new U8, v6, v7] ∧
      List.Forall₂ (FieldIs t 2 true) more.val
        [.echo "dealt" t.partyList t.partyList, .toCoordinator (t.rounders.sort (· ≤ ·)) [(true, 5632 * t.attempts)], .word 64] ∧ ThinFields more ∧
      Prog.Is c3 (afterTakes M count.val) ∧ IsW c3 cx (M.take true count.val).1 ∧ IsW c3 m ((M.take true count.val).2.take true 2816).1 ∧
      Ext c c3 := by
  have big := Code.usize_big
  have co : COORDINATES.val = 2816 := by unfold COORDINATES; rfl
  obtain ⟨⟨cx, c2⟩, e1, i2, w1, x1⟩ := spec_imp_exists (Prog.take_spec hM .Kept count (show M.taken true + _ ≤ M.dealt true by omega))
  obtain ⟨⟨m, c3⟩, e2, i3, w2, x2⟩ := spec_imp_exists (Prog.take_spec i2 .Kept COORDINATES
    (show Function.update M.taken true _ true + _ ≤ M.dealt true by rw [Function.update_self, co]; exact room))
  rw [co] at i3 w2
  obtain ⟨f3, e3, c0, v3, fi⟩ := spec_imp_exists (rounds_empty_spec (G := G) wire.Name.Dealt)
  have thin0 : c0.other_entry.val.length ≤ 4 := by
    have := (fi t 2 true).2.2.2.2.2.1
    rw [VecsAre, List.forall₂_nil_right_iff] at this; simp [this]
  obtain ⟨v5, e5, h5⟩ := spec_imp_exists (vector_values_q_spec count)
  obtain ⟨f2, e6, k2, en, ot, to'⟩ := spec_imp_exists (show wire.Field.new wire.Route.Kept (Array.make 1#usize [v5]) ⦃ f =>
      f.kind.val = 6 ∧ f.entry.val = [v5] ∧ f.other_entry = f.entry ∧ f.to ≠ .New ⦄ by
    unfold wire.Field.new
    refine spec_bind (new_loop_spec _ _ _ (by simp) (by simp [alloc.vec.Vec.with_capacity]; scalar_tac)) fun l hl => ?_
    refine spec_mono (field_of_spec _ _) fun f ⟨a, _, _, e, o, _, b, _⟩ => ⟨a, ?_, o.trans e.symm, by rw [b]; nofun⟩
    rw [e]; simpa [alloc.vec.Vec.with_capacity, Array.make] using hl)
  obtain ⟨f4, e7, v4⟩ := spec_imp_exists (alloc.vec.Vec.push_spec f3 { f2 with «from» := .Rounders } (by simp [v3]; omega))
  obtain ⟨f5, e8, v5'⟩ := spec_imp_exists (alloc.vec.Vec.push_spec f4 word (by simp [v4, v3]; omega))
  obtain ⟨d4, e9, u4⟩ := spec_imp_exists (alloc.vec.Vec.push_spec (alloc.vec.Vec.with_capacity (alloc.vec.Vec U8) 3#usize) (.new U8)
    (by simp [alloc.vec.Vec.with_capacity]; omega))
  have u4 : d4.val = [.new U8] := by simpa [alloc.vec.Vec.with_capacity] using u4
  obtain ⟨d5, e10, u5⟩ := spec_imp_exists (alloc.vec.Vec.push_spec d4 v6 (by simp [u4]; omega))
  obtain ⟨v7, e11, -⟩ := spec_imp_exists (fresh_of_spec hub 1#usize (by simp))
  obtain ⟨d6, e12, u6⟩ := spec_imp_exists (alloc.vec.Vec.push_spec d5 v7 (by simp [u5, u4]; omega))
  have back : core.array.TryFromArrayCopySlice.try_from 64#usize core.marker.CopyU8 (Std.Array.to_slice nu) = ok (.Ok nu) := by
    simp [core.array.TryFromArrayCopySlice.try_from]
  refine ⟨cx, m, c3, f5, d6, v7, ?_, e11, by simp [u6, u5, u4], ?_, ?_, i3, w1.ext x2, w2, x1.1.trans x2.1, x1.2.1.trans x2.2.1,
    x1.2.2.1.trans x2.2.2.1, fun h => x2.2.2.2 (x1.2.2.2 h)⟩
  · simp only [earlyAfterDeal, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok, rid, crw, alloc.sync.Arc.Insts.CoreOpsDerefDeref.deref, fOf_eq crIs.f, common, back, core.result.Result.expect, core.mem.drop,
      e1, e2, e3, e5, e6, wire.Field.impl.from, e7, e8, e9, lk, field, e10, e11, e12, uncurry_apply_pair]
  · rw [v5', v4, v3]
    refine .cons (by have := fi t 2 true; rwa [targetParties_zero hk] at this) (.cons ⟨rfl, fun _ => ⟨nofun, to'⟩, k2, ?_, ot⟩ (.cons hw .nil))
    rw [VecsAre, en]; exact .cons (hc ▸ h5) .nil
  · intro f mf
    rw [v5', v4, v3] at mf
    simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil, or_false] at mf
    rcases mf with rfl | rfl | rfl
    exacts [thin0, by simp [ot, en], thin]
end Refine.MoulinMajorityFull.Batch
