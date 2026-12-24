import Refine.GlazeLasting.Proof.Setup.Tests.Hold
import Refine.GlazeLasting.Proof.Setup.Sums
import Refine.GlazeLasting.Proof.Code.Row
/-! # The tests of the set-up on incoming bytes -/
noncomputable section
namespace Refine.GlazeLasting.Setup
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Glaze (F Runs text strs)
open GlazeJoined (cut)
open MoulinUnaided.Ring (big Mask)
open Trees (IsProver IsVerifier)

variable {s : setup.shape.Shape} {a : Ask}
theorem Tested.add_all_spec [I : Arith.Laws] {S V} (x v : Slice zq.Zq) (hs : AreZ x.val S) (hv : AreZ v.val V) (h : V.length ≤ S.length) :
    setup.share.add_all x v ⦃ r => AreZ r.val (addAt S (List.range V.length) V) ⦄ := by
  have lv := hv.length
  unfold setup.share.add_all setup.share.add_all_loop
  refine index_loop _ (fun i (y : Slice zq.Zq) => AreZ y.val (addUpto S (List.range V.length) V i)) _ _ _ _ (by simp) (by simpa [addUpto] using hs) ?_ ?_
  · intro i it it' y hi e hy
    have hi : i.val < V.length := by simpa [lv] using hi
    have ly := hy.length.trans (addUpto_length ..)
    simp only [setup.share.add_all_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨z, back, hz, hb⟩; step as ⟨u, hu⟩
    refine spec_bind (I.add_assign (hz ▸ hy.get (by omega)) (hu ▸ hv.get (by omega))) fun w hw => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [addUpto_succ _ _ _ hi (by simpa using hi), hb, List.getElem_range, Slice.set_val_eq]
    exact hy.set hw _
  · intro it it' y e hy
    simp only [setup.share.add_all_loop.body, e, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨y, rfl, by rwa [addUpto_all _ _ _ (by simp [lv])] at hy⟩
theorem Tested.dealt_spec [I : Arith.Laws] {v} (share : Slice zq.Zq) (b : Slice U8) (hs : ShapeIs s a) (hv : AreZ share.val v) (hl : v.length = 143360) :
    setup.share.dealt s share b ⦃ r => match dealt a v (bytes b.val) with
      | .ok x => r.1 = .Ok () ∧ AreZ r.2.val x | .error e => r.1 = .Err e ∧ r.2 = share ⦄ := by
  unfold setup.share.dealt dealt
  have := usize_big
  have small : a.sums ≤ 143360 := by unfold Ask.sums; split <;> omega
  step with sums_spec hs as ⟨n, hn⟩; step with I.unpack b n (by omega) as ⟨o, ho⟩
  rw [hn] at ho
  generalize hu : unpackZ a.sums (bytes b.val) = u at *
  cases ho with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Tested.refused, throw, throwThe, MonadExceptOf.throw]
  | some h =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with Tested.add_all_spec share _ hv (by rwa [deref_val]) (by rw [(unpackZ_length hu).1]; omega) as ⟨r, hr⟩
    exact hr

theorem Tests.claim : Tests.Claim := fun _ _ _ =>
  ⟨Tested.dealt_spec, Tested.hold_spec, Tested.listed_spec, Tested.test_spec, Tested.lanes_spec, Tested.ties_spec⟩
theorem Code.row [Arith.Laws] : Code.Row := ⟨GlazeLasting.Code.extend_row_spec⟩

end Refine.GlazeLasting.Setup
