import Refine.GlazeSamples.Proof.Share.Hand
import Refine.GlazeSamples.Proof.Share.Deal
import Refine.GlazeLasting.Proof.Setup.Tests
/-! # Steps 1 to 3 of the set-up -/
namespace Refine.GlazeSamples.Share
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust GlazeLasting GlazeLasting.Setup

theorem Own.dealt_holds [I : Arith.Laws] {s a v} (share : Slice glaze_lasting.zq.Zq) (b : Slice U8) (hs : Shaped s a) (hv : AreZ share.val v) (hl : v.length = 143360) :
    glaze_lasting_samples.setup.share.dealt s share b ⦃ r => match dealt a v (bytes b.val) with
      | .ok x => r.1 = .Ok () ∧ AreZ r.2.val x | .error e => r.1 = .Err e ∧ r.2 = share ⦄ := by
  unfold glaze_lasting_samples.setup.share.dealt dealt
  have := usize_big
  have small : a.sums ≤ 143360 := by unfold Ask.sums; split <;> omega
  step with Own.sums_spec hs as ⟨n, hn⟩; step with I.unpack b n (by omega) as ⟨o, ho⟩
  rw [hn] at ho
  generalize hu : unpackZ a.sums (bytes b.val) = u at *
  cases ho with
  | none => simp [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, Tested.refused, throw, throwThe, MonadExceptOf.throw]
  | some h =>
    simp only [core.option.Option.ok_or, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
    step with Own.add_all_spec share _ hv (by rwa [deref_val]) (by rw [(unpackZ_length hu).1]; omega) as ⟨r, hr⟩
    exact hr

theorem claim : Claim := fun w64 =>
  ⟨fun dg x hs hp hd hx lv => Own.hand_over_spec w64 hs hp.1 hp.2 hd dg x hx lv,
    fun own j x hs hd _ hj hx lv => Own.of_pair_spec hd hs.2.2.2.2.2.2 own j hj x hx lv,
    fun dg x hs hp hd hx lv => Own.raise_spec w64 hs hp.1 hd dg x hx lv,
    fun dg o w hs hp ho lv lw => Own.deal_spec w64 hs hp.1 hp.2 dg o w ho lv lw,
    fun x b hs hv hl => Own.dealt_holds x b hs hv hl⟩

end Refine.GlazeSamples.Share
