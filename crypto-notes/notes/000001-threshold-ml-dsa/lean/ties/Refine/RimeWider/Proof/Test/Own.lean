import Refine.RimeWider.Proof.Piece
import Refine.RimeWider.Proof.Test.Numbers
import Refine.Rime.Proof.Accept
import Refine.Rime.Proof.Keycheck
import Refine.Rime.Proof.Arith
import Refine.RimeWider.Proof.Test.Own.Run
/-! # Rime's own key check and test -/
noncomputable section
namespace Refine.RimeWider
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open AllLive.Tie (Stream first blocks unpackAt word fqs IsMat IsPick chal Picked hat polys)
open AllLive (coef shift wt Filter)
open Refine.Mldsa (Poly SignedPoly Under Red AllUnder AllRed Written IsMatrix IsPublicOn)
open Refine.Gauss (IsShape flat)

namespace Own
/-- The two parts of a vector that IsVec reads. -/
theorem split_of {f : ℕ → ℤ} {y : Common.Pair} (h : ∀ p < 2816, f p = coef y p) : split f = y := by
  refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
  · simp only [split]; rw [h i (by omega)]; simp [coef, i.isLt]
  · simp only [split]; rw [h _ (by omega)]; simp [coef]
end Own
variable [rime_wider.Ext]
theorem own_key_check_spec (nb : U32) (nom : U64) (tilt off : I64) (l : ℕ) (hl : tilt.val = l) (h1 : nb.val ≤ 13) (h2 : 0 < nom.val)
    (h4 : 4352 * 4 ^ nb.val * (2 ^ 88 / nom.val) ≤ 2 ^ 91) (h5 : l ≤ 64) (h6 : off.val.natAbs ≤ 2 ^ 40)
    (r : alloc.vec.Vec Long) {y : Pair} (hr : IsVec r.val y) :
    own.key_check nb nom tilt off r ⦃ o => o = Rime.keyCheck nb.val nom.val l off.val (Rime.scaled y) ⦄ := by
  have e := Own.split_of (f := Own.cw r.val) hr.2
  rw [← e]
  exact Own.key_check_cw nb nom tilt off l hl h1 h2 h4 h5 h6 r hr.1
theorem own_accept_spec (den lnMZ : U64) (trials : Array U64 64#usize) {Z : ℕ} (ht : Rime.Tie.TrialsAre trials Z) (hd : den.val ≤ 60)
    (hz : lnMZ.val < 2 ^ 45) (y : alloc.vec.Vec SignedPoly) {n : Pair} (hy : IsVec y.val n) (hn : Small (2 ^ 20) n) (c : Poly) (hc : Red c)
    {o : Out} (ho : chal c = sampleInBall o) (r : alloc.vec.Vec Long) {s : Pair} (hr : IsVec r.val s)
    (hs : Rime.Tie.Both (2 ^ 13) (Rime.scaled s)) (coin : Slice U8) (hl : coin.val.length = 512) :
    own.accept den lnMZ trials y c r coin ⦃ v => v.val = if Rime.accept Z den.val lnMZ.val (chal c) (Rime.scaled s) n
      (fun j => Rust.fix 8 ((bytes coin.val).drop (8 * j.val))) then 1 else 0 ⦄ := by
  have ey := Own.split_of (f := Own.cw y.val) hy.2
  have er := Own.split_of (f := Own.cw r.val) hr.2
  rw [← ey, ← er]
  rw [← er] at hs
  exact Own.accept_cw den lnMZ trials ht hd hz y hy.1 (fun p hp => by rw [show Own.cw y.val p = coef n p from hy.2 p hp]; exact hn p)
    c hc ho r hr.1 hs coin hl
end Refine.RimeWider
