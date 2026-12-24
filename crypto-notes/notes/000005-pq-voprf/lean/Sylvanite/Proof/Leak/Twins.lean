import Meta.Twin
import Sylvanite.TCB.Traces.Core
import Meta.Instrument
/-! The API over two hash layers that give the same answers: `Sylvanite.Leak.Twin.runs.f`. -/
open Aeneas Aeneas.Std sylvanite_core
set_option maxHeartbeats 0
set_option maxRecDepth 100000

namespace Sylvanite.Leak
open Of.sylvanite_core

theorem Rate.index {s s'} (h : Rate s s') {i : Usize} (hi : i.val < 17) : s.index_usize i = s'.index_usize i := by
  simp only [Std.Array.index_usize, Std.Array.getElem?_Usize_eq, h _ hi]

theorem Rate.copy {s s'} (h : Rate s s') : (xof.copy_block_loop · s) = (xof.copy_block_loop · s') ∧
    (xof.copy_block.tr · s) = (xof.copy_block.tr · s') := by
  have b : xof.copy_block_loop.body s = xof.copy_block_loop.body s' := by
    funext l buf i; unfold xof.copy_block_loop.body; split
    · rw [h.index (by scalar_tac)]
    · rfl
  have t : xof.copy_block_loop.body.tr s = xof.copy_block_loop.body.tr s' := by
    funext l buf i; unfold xof.copy_block_loop.body.tr; split
    · rw [h.index (by scalar_tac)]; rfl
    · rfl
  constructor <;> funext buf l
  · funext i; simp only [xof.copy_block_loop, b]
  · simp only [xof.copy_block.tr, xof.copy_block_loop.tr, b, t]

theorem Tw.of_eq {φ A α} {m m' : Result α} {t t'} (e : m = m') (e' : t = t') : Tw φ A Eq m t m' t' :=
  e ▸ e' ▸ .refl _ _

namespace Twin.byHand.sylvanite_core

theorem xof.Stream.refill (p : Twin) (x) : Tw p.φ p.A Eq (@xof.Stream.refill p.left x)
    (@xof.Stream.refill.tr p.left p.d x) (@xof.Stream.refill p.right x) (@xof.Stream.refill.tr p.right p.d' x) := by
  unfold _root_.sylvanite_core.xof.Stream.refill Of.sylvanite_core.xof.Stream.refill.tr
  refine .bindEq (.refl _ _) fun _ => .bindEq (.refl _ _) fun _ => .bindEq (.refl _ _) fun _ => .pre _ <|
    .bind (p.block4 _ _ _ _) fun s s' h => ?_
  have a := congrFun h.copy.1; have b := congrFun h.copy.2
  exact .of_eq (by simp only [xof.copy_block, a]) (by simp only [xof.copy_block, a, b])

theorem transcript.grind_range_loop.body (p : Twin) (a b c d e f) :
    Tw p.φ p.A Eq (@transcript.grind_range_loop.body p.left a b c d e f)
      (@transcript.grind_range_loop.body.tr p.left p.d a b c d e f)
      (@transcript.grind_range_loop.body p.right a b c d e f)
      (@transcript.grind_range_loop.body.tr p.right p.d' a b c d e f) := by
  unfold _root_.sylvanite_core.transcript.grind_range_loop.body Of.sylvanite_core.transcript.grind_range_loop.body.tr
  refine .ite (.arm _ <| .bindEq (.refl _ _) fun _ => .bindEq (.refl _ _) fun _ => .bindEq (.refl _ _) fun _ =>
    .pre _ <| .bind (p.block4 _ _ _ _) fun s s' h => ?_) (.refl _ _)
  rw [h.index (by decide)]; exact .refl _ _

end Twin.byHand.sylvanite_core

twin_theorems api.derive_seed api.Server.generate api.Server.from_seed api.Server.from_seed_expecting
  api.Server.load api.Server.public_key api.Server.check_public_key api.Server.blind_evaluate
  api.Server.evaluate api.Evaluator.evaluate api.Evaluator.verify api.PublicKey.validate
  api.PublicKey.validate_any api.PublicKey.shorten api.PublicKey.from_short api.PublicKey.blind
  api.PublicKey.finalize api.PublicKey.finalize_one keygen.shorten keygen.load_short server.verify_request

end Sylvanite.Leak
