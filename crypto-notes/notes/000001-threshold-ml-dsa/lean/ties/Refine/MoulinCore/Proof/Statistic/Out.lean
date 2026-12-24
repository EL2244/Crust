import Refine.MoulinCore.Proof.Ntt.All
import Refine.MoulinCore.Proof.Pick.Loops
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Task
open Moulin
namespace Refine.Moulin.Fips
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result Shared.Games moulin_core
open _root_.Moulin (Fp)

theorem of_okp {r : U64} {x : Fp} (h : FpOk r ∧ fpOf r = x) : r.val = x.val := by rw [← h.2, fpOf, ZMod.val_cast_of_lt h.1]
theorem okp_of {a : U64} {x : Fp} (h : a.val = x.val) : FpOk a ∧ fpOf a = x :=
  ⟨h.trans_lt x.val_lt, by rw [fpOf, h, ZMod.natCast_zmod_val]⟩
theorem small_p (x : I64) : field.Fp.Insts.Moulin_coreFieldScalar.small x ⦃ r => r.val = (x.val : Fp).val ⦄ :=
  spec_mono (fp_from_i64_spec x) fun _ => of_okp
theorem sub_p {a b : U64} {x y : Fp} (ha : a.val = x.val) (hb : b.val = y.val) :
    field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => r.val = (x - y).val ⦄ :=
  spec_mono (fp_sub_spec a b (okp_of ha).1 (okp_of hb).1) fun _ h => of_okp ((okp_of ha).2 ▸ (okp_of hb).2 ▸ h)
theorem mul_p {a b : U64} {x y : Fp} (ha : a.val = x.val) (hb : b.val = y.val) :
    field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => r.val = (x * y).val ⦄ :=
  spec_mono (fp_mul_spec a b (okp_of ha).1 (okp_of hb).1) fun _ h => of_okp ((okp_of ha).2 ▸ (okp_of hb).2 ▸ h)
theorem inv_p {a : U64} {x : Fp} (ha : a.val = x.val) : field.Fp.inv a ⦃ r => r.val = x⁻¹.val ⦄ :=
  spec_mono (fp_inv_spec a (okp_of ha).1) fun _ h => of_okp ((okp_of ha).2 ▸ h)
theorem forward_p {a : Slice U64} {x : Fin 256 → Fp} (h : Below P a.val x) :
    ntt.forward a ⦃ r => Below P r.val (Proof.ntt x) ⦄ := by
  have ha := (Steer.map_ofFn (fun y : U64 => y.val) _ _).1 h
  refine spec_mono (Circ.forward_spec a (fun i => x (.ofNat 256 i)) ⟨ha.1, fun i hi => okp_of ?_⟩) fun r hr =>
    (Steer.map_ofFn (fun y : U64 => y.val) _ _).2 ⟨hr.1, fun k => ?_⟩
  · dsimp only; rw [show Fin.ofNat 256 i = ⟨i, hi⟩ from Fin.ext (Nat.mod_eq_of_lt hi)]; exact ha.2 ⟨i, hi⟩
  · simpa only [Fin.ofNat_val_eq_self] using of_okp (hr.2 k k.isLt)
end Refine.Moulin.Fips
