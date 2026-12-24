import Sylvanite.TCB.Traces.Decl
import Meta.Decl
import Meta.Instrument
import Sylvanite.Spec.Leak.Nizk
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Impl.NizkProjM
/-! The norm test declassifies its verdict. -/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.LeakCode
open Leak hiding Word
open Impl Nizk

theorem z_ok_same (zb zsq u) : Same (fun b => [[b.toNat]]) (nizk_proj.z_ok zb zsq u)
    (Of.sylvanite_core.nizk_proj.z_ok.dec zb zsq u) := by
  unfold nizk_proj.z_ok Of.sylvanite_core.nizk_proj.z_ok.dec
  refine .bind fun _ => .bind fun _ => .bind fun ⟨_, _⟩ => .bind fun _ => .bind fun _ => ?_
  intro b e
  rw [← Result.ok_injective e]

theorem masked_same (z p r x y) : Same (fun o => [[o.isSome.toNat]]) (nizk_proj.masked z p r x y)
    (Of.sylvanite_core.nizk_proj.masked.dec z p r x y) := by
  unfold nizk_proj.masked Of.sylvanite_core.nizk_proj.masked.dec
  refine .bind fun _ => .bind fun _ => .bind fun _ => ?_
  intro o e
  obtain ⟨b, hb, e1⟩ := bind_eq_ok e
  rw [z_ok_same _ _ _ b hb]
  cases b <;> cases Result.ok_injective e1 <;> rfl

theorem masked_dec {q : ℕ} {z : zq.Zq} (h : Zq.WF z q) (p : nizk_proj.Proj) (r x y : Slice U64) {B f g}
    {X : Raw B} {sid} (hp : Proj.WF q p B) (hr : RWords p r.val X sid) (hx : IsVec q p.cols.val x.val f)
    (hy : IsVec q p.rows.val y.val g) :
    Of.sylvanite_core.nizk_proj.masked.dec z p r x y ⦃ d => d = Words.bit (ZOk p.zb.val p.zsq.val p.rows.val
      fun i => ∑ j ∈ range p.cols.val, X.bin q p.cols.val sid i j * f j + g i) ⦄ := by
  apply WP.spec_mono ((masked_same z p r x y).spec (masked_spec h p r x y hp hr hx hy))
  rintro _ ⟨o, ho, rfl⟩
  cases o with
  | none => simp [Words.bit, show ¬ _ from ho]
  | some u => simp [Words.bit, ho.1]

end Sylvanite.LeakCode
