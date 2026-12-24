import Sylvanite.Proof.Impl.NizkProjP
import Sylvanite.Proof.Impl.NizkProjSeg
import Sylvanite.Proof.Impl.NizkProjZ
open Aeneas Aeneas.Std sylvanite_core Finset
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Nizk
variable {q : ℕ} {z : zq.Zq}

@[step] theorem masked_spec (h : Zq.WF z q) (p : nizk_proj.Proj) (r x y : Slice U64) {B f g} {X : Raw B} {sid}
    (hp : Proj.WF q p B) (hr : RWords p r.val X sid) (hx : IsVec q p.cols.val x.val f)
    (hy : IsVec q p.rows.val y.val g) :
    nizk_proj.masked z p r x y ⦃ o =>
      let zf := fun i => ∑ j ∈ range p.cols.val, X.bin q p.cols.val sid i j * f j + g i
      match o with
      | some u => ZOk p.zb.val p.zsq.val p.rows.val zf ∧ IsShift p.zb.val p.rows.val u.val zf ∧
          IsVec q p.rows.val u.val fun i => zf i + 2 ^ (p.zb.val - 1)
      | none => ¬ ZOk p.zb.val p.zsq.val p.rows.val zf ⦄ := by
  unfold nizk_proj.masked
  step with project_spec h p r x hp hr hx as ⟨v, hv⟩
  step with nvadd_spec h v.deref y (deref_val v ▸ hv :) hy as ⟨v1, hv1⟩
  step with z_shift_spec h p.zb v1.deref hp.zb.1 hp.zb.2 (deref_val v1 ▸ hv1 :) as ⟨u, hu⟩
  step with z_ok_spec h p.zb p.zsq u.deref hp.zb.1 hp.zb.2 hp.rows.2 (deref_val u ▸ hu :) as ⟨b, hb, hb'⟩
  simp only [add_sub_cancel_right, deref_val] at hb hb'
  split
  · rename_i c
    simp only [WP.spec_ok]
    exact ⟨hb.1 c, hb' c, hu⟩
  · rename_i c
    simp only [WP.spec_ok]
    exact fun k => c (hb.2 k)

end Sylvanite.Impl
