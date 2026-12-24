import Refine.MoulinHelped.Core.Proof.Field.WeighSpecLoop
noncomputable section
namespace Refine.Helped
open Rust moulin_core
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core

/-- weigh gives the weighed sum of both lists in a row, in each degree up to 32. -/
@[step] theorem weigh_spec {F W : Type} {I : field.Scalar F} {m : ℕ} (L : Laws I m) {E : field.Element W F}
    {K : Type} [_root_.Field K] [Algebra (ZMod m) K] {d : ℕ} (A : ElemLaws L E K d) (hd : 0 < d) (hd' : d ≤ 32)
    (r : W) (first last : Slice F) (hr : A.good r) (ha : ∀ x ∈ first.val, L.good x) (hb : ∀ x ∈ last.val, L.good x) :
    field.weigh I E r first last ⦃ z => A.good z ∧ A.val z = weighed (A.val r) ((first.val ++ last.val).map L.val) ⦄ := by
  unfold field.weigh
  simp only [secret.Secret.new, secret.Secret.Insts.CoreOpsDerefDeref.deref, bind_tc_ok]
  step with weigh_powers_spec A r hr as ⟨powers, hp⟩
  step with weigh_rows_spec (I := I) A (A.val r) powers.deref (by simpa [alloc.vec.Vec.deref] using hp) hd' as ⟨rows, hrows⟩
  have hz := A.zero
  step with hz as ⟨z, hz1, hz2⟩
  have ho := A.one
  step with ho as ⟨o, ho1, ho2⟩
  have hpd : WeighPowers A (A.val r) powers.deref.val 256 := by simpa [alloc.vec.Vec.deref] using hp
  have hrd : WeighRows A (A.val r) rows.deref.val (256 * d) := by simpa [alloc.vec.Vec.deref] using hrows
  step with weigh_blocks_spec A (A.val r) powers.deref hpd rows.deref hrd hd' first ha z o hz1 ho1 as ⟨sum, before, hs1, hb1, hsv, hbv⟩
  step with weigh_blocks_spec A (A.val r) powers.deref hpd rows.deref hrd hd' last hb sum before hs1 hb1 as ⟨t2, t3, ht2, ht3, htv, htv3⟩
  refine ⟨ht2, ?_⟩
  rw [htv, hsv, hbv, hz2, ho2, List.map_append, weighed_append, List.length_map]
  ring
end Refine.Helped
