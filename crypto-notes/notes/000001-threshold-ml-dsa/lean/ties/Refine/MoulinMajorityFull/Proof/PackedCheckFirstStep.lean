import Refine.MoulinMajorityFull.Proof.AuditRowsSum
import Refine.MoulinMajorityFull.Proof.FieldKpAt
import Refine.MoulinMajorityFull.Proof.PackedCheckFirstCode
import Rust.MoulinMajorityFull.Funs.PackedClaims
open Moulin MoulinMajority.Check moulin_majority_full.field
open moulin_majority_full.field.Fp.Insts
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Moulin.Proof Finset

def MatrixOf (m : Array (Array U64 8#usize) 8#usize) (ρ : MoulinMajority.Check.Kp) : Prop :=
  ∀ c s, FpOk (cell44 m c s) ∧ fpOf (cell44 m c s) = matrixOf (MoulinMajority.Check.coords ρ) c s

theorem matrix_of_spec {r : field.Kp} {ρ : MoulinMajority.Check.Kp} (hr : Check.Is4 r ρ) : field.Ext.matrix Moulin_majority_fullFieldScalar r ⦃ m => MatrixOf m ρ ⦄ := by
  refine spec_mono (kp_matrix_spec r hr.1) fun m hm c s => ?_
  rw [← hr.2]; exact hm c s

theorem under_mul {m : Array (Array U64 8#usize) 8#usize} {ρ β : MoulinMajority.Check.Kp} (hm : MatrixOf m ρ) {b : field.Kp} (hb : Check.Is4 b β) :
    field.Ext.under Moulin_majority_fullFieldScalar b m ⦃ r => Check.Is4 r (ρ * β) ⦄ := by
  refine spec_mono (kp_under_spec b m hb.1 fun c s => (hm c s).1) ?_
  rintro r ⟨hr, hv⟩
  refine ⟨hr, ?_⟩
  have : MoulinMajority.Check.coords (kpOf r) = MoulinMajority.Check.coords (ρ * β) := by
    funext c
    rw [hv c, MoulinMajority.Run.vals4_mul', ← kp_matrix_sum, ← hb.2]
    exact Finset.sum_congr rfl fun s _ => by rw [(hm c s).2]
  exact MoulinMajority.Check.coords.injective this

theorem add_claim_spec {x : alloc.vec.Vec field.Kp} {y : alloc.vec.Vec field.Fp} {rest weight : field.Kp} {ρr w : MoulinMajority.Check.Kp}
    (hr : Check.Is4 rest ρr) (hw : Check.Is4 weight w) {pair : Array field.Fp 2#usize} {u0 u1 : U64} {p0 p1 : Moulin.Fp}
    (hpair : pair.val = [u0, u1]) (h0 : Check.IsP u0 p0) (h1 : Check.IsP u1 p1)
    {v : U64} {a : Moulin.Fp} (hv : Check.IsP v a) (hx : x.val.length < Usize.max) (hy : y.val.length < Usize.max) :
    packed.claims.add_claim x y rest weight pair v ⦃ o => ∃ e1 e2, o.1.val = x.val ++ [e1] ∧ Check.Is4 e1 (p0 • w) ∧
      o.2.1.val = y.val ++ [e2] ∧ Check.IsP e2 p1 ∧ Check.Is4 o.2.2 (ρr + a • w) ⦄ := by
  unfold packed.claims.add_claim
  have g0 : pair.val[0]'(by simp [pair.property]) = u0 := by simp [hpair]
  have g1 : pair.val[1]'(by simp [pair.property]) = u1 := by simp [hpair]
  step as ⟨f, hf⟩
  rw [g0] at hf
  step with kp_scale_spec weight f hw.1 (hf ▸ h0.1) as ⟨f1, hf1, ef1⟩
  step as ⟨x1, ex1⟩
  step as ⟨f2, hf2⟩
  rw [g1] at hf2
  step as ⟨y1, ey1⟩
  step with kp_scale_spec weight v hw.1 hv.1 as ⟨f3, hf3, ef3⟩
  step as ⟨r1, hr1, er1⟩
  refine ⟨f1, f2, ex1, ⟨hf1, by rw [ef1, hf, h0.2, hw.2]⟩, ey1, hf2 ▸ h1, hr1, ?_⟩
  rw [er1, ef3, hr.2, hv.2, hw.2]
theorem outs_loop {Self : Type} {I : packed.claims.Reveals Self} {s : Self} {V : View} (hS : ShowsLaw I s V) {sh e : Usize}
    (hsh : sh.val < V.shows) (he : e.val < 2 ^ 32) (cap : Usize) :
    packed.claims.first_part_loop0_loop0 I ⟨0#usize, e⟩ s sh (alloc.vec.Vec.with_capacity field.Fp cap) ⦃ o =>
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from o).val e.val fun j => V.out sh.val j ⦄ := by
  unfold packed.claims.first_part_loop0_loop0
  have hbig := Audit.usize_big
  refine Check.span_loop _ (fun j (o : secret.Secret (alloc.vec.Vec field.Fp)) =>
      Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from o).val j fun j => V.out sh.val j) _ _ _ _ (by scalar_tac)
    (by simpa [alloc.vec.Vec.with_capacity] using Check.Tab.nil (R := Check.IsP) _) ?_ ?_
  · rintro i it it' o - hlt e1 ho
    have hol : o.val.length = i.val := ho.len
    simp only [packed.claims.first_part_loop0_loop0.body, e1, bind_tc_ok]
    step with hS.out sh i hsh as ⟨f, hf⟩
    step with Audit.secret_push _ o f (by omega) as ⟨o1, eo1⟩
    refine ⟨o1, rfl, ?_⟩
    show Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from o1).val (i.val + 1) _
    rw [eo1]
    exact ho.push hf
  · rintro it it' o e1 ho
    simp only [packed.claims.first_part_loop0_loop0.body, e1, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, ho⟩
end Refine.MoulinMajorityFull.Packed
