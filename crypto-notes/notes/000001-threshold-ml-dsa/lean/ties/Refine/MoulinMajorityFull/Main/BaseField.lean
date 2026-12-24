import Refine.MoulinMajorityFull.Proof.FieldKpBaseDefs
import Refine.MoulinMajorityFull.Proof.FieldNames
import Refine.MoulinMajorityFull.Proof.FieldRead
import Refine.MoulinMajorityFull.Proof.FieldWeigh
import Refine.MoulinMajorityFull.Proof.Laws
import Refine.MoulinMajorityFull.Proof.SteerPhase
import Rust.MoulinMajorityFull.Funs.Lift
import Rust.Std.DefaultsSpec
/-! # The claims on field.rs and lift.rs -/
open Common Moulin MoulinMajority MoulinMajority.Check MoulinMajority.ResharingField moulin_majority_full.field
open moulin_majority_full.field.Ext.Insts moulin_majority_full.field.Fp.Insts moulin_majority_full.field.Fq.Insts moulin_majority_full.lift
noncomputable section
namespace Refine.MoulinMajorityFull.Base
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full

/-- The calls of Scalar and Element on Fp, Fq and the four extension fields compute in the game's fields, on values in
range. weigh and the roundings of lift.rs give the values below. -/
structure Fields : Prop where
  /-- Fp and Kp, of degree 8 over it. -/
  p : ∃ (L : Laws field.Fp.Insts.Moulin_majority_fullFieldScalar Moulin.P) (A : ElemLaws L (Moulin_majority_fullFieldElement 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) Check.Kp 8),
    L.good = FpOk ∧ L.val = fpOf ∧ A.good = KpOk ∧ A.val = kpOf ∧ A.coords = Check.coords
  /-- Fq and Kq, of degree 16 over it. -/
  q : ∃ (L : Laws field.Fq.Insts.Moulin_majority_fullFieldScalar Common.q) (A : ElemLaws L (Moulin_majority_fullFieldElement 16#usize 5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar) MoulinMajority.Kq 16),
    L.good = FqOk ∧ L.val = fqOf ∧ A.good = KqOk ∧ A.val = kqOf ∧ A.coords = coordsq
  /-- Fp and Lp, of degree 16 over it. -/
  lp : ∃ (L : Laws field.Fp.Insts.Moulin_majority_fullFieldScalar Moulin.P) (A : ElemLaws L (Moulin_majority_fullFieldElement 16#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar) KP 16),
    L.good = FpOk ∧ L.val = fpOf ∧ A.good = LpOk ∧ A.val = lpOf ∧ A.coords = valsP
  /-- Fq and Lq, of degree 32 over it. -/
  lq : ∃ (L : Laws field.Fq.Insts.Moulin_majority_fullFieldScalar Common.q) (A : ElemLaws L (Moulin_majority_fullFieldElement 32#usize 5#usize field.Fq.Insts.Moulin_majority_fullFieldScalar) ResharingField.Kq 32),
    L.good = FqOk ∧ L.val = fqOf ∧ A.good = LqOk ∧ A.val = lqOf ∧ A.coords = valsq
  /-- weigh gives the sum of r^(k + 1) times value k, in each extension of degree at most 32 that meets the laws. The
  game's fitSum takes this sum in each field. -/
  weigh : ∀ {F W} {I : field.Scalar F} {m} (L : Laws I m) {E : field.Element W F} {K} [_root_.Field K] [Algebra (ZMod m) K] {d}
    (A : ElemLaws L E K d) (r : W) (first last : Slice F), d ≤ 32 → A.good r → (∀ x ∈ first.val ++ last.val, L.good x) →
    field.weigh I E r first last ⦃ z => A.good z ∧ A.val z = weighed (A.val r) ((first.val ++ last.val).map L.val) ⦄
  /-- residue gives -q x - d mod P, for a dither d of size below 2^62. -/
  residue : ∀ x (d : I128), FpOk x → |d.val| < 2 ^ 62 →
    lift.residue x d ⦃ r => FpOk r ∧ fpOf r = -((Common.q : Moulin.Fp) * fpOf x) - (d.val : Moulin.Fp) ⦄
  /-- round_to_q gives d + e mod q, where e is the centred residue of -q x - d mod P and d has size below 2^62. That this
  is round((q x + d) / P) mod q is not stated here. -/
  spread : ∀ x (d : I128), FpOk x → |d.val| < 2 ^ 62 → round_to_q x d ⦃ y => FqOk y ∧
    fqOf y = ((d.val + (-((Common.q : Moulin.Fp) * fpOf x) - (d.val : Moulin.Fp)).valMinAbs : ℤ) : Common.Fq) ⦄
  /-- phase gives w scaled from mod q to 14 bits and rounded. -/
  phase : ∀ w, FqOk w → lift.phase w ⦃ r => r.val = (Steer.ph (fqOf w)).val ⦄
/-- Further calls of field.rs compute what their names say, on values in range. reduce_sum takes a value below 2^120, and
of, scale, matrix and under are stated in Kp alone. -/
structure Others : Prop where
  sum : ∀ x : U128, x.val < 2 ^ 120 → field.Fp.reduce_sum x ⦃ r => FpOk r ∧ fpOf r = (x.val : Moulin.Fp) ⦄
  times : ∀ a b, field.Fp.times a b ⦃ r => r.val = a.val * b.val ⦄
  centred : ∀ a, FpOk a → field.Fp.centred a ⦃ r => r.val = (fpOf a).valMinAbs ⦄
  value : (∀ a, field.Fp.value a = ok a) ∧ ∀ a, field.Fq.value a = ok a
  pow : (∀ a e, FpOk a → field.Fp.pow a e ⦃ r => FpOk r ∧ fpOf r = fpOf a ^ e.val ⦄) ∧
    ∀ a e, FqOk a → field.Fq.pow a e ⦃ r => FqOk r ∧ fqOf r = fqOf a ^ e.val ⦄
  of : ∀ x, FpOk x → field.Ext.of 8#usize 7#usize field.Fp.Insts.Moulin_majority_fullFieldScalar x ⦃ r => KpOk r ∧ kpOf r = algebraMap Moulin.Fp Check.Kp (fpOf x) ⦄
  scale : ∀ (a : field.Kp) x, KpOk a → FpOk x → field.Ext.scale field.Fp.Insts.Moulin_majority_fullFieldScalar a x ⦃ r => KpOk r ∧ kpOf r = fpOf x • kpOf a ⦄
  matrix : ∀ a : field.Kp, KpOk a →
    field.Ext.matrix field.Fp.Insts.Moulin_majority_fullFieldScalar a ⦃ m => ∀ c s, FpOk (cell44 m c s) ∧ fpOf (cell44 m c s) = matrixOf (Check.coords (kpOf a)) c s ⦄
  under : ∀ (b : field.Kp) m, KpOk b → (∀ c s, FpOk (cell44 m c s)) →
    field.Ext.under field.Fp.Insts.Moulin_majority_fullFieldScalar b m ⦃ r => KpOk r ∧ ∀ c, Check.coords (kpOf r) c = ∑ s, fpOf (cell44 m c s) * Check.coords (kpOf b) s ⦄
  /-- inverse_roots gives the inverse of the square root below P / 2 for each nonzero square, and 0 for each other value. -/
  roots : ∀ v : Slice field.Fp, (∀ x ∈ v.val, FpOk x) → field.Fp.inverse_roots v ⦃ r => (∀ u ∈ r.val, FpOk u) ∧
    r.val.map fpOf = v.val.map fun x => if fpOf x ≠ 0 ∧ IsSquare (fpOf x) then (Proof.sqrtLow (fpOf x))⁻¹ else 0 ⦄
end Refine.MoulinMajorityFull.Base
