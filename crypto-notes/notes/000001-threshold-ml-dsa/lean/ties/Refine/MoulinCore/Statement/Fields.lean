import Refine.MoulinCore.Statement.Readings.Fields
import Moulin.Proof.Signer.Whole.Prep
open Common Moulin Moulin.Proof
/-! # Claims on the fields, the roundings and the transforms mod P -/
noncomputable section
namespace Refine.MoulinCore
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core Refine.Moulin Finset

/-- The calls of Scalar compute mod P and mod q, and those of Element in the extensions of degrees 4 and 8. weigh gives the
sum of r^k times value number k, from k = 1, in each extension of degree at most 32. -/
structure Fields : Prop where
  p : ∃ (L : Laws field.Fp.Insts.Moulin_coreFieldScalar Moulin.P) (A : ElemLaws L field.F4.Insts.Moulin_coreFieldElementFp Small.F4 4),
    L.good = FpOk ∧ L.val = fpOf ∧ A.good = F4Ok ∧ A.val = f4Of ∧ A.coords = Small.vals4
  q : ∃ (L : Laws field.Fq.Insts.Moulin_coreFieldScalar Common.q) (A : ElemLaws L field.F8.Insts.Moulin_coreFieldElementFq Small.F8 8),
    L.good = FqOk ∧ L.val = fqOf ∧ A.good = F8Ok ∧ A.val = f8Of ∧ A.coords = Small.vals8
  weigh : ∀ {F W} {I : field.Scalar F} {m} (L : Laws I m) {E : field.Element W F} {K} [Field K] [Algebra (ZMod m) K] {d}
    (A : ElemLaws L E K d) (r : W) (first last : Slice F), d ≤ 32 → A.good r → (∀ x ∈ first.val ++ last.val, L.good x) →
    field.weigh I E r first last ⦃ z => A.good z ∧ A.val z = weighed (A.val r) ((first.val ++ last.val).map L.val) ⦄
  four : ∀ a b x, F4Ok a → F4Ok b → FpOk x → field.F4.of x ⦃ r => F4Ok r ∧ f4Of r = algebraMap Fp Small.F4 (fpOf x) ⦄ ∧
    field.F4.scale a x ⦃ r => F4Ok r ∧ f4Of r = fpOf x • f4Of a ⦄ ∧
    (do let m ← field.F4.matrix a; field.F4.under b m) ⦃ r => F4Ok r ∧ f4Of r = f4Of a * f4Of b ⦄
  sum : ∀ x : U128, x.val < 2 ^ 120 → field.Fp.reduce_sum x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄
  times : ∀ a b, field.Fp.times a b ⦃ r => r.val = a.val * b.val ⦄
  centred : ∀ a, FpOk a → field.Fp.centred a ⦃ r => r.val = (fpOf a).valMinAbs ⦄
  signed : ∀ x : I64, field.Fp.from_i64 x ⦃ r => FpOk r ∧ fpOf r = (x.val : Fp) ⦄ ∧
    field.Fq.from_i64 x ⦃ r => FqOk r ∧ fqOf r = (x.val : Fq) ⦄
  value : (∀ a, field.Fp.value a = ok a) ∧ ∀ a, field.Fq.value a = ok a
  pow : (∀ a e, FpOk a → field.Fp.pow a e ⦃ r => FpOk r ∧ fpOf r = fpOf a ^ e.val ⦄) ∧
    ∀ a e, FqOk a → field.Fq.pow a e ⦃ r => FqOk r ∧ fqOf r = fqOf a ^ e.val ⦄
  /-- The inverse of the root under P/2 of each nonzero square, and 0 for each other value. -/
  roots : ∀ v : Slice field.Fp, (∀ x ∈ v.val, FpOk x) → field.Fp.inverse_roots v ⦃ r => (∀ u ∈ r.val, FpOk u) ∧
    r.val.map fpOf = v.val.map fun x => if fpOf x ≠ 0 ∧ IsSquare (fpOf x) then (sqrtLow (fpOf x))⁻¹ else 0 ⦄

/-- The rounding from P to q under a dither below 2^62, the phase of a value mod q, the transform on 256 values mod P, and
the Hadamard map on blocks of 11,264 values. A tail that fills no block stays as it is. -/
structure Maps : Prop where
  residue : ∀ x (d : I128), FpOk x → |d.val| < 2 ^ 62 →
    lift.residue x d ⦃ r => FpOk r ∧ fpOf r = -((q : Fp) * fpOf x) - (d.val : Fp) ⦄
  round : ∀ x (d : I128), FpOk x → |d.val| < 2 ^ 62 → lift.round_to_q x d ⦃ y => FqOk y ∧
    fqOf y = ((d.val + (-((q : Fp) * fpOf x) - (d.val : Fp)).valMinAbs : ℤ) : Fq) ⦄
  phase : ∀ w, FqOk w → lift.phase w ⦃ r => r.val = (Steer.ph (fqOf w)).val ⦄
  one : ∀ (a : Slice U64) f, Fps a.val 256 f →
    ntt.forward a ⦃ r => Fps r.val 256 fun k => ntt (fun i : Fin 256 => f i) (.ofNat 256 k) ⦄ ∧
    ntt.inverse a ⦃ r => Fps r.val 256 fun i => intt (fun k : Fin 256 => f k) (.ofNat 256 i) ⦄
  each : ∀ (x : Slice U64) n f, Fps x.val n f → ntt.forward_each x ⦃ r => Fps r.val n (Mapping.slots.apply n f) ⦄ ∧
    ntt.inverse_each x ⦃ r => Fps r.val n (Mapping.coefficients.apply n f) ⦄ ∧
    hadamard.on_blocks x ⦃ r => Fps r.val n (Mapping.mixer.apply n f) ⦄
end Refine.MoulinCore
