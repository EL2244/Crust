import Refine.MoulinUnaided.Statement.Claims
import MoulinUnaided.Statement.Scheme
/-! # Share conversion and the public key

src/convert.rs and the last part of src/keygen/program.rs, after the final check, compute the messages of KeyingShare and
the tests Conforms and Accepted of MoulinUnaided.Statement. -/
noncomputable section
namespace Refine.MoulinUnaided
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Common.Threshold _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- The 21 rows of weights. -/
def WeightsAre (w : alloc.vec.Vec (Array I16 1280#usize)) (g : Weights) : Prop :=
  List.Forall₂ (fun (r : Array I16 1280#usize) l => IntsAre r.val (cw g l)) w.val (List.finRange 21)
/-- The 1,301 values of s₁ and of the 21 masks beside it. -/
def wideValues {R : Type} (x : Wide R) : Fin (5 * 256 + 21) → R := Fin.append x.1 x.2
/-- The seven conversion rows. -/
def ConversionIs (R : mac.Rows) (first : Bool) (x : KeyingShare) : Prop := Carries R first (.refl _) finSumFinEquiv x.2.2.1
/-- The values that the parties of c list, party by party in rising order. -/
def listedValues (c : Committee τ) (l : Fin 128 → Fin 21 → Fq) : List ℕ :=
  (c.parties.sort (· ≤ ·)).flatMap fun i => List.ofFn fun j => (l (.ofNat _ (rank c.parties i - 1)) j).val
/-- A test passes just when p holds, and else ends the run with the abort a. -/
def Tests (r : core.result.Result Unit error.Abort) (a : error.Abort) (p : Prop) : Prop :=
  open Classical in r = if p then .Ok () else .Err a
structure AfterSeedIs (k : keygen.program.AfterSeed) (first : Bool) (x : KeyingShare) : Prop where
  conversion : ConversionIs k.conversion first x
  bits : Carries k.test_bits first (.refl (Fin 1)) (.refl _) fun _ => x.2.2.2.2.1
  tilde : Carries k.t first finProdFinEquiv finSumFinEquiv x.2.2.2.2.2

variable [X : Ext]
/-- The steps of share conversion, on any returned sums (a, db), load D and opened values Ξ, and any lists l. Wide masks
are at most 2^61 in size. -/
def Convert : Prop :=
  (∀ R first x gen held (w : Slice I128) (wide : Wide ℤ), ConversionIs R first x → IntsAre w.val (wideValues wide) →
    size (wideValues wide) ≤ 2 ^ 61 → convert.masked R w ⦃ v => Below P v.val (wideValues (x.first gen wide held .conv)) ⦄) ∧
  (∀ (s : Slice U64) (sd : LateSeed), Below P s.val sd → convert.rho s ⦃ r => Rust.fixed 32 r.val = sd.rho ⦄) ∧
  (∀ (sums d : Slice U64) (D : Auth) a db, Below P sums.val (wideValues (a, db)) → Below P d.val D.1.s1 →
    convert.dq sums d ⦃ r => Below q r.val (modq (dqOf D a)) ⦄ ∧
    ∀ R first x w g, ConversionIs R first x → WeightsAre w g → convert.claims R w sums d ⦃ o =>
      OpensAs o first (.refl _) x.2.2.1 (convClaim g 0) fun ι => group (shift g D db) ι ⦄) ∧
  (∀ w g (dealt : Slice U32) (x : Wide Fq), WeightsAre w g → Below q dealt.val (wideValues x) →
    convert.listed w dealt ⦃ r => Below q r.val (listing g x) ⦄) ∧
  ∀ (c : Committee τ) w g (opened : Slice U64) Xi (d lists : Slice U32) dq l (t : Usize), WeightsAre w g →
    Below P opened.val Xi → Below q d.val (modq dq) → nats lists.val = listedValues c l → t.val = c.T →
    c.T ≤ #c.parties → #c.parties ≤ 128 →
    convert.test opened w d lists t ⦃ r => Tests r .DegreeModQ (Conforms c g Xi dq l) ⦄
/-- The steps that serve both fields, for the instance I of the code's trait on words of the type ty modulo m: a share plus
its public shift, and the test that lists of values at the points 0, 1, 2 and so on lie on polynomials of degree below t. -/
def Sharing {ty : UScalarTy} (I : moulin_core.field.Scalar (UScalar ty)) (m : ℕ) [Fact m.Prime] : Prop :=
  (∀ n (dealt d : Slice _) (x y : Fin n → ZMod m), Below m (dealt.val.take n) x → Below m d.val y →
    convert.shifted I dealt d ⦃ r => Below m r.val (x + y) ⦄) ∧
  ∀ n w (points : alloc.vec.Vec _) (y : Fin n → Fin w → ZMod m) (lists t : Usize), Below m points.val (flat y) →
    lists.val = w → t.val ≤ n → n ≤ 129 → convert.low_degree I points lists t ⦃ b => b = true ↔
      ∀ l, ∃ f : Polynomial (ZMod m), f.degree < t.val ∧ ∀ i : Fin n, f.eval (i.val : ZMod m) = y i l ⦄
def Sharings : Prop := Sharing moulin_core.field.Fp.Insts.Moulin_coreFieldScalar Moulin.P ∧
  Sharing moulin_core.field.Fq.Insts.Moulin_coreFieldScalar q
/-- Key generation: the opening of the late seed, the last three openings for the matrix A, t~ from any returned slots,
and the test of the key on any returned bits. -/
def KeyEnd : Prop :=
  (∀ (k : keygen.program.Kept) w, keygen.program.Kept.masked k w = convert.masked k.conversion w) ∧
  (∀ k first x, AfterSeedIs ⟨k.conversion, k.test_bits, k.t⟩ first x → Carries k.seed first (.refl _) (.refl _) x.2.2.2.1 →
    keygen.program.Kept.impl.seed k ⦃ r => OpensAs r.1 first (.refl _) x.2.2.2.1 (fun _ => bare 0) 0 ∧
      AfterSeedIs r.2.1 first x ∧ r.2.2 = k.shift ⦄) ∧
  (∀ k first x m rho A w g (sums : Slice U64) a db, AfterSeedIs k first x → MatrixIs m rho A → WeightsAre w g →
    Below P sums.val (wideValues (a, db)) → keygen.program.AfterSeed.claims k m w sums ⦃ r => ∃ o₀ o₁ o₂, r.val = [o₀, o₁, o₂] ∧
      OpensAs o₀ first (.refl (Fin 1)) (fun _ => x.2.2.2.2.1) (fun _ => bitsClaim 0) 0 ∧
      OpensAs o₁ first (.refl _) x.2.2.1 (convClaim g 0) (fun ι => group (shift g 0 db) ι) ∧
      OpensAs o₂ first finProdFinEquiv x.2.2.2.2.2 (tildeClaim A 0) 0 ⦄) ∧
  (∀ (opened : Slice U64) (y : Fin 1536 → Fp), Below P opened.val y → keygen.program.t_values opened ⦃ r =>
    ∃ t : Vec 6 Fp, Below P r.val t ∧ ∀ g, slotsAt t g = group y (finProdFinEquiv g) ⦄) ∧
  ∀ (bits t : Slice U64) (b : F) (t' : Vec 6 Fp), Below P bits.val (coords b) → Below P t.val t' →
    keygen.program.test_key bits t ⦃ r => Tests r .KeyRefused (Accepted b t') ⦄
end Refine.MoulinUnaided
