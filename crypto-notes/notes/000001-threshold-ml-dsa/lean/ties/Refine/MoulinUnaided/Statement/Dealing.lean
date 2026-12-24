import Refine.MoulinUnaided.Statement.Keying
import Refine.MoulinUnaided.Statement.Reading
/-! # The weights of share conversion, and dealing

The model takes the weights from an oracle and dealt points from ideal preprocessing. These claims say which bytes of G
the weights are, and that share_out gives the points of polynomials whose higher coefficients come from a stream. -/
noncomputable section
namespace Refine.MoulinUnaided.Wire
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common _root_.Moulin _root_.MoulinUnaided Rust moulin_unaided moulin_mpc Finset

/-- The bytes of weight vector l, before 128 is taken off each, are the first 1,280 bytes of G on the session's name, the late seed and l. -/
def weightsOf (O : Calls) (sid : Bytes) (sd : LateSeed) : Weights :=
  fun l k => O.g (purpose "weights") [sid, packMod (List.ofFn sd), le 2 l] k
/-- The stream after a draw of n values modulo m, which reads until it has them or has read 2n + 1,024 words. -/
def afterDraw (m n : ℕ) (f : Stream) : Stream :=
  fun i => f ((bitsOf m + 7) / 8 * sInf {k | n ≤ (kept m k f).length ∨ k = 2 * n + 1024} + i)
variable [X : Ext]
def Weighs : Prop := ∀ (sid : Array U8 64#usize) (seed : Slice U64) sd, Below P seed.val sd →
  convert.weights sid seed ⦃ w => WeightsAre w (weightsOf calls (bytes sid.val) sd) ⦄
/-- Of up to 128 parties, party j + 1 gets the values at j + 1 of polynomials of degree at most t - 1 with the values x at 0. The stream gives the
coefficients in t - 1 draws ψ, those of degree t - 1 first, and the run aborts if a draw falls short. -/
def Deal {ty : UScalarTy} (I : moulin_core.field.Scalar (UScalar ty)) (m : ℕ) : Prop :=
  ∀ w (values : Slice _) (x : Fin w → ZMod m) (t n : Usize) s f, Below m values.val x → w ≤ 2 ^ 30 → n.val ≤ 128 → Yields s f →
    let ψ e := draw m w ((afterDraw m w)^[e] f)
    convert.share_out I values t n s ⦃ r => Yields r.2 ((afterDraw m w)^[t.val - 1] f) ∧
      if ∀ e < t.val - 1, (ψ e).isSome then ∃ p, r.1 = .Ok p ∧ List.Forall₂ (fun (p : alloc.vec.Vec _) y => Below m p.val y) p.val
        (List.ofFn fun j : Fin n.val => x + ∑ e ∈ range (t.val - 1), ((j.val + 1 : ℕ) : ZMod m) ^ (t.val - 1 - e) • (ψ e).getD 0)
      else r.1 = .Err .Draw ⦄
def Deals : Prop := Deal moulin_core.field.Fp.Insts.Moulin_coreFieldScalar Moulin.P ∧
  Deal moulin_core.field.Fq.Insts.Moulin_coreFieldScalar q
/-- The matrix, the public key and μ, as moulin-core forms them. -/
def Keys : Prop := (∀ rho A, Expands rho A → moulin_core.fips.Matrix.expand (arr 32#usize rho) ⦃ m => MatrixIs m rho A ⦄) ∧
  (∀ m (pk : PK) (v : alloc.vec.Vec U32) t, MatrixIs m pk.rho pk.A → Below q v.val t → high t = pk.t1 →
    moulin_core.fips.PublicKey.new m v ⦃ k => KeyIs k pk ∧ Below q k.t.val t ⦄) ∧
  ∀ H k pk (s : Slice U8), Reads H → KeyIs k pk →
    moulin_core.fips.PublicKey.mu k s ⦃ r => Gives H (digest call pk (bytes s.val)) (bytes r.val) ⦄
end Refine.MoulinUnaided.Wire
