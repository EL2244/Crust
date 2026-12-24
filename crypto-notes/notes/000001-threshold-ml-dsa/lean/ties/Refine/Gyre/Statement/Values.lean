import Gyre.Engine.Statement.Game
import Fips204.Statement.Model
import Refine.Mldsa.Abs
import Rust.Gyre.Types
/-! # How values of the crate gyre read as values of the model

A share or an opened value is a word below `q`. In `f x ⦃ r => P r ⦄` the call `f x` returns, with no panic and no overflow,
some `r` for which `P r` holds. -/
noncomputable section
namespace Refine.Gyre
open Aeneas Aeneas.Std Common gyre
open _root_.Gyre.Circuit (Round)

/-- The words `l` hold the values `v`, each as its residue in `[0, q)`. -/
def Holds (l : List U32) (v : List Fq) : Prop := Rust.nats l = v.map ZMod.val
/-- Sixteen words hold an element of the field of challenges, or a share of one. -/
def ExtIs (a : Array U32 16#usize) (x : Gyre.Engine.Ext Fq) : Prop := Holds a.val (List.ofFn x)
/-- The Rust round holds the gates and the plain values of the model's round, in order. -/
def RoundIs (r : circuit.Round) (m : Round Fq) : Prop :=
  Holds r.x.val (m.gates.map (·.1)) ∧ Holds r.y.val (m.gates.map (·.2.1)) ∧ Holds r.l.val (m.gates.map (·.2.2)) ∧
  Holds r.plain.val m.plain

/-- The hash `H` of the model is SHAKE256. -/
abbrev H : Bytes → Out := Fips204.real.out
/-- The matrix that a Rust value holds, taken out of the transform. -/
def matrixOf (a : mldsa.ring.Matrix) : Mat := Fips204.toMat (.ofFn fun r => Mldsa.vq (a.rows.val[r.val]!).val 5)
/-- The value holds six rows of five elements, with words below `q`. -/
def Shaped (a : mldsa.ring.Matrix) : Prop := ∃ A : Vector (Vector Fips204.Rq 5) 6, Mldsa.IsMatrix a A
/-- ExpandA as the code runs it. It is that of FIPS 204 wherever the sampler ends within its bound (`Expands`). -/
def E (rho : Rho) : Mat :=
  open Classical in if h : ∃ a, mldsa.sample.expand_a .MlDsa65 (Rust.arr 32#usize rho) = .ok a then matrixOf h.choose else 0
/-- ExpandA ends on `ρ` within the bound that the code sets on its sampler. -/
def Ends (rho : Rho) : Prop := (Fips204.expandA Fips204.ml65 Fips204.real Mldsa.used (List.ofFn rho)).isSome
/-- The Rust key holds `ρ` and `t`, their encoding, its expansion, and the transform of `t₀`. -/
structure KeyIs (k : finish.Key) (rho : Rho) (t : Vec 6 Fq) : Prop where
  (seed : Rust.bytes k.rho.val = List.ofFn rho) (vector : Holds k.t.val (List.ofFn t))
  (encoded : Rust.bytes k.encoded.val = (PK.of (rho, E rho) t).encode)
  (set : k.stock.set = .MlDsa65) (stock : Mldsa.IsPublic k.stock (Rust.bytes k.encoded.val))
  (shaped : Shaped k.stock.a) (matrix : matrixOf k.stock.a = E rho)
  (low : Mldsa.AllRed k.low.val 6 ∧ Mldsa.vq k.low.val 6 =
    .ofFn fun i => Fips204.ntt (.ofFn fun j => (low t (finProdFinEquiv (i, j)) : Fq)))
/-- A signature of the model as FIPS 204 encodes it. -/
def encode (σ : Sig) : Bytes :=
  Fips204.sigEncode Fips204.ml65 σ.ct (.ofFn fun i => .ofFn fun j => centred σ.z (finProdFinEquiv (i, j)))
    (.ofFn fun i => .ofFn fun j => σ.h (finProdFinEquiv (i, j)))
end Refine.Gyre
