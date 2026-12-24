import Sylvanite.Spec.Code.ProtoDefs
import Sylvanite.Proof.Impl.HashView
import Sylvanite.Spec.Encode
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Gen.Client
import Sylvanite.Gen.Server
import Sylvanite.Proof.Impl.Ring
import Sylvanite.Proof.Impl.Slot
import Sylvanite.Proof.Impl.SampleSuites
/-! How the values of the protocol code are read as values of the specification. -/
open Aeneas Aeneas.Std sylvanite_core Matrix
variable {𝒪 : List Sylvanite.Byte → Sylvanite.Block} [Sylvanite.Hashing 𝒪]

namespace Sylvanite.Impl
open Params Spec.Sample Hash

/-- Integer coefficients of a family with two indices. -/
structure ICoefs2 (N : ℕ) {a b : ℕ} (l : List I64) (v : Fin a → Fin b → Neg ℤ N) : Prop where
  len : l.length = a * b * N
  eq : ∀ (i : Fin a) (j : Fin b), Neg.ofCoeff (fun c : Fin N => gi l ((i * b + j) * N + c)) = v i j

namespace Env
variable (E : Env)
structure BodyRep (x : wire.Body) (pk : PubKey E.C.hashes) : Prop where
  rho : digestV x.rho = pk.seed
  b : MatVals E.wf.rg x.b.val pk.mat.B
  u : MatVals E.wf.rg x.u.val (cols pk.mat.U)
  v : MatVals E.wf.rg x.v.val (cols pk.mat.V)

structure DrawRep (d : keygen.Draw) (ρ : Digest) (A : E.P.MatA) (c : E.P.KeyCoins) : Prop where
  a : MatVals E.wf.rg d.a.val A
  body : E.BodyRep d.body ⟨ρ, c.pub A⟩
  st : MatVals E.wf.rg d.st.val (c.S.map E.P.red)ᵀ
  et : MatVals E.wf.rg d.et.val (c.E.map E.P.red)ᵀ
  wit : Vals E.wf.rg d.wit.val (witList c.wit).get
  k : Fps E.P.p d.k.val c.k

structure TweakRep (tw : phash.Tweak) (h : Fin E.P.e → E.P.F) : Prop where
  val : ∃ x, Fp.Rep E.P.p tw.h x ∧ ∀ b, x = h b
  enc : bytesV tw.enc.val = encFs h
  hh : ∃ x, Vals E.wf.rg tw.hh.val (fun _ : Fin 1 => x) ∧
    ∀ b, x = E.P.red (E.P.incl (E.P.short (h b)))

end Env
end Sylvanite.Impl
