import Basic.Update
import Prob.Pick
set_option autoImplicit true
set_option relaxedAutoImplicit true
namespace Problems
open Lean.Grind FinSum Modular Classical Skel
open Sig.Polys (Rq coef toq)
attribute [local instance] Semiring.natCast Ring.intCast

/-- An output of H: 64 bytes. c̃ is its first 64. -/
abbrev Y := Fin 64 → Fin 256
def bytesOf {n : Nat} (y : Fin n → Fin 256) : Bytes := (List.finRange n).map fun i => (y i).val
/-- ExpandA, and SHAKE256 on inputs of 64 bytes (384 bytes of it), as random functions that everyone reads freely. Neither the signer
nor the verifier calls H on 64 bytes, so the two parts of SHAKE256 are independent.
This needs a nonempty M': the signer and the verifier refuse the empty one. -/
structure Env where
  xa : Rho → Mat
  sb : (Fin 64 → Fin 256) → Fin 384 → Fin 256
/-- SampleInBall reads the first 384 bytes of its stream alone, and positions that it has not filled by then stay 0. -/
def Env.sib (E : Env) (ct : Bytes) : Sig.NP Int :=
  let s := bytesOf (E.sb fun i => Fin.ofNat 256 (ct.getD i 0))
  Sig.sampleInBall (fun t => (s.getD (t / 8) 0).testBit (t % 8)) (s.drop 8)
def Env.chal (E : Env) (y : Y) : Sig.NP Int := E.sib ((bytesOf y).take 64)

def polyQ (v : Nat → Fq) (o i : Nat) : Rq := .ofCoeffs fun j => v (o + 256 * i + j)

def rhoBytes (ρ : Rho) : Bytes := tab 32 fun i => ρ.val / 256 ^ i % 256
def Key.t1 (k : Key) (i j : Nat) : Nat := (Rounding.power2Round (k.t.getD (256 * i + j) 0).val).1.toNat
/-- pk = pkEncode(ρ, t_1). -/
def Key.pk (k : Key) : Bytes := Sig.Codec.pkEncode (rhoBytes k.ρ) k.t1
def askH (x : Bytes) : Prog Bytes Y Y := .ask x .ret
/-- μ = H(H(pk, 64)‖M', 64). -/
def muProg (k : Key) (M : Bytes) : Prog Bytes Y Y := (askH k.pk).bind fun tr => askH (bytesOf tr ++ M)
/-- The w_1 that the verifier hashes, or none if the signature fails a test before the hash (FIPS 204, Algorithm 8). -/
noncomputable def sigW1 (E : Env) (k : Key) (σ : Bytes) : Option (Nat → Nat → Int) :=
  if σ.length = 4627 ∧ Sig.Polys.ShortZ (Sig.Encode.sigZ σ) then
    (Sig.Encode.sigH σ).map (Sig.Polys.useHints (E.xa k.ρ) (fun i => Sig.Polys.ofInts fun j => k.t1 i j)
      (toq (E.sib (Sig.Encode.sigC σ))) (Sig.Encode.sigZ σ))
  else none
/-- Verify_internal(pk, M', σ). -/
noncomputable def verifyProg (E : Env) (k : Key) (M σ : Bytes) : Prog Bytes Y Bool :=
  match sigW1 E k σ with
  | none => .ret false
  | some w1 => (muProg k M).bind fun μ => (askH (bytesOf μ ++ Sig.Encode.w1Encode w1)).map fun y =>
      decide (Sig.Encode.sigC σ = (bytesOf y).take 64)

end Problems
