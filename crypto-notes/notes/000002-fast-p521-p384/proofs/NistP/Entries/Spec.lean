import Isa.Abi
import NistP.Protocol.ApiExec
/-!
# Specifications on the buffers of a call

A specification relates the contents of the input buffers at the call, the value returned in `rax` and the
contents of the output buffers after the return, in the order of the parameters.
-/
namespace NistP.Entries
open Isa Isa.Core Isa.X86

abbrev Spec := List (List Byte) → W → List (List Byte) → Prop

def octets (l : List Byte) : Bytes := l.map fun b => UInt8.ofNat b.toNat

/-- The status is returned and the bytes are written. -/
def Gives (r : Api.Status × Bytes) (st : W) (outs : List (List Byte)) : Prop :=
  st.toNat = r.1.code ∧ outs.map octets = [r.2]

def result1 (f : Bytes → Api.Status × Bytes) : Spec
  | [a], st, outs => Gives (f (octets a)) st outs
  | _, _, _ => False

def result2 (f : Bytes → Bytes → Api.Status × Bytes) : Spec
  | [a, b], st, outs => Gives (f (octets a) (octets b)) st outs
  | _, _, _ => False

def result3 (f : Bytes → Bytes → Bytes → Api.Status × Bytes) : Spec
  | [a, b, c], st, outs => Gives (f (octets a) (octets b) (octets c)) st outs
  | _, _, _ => False

variable (c : Params)

def mulBase : Spec := result1 (Api.mulBase c)
def mul : Spec := result2 (Api.mul c)
def ecdh : Spec := result2 (Api.ecdh c)
def mul2 : Spec := result3 (Api.mul2 c)
def ecdsaSign : Spec := result3 (Api.ecdsaSign c)
def decompress : Spec := result1 (Api.decompress c)
def add : Spec := result2 (Api.add c)

def ecdsaVerify : Spec
  | [rs, q, e], st, _ => st.toNat = (Api.ecdsaVerify c (octets rs) (octets q) (octets e)).code
  | _, _, _ => False

def pointCheck : Spec
  | [p], st, _ => st.toNat = (Api.pointCheck c (octets p)).code
  | _, _, _ => False

/-! Functions without a result leave 0 in `rax`. -/

def scalarAdd : Spec
  | [a, b], st, outs => st = 0 ∧ outs.map octets = [Api.scalarAdd c (octets a) (octets b)]
  | _, _, _ => False

def scalarMul : Spec
  | [a, b], st, outs => st = 0 ∧ outs.map octets = [Api.scalarMul c (octets a) (octets b)]
  | _, _, _ => False

def scalarInv : Spec
  | [a], st, outs => st = 0 ∧ outs.map octets = [Api.scalarInv c (octets a)]
  | _, _, _ => False

def scalarReduceWide : Spec
  | [a], st, outs => st = 0 ∧ outs.map octets = [Api.scalarReduceWide c (octets a)]
  | _, _, _ => False

end NistP.Entries
