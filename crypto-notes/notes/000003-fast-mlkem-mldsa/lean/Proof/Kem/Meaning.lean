import Proof.Routine.Means
import Proof.Twin.Fips203
/-!
# Contracts of the ML-KEM routines

A routine reads byte strings that hold polynomials or bits and writes one result, given as an expression in the functions of FIPS 203.
The representation of a polynomial between two routines depends on the target.
-/
namespace PQ.Kem
open Spec.Kem (Poly q ntt nttInv dot add sub samplePolyCBD byteEncode byteDecode byteEncode12 byteDecode12 compress decompress)
open Spec.Keccak (little)

/-- The `i`-th signed `w`-bit number of the string. -/
def signed (w : Nat) (b : Bytes) (i : Nat) : Int := (BitVec.ofNat w (little b / 2 ^ (w * i))).toInt

inductive Shape where
  | plain (lo hi : Int)   -- the coefficients in the order of FIPS 203
  | factor (big : Nat)    -- the right operand of a product, precomputed, with absolute values at most big
  | own (n : Nat)         -- an intermediate representation of the target
  deriving DecidableEq, Repr, Inhabited

/-- `words` numbers of `width` bits between `lo` and `hi`; number `j` is the sum of `c · f[i]` over `terms j`, modulo q. -/
structure Form where
  width : Nat
  words : Nat
  lo : Int
  hi : Int
  terms : Nat → List (Int × Nat)

def sum (f : Poly) : List (Int × Nat) → Int
  | [] => 0
  | t :: r => t.1 * (f[t.2]!).val + sum f r

def Form.Holds (F : Form) (b : Bytes) (f : Poly) : Prop :=
  f.length = 256 ∧ ∀ j < F.words, F.lo ≤ signed F.width b j ∧ signed F.width b j ≤ F.hi ∧ (q : Int) ∣ signed F.width b j - sum f (F.terms j)

structure Target where
  a64 : Bool
  /-- NTT outputs lie between `-hat` and `hat`. -/
  hat : Nat
  factor : Nat → Form
  own : Nat → Form
  /-- The offset that the code adds before compression. It is used in proofs only. -/
  lift : Nat := 0

def Target.form (T : Target) : Shape → Form
  | .plain lo hi => ⟨16, 256, lo, hi, fun j => [(1, j)]⟩
  | .factor big => T.factor big
  | .own n => T.own n

def expanded (d : Nat) (b : Bytes) : Poly := (byteDecode d b).map (decompress d)
def squeezed (d : Nat) (f : Poly) : Bytes := byteEncode d (f.map (compress d))

/-- Polynomials computed from the input strings, which are named by index. -/
inductive PE where
  | held (j : Nat)
  | cbd (η j : Nat)
  | expand (d j : Nat)
  | decode12 (j : Nat)
  | ntt (e : PE)
  | inv (e : PE)
  | add (a b : PE)
  | sub (a b : PE)
  | dot (k a b : Nat)    -- strings a, a + 1, .. times b, b + 1, ..
  deriving DecidableEq, Repr, Inhabited

/-- String `j` holds `g j`. -/
def PE.eval (g : Nat → Poly) (i : List Bytes) : PE → Poly
  | .held j => g j
  | .cbd η j => samplePolyCBD η i[j]!
  | .expand d j => expanded d i[j]!
  | .decode12 j => byteDecode12 i[j]!
  | .ntt e => Spec.Kem.ntt (e.eval g i)
  | .inv e => nttInv (e.eval g i)
  | .add a b => Spec.Kem.add (a.eval g i) (b.eval g i)
  | .sub a b => Spec.Kem.sub (a.eval g i) (b.eval g i)
  | .dot k a b => Spec.Kem.dot k (fun t => g (a + t)) fun t => g (b + t)

inductive In where
  | form (s : Shape)
  | bits (n : Nat)    -- n bytes
  | skip (n : Nat)    -- n bytes that may be read and do not affect the result
  deriving DecidableEq, Repr, Inhabited

inductive Out where
  | form (s : Shape) (e : PE)
  | pack12 (e : PE)
  | squeeze (d : Nat) (e : PE)
  /-- Unpacks the 12-bit numbers of string 0; the return value says whether one is q or more. -/
  | unpack
  deriving DecidableEq, Repr, Inhabited

structure Job where
  params : List Param
  ins : List In
  out : Out
  deriving Repr, Inhabited

def Target.Given (T : Target) (ins : List In) (g : Nat → Poly) (i : List Bytes) : Prop :=
  ∀ j s, ins[j]? = some (.form s) → (T.form s).Holds i[j]! (g j)

def Out.Is (T : Target) (g : Nat → Poly) (i o : List Bytes) : Out → Prop
  | .form s e => (T.form s).Holds o[0]! (e.eval g i)
  | .pack12 e => o[0]! = byteEncode12 (e.eval g i)
  | .squeeze d e => o[0]! = squeezed d (e.eval g i)
  | .unpack => (T.form (.plain 0 4095)).Holds o[0]! (byteDecode12 i[0]!) ∧ (little o[1]! = 0 ↔ ∀ x ∈ byteDecode 12 i[0]!, x < q)

/-- `stack` is the number of bytes of stack used. -/
def Job.meaning (J : Job) (T : Target) (stack : Nat) : Meaning where
  sig := { a64 := T.a64, params := J.params, status := J.out == .unpack, stack }
  pre i := ∃ g, T.Given J.ins g i
  post i o := ∀ g, T.Given J.ins g i → J.out.Is T g i o

/-- One routine with a contract for each of several input ranges; it is safe on all inputs. -/
def jobs (T : Target) (stack : Nat) (Js : List Job) : Meaning where
  sig := ((Js.headD default).meaning T stack).sig
  pre _ := True
  post i o := ∀ J ∈ Js, (J.meaning T stack).post i o

/-- On x86-64 the size is an argument. -/
def select (T : Target) (n stack : Nat) : Meaning where
  sig := { a64 := T.a64, params := [.output 32, .input 32, .input 32, .input n, .input n] ++ if T.a64 then [] else [.const n], stack }
  pre _ := True
  post i o := o[0]! = if i[2]! = i[3]! then i[0]! else i[1]!

end PQ.Kem
