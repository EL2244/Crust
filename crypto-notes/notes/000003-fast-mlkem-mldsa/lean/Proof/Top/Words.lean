import Proof.Routine.Acts
import Proof.Keccak.Statement
/-! # The contracts of the Keccak routines, of clearing and of comparing -/
namespace PQ.Top
open Isa (W)
open Spec.Keccak (little lanes State roundConstants)
open PQ.Keccak
variable [Perm]

def toWords (b : Bytes) : List W := (List.range (b.length / 8)).map fun j => BitVec.ofNat 64 (little ((b.drop (8 * j)).take 8))

/-- A contract given as a relation between the words of the inputs and of the results. -/
def onWords (g : Sig) (R : List W → List W → Prop) (P : List W → Prop := fun _ => True) : Meaning where
  sig := g
  pre i := P (toWords i.flatten)
  post i o := ∃ y, R (toWords i.flatten) y ∧ o = cut g.outSizes y

inductive Common where
  | run (q : Pool) (n : Nat) (lost : List Nat) (count step : Nat)
  | skip (q : Pool) (n flags : Nat) (skipped : List Nat) (count step : Nat)
  | chain (q : Pool) (n : Nat) (lost : List Nat) (count : Nat)
  | one (a64 : Bool) (r count : Nat)
  | seed (w a : Nat)
  | wipe (a64 : Bool) (n : Nat)
  | memcmp (n : Nat)
  | spoil (n : Nat)

/-- `s` is the stack use in bytes. -/
def Common.meaning (s : Nat) : Common → Meaning
  | .run q n lost count step => onWords (runSig q s n lost count step) fun x y => y = runResult q n lost count step x
  | .skip q n flags skipped count step => onWords (skipSig q s n flags count step) (fun x y => y = runResult q n [] count step x)
      fun x => ∀ j ∈ skipped, Zeros q count x j
  | .chain q n lost count => onWords (chainSig q s n lost count) fun x y => y = chainResult q n lost count x
  | .one a64 r count => onWords (oneSig a64 s r count) fun x y => y = oneResult a64 r count x
  | .seed w a => onWords (seedSig w a) fun x y =>
      ∀ rate ∈ [0, 72, 136, 168], ∀ mask, mask < 2 ^ w → x.getD (25 * w) 0 = maskWord rate mask → y = seedResult w a rate mask x
  | .wipe a64 n => { sig := { a64, params := [.output n 64, .const n], mx := false }, pre _ := True, post _ o := o = [List.replicate n 0] }
  | .memcmp n => PQ.memcmp n
  | .spoil n => PQ.spoil n

theorem Common.sig_eq (s : Nat) (c : Common) : (c.meaning s).sig = (@meaning Spec.Keccak.onLanes s c).sig := by cases c <;> rfl

/-! ## Routines that interleave rounds of a single-state permutation with their work -/

def stateBytes (a : State) : Bytes := ((List.range 25).map fun i => (List.range 8).map fun j => BitVec.ofNat 8 ((a.getD i 0).toNat >>> (8 * j))).flatten

/-- Between two such routines, lane i is stored rotated right by this many bits (deferred rotations). -/
def owed : List Nat := [0, 21, 14, 0, 44, 3, 45, 61, 28, 20, 25, 8, 18, 1, 6, 10, 15, 56, 27, 36, 39, 41, 2, 62, 55]

def rotated (f : W → Nat → W) (r : Nat) (a : State) : State :=
  if r = 0 ∨ r = 24 then a else (List.range 25).map fun i => f (a.getD i 0) (owed.getD i 0)

/-- Rounds `r` to `r' - 1`. -/
def rounds (r r' : Nat) (a : State) : State :=
  rotated BitVec.rotateRight r' (((roundConstants.take r').drop r).foldl Perm.round (rotated BitVec.rotateLeft r a))

/-- The state follows 208 bytes of scratch space. Before the first round a block is XORed in. -/
def Meaning.riding (μ : Meaning) (r r' : Nat) : Meaning where
  sig := { μ.sig with params := μ.sig.params ++ .buffer 408 8 [(208, 408)] [(208, 408)] [(0, 208)] false :: if r = 0 then [.input 136] else [] }
  pre i := μ.pre (i.take μ.sig.inSizes.length)
  post i o := let n := μ.sig.inSizes.length
    μ.post (i.take n) (o.take μ.sig.outSizes.length) ∧ o.drop μ.sig.outSizes.length =
      [stateBytes (rounds r r' (List.zipWith (· ^^^ ·) (lanes (i.getD n [])) (lanes (if r = 0 then i.getD (n + 1) [] else []))))]

end PQ.Top
