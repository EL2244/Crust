import Proof.Dsa.Meaning
import Proof.Lanes.Total
import Proof.Top.Serves
import Proof.Top.Words
/-! # The calls that the top-level functions of ML-DSA make -/
namespace PQ.Dsa
open Spec Spec.Dsa Math.Dsa
open Spec.Keccak (little)
variable [π : Perm]

variable (T : Target) (s : Nat)

/-- The accepted candidates are appended to the entries, up to 256; their number is returned. -/
def Appends (read : Bytes → Poly) (found : List Int) (i o : List Bytes) : Prop :=
  let l := fill ((read i[0]!).toList.take (little i[3]!)) found
  little o[1]! = l.length ∧ (read o[0]!).toList.take l.length = l

def sample (blocks : Nat) : Meaning where
  sig := sig T s [.buffer 1088 4 [(0, 1024)] [(0, 1024)] [(1024, 1088)] false, loose (168 * blocks), .const blocks, .word true] true
  pre i := little i[3]! < 256
  post i o := Appends large (triples i[1]!) i o
  shows i := [i[1]!]

def eta (η : Nat) : Meaning where
  sig := sig T s [.buffer 320 1 [(0, 256)] [(0, 256)] [(256, 320)] false, loose 136, .word true] true
  pre i := little i[3]! < 256
  post i o := Appends small (halves η i[1]!) i o
  shows i := [verdicts η i[1]!]

def challenge (len τ : Nat) : Meaning where
  sig := sig T s [.output 128 2, .input len 1 true, .const len, .const τ] true
  pre _ := True
  post i o := match Math.Dsa.challenge τ i[0]! with
    | none => little o[1]! = 0
    | some os => little o[1]! = 1 ∧ offsetsOf τ o[0]! = os

/-! ## Functions in C whose addresses or lengths depend on data -/

def masks (k : Nat) (b : Bytes) : List Nat := (List.range k).map fun i => little (part b (32 * i) 32)

def spreadC (τ : Nat) : Meaning where
  sig := sig T s [.output 256, .input (2 * τ) 2 true, .const τ]
  pre _ := True
  post i o := let os := offsetsOf τ i[0]!
    (∀ x ∈ os, 1 ≤ x ∧ x ≤ 512) → (os.map fun x => (512 - x) % 256).Nodup → small o[0]! = ofOffsets os

def packHintsC (k ω : Nat) : Meaning where
  sig := sig T s [.output (ω + k), .input (32 * k) 1 true, .const k, .const ω]
  pre i := ((masks k i[0]!).flatMap places).length ≤ ω
  post i o := o[0]! = packHints ω (masks k i[0]!)

def unpackHintsC (k ω : Nat) : Meaning where
  sig := sig T s [.output (32 * k), .input (ω + k) 1 true, .const k, .const ω] true
  pre _ := True
  post i o := match unpackHints k ω i[0]! with
    | none => little o[1]! = 0
    | some ms => little o[1]! = 1 ∧ masks k o[0]! = ms

/-- The inputs are tr, the domain, the context, its length, the text and its length. -/
def message (i : List Bytes) : Bytes := i[0]! ++ [i[1]![0]!, i[3]![0]!] ++ i[2]! ++ i[4]!

/-- The state of SHAKE256 before the permutation that follows the last block. -/
def messageState : Meaning where
  sig := sig T s [.output 200 8, .input 64, .word true, .free, .word true, .free, .word true]
  pre i := little i[1]! < 256 ∧ little i[3]! = i[2]!.length ∧ i[2]!.length < 256 ∧ little i[5]! = i[4]!.length
  post i o := Keccak.permute (Keccak.lanes o[0]!) = Keccak.absorb 136 (Keccak.pad 136 0x1f (message i))

/-! ## Parts of the C models of routines that write addresses -/

def transformC : Meaning where
  sig := sig T s [.output 1024 64 576, scratch, .input 256 64]
  pre i := Below 2 (small i[0]!)
  post i o := T.C o[0]! (small i[0]!)

/-- The routine also absorbs a block into a single state, permutes it and writes 168 bytes of it. -/
def carrying (μ : Meaning) : Meaning where
  sig := { μ.sig with params := μ.sig.params ++ [.both 200 8, .input 136, .output 168] }
  pre i := μ.pre (i.take μ.sig.inSizes.length)
  post i o := let n := μ.sig.inSizes.length
    let a := Top.stateBytes (Keccak.absorbBlock (Keccak.lanes i[n]!) i[n + 1]!)
    μ.post (i.take n) (o.take μ.sig.outSizes.length) ∧ o.drop μ.sig.outSizes.length = [a, a.take 168]

/-- The contracts by tag; other tags are those of Keccak. -/
def table (P : Params) (common : List Nat → Top.Common) : List Nat → Meaning
  | [100, blocks] => sample T 0 blocks
  | [101] => eta T 0 P.η
  | [102, len] => challenge T 0 len P.τ
  | [103] => (packEta T 0 P.η).total
  | [104] => (nttSmall T 0).total
  | [105] => (keyRow T 0 P).total
  | [106] => windows T 0 P.η
  | [107] => maskNtt T 0 P.γ1
  | [108] => (commitRow T 0 P).total
  | [109, f] => (r0 T 0 P f).total
  | [110, f] => (z T 0 P f).total
  | [111] => prepareT0 T 0
  | [112, f] => (hint T 0 P f).total
  | [113] => zNtt T 0 P
  | [114] => prepareT1 T 0
  | [115] => (transformC T 0).total
  | [116, f] => (verifyRow T 0 P f).total
  | [117] => spreadC T 0 P.τ
  | [118] => packHintsC T 0 P.k P.ω
  | [119] => unpackHintsC T 0 P.k P.ω
  | [120] => messageState T 0
  | [121] => carrying (maskNtt T 0 P.γ1)
  | [122] => carrying (commitRow T 0 P).total
  | tag => (common tag).meaning 0

variable {π}

theorem table_sig {T P cm} (tag) : (table T P cm tag).sig = (@table Spec.Keccak.onLanes T P cm tag).sig := by
  unfold table; split <;> first | rfl | exact Top.Common.sig_eq ..

end PQ.Dsa
