import Gyre.Prf.Words.Statement.Code
import Fips204.Statement.Keccak
/-! # Values read word by word, and the family that gives the words

A block is a row of `2^25` words of 64 bytes (2 GiB). Each place of a value reads one word of its own: a field element is the word modulo `q`, and a key or a digest is its
low digits. The named family is SHA3-512 in counter form under a key of 64 bytes, so each word costs one hash of the key, the coded point and its place. -/
noncomputable section
namespace Gyre.Prf.Words
open Common Classical Quantum Gyre.Keyed Gyre.Keyed.Typed Gyre.Keyed.Typed.Lifted
open Gyre.Engine (Setup Party Ext)
variable {p : Setup} {π : Primitives}

abbrev Block := Fin (2 ^ 25) → Dig
/-- SHA3-512 on the key and a string. -/
def hashed (k : Dig) (y : Bytes) : Dig := fun j => Fips204.Keccak.sponge 72 0x06 (List.ofFn k ++ y) j
/-- A point with a place in four bytes. -/
def placed (x : Bytes) (i : Fin (2 ^ 25)) : Bytes := x ++ List.ofFn fun b : Fin 4 => Fin.ofNat 256 (i / 256 ^ b.val)
def counter (k : Dig) (x : Bytes) : Block := fun i => hashed k (placed x i)
def element (w : Dig) : Fq := ZMod.finEquiv q (Fin.ofNat q (finFunctionFinEquiv w))
/-- The low `n` digits of a word in base `a`. -/
def figures (a n : ℕ) [NeZero a] (w : Dig) : Fin n → ZMod a :=
  fun i => ZMod.finEquiv a (finFunctionFinEquiv.symm (Fin.ofNat (a ^ n) (finFunctionFinEquiv w)) i)
def word (w : Block) (i : ℕ) : Dig := w (Fin.ofNat _ i)
def key (w : Block) (i : ℕ) : Key := figures 2 256 (word w i)
def digest (w : Block) : Digest := figures 256 64 (word w 0)
def challenge (w : Block) : Ext Fq := fun i => element (word w i)
def column (w : Block) : Long := fun i => element (w i)

def typed : (x : Typed.In p π) → Block → x.Out
  | .mask .. | .half .. | .tagKey .. | .tag .. => (key · 0) | .kappa .. | .hash _ | .nonce .. => digest
  | .stream .. | .pad .. => column | .coin _ => challenge
def late : (x : Late.In (kinds p π)) → Block → x.Out
  | .hash _ | .kappa .. => digest | .challenge _ => challenge | .stream .. => column | .pad .. => fun w => element (word w 0)
/-- The values of the online forgers. An address has a key and coins for each party. -/
def wide : (z : Both p π ⊕ Column p) → Block → Wide.Out z
  | .inl (.inl (.inl x)) | .inl (.inl (.inr (.inl x))) => typed x
  | .inl (.inl (.inr (.inr _))) => fun w => (fun i => key w i, fun i => key w (p.N + i))
  | .inl (.inr x) => late x | .inr _ => column
def label : (l : Party.Label) → Block → l.Out
  | .challenge | .points | .pads | .give => column
  | .digest | .view | .linkKemSeed | .linkCoins | .batchSeed | .nonce | .spareSeed | .hedgeSeed | .hedge | .signCoins | .sessionSeed | .dealtKey
    | .keyName | .keyMask | .spareMask | .spareCoins | .padHalf | .tagKey | .tag => (word · 0)
/-- The translator's table beside the parties' oracle. -/
def joint : (z : (Party.Label × Party.Input) ⊕ Typed.In p π) → Block → Two (fun x : Party.Label × Party.Input => x.1.Out) Typed.In.Out z
  | .inl x => label x.1 | .inr x => typed x
/-- The family at the written code of points and a reading of blocks. -/
def family {Z : Type} [Writes Z] {W : Z → Type} (m : (z : Z) → Block → W z) : Family W :=
  (⟨Dig, unif Dig, counter⟩ : Family fun _ : Bytes => Block).mapped write m
variable (p π) [Writes π.kem.EK] [Writes π.kem.CT] [Writes π.sig.PK]
/-- The families of the parties over the service and of the online forgers. -/
def forParties : Family (Typed.In.Out (p := p) (π := π)) := family typed
def forForgers : Family (Wide.Out (p := p) (π := π)) := family wide
end Gyre.Prf.Words
