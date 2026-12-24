import Rust.Gen.Kem
import Rust.Gen.Types

/-!
# Values of the translated Rust as values of the Verus text

Aeneas has types of its own for machine integers and for the crate's enumerations. These maps read them
as the words, sequences and enumerations over which `Gen/Verus.lean` and `Gen/Kem.lean` are printed.
-/

open Aeneas Aeneas.Std fastfrodo

namespace FrodoAsm.Verus.Kem

/-- Bytes. -/
def by8 (l : List U8) : Seq u8 := l.map (·.bv)

/-- Lanes of Keccak states. -/
def by64 (l : List U64) : Seq u64 := l.map (·.bv)

/-- The bytes of a buffer: its block without the first 32 bytes and the last 8. -/
def held (h : frodo.buf.Heap) : List U8 := (h.v.val.drop 32).take (h.v.val.length - 40)

/-- A length or a count, as a routine receives it. -/
def usz (x : Usize) : usize := BitVec.ofNat 64 x.val

def vLevel : frodo.params.Level → Level
  | .N640 => .N640
  | .N976 => .N976
  | .N1344 => .N1344

def vPrg : frodo.params.Prg → Prg
  | .Aes => .Aes
  | .Shake => .Shake

def vParamSet (s : frodo.params.ParamSet) : ParamSet := ⟨vLevel s.level, vPrg s.prg, s.ephemeral⟩

def vAesForm : kernels.frodo.AesForm → AesForm
  | .Vnni => .Vnni
  | .Wino => .Wino
  | .VnniYmm => .VnniYmm
  | .Vaes => .Vaes
  | .Aesni => .Aesni

def vRowsForm : kernels.frodo.RowsForm → RowsForm
  | .Vnni => .Vnni
  | .VnniYmm => .VnniYmm
  | .Avx2 => .Avx2

def vShakeRows : kernels.frodo.ShakeRows → ShakeRows
  | .Zmm => .Zmm
  | .Vl => .Vl
  | .Avx2 => .Avx2

def vLayout : kernels.frodo.Layout → Layout
  | .Mla => .Mla
  | .Dot => .Dot

def vSqueeze : kernels.frodo.Squeeze → Squeeze
  | .Two => .Two
  | .Three => .Three
  | .Four => .Four

end FrodoAsm.Verus.Kem
