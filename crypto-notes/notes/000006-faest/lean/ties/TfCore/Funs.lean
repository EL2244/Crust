import TfCore.Types
import TfCore.Compiled
/-!
# Models of the functions of tf-core, whose code is not translated

AES, Keccak and SHAKE are those of FIPS 197 and FIPS 202 in note 000014.
-/
open Aeneas Aeneas.Std Result Faest
open Standards.Fips202 (KECCAK_p SHAKE128 SHAKE256)

namespace TfCore

/-- The bits of a string of bytes. -/
def bits (l : List U8) : Bits := l.flatMap fun b => toBits b.bv

/-- The first `n` bytes of a string of bits. -/
def bytes (n : Nat) (x : Bits) : List U8 := (List.range n).map fun i => ⟨ofBits 8 (x.drop (8 * i))⟩

theorem length_bytes (n : Nat) (x : Bits) : (bytes n x).length = n := by simp [bytes]

/-- The `n` bytes of SHAKE128 that follow the first `start` bytes. -/
def output (input : Bits) (start n : Nat) : List U8 :=
  bytes n ((SHAKE128 input (8 * (start + n))).toList.drop (8 * start))

theorem length_output (x : Bits) (start n : Nat) : (output x start n).length = n := length_bytes ..

/-- The same, with SHAKE256 at its rate. -/
def outputAt (rate : Nat) (input : Bits) (start n : Nat) : List U8 :=
  if rate = 136 then bytes n ((SHAKE256 input (8 * (start + n))).toList.drop (8 * start)) else output input start n

theorem length_outputAt (rate : Nat) (x : Bits) (start n : Nat) : (outputAt rate x start n).length = n := by
  unfold outputAt; split <;> exact length_bytes ..
@[simp] theorem outputAt_168 : outputAt (168#usize).val = output := rfl
@[simp] theorem outputAt_rate : outputAt 168 = output := rfl

/-- The state of Keccak that 25 words hold. -/
def state (words : List U64) : Vector Bool 1600 := .ofFn fun i => (words.getD (i / 64) 0#u64).bv.getLsbD (i % 64)

/-- The 25 words of a state. -/
def words (S : Vector Bool 1600) : List U64 :=
  (List.range 25).map fun j => ⟨bvOfFn 64 fun i => S.toList.getD (64 * j + i) false⟩

end TfCore
open TfCore

def core.num.Usize.trailing_zeros (x : Usize) : Result U32 :=
  ok ⟨.ofNat 32 ((List.range System.Platform.numBits).findIdx x.val.testBit)⟩

/-- The instances of the trait `Spare` name these functions, and no model calls them. -/
def core.option.Option.Insts.Tf_coreGuardSpare.clear_spare {T S : Type} (_ : S) (x : Option T) : Result (Option T) := ok x
def alloc.vec.Vec.Insts.Tf_coreGuardSpare.clear_spare {T S : Type} (_ : S) (x : alloc.vec.Vec T) : Result (alloc.vec.Vec T) := ok x

namespace tf_core

def ct.wipe {T : Type} (_ : core.marker.Copy T) (inst : core.default.Default T) (s : Slice T) : Result (Slice T) := do
  let zero ← inst.default
  ok (.from (List.replicate s.val.length zero) (by simp))

/-- The clearing of the stack, the registers and the spare bytes of the result changes no value. The first argument is the
instance of the trait `Spare`, which each translation declares. -/
def guard.guarded_deep {T F S : Type} (_ : S) (inst : core.ops.function.FnOnce F Unit T) (call : F) : Result T :=
  inst.call_once call ()
def guard.guarded {T F S : Type} (_ : S) (inst : core.ops.function.FnOnce F Unit T) (call : F) : Result T :=
  inst.call_once call ()
@[trait_default] def guard.Spare.clear_spare.default {T S : Type} (_ : S) (x : T) : Result T := ok x

namespace gf128.Gf128
def ZERO : Result Gf128 := ok 0
def new (x : U128) : Result Gf128 := ok ⟨x.bv⟩
def to_u128 (x : Gf128) : Result U128 := ok ⟨x.val⟩
def from_bytes (a : Std.Array U8 16#usize) : Result Gf128 := ok ⟨ofBits 128 (bits a.val)⟩
def to_bytes (x : Gf128) : Result (Std.Array U8 16#usize) := ok (.from (bytes 16 (toBits x.val)) (length_bytes ..))
def Insts.CoreCloneClone.clone (x : Gf128) : Result Gf128 := ok x
def Insts.CoreDefaultDefault.default : Result Gf128 := ok 0
def Insts.CoreOpsBitBitXorGf128Gf128.bitxor (x y : Gf128) : Result Gf128 := ok (x + y)
def Insts.CoreOpsBitBitXorAssignGf128.bitxor_assign (x y : Gf128) : Result Gf128 := ok (x + y)
end gf128.Gf128

def aes.Aes128.new (key : gf128.Gf128) : Result aes.Aes128 := ok ⟨key⟩
def aes.Aes128.encrypt {N : Usize} (cipher : aes.Aes128) (blocks : Std.Array gf128.Gf128 N) :
    Result (Std.Array gf128.Gf128 N) :=
  ok (.from (blocks.val.map fun x => ⟨Faest.aes 128 cipher.key.val x.val⟩) (by simp))

def keccak.keccak_f (a : Std.Array U64 25#usize) : Result (Std.Array U64 25#usize) :=
  ok (.from (words (KECCAK_p 1600 24 (state a.val))) (by simp [words]))

/-! `new` has a model at the rate of SHAKE128 only; note 000008 models `tagged_hash`, which starts SHAKE256.
A function that returns its `&mut self` gives the new value and the function that takes it back. -/
namespace shake
variable {RATE : Usize}

def Shake.new (RATE : Usize) : Result (Shake RATE) := if RATE.val = 168 then ok ⟨[]⟩ else fail .undef
def Shake.absorb (s : Shake RATE) (data : Slice U8) : Result (Shake RATE × (Shake RATE → Shake RATE)) :=
  ok (⟨s.input ++ bits data.val⟩, id)
def Shake.finish (s : Shake RATE) : Result (Xof RATE) := ok ⟨s.input, 0⟩
def Shake.times8 (s : Shake RATE) : Result (ShakeTimes8 RATE) := ok ⟨.replicate 8 s.input⟩

def Xof.fill (x : Xof RATE) (out : Slice U8) : Result (Xof RATE × Slice U8) :=
  ok (⟨x.input, x.read + out.length⟩, .from (outputAt RATE.val x.input x.read out.length) (by simp [length_outputAt]))
def Xof.bytes (N : Usize) (x : Xof RATE) : Result (Std.Array U8 N × Xof RATE) :=
  ok (.from (outputAt RATE.val x.input x.read N.val) (length_outputAt ..), ⟨x.input, x.read + N.val⟩)

def ShakeTimes8.absorb (s : ShakeTimes8 RATE) (data : Std.Array (Slice U8) 8#usize) :
    Result (ShakeTimes8 RATE × (ShakeTimes8 RATE → ShakeTimes8 RATE)) :=
  if ∀ a ∈ data.val, ∀ b ∈ data.val, a.length = b.length then
    ok (⟨List.zipWith (fun x (a : Slice U8) => x ++ bits a.val) s.inputs data.val⟩, id)
  else fail .panic
def ShakeTimes8.finish (N : Usize) (s : ShakeTimes8 RATE) : Result (Std.Array (Std.Array U8 N) 8#usize) :=
  if N.val ≤ 168 then
    ok (.from ((List.range 8).map fun i => .from (output (s.inputs.getD i []) 0 N.val) (length_output ..)) (by simp))
  else fail .undef

end shake
end tf_core
