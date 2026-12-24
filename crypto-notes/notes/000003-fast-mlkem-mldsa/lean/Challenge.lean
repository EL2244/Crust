import TCB.Claim
import TCB.Portable
import TCB.Frames
import TCB.Stack
import TCB.Joined
import TCB.Bytes
import TCB.Moves
import TCB.Observer
import TCB.Forms
import Spec.DsaApi
import Spec.KemApi
import Spec.Sha3Api
import Spec.Real
import Spec.Sequences
import Spec.Left
import Gen.Asm.avx2
import Gen.Asm.avx512y
import Gen.Asm.avx512
import Gen.Asm.zen
import Gen.Asm.neon
import Gen.Asm.sha3
import Gen.Asm.v2
import Gen.Asm.apple
import Gen.Asm.Files
import Gen.Asm.Objects
import Gen.Text.avx2
import Gen.Text.avx512y
import Gen.Text.avx512
import Gen.Text.zen
import Gen.Text.neon
import Gen.Text.sha3
import Gen.Text.v2
import Gen.Text.apple
import Gen.Text.Units
import Gen.Text.Source
import NistP.Read.Out
import Gen.Text.Cleared
import Gen.Text.Api
/-! # The claims. `Solution.lean` has a theorem of the same name for each. -/
namespace Challenge
open PQ

/-! ## The functions of each target -/

def kem_avx2 : Prop := ∃ K, Build.Holds ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => MlKem.api K "avx2"
def kem_avx512y : Prop := ∃ K, Build.Holds ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => MlKem.api K "avx512y"
def kem_avx512 : Prop := ∃ K, Build.Holds ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => MlKem.api K "avx512"
def kem_zen : Prop := ∃ K, Build.Holds ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => MlKem.api K "zen"
def kem_neon : Prop := ∃ K, Build.Holds ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => MlKem.api K "neon"
def kem_sha3 : Prop := ∃ K, Build.Holds ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => MlKem.api K "sha3"
def kem_v2 : Prop := ∃ K, Build.Holds ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => MlKem.api K "v2"
def kem_apple : Prop := ∃ K, Build.Holds ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => MlKem.api K "apple"
def dsa_avx2 : Prop := ∃ K, Build.Holds ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => MlDsa.api K "avx2"
def dsa_avx512y : Prop := ∃ K, Build.Holds ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => MlDsa.api K "avx512y"
def dsa_avx512 : Prop := ∃ K, Build.Holds ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => MlDsa.api K "avx512"
def dsa_zen : Prop := ∃ K, Build.Holds ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => MlDsa.api K "zen"
def dsa_neon : Prop := ∃ K, Build.Holds ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => MlDsa.api K "neon"
def dsa_sha3 : Prop := ∃ K, Build.Holds ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => MlDsa.api K "sha3"
def dsa_v2 : Prop := ∃ K, Build.Holds ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => MlDsa.api K "v2"
def dsa_apple : Prop := ∃ K, Build.Holds ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => MlDsa.api K "apple"
def sha3_avx2 : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨false, Top.avx2Asm, Text.avx2⟩ fun _ : Perm => Sha3.api Is "avx2"
def sha3_avx512y : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨false, Top.avx512yAsm, Text.avx512y⟩ fun _ : Perm => Sha3.api Is "avx512y"
def sha3_avx512 : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨false, Top.avx512Asm, Text.avx512⟩ fun _ : Perm => Sha3.api Is "avx512"
def sha3_zen : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨false, Top.zenAsm, Text.zen⟩ fun _ : Perm => Sha3.api Is "zen"
def sha3_neon : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨true, Top.neonAsm, Text.neon⟩ fun _ : Perm => Sha3.api Is "neon"
def sha3_sha3 : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨true, Top.sha3Asm, Text.sha3⟩ fun _ : Perm => Sha3.api Is "sha3"
def sha3_v2 : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨true, Top.v2Asm, Text.v2⟩ fun _ : Perm => Sha3.api Is "v2"
def sha3_apple : Prop := ∃ Is, Sha3.Proper Is ∧ Build.Holds ⟨true, Top.appleAsm, Text.apple⟩ fun _ : Perm => Sha3.api Is "apple"
def kem_portable : Prop := ∃ K, Port.Proved Port.library fun _ : Perm => MlKem.api K "portable"
def dsa_portable : Prop := ∃ K, Port.Proved Port.library fun _ : Perm => MlDsa.api K "portable"
def sha3_portable : Prop := ∃ Is, Sha3.Proper Is ∧ Port.Proved Port.library fun _ : Perm => Sha3.api Is "portable"

/-! ## Entry and exit code -/

section
open Edge Code
def enter : Prop := EntersX86 edge_x86 "fastpq_edge_enter_x86" ∧ EntersA64 edge_a64 "fastpq_edge_enter_dit" ∧
  EntersA64 edge_a64 "fastpq_edge_enter_dit_sb"
def leave : Prop := LeavesX86 edge_x86 "fastpq_edge_leave_sse2" clearedSse2 ∧ LeavesX86 edge_x86 "fastpq_edge_leave_avx2" clearedAvx2 ∧
  LeavesX86 edge_x86 "fastpq_edge_leave_avx512" clearedAvx512 ∧
  LeavesDit edge_a64 "fastpq_edge_leave_dit" ∧ LeavesNeon edge_a64 "fastpq_edge_leave_neon"
/-- A fence follows the write to MXCSR or DIT on entry, and precedes the write to MXCSR on exit. -/
def fences : Prop :=
  (text edge_x86 "fastpq_edge_enter_x86").dropWhile (· != .v .ldmxcsr) = [.v .ldmxcsr, .s .mov, .s .lfence] ∧
  (∀ n ∈ ["fastpq_edge_leave_sse2", "fastpq_edge_leave_avx2", "fastpq_edge_leave_avx512"],
    ((text edge_x86 n).dropWhile (· != .s .lfence)).take 2 = [.s .lfence, .v .ldmxcsr] ∧ (text edge_x86 n).count (.v .ldmxcsr) = 1) ∧
  (text edge_a64 "fastpq_edge_enter_dit").drop 2 = [.a (.msrImm .dit 1), .a (.barrier .dsb), .a (.barrier .isb)] ∧
  (text edge_a64 "fastpq_edge_enter_dit_sb").drop 2 = [.a (.msrImm .dit 1), .a (.barrier .sb)]
end

/-! ## The public functions -/

section
open Api
def archs : List Arch := [x86 Text.apiX86, a64 Text.apiA64]
def api : Prop := ∀ A ∈ archs, (∀ K, Exposes A (MlKem.api K)) ∧ (∀ K, Exposes A (MlDsa.api K)) ∧ ∀ Is, Exposes A (Sha3.api Is)
def init : Prop := ∀ e ∈ Sha3.initNames.zip Sha3.kinds, ∀ X Λ, Steady Text.init X Λ e.1 (Sha3.starting e.2)
def prepared : Prop := ∀ A ∈ archs, ∀ B cpu, cpu < 2 ^ 32 →
  (∀ K, Offers A B cpu (MlKem.api K) → MlKem.Prepared A B cpu) ∧ ∀ K, Offers A B cpu (MlDsa.api K) → MlDsa.Prepared A B cpu
def hashing : Prop := ∀ A ∈ archs, ∀ B cpu Is, cpu < 2 ^ 32 → Sha3.Proper Is → Offers A B cpu (Sha3.api Is) → Sha3.Hashes A B cpu Text.init
/-- The C code of the targets does not name the entry and exit code. -/
def modes : Prop :=
  ∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen, Text.neon, Text.sha3, Text.v2, Text.apple, Port.library],
    ∀ F ∈ P.funcs, ∀ f ∈ enters ++ leaves, Top.names f F.2.body = false
end

/-! ## Names in the C and assembly files -/

/-- The C files leave the reserved names and the stand-ins alone, and each label is defined once among the files of an architecture. -/
def linking : Prop :=
  (∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen, Text.neon, Text.sha3, Text.v2, Text.apple], Top.Separate P) ∧
  Port.Distinct Port.library ∧
  ∀ files ∈ [Top.x86Files, Top.a64Files], (Top.reserved ++ files.flatMap (·.labels.map (·.1))).Nodup

/-! ## The observer of timing -/

def watched : Prop := ∀ p ∈ Top.x86Files ++ Top.a64Files, Watched p ∧ ∀ i ∈ p.code, Plain i

/-! ## The programs are what the C parser makes of the files -/

/-- The switches of the parser, the text of a file and its program. -/
def reading : Prop := ∀ e ∈ [
    ("narrow:domain", Source.avx2, Text.avx2), ("narrow:domain", Source.avx512y, Text.avx512y), ("narrow:domain", Source.avx512, Text.avx512),
    ("narrow:domain", Source.zen, Text.zen), ("narrow:domain", Source.neon, Text.neon), ("narrow:domain", Source.sha3, Text.sha3),
    ("narrow:domain", Source.v2, Text.v2), ("narrow:domain", Source.apple, Text.apple), ("narrow:domain", Source.portable, Text.portable),
    ("narrow:domain", Source.keccak_portable, Port.keccakText), ("narrow:domain", Source.kem_portable, Port.kemText),
    ("narrow:domain", Source.dsa_portable, Dsa.Portable.dsaText), ("narrow:domain", Source.dsa_sample_portable, Port.sampleText),
    ("narrow:domain", Source.wipe_portable, Port.wipeText), ("narrow:domain narrow:cpu", Source.init, Text.init),
    ("narrow:domain narrow:cpu narrow:calls", Source.api_x86, Text.apiX86), ("narrow:domain narrow:cpu narrow:calls", Source.api_a64, Text.apiA64)],
  NistP.Read.program e.1 e.2.1 = some e.2.2

/-! ## Machine code -/

def executes : Prop := Top.objects.map (·.1) = Top.x86Files ++ Top.a64Files ∧ ∀ x ∈ Top.objects, Executes x ∧ Barriers x
def fetched : Prop := ∀ (B : Build) E κ, (∀ p ∈ B.asm, p ∈ Top.x86Files ++ Top.a64Files) → B.Runs E κ → B.Fetched Top.objects E κ
def edges : Prop := ∀ x ∈ Top.objects, Edge.LeafFetched x
def moves : Prop := ∀ x ∈ Top.objects, Moves x

/-! ## The stack -/

/-- A routine is counted with 528 bytes, and `memcmp` in the portable target with 128. `Text.cleared` holds the depths that `api.h` clears. -/
def frames : Prop :=
  (∀ e ∈ [("avx2", Text.avx2), ("avx512y", Text.avx512y), ("avx512", Text.avx512), ("zen", Text.zen), ("neon", Text.neon), ("sha3", Text.sha3),
    ("v2", Text.v2), ("apple", Text.apple)], Frames.Below (Top.linked e.2) (fun _ => 528) e.1 (Text.cleared.map Frames.promised)) ∧
  Frames.Below Port.library (fun _ => 128) "portable" Text.cleared
/-- In a call of `f`, the local objects take at most `d f` bytes at the birth of each, where `g` measures them, and together with the needs of
each external function that is called. -/
def depth : Prop := ∀ P outside d X Λ g, Frames.Fits P outside d → (∀ f a m r m', X f a m = some (r, m') → Frames.sizes m' = Frames.sizes m) →
  Frames.Unused g P → ∀ f a m e m' l, f ≠ g → Ev P X Λ (.call f a) #[] m e #[] m' l → ∃ l', l.Sublist l' ∧
    Ev (Frames.probed g P) (Frames.gauged g X outside ((Frames.sizes m).sum + d f)) Λ (.call f a) #[] m e #[] m' l'
def calls : Prop := (∀ P ∈ [Text.avx2, Text.avx512y, Text.avx512, Text.zen], CallsRoutines Top.x86Files P) ∧
  (∀ P ∈ [Text.neon, Text.sha3, Text.v2, Text.apple], CallsRoutines Top.a64Files P) ∧ CallsRoutines [] Port.library
def stack_x86 : Prop := (∀ p ∈ Top.x86Files, ∀ f, routineName f → FramedRoutine p false f) ∧
  (∀ f ∈ Edge.x86Names, FramedEdge Code.edge_x86 false f) ∧ FramedCopy Code.edge_x86 false "fastpq_edge_copy_avx2"
def stack_a64 : Prop := (∀ p ∈ Top.a64Files, ∀ f, routineName f → FramedRoutine p true f) ∧
  (∀ f ∈ Edge.a64Names, FramedEdge Code.edge_a64 true f) ∧ FramedCopy Code.edge_a64 true "fastpq_edge_copy_neon"

/-! ## What calls leave on the stack -/

def left_avx2 : Prop := Build.Tidy ⟨false, Top.avx2Asm, Text.avx2⟩ "avx2"
def left_avx512y : Prop := Build.Tidy ⟨false, Top.avx512yAsm, Text.avx512y⟩ "avx512y"
def left_avx512 : Prop := Build.Tidy ⟨false, Top.avx512Asm, Text.avx512⟩ "avx512"
def left_zen : Prop := Build.Tidy ⟨false, Top.zenAsm, Text.zen⟩ "zen"
def left_neon : Prop := Build.Tidy ⟨true, Top.neonAsm, Text.neon⟩ "neon"
def left_sha3 : Prop := Build.Tidy ⟨true, Top.sha3Asm, Text.sha3⟩ "sha3"
def left_v2 : Prop := Build.Tidy ⟨true, Top.v2Asm, Text.v2⟩ "v2"
def left_apple : Prop := Build.Tidy ⟨true, Top.appleAsm, Text.apple⟩ "apple"
/-- The object that is made after a call of the portable target ends filled with zeros. -/
def cleared : Prop := ∀ A ∈ archs, ∀ k ∈ Text.cleared, ∀ X Λ m e n l r,
  Run A.text X Λ (.call Api.clear [.int k.2]) #[] m e #[] n l r → r = [.replicate (1024 * k.2) (.byte 0)]

/-! ## For the round function of FIPS 202, the hash functions under the contracts are those of the standard -/

section
open Spec Standards Standards.Fips202
def fips202 : Prop := Keccak.permutation = KECCAK_p 1600 24 ∧ functions = Functions.text ∧
  (∀ [Perm], ∀ k ∈ Sha3.kinds, ∀ M, (∀ d, ∀ n ≤ d, Sha3.output k M n = (Sha3.output k M d).take n) ∧ ∀ j,
    (Keccak.lanes ((Sha3.output k M (k.1 * j + k.1)).drop (k.1 * j))).take (k.1 / 8) = (Hash.states (k.1, .ofNat 8 k.2, M) j).take (k.1 / 8)) ∧
  ∀ M, let m := bitsOfBytesLsb M
  Sha3.output Sha3.kinds[0] M 28 = bytesOfBitsLsb (n := 28) (SHA3_224 m) ∧ Sha3.output Sha3.kinds[1] M 32 = bytesOfBitsLsb (n := 32) (SHA3_256 m) ∧
  Sha3.output Sha3.kinds[2] M 48 = bytesOfBitsLsb (n := 48) (SHA3_384 m) ∧ Sha3.output Sha3.kinds[3] M 64 = bytesOfBitsLsb (n := 64) (SHA3_512 m) ∧
  ∀ n, Sha3.output Sha3.kinds[4] M n = bytesOfBitsLsb (SHAKE128 m (8 * n)) ∧ Sha3.output Sha3.kinds[5] M n = bytesOfBitsLsb (SHAKE256 m (8 * n))
end

end Challenge
