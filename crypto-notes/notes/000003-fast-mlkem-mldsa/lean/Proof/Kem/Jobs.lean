import Proof.Kem.Meaning
/-! # The data layouts and the routines of each target -/
namespace PQ.Kem
open Spec.Kem (q bitRev7)

def power (e : Nat) : Int := (17 ^ e % q : Nat)
def root (i : Nat) : Int := power (2 * bitRev7 (i / 2) + 1)
def times (c : Int) (l : List (Int × Nat)) : List (Int × Nat) := l.map fun t => (c * t.1 % q, t.2)

/-- Coefficient `p` after the NTT layers of Algorithm 9 with the given lengths, listed last layer first. -/
def after : List Nat → Nat → List (Int × Nat)
  | [], p => [(1, p)]
  | len :: r, p =>
    let z := power (bitRev7 (128 / len + p / (2 * len)))
    if p % (2 * len) < len then after r p ++ times z (after r (p + len)) else after r (p - len) ++ times (-z) (after r p)

/-- The factor on coefficient `p` of an inverse NTT before its final multiplication; 169 is 2^-16 mod q. -/
def twisted (p : Nat) : Int := power (p / 2) * 128 * 169 % q

/-- Coefficient `p` before the layers on the given bits as well, listed first layer first. The code computes the inverse as a cyclic
transform with butterflies `x ± ω y`; 1665 is 1/2 mod q. -/
def before : List Nat → Nat → List (Int × Nat)
  | [], p => [(twisted p, p)]
  | bit :: r, p =>
    if p / 2 ^ bit % 2 = 0 then times 1665 (before r p ++ before r (p + 2 ^ bit))
    else times (1665 * power (p % 2 ^ bit / 2 * 2 ^ (8 - bit))) (before r (p - 2 ^ bit) ++ times (-1) (before r p))

/-- With 256-bit registers, bits 2 and 3 of the index of a coefficient are exchanged. -/
def turned (j : Nat) : Nat := j / 16 * 16 + j % 4 + j / 4 % 2 * 8 + j / 8 % 2 * 4

/-- Small coefficients as bytes, those of two registers interleaved. -/
def bytes (c bound : Int) : Form := ⟨8, 256, -bound, bound, fun j => [(c, turned (j / 32 * 32 + j % 2 * 16 + j % 32 / 2))]⟩

/-- Registers of `n` words. A precomputed factor has the pairs `(x₀, γ x₁)` and then the pairs `(x₁, x₀)`. -/
def x86 (n : Nat) (left : List Nat) (bound : Int) : Target where
  a64 := false
  hat := 14800
  factor big := ⟨16, 512, -big, big, fun j =>
    let p := j / (2 * n) * n + j % n
    if j / n % 2 = 0 then [(if p % 2 = 1 then root p else 1, p)] else [(1, p / 2 * 2 + (1 - p % 2))]⟩
  own
    | 0 => ⟨16, 256, -3348, 3348, fun j => after [128] (turned j)⟩
    | 1 => ⟨16, 256, -bound, bound, fun j => before left (turned j)⟩
    | 2 => bytes 1 2
    | 3 => bytes 1 3
    | _ => bytes 16 32

def avx2 : Target := x86 16 [7] 28400
def avx512y : Target := x86 16 [] 30600
def avx512 : Target := x86 32 [] 0

/-- A precomputed factor has six vectors for 32 coefficients: the even and the odd ones of each half, and the odd ones times their roots. -/
def neon : Target where
  a64 := true
  hat := 17600
  factor big := ⟨16, 384, -big, big, fun j =>
    let v := j / 8 % 6
    let p := j / 48 * 32 + (if v < 4 then v / 2 * 16 + v % 2 else (v - 4) * 16 + 1) + j % 8 * 2
    [(if v < 4 then 1 else root p, p)]⟩
  own
    | 0 => ⟨16, 256, -8817, 8817, fun j => after [32, 64, 128] j⟩
    | 1 => ⟨16, 256, -23600, 23600, fun j => before [5, 6, 7] j⟩
    | _ => ⟨16, 256, -32500, 32500, fun j => before [] j⟩
  lift := 1664

/-! ## Arguments -/

/-- `k` polynomials, each followed by padding, with a stride of `step` polynomials. -/
def polys (k : Nat) (step := 1) : Param :=
  .buffer (576 * (step * (k - 1) + 1)) 64 ((List.range k).map fun i => (576 * step * i, 576 * step * i + 512)) [] [] false
def poly : Param := .output 512 64 64
def inPlace : Param := .buffer 576 64 [(0, 512)] [(0, 512)] [] false
/-- `n` bytes, of which the routine may read 32 bytes past the end. -/
def noise (n : Nat) : Param := .buffer (n + 32) 1 [(0, n), (n, n + 32)] [] [] false

variable (T : Target)

def factors (k : Nat) : Param :=
  .buffer (1024 * k) 64 ((List.range k).map fun i => (1024 * i, 1024 * i + 2 * (T.factor 0).words)) [] [] false
def factor : Param := .output (2 * (T.factor 0).words) 64 (1024 - 2 * (T.factor 0).words)
def hat : Shape := .plain (-T.hat) T.hat
def left : Shape := .plain 0 4095

/-- The operands of a row product: a key or matrix times NTT-domain factors, or (`kept`) NTT-domain polynomials times a key that is stored as factors. -/
def sides (k : Nat) (kept := false) : List In :=
  if kept then .replicate k (.form (hat T)) ++ .replicate k (.form (.factor 4095))
  else .replicate k (.form left) ++ .replicate k (.form (.factor T.hat))
def row (k : Nat) : PE := .inv (.dot k 0 k)

/-! ## All targets; on x86-64 the number of terms is an argument -/

def terms (k : Nat) : List Param := if T.a64 then [] else [.const k]

def prepare (kept := false) : Job :=
  if kept then ⟨[factor T, polys 1], [.form left], .form (.factor 4095) (.held 0)⟩
  else ⟨[factor T, polys 1], [.form (hat T)], .form (.factor T.hat) (.held 0)⟩
def pack12 : Job := ⟨[.output 384, polys 1], [.form (hat T)], .pack12 (.held 0)⟩
def unpack12 : Job := ⟨[poly, .input 384], [.bits 384], .unpack⟩
def keyRow (k : Nat) : Job :=
  ⟨[.output 384, polys k k, factors T k, polys 1] ++ terms T k,
    .replicate k (.form (.plain 0 3328)) ++ .replicate k (.form (.factor T.hat)) ++ [.form (hat T)],
    .pack12 (.add (.dot k 0 k) (.held (2 * k)))⟩
def expandFirst (d : Nat) : Job := ⟨[poly, .input (32 * d)], [.bits (32 * d)], .form (.own 0) (.expand d 0)⟩
def rowFirst (k : Nat) (kept := false) : Job := ⟨[poly, polys k, factors T k] ++ terms T k, sides T k kept, .form (.own 1) (row k)⟩

/-! ## x86-64 with 512-bit registers -/

def noiseNtt (η : Nat) : Job := ⟨[poly, noise (64 * η), .unused], [.bits (64 * η), .skip 32], .form (hat T) (.ntt (.cbd η 0))⟩
def noisePrepare (η : Nat) : Job :=
  ⟨[factor T, noise (64 * η), .unused], [.bits (64 * η), .skip 32], .form (.factor T.hat) (.ntt (.cbd η 0))⟩
def expandNtt (d : Nat) : Job := ⟨[poly, .input (32 * d), .unused], [.bits (32 * d)], .form (hat T) (.ntt (.expand d 0))⟩
def expandPrepare (d : Nat) : Job := ⟨[factor T, .input (32 * d), .unused], [.bits (32 * d)], .form (.factor T.hat) (.ntt (.expand d 0))⟩
def encryptU (k d : Nat) : Job :=
  ⟨[.output (32 * d), polys k, factors T k, noise 128, .const 0, .const k], sides T k ++ [.bits 128, .skip 32],
    .squeeze d (.add (row k) (.cbd 2 (2 * k)))⟩
def encryptV (k d : Nat) : Job :=
  ⟨[.output (32 * d), polys k, factors T k, noise 128, .input 32, .const k], sides T k ++ [.bits 128, .skip 32, .bits 32],
    .squeeze d (.add (.add (row k) (.cbd 2 (2 * k))) (.expand 1 (2 * k + 2)))⟩
def decrypt (k d : Nat) (kept := false) : Job :=
  ⟨[.output 32, polys k, factors T k, .input (32 * d), .const 0, .const k], sides T k kept ++ [.bits (32 * d)],
    .squeeze 1 (.sub (.expand d (2 * k)) (row k))⟩

/-! ## x86-64 in 256 bits -/

def noiseBytes (η form : Nat) : Job := ⟨[.output 256 64, noise (64 * η)], [.bits (64 * η), .skip 32], .form (.own form) (.cbd η 0)⟩
def widen (η : Nat) : Job := ⟨[poly, .input 256 64], [.form (.own η)], .form (.own 0) (.held 0)⟩
def forwardRest : Job := ⟨[poly, polys 1], [.form (.own 0)], .form (hat T) (.ntt (.held 0))⟩
/-- The row, followed by the noise. -/
def rowAndNoise : Param := .buffer 1152 64 [(0, 512), (576, 832)] [] [] false
def compressU (d : Nat) : Job :=
  ⟨[.output (32 * d), rowAndNoise, .const 0], [.form (.own 1), .form (.own 4)], .squeeze d (.add (.held 0) (.held 1))⟩
def compressV (d : Nat) : Job :=
  ⟨[.output (32 * d), rowAndNoise, .input 32], [.form (.own 1), .form (.own 4), .bits 32],
    .squeeze d (.add (.add (.held 0) (.held 1)) (.expand 1 2))⟩
def recover (d : Nat) : Job :=
  ⟨[.output 32, .input (32 * d), .buffer 1152 64 [(0, 512)] [] [(512, 1152)] false], [.bits (32 * d), .form (.own 1)],
    .squeeze 1 (.sub (.expand d 0) (.held 1))⟩

/-! ## Neon -/

def noise2 : Job := ⟨[poly, noise 128], [.bits 128, .skip 32], .form (.own 0) (.cbd 2 0)⟩
def noise3 : Job := ⟨[poly, noise 192, .scratch 576], [.bits 192, .skip 32], .form (.own 0) (.cbd 3 0)⟩
def toOrder : Job := ⟨[inPlace], [.form (.own 0)], .form (hat T) (.ntt (.held 0))⟩
def toFactor : Job := ⟨[factor T, polys 1], [.form (.own 0)], .form (.factor T.hat) (.ntt (.held 0))⟩
def middle : Job := ⟨[inPlace], [.form (.own 1)], .form (.own 2) (.held 0)⟩
def finishU (d : Nat) : Job :=
  ⟨[.output (32 * d), polys 1, noise 128], [.form (.own 2), .bits 128, .skip 32], .squeeze d (.add (.held 0) (.cbd 2 1))⟩
def finishV (d : Nat) : Job :=
  ⟨[.output (32 * d), polys 1, noise 128, .input 32], [.form (.own 2), .bits 128, .skip 32, .bits 32],
    .squeeze d (.add (.add (.held 0) (.cbd 2 1)) (.expand 1 3))⟩
def finishM (d : Nat) : Job :=
  ⟨[.output 32, polys 1, .input (32 * d)], [.form (.own 2), .bits (32 * d)], .squeeze 1 (.sub (.expand d 1) (.held 0))⟩

end PQ.Kem
