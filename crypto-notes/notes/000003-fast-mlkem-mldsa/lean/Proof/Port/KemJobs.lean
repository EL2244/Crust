import Proof.Kem.Gives
/-! # The portable routines of ML-KEM -/
namespace PQ.Kem
open Lanes Math.Dsa

/-- A precomputed factor holds the coefficients, followed by the odd ones times their roots. -/
def portable : Target where
  a64 := true
  hat := 4095
  factor _ := ⟨16, 384, -2000, 2000, fun j => if j < 256 then [(1, j)] else [(root (2 * (j - 256) + 1), 2 * (j - 256) + 1)]⟩
  own _ := ⟨16, 256, 0, 0, fun j => [(1, j)]⟩

namespace Portable
abbrev T := portable
def tmp : Param := .scratch 1152
def noiseNtt (η : Nat) : Job := ⟨[poly, noise (64 * η), .scratch 576], [.bits (64 * η), .skip 32], .form (hat T) (.ntt (.cbd η 0))⟩
def noisePrepare (η : Nat) : Job := ⟨[factor T, noise (64 * η), .scratch 576], [.bits (64 * η), .skip 32], .form (.factor T.hat) (.ntt (.cbd η 0))⟩
def expandPrepare (d : Nat) : Job := ⟨[factor T, .input (32 * d), .scratch 576], [.bits (32 * d)], .form (.factor T.hat) (.ntt (.expand d 0))⟩
def encryptU (k d : Nat) : Job :=
  ⟨[.output (32 * d), polys k, factors T k, noise 128, tmp], sides T k ++ [.bits 128, .skip 32], .squeeze d (.add (row k) (.cbd 2 (2 * k)))⟩
def encryptV (k d : Nat) : Job :=
  ⟨[.output (32 * d), polys k, factors T k, noise 128, .input 32, tmp], sides T k ++ [.bits 128, .skip 32, .bits 32],
    .squeeze d (.add (.add (row k) (.cbd 2 (2 * k))) (.expand 1 (2 * k + 2)))⟩
def decrypt (k d : Nat) : Job :=
  ⟨[.output 32, polys k, factors T k, .input (32 * d), tmp], sides T k ++ [.bits (32 * d)], .squeeze 1 (.sub (.expand d (2 * k)) (row k))⟩

/-- The claim of the job, for code that compresses the coefficient itself. -/
def claim (J : Job) : Claim :=
  let r := J.out.expr.lines T (varAt J.ins) (J.claim T).free
  { J.claim T with
    small := small T ++ (List.range 12).map fun d => packer 0 d 0
    lines := r.1 ++ match J.out with
      | .squeeze d _ => block 256 (fun i => .lin ⟨0, [(1, r.2 + i)]⟩ false false) ++ block 256 fun i => .fn (24 + d) [(J.claim T).free + r.1.length + i]
      | o => (o.ending T ((J.claim T).free + r.1.length) r.2).1 }
end Portable
end PQ.Kem
