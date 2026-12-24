import Common.Hardness

/-! # The format with hints of three bits on 64 cells

The verifier of this format is not that of FIPS 204. It keeps the ring, the matrix, the public key, `μ`, SampleInBall and the 48 bytes
of `c~`. It cuts the residues into 64 cells of width `α = (q - 1)/64 = 130944`, takes a hint of eight values at each place with no limit on
their count, tests `‖z‖∞ ≤ 524091`, and hashes `w₁` in six bits a place. As in `Common/MLDSA`, signatures are decoded values, a message is
the formatted string, and SampleInBall reads one answer of 256 bytes. The byte that names the format is left out. This file holds definitions and no theorem,
and `RoomLocal` reads the hint rule and the packing of `w₁`. -/
noncomputable section
namespace Pingo.Room
open Common Classical

/-- `w₁`: one of 64 cells at each place. -/
abbrev High := Vec 6 (ZMod 64)
/-- Decompose of FIPS 204 with `α` in place of `2 γ₂`. -/
def decompose (r : Fq) : ℤ × ℤ :=
  let r0 := modpm r.val 130944
  if r.val - r0 = q - 1 then (0, r0 - 1) else ((r.val - r0) / 130944, r0)
/-- The hint rule: an odd `h` moves `⌈h/2⌉` cells toward the side of `r₀`, and an even one moves `h/2` cells away from it. -/
def useHint (h : ℕ) (v : Fq) : ZMod 64 :=
  let d := decompose v; let ε : ℤ := if 0 < d.2 then 1 else -1
  ((if h % 2 = 1 then d.1 + ε * ((h + 1) / 2 : ℕ) else d.1 - ε * (h / 2 : ℕ) : ℤ) : ZMod 64)
/-- `w₁` in six bits a place, 1,152 bytes. -/
def pack (w : High) : Bytes := bitPack 6 fun i => (w i).val
/-- A decoded signature `(c~, z, h)`. -/
structure Sig where (ct : Bytes) (z : Vec 5 Fq) (h : Vec 6 (Fin 8))
section Verify
variable {M : Type → Type 1} [Monad M] (hash : Bytes → M Out)
/-- `μ`, `w₁ = UseHint(h, A z - c 2¹³ t₁)` and `c`. -/
def recompute (k : PK) (msg : Bytes) (s : Sig) : M (Bytes × High × (Fin 256 → ℤ)) := do
  let mu ← digest hash k msg
  let c := sampleInBall (← hash s.ct)
  pure (mu, fun i => useHint (s.h i) ((k.A.app s.z - scale c (scaleUp k.t1)) i), c)
/-- Verify of the format. -/
def accepts (k : PK) (msg : Bytes) (s : Sig) : M Prop := do
  let (mu, w1, _) ← recompute hash k msg s
  pure (size (centred s.z) ≤ 524091 ∧ s.ct = take 48 (← hash (mu ++ pack w1)))
end Verify

/-- The distance from `v` to the centre `α w₁` of a cell, modulo `q`. -/
def move (w : ZMod 64) (v : Fq) : ℕ := ((130944 * w.val : Fq) - v).valMinAbs.natAbs

/-- `ST_F`, SelfTargetMSIS on the grid of the format, with the hash as a random oracle that is called twice. For uniform `A` and `t`, find 64
bytes `μ`, `w₁` and `z` with `‖z‖∞ ≤ 524091` and `‖α w₁ - (A z - c t)‖∞ ≤ 724481`, where `c = SampleInBall(H(μ ‖ w₁))`. It is not ML-DSA-65's own instance,
which has 16 cells, and no claim takes it to the published problem. -/
def selfTarget (B : Rho × Mat → Vec 6 Fq → P (Bytes × High × Vec 5 Fq)) : ℝ := Pr do
  let a ← sample (unif (Rho × Mat)); let t ← sample (unif (Vec 6 Fq)); let (mu, w1, z) ← B a t
  let c := sampleInBall (← call (take 48 (← call (mu ++ pack w1))))
  pure (mu.length = 64 ∧ size (centred z) ≤ 524091 ∧
    size (centred ((fun k => (130944 * (w1 k).val : Fq)) - (a.2.app z - scale c t))) ≤ 724481)

end Pingo.Room
