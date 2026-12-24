import Common.Dist
import Common.Standard.Decode
import Shared.Games.Bridge.StockSpec
/-! # The verifier of ML-DSA-87

Verify of FIPS 204 at the parameters of ML-DSA-87 (k = 8, l = 7, τ = 60, β = 120, ω = 75, and 64 bytes of c̃), with
the decoder of signatures. Every win of the games in Rime.Mldsa87 reads this verifier. The parts that are the same at
ML-DSA-65 (products of polynomials, UseHint and bit packing) are those of Common. Algorithm numbers are those of FIPS
204.

*Limits.* An answer of the hash has 256 bytes. If SampleInBall runs out of them, it keeps a challenge with fewer than
60 nonzero coefficients, where FIPS 204 reads on. This has a chance under 2^-331 for one answer, and
Rime.Mldsa87.ReadsOn pays for it in the main bounds of the masked form alone. A key carries its matrix, so ExpandA is not part of this module. Messages are in the pure mode, and
HashML-DSA and an external μ are not defined, so a forgery in those modes is no win of any game here. Rime.Mldsa87.Standard.Statement ties this verifier to the
model of FIPS 204 on bytes, wherever ExpandA and
SampleInBall end within their bounds. -/
open Common
noncomputable section
namespace Rime.Mldsa87
open Classical Finset Function Shared.Games
open Standards.Fips204 (ML_DSA_87 Power2Round)
/-- The matrix A: eight rows of seven polynomials, in coefficient form. -/
abbrev Mat := Fin 8 → Fin 7 → Fin 256 → Fq
/-- A stacked vector over the integers, with seven polynomials in its first part and eight in its second: a piece, a share
or a nonce. -/
abbrev Pair := Vec 7 ℤ × Vec 8 ℤ
/-- The product A v in the ring. -/
def Mat.app (A : Mat) (v : Vec 7 Fq) : Vec 8 Fq := fun c => ∑ j, ringMul (A c.divNat j) v j c.modNat
/-- The image A x + x' mod q of a stacked vector (x, x'). -/
def image (A : Mat) (s : Pair) : Vec 8 Fq := A.app (modq s.1) + modq s.2
/-- A stacked vector with independent discrete Gaussian coefficients, of width s1 in the first part and s2 in the second.
A width is the square root of the variance parameter. -/
def gauss₂ (s1 s2 : ℝ) : PMF Pair := do pure (← each _ fun _ => gauss s1, ← each _ fun _ => gauss s2)
/-- The high part t₁ of Power2Round (Algorithm 35), at d = 13. -/
def high (t : Vec 8 Fq) : Vec 8 (Fin 1024) := fun i => .ofNat _ (Power2Round (t i)).1.toNat
/-- w1Encode (Algorithm 28): four bits for each of the 2,048 coefficients. -/
def w1Encode (w1 : Vec 8 (ZMod 16)) : Bytes := Standard.w1Encode ML_DSA_87 w1
/-- SampleInBall (Algorithm 29) at τ = 60, on an answer of 256 bytes. The first eight bytes give the signs, and the others
give the places. -/
def sampleInBall (o : Out) : Fin 256 → ℤ := fun k => ((List.ofFn o).drop 8 |>.foldl (fun (c, i) j =>
  if i < 256 ∧ j.val ≤ i then (update (update c i (c j)) j
    (if (o (.ofNat _ ((i - 196) / 8))).val.testBit ((i - 196) % 8) then -1 else 1), i + 1) else (c, i))
  (fun _ : ℕ => (0 : ℤ), 196)).1 k
/-- A public key (ρ, t₁) with its matrix, which FIPS 204 expands from ρ. -/
structure PK where (rho : Fin 32 → Fin 256) (A : Mat) (t1 : Vec 8 (Fin 1024))
/-- pkEncode (Algorithm 22): ρ, then ten bits for each coefficient of t₁, 2,592 bytes in all. -/
def PK.encode (k : PK) : Bytes := Standard.pkEncode ML_DSA_87 k.rho k.t1
theorem high_fun : high = fun t i => .ofNat _ (((t i).val - modpm (t i).val 8192) / 8192).toNat := by
  funext t i; rw [high, Standard.power2Round_eq]
theorem w1Encode_fun : w1Encode = fun w1 => bitPack 4 fun i => (w1 i).val :=
  funext fun w1 => by unfold bitPack; exact Standard.w1Encode_eq ML_DSA_87 w1 rfl
theorem PK.encode_fun : PK.encode = fun k => List.ofFn k.rho ++ bitPack 10 fun i => k.t1 i :=
  funext fun k => by unfold bitPack; exact Standard.pkEncode_eq ML_DSA_87 k.rho k.t1
theorem high_form (t : Vec 8 Fq) (i) : high t i = .ofNat _ (((t i).val - modpm (t i).val 8192) / 8192).toNat :=
  congrFun₂ high_fun t i
theorem w1Encode_form (w1 : Vec 8 (ZMod 16)) : w1Encode w1 = bitPack 4 fun i => (w1 i).val := congrFun w1Encode_fun w1
theorem PK.encode_form (k : PK) : k.encode = List.ofFn k.rho ++ bitPack 10 fun i => k.t1 i := congrFun PK.encode_fun k
/-- A decoded signature: c̃ (the field ct), z and the hint h. -/
structure Sig where (ct : Bytes) (z : Vec 7 Fq) (h : Vec 8 Bool)
variable {M : Type → Type 1} [Monad M] (hash : Bytes → M Out)
/-- μ for a formatted message: the first 64 bytes of the hash of tr and the message, where tr is the first 64 bytes of the
hash of the encoded key. -/
def digest (k : PK) (msg : Bytes) : M Bytes := do pure (take 64 (← hash (take 64 (← hash k.encode) ++ msg)))
/-- The steps of Verify_internal (Algorithm 8) that give μ, the candidate w₁ and the challenge c. -/
def recompute (k : PK) (msg : Bytes) (s : Sig) : M (Bytes × Vec 8 (ZMod 16) × (Fin 256 → ℤ)) := do
  let mu ← digest hash k msg
  let c := sampleInBall (← hash s.ct)
  pure (mu, fun i => useHint (s.h i) ((k.A.app s.z - scale c fun i => ((k.t1 i).val * 2 ^ 13 : Fq)) i), c)
/-- Verify_internal on a decoded signature: each coefficient of z is under γ₁ - β = 2^19 - 120 in size, and c̃ is the
first 64 bytes of the hash of μ ‖ w1Encode(w₁). The limit of 75 hints lies in the decoder. -/
def verify (k : PK) (msg : Bytes) (s : Sig) : M Prop := do
  let (mu, w1, _) ← recompute hash k msg s
  pure (size (centred s.z) < 524288 - 120 ∧ s.ct = take 64 (← hash (mu ++ w1Encode w1)))
namespace Strong
/-- sigDecode (Algorithm 27), on strings of 4,627 bytes alone. It gives none where the hint does not decode. -/
def sigDecode (y : Bytes) : Option Sig :=
  (Standard.sigDecode Standards.Fips204.ML_DSA_87 y).map fun σ => ⟨σ.1, σ.2.1, σ.2.2⟩

/-! The decoder in closed form, for proofs. -/
/-- BitUnpack (Algorithm 19) on the 4,480 bytes of z: value i is γ₁ less the i-th field of 20 bits, low end first. -/
def unpackZ (v : Bytes) : Vec 7 Fq :=
  fun i => 524288 - (Nat.ofDigits 256 (v.map Fin.val) / 2 ^ (20 * i.val) % 2 ^ 20 : ℕ)
/-- HintBitUnpack (Algorithm 21) on 83 bytes, with its loops written as conditions. It refuses places out of order, counts
above 75 and nonzero padding. -/
def unpackH (y : Bytes) : Option (Vec 8 Bool) :=
  let b (j : ℕ) : ℕ := (y.getD j 0).val
  let last (i : ℕ) := b (75 + i)
  let first (i : ℕ) := if i = 0 then 0 else last (i - 1)
  if (∀ i < 8, first i ≤ last i ∧ last i ≤ 75) ∧ (∀ i < 8, ∀ j, first i < j → j < last i → b (j - 1) < b j) ∧
    (∀ j, last 7 ≤ j → j < 75 → b j = 0)
  then some fun c => decide (∃ j, first c.divNat ≤ j ∧ j < last c.divNat ∧ b j = c.modNat) else none
theorem sigDecode_form (y : Bytes) : sigDecode y = if y.length = 4627 then (unpackH (y.drop 4544)).map
    fun h => ⟨y.take 64, unpackZ ((y.drop 64).take 4480), h⟩ else none := by
  have e (x : Bytes) : Standard.hints 75 8 x = unpackH x := by
    simp only [Standard.hints, Standard.Rows, Standard.first, unpackH, forall_const, and_assoc]; congr!
  rw [sigDecode, Standard.sigDecode_eq _ (c := 20) (by decide +kernel), ← e]
  exact (apply_ite (Option.map _) ..).trans (if_congr .rfl (Option.map_map ..) rfl)
theorem sigDecode_fun : sigDecode = fun y => if y.length = 4627 then (unpackH (y.drop 4544)).map
    fun h => ⟨y.take 64, unpackZ ((y.drop 64).take 4480), h⟩ else none := funext sigDecode_form
end Strong
end Rime.Mldsa87
