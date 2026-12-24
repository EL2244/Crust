import Moulin.Statement.Lift
import Moulin.Statement.Mac
/-! # Correctness: an honest attempt that passes gives a signature that the stock verifier accepts

All claims here are deterministic. They hold for every hash function `H`, matrix, key, sharing and dither. The chance
that the three bounds of `Honest` hold is not treated. The verifier is `Common.accepts` with the stock limit of 55 hints. -/
noncomputable section
namespace Moulin.Correct
open Common Finset

/-- **The lift.** If the shares sum to the integer `x` modulo `P`, the lifted values sum modulo `q` to an integer `y` near
`x/(2 g)`. Each party adds at most one half for its rounding, and its dither over `P`. -/
def Lifts : Prop := ∀ g Λ : ℕ, P = 2 * g * q * Λ + 1 →
  ∀ (ι : Type) [Fintype ι] (X : ι → Fp) (e : ι → ℤ) (x : ℤ), ∑ i, X i = x →
    ∃ y : ℤ, ∑ i, lift Λ (X i) (e i) = y ∧
      |(y : ℝ) - x / (2 * g)| ≤ Fintype.card ι / 2 + |∑ i, (e i : ℝ)| / P + |(x : ℝ)| / (2 * g * P)
/-- The form with no division that an implementation uses, since `P = 1 mod q`: the dither plus the residue. -/
def LiftForm : Prop := ∀ (Λ : ℕ) (x : Fp) (e : ℤ), lift Λ x e = (e + residue Λ x e : ℤ)
/-- **Packing.** Up to 128 packed vectors add with no carry. -/
def Unpacks : Prop := ∀ (ι : Type) [Fintype ι] (v : ι → Digits), Fintype.card ι ≤ 128 →
  unpack (∑ i, pack (v i)) = ∑ i, v i
/-- **Rounded pieces.** If `w` is the sum of `n` pieces, each rounded alone, then `w` lies within `γ₂ + 1 + 256 n` of the
centre `2 γ₂ w₁` of the high bits that the summed digits give. -/
def Buckets : Prop := ∀ (ι : Type) [Fintype ι] (w : ι → Vec 6 Fq) (k : Fin (6 * 256)), ∃ d : ℤ,
  |d| ≤ 261889 + 256 * Fintype.card ι ∧ (∑ i, w i) k = 523776 * (bucket (∑ i, phase (w i)) k).val + d
/-- **The response.** Shares on `[0, q)` add inside `F_P` with no wrap. -/
def Reduces : Prop := ∀ (ι : Type) [Fintype ι] (z : ι → Vec 5 Fq), Fintype.card ι ≤ 2 ^ 20 →
  reduce (∑ i, embed (z i)) = ∑ i, z i

variable (H : Bytes → Out)
/-- `μ = H(H(pk) ‖ M')`. -/
def mu (pk : PK) (msg : Bytes) : Bytes := take 64 (H (take 64 (H pk.encode) ++ msg))
/-- The commitment hash of the high bits `w₁`, and its challenge. -/
def commitHash (pk : PK) (msg : Bytes) (w₁ : Vec 6 (ZMod 16)) : Bytes := take 48 (H (mu H pk msg ++ w1Encode w₁))
def challenge (pk : PK) (msg : Bytes) (w₁ : Vec 6 (ZMod 16)) : Fin 256 → ℤ := sampleInBall (H (commitHash H pk msg w₁))
/-- The signature that the coordinator forms from `w₁` and `z`. -/
def signature (pk : PK) (msg : Bytes) (w₁ : Vec 6 (ZMod 16)) (z : Vec 5 Fq) : Sig :=
  ⟨commitHash H pk msg w₁, z, hintsFor pk (challenge H pk msg w₁) z w₁⟩
/-- The stock verifier accepts, with `H` as its hash. -/
def Accepted (pk : PK) (msg : Bytes) (σ : Sig) : Prop := fixed (fun y => H y) (accepts call 55 pk msg σ) = .pure True

/-- **Hints.** The signature verifies if `z` is short, the verifier's point lies less than `2 γ₂` from the centre of `w₁`, and
the hints are at most 55. -/
def Verifies : Prop := ∀ (H : Bytes → Out) pk msg w₁ z, size (centred z) < 524288 - 196 →
  size (centred (recomputed pk (challenge H pk msg w₁) z - fun k => (523776 * (w₁ k).val : Fq))) < 523776 →
  weight (signature H pk msg w₁ z).h ≤ 55 → Accepted H pk msg (signature H pk msg w₁ z)

section
variable {ι Rows : Type} [Fintype ι] [Fintype Rows] {κ : Rows → Type} [∀ ρ, Fintype (κ ρ)] {n : ℕ}
/-- The high bits that all parties hash, from the true sum of their packed pieces and the public pieces. -/
def committed (A : Mat) (y : ι → Vec 5 Fq × Vec 6 Fq) (piece : Fin n → Vec 6 Fq) : Vec 6 (ZMod 16) :=
  bucket (unpack (∑ i, pack (phase (A.app (y i).1 + (y i).2))) + ∑ j, phase (piece j))
/-- The response that the coordinator reads from the fourth messages, after it returned the true sum of the third. -/
def response (c : Fin 256 → ℤ) (y k : ι → Vec 5 Fq) (S : ι → Shares κ) (claims : (ρ : Rows) → Claim (κ ρ)) (o : Vec 5 Fq) :
    Vec 5 Fq := reduce (∑ i, (embed (y i + scale c (k i)) + (S i).cover (∑ i, (S i).masked claims))) + o
end

/-- **An honest attempt.** Up to 128 parties hold shares `y i` of the nonce modulo `q`, shares `k i` of `s₁` and MAC shares
`S i`. The parties and the coordinator add the same public pieces, up to three, to the opened commitment, which stand for the offset `o` of `y` and `o'` of
`y'`. All claims are true, `b = 1` among them, and the coordinator returns true sums. Then the covers cancel and
`z = y + o + c s₁`. The signature verifies if `z` is short, the gap `y' + o' + c s₂ - c t₀` is at most 228,350 in each
coefficient, and the hints are at most 55. The bound on the gap is the most that `Buckets` and `Verifies` allow at 131
pieces, since `228,350 + 261,889 + 256 · 131 = 2 γ₂ - 1`. -/
def Honest : Prop := ∀ (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes)
  (ι : Type) [Fintype ι] (y : ι → Vec 5 Fq × Vec 6 Fq) (k : ι → Vec 5 Fq)
  (n : ℕ) (piece : Fin n → Vec 6 Fq) (o : Vec 5 Fq) (o' : Vec 6 Fq)
  (Rows : Type) [Fintype Rows] (κ : Rows → Type) [∀ ρ, Fintype (κ ρ)]
  (m : (ρ : Rows) → κ ρ → Fp) (K : Keys Rows) (S : ι → Shares κ) (claims : (ρ : Rows) → Claim (κ ρ)),
  Fintype.card ι ≤ 128 → n ≤ 3 → ∑ i, k i = modq s.1 → ∑ j, piece j = a.2.app o + o' →
  ∑ i, S i = total m K → (∀ ρ, (claims ρ).error (m ρ) = 0) →
  let t := image a.2 s
  let pk := PK.of a t
  let w₁ := committed a.2 y piece
  let c := challenge H pk msg w₁
  let z := response c (fun i => (y i).1) k S claims o
  z = ∑ i, (y i).1 + o + scale c (modq s.1) ∧
  (size (centred z) < 524288 - 196 →
    size (centred (∑ i, (y i).2 + o' + scale c (modq s.2) - scale c (modq (low t)))) ≤ 228350 →
    weight (signature H pk msg w₁ z).h ≤ 55 → Accepted H pk msg (signature H pk msg w₁ z))

/-- **The nonce of an honest attempt.** Let the parties lift their shares `X i` of one part `x` of the integer nonce, and let
the public term `X₀` be lifted with no dither. The lifted public term enters `Honest` as a part of `o`, beside the offset. The sum is an integer vector
within `(parties + 1)/2`, the summed dithers over `P` and `|x|/(2 g P)` of `x/(2 g)` in each coefficient. -/
def Nonce : Prop := ∀ g Λ : ℕ, P = 2 * g * q * Λ + 1 → ∀ (n : ℕ) (ι : Type) [Fintype ι]
  (X : ι → Vec n Fp) (X₀ : Vec n Fp) (e : ι → Vec n ℤ) (x : Vec n ℤ), (∀ j, ∑ i, X i j + X₀ j = x j) →
    ∃ y : Vec n ℤ, ∑ i, liftVec Λ (X i) (e i) + liftVec Λ X₀ 0 = modq y ∧ ∀ j,
      |(y j : ℝ) - x j / (2 * g)| ≤ (Fintype.card ι + 1) / 2 + |∑ i, (e i j : ℝ)| / P + |(x j : ℝ)| / (2 * g * P)
end Moulin.Correct
