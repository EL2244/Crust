import NunatakCores.Statement.Attempt
/-! # Nunatak on cores: honest values sign

The paragraph after Lemma 1 of proofs/nunatak-cores.md. All `T = n + 1` signers are honest, and `Others` holds the values of the `n` signers
beside the hidden one. The dithers are binary: a signer that holds none has the value 0. The public shift of half a cell in the first
entry is left out, and so is the rate at which attempts pass or keep to 55 hints, and so are the pads and the lift of the sum from its modulus. -/
noncomputable section
namespace NunatakCores
open Classical Finset Function Common Common.KeyOnly

/-- Step 5: `z = (ψ + g - (8 m + U))/8 - c₀`, and a hint where the high bits of `A z - c t₁ 2^d` differ from `w₁`. -/
def formed (pk : PK) (ct : Bytes) (c : Chal) (w : High) (ψ : Vec 5 Fq) (g : Vec 5 (ZMod 8)) (sum : Vec 5 ℤ) : Sig :=
  let z : Vec 5 Fq := modq fun i => ((ψ i).val + (g i).val - sum i) / 8 - G
  ⟨ct, z, fun i => highBits (pk.A.app z - scale c (scaleUp pk.t1)) i ≠ w i⟩
/-- If Test passes, step 5 on the release of the hidden signer and the sum `sent` of the others' terms gives a valid triple, unless it
has over 55 hints. -/
def Completes {p : Profile} (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (σ : Setting p) (ρ : Round p) (x : Draw p) (msg : Bytes)
    (sent : Vec 5 ℤ) : Prop :=
  let pk := PK.of a (image a.2 s); let w := x.top σ ρ
  let ct := take 48 (H (take 64 (H (take 64 (H pk.encode) ++ msg)) ++ w1Encode w)); let c := sampleInBall (H ct)
  let sig := formed pk ct c w (x.resp s c) σ.birth.g (x.release + sent)
  p.Test (x.view s σ ρ c) → weight sig.h ≤ 55 → fixed (V := fun _ => Out) H (accepts call 55 pk msg sig) = pure True
/-- `X' = 16 (A y + γ₂ + ε)` with `|ε| < 61,000`, for `U = u + U₀` and `m = m_h + m₀`. Here `η` is `16 ε`. -/
def SmallError {p : Profile} (A : Mat) (σ : Setting p) (ρ : Round p) (x : Draw p) (U₀ m₀ : Vec 5 ℤ) : Prop :=
  let y : Vec 5 ℤ := fun i => (p.lift σ.birth.named x.items.1.xi x.items.1.coins i + (σ.birth.g i).val -
    ((x.items.1.u i).val + U₀ i)) / 8 - G - (x.masks.1 i + m₀ i)
  ∃ η : Vec 6 ℤ, size η < 16 * 61000 ∧ (∀ i, (η i : ZMod 16) = x.dither i + ρ.turn i) ∧
    x.point ρ.J = (16 : Fq) • (A.app (modq y) + fun _ => 261888) + modq η

/-- The masks, bits, dithers and terms `d_j` of `n` signers. -/
structure Others (n : ℕ) where
  (masks : Fin n → Pair) (bits : Fin n → Vec 5 (ZMod 8)) (dithers : Fin n → High) (terms : Fin n → Vec 6 Fq)
namespace Others
variable {n : ℕ} (o : Others n)
def U : Vec 5 ℤ := fun i => ∑ j, ((o.bits j i).val : ℤ)
def m : Vec 5 ℤ := ∑ j, (o.masks j).1
/-- The entries `W_j` with the dithers over 16, less the terms `d_j`, and the term `A (g/8 - c₀)` of the first signer. -/
def R (A : Mat) (g : Vec 5 (ZMod 8)) : Vec 6 Fq :=
  ∑ j, (modq (o.masks j).2 - A.app ((8⁻¹ : Fq) • up (o.bits j) + modq (o.masks j).1) + (16⁻¹ : Fq) • up (o.dithers j) - o.terms j) +
    A.app ((8⁻¹ : Fq) • up g - fun _ => (G : Fq))
/-- All values are those of honest parties, and no term is void. `J` is the sum of all cells plus `2^(r - 5) + T/2`, less the mean of
`U'/16Γ` for `k` holders of dithers, rounded to a nearest multiple `N` of `2^(r - r₂)` and reduced modulo `2^r`. -/
structure Honest {p : Profile} (A : Mat) (σ : Setting p) (ρ : Round p) (x : Draw p) : Prop where
  masks : Short x.masks ∧ ∀ j, Short (o.masks j)
  nonce : σ.birth.rest = ∑ j, o.bits j ∧ x.items.1.arc σ.birth.named σ.birth.rest = σ.birth.g
  entry : σ.R = o.R A σ.birth.g
  turn : ρ.turn = ∑ j, o.dithers j
  grid : p.OnGrid ρ.J
  round : ∃ (own : Vec 6 ℕ) (cells : Fin n → Vec 6 ℕ) (k : ℕ) (N : Vec 6 ℤ), p.cells (x.term A σ.R) = some own ∧
    (∀ j, p.cells (o.terms j) = some (cells j)) ∧ k ≤ n + 1 ∧ ∀ i, (2 ^ p.r : ℤ) ∣ N i - ρ.J i ∧
      |(N i : ℚ) - (own i + ∑ j, (cells j i : ℚ) + 2 ^ (p.r - 5) + (n + 1) / 2 - 15 * k / 2 / (16 * p.cell))| ≤ 2 ^ (p.r - p.r₂) / 2
end Others

/-! ## The claims -/
/-- `Signs` on the value that the last step shows, for at most 100 signers. -/
def ReleaseSigns : Prop := ∀ (p : Profile) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (σ : Setting p) (ρ : Round p) (x : Draw p)
    (msg : Bytes) (U₀ m₀ : Vec 5 ℤ), p.Ok → Short s → p.OnGrid ρ.J → size x.masks.1 ≤ 4 → (∀ i, 0 ≤ U₀ i ∧ U₀ i ≤ 693) → size m₀ ≤ 396 →
  SmallError a.2 σ ρ x U₀ m₀ → Completes H a s σ ρ x msg fun i => 8 * m₀ i + U₀ i
/-- The rows at which proofs/nunatak-cores.md calls the bound on `ε` sure. -/
def Sure (p : Profile) (T : ℕ) : Prop := 9 ≤ p.r₂ ∧ (p.r = 11 ∧ T ≤ 23 ∨ p.r = 10 ∧ T ≤ 12)
/-- **Honest values meet the bound on `ε`.** -/
def HonestError : Prop := ∀ (p : Profile) (n : ℕ) (o : Others n) (A : Mat) (σ : Setting p) (ρ : Round p) (x : Draw p),
  p.Ok → Sure p (n + 1) → o.Honest A σ ρ x → SmallError A σ ρ x o.U o.m
/-- **Only the count of hints can fail.** -/
def HonestSigns : Prop := ∀ (p : Profile) (n : ℕ) (o : Others n) (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (σ : Setting p)
    (ρ : Round p) (x : Draw p) (msg : Bytes), p.Ok → Sure p (n + 1) → Short s → o.Honest a.2 σ ρ x →
  Completes H a s σ ρ x msg fun i => 8 * o.m i + o.U i
end NunatakCores
