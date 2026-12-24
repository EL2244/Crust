import MoulinTables.Statement.Test

/-! # Frazil in two rounds: an attempt with its kit, and the test modulo `M₀`

Here an attempt holds its kit, and the test runs modulo a product `M₀` of five small primes (sections 1, 2 and 4 of proofs/frazil.md). The
values `u` and `g₀ Γ` pass to this modulus by scaled pieces. There are `m` known pieces and one hidden piece of each drawn value.
All drawn pieces are exactly uniform, so layout (1) of Serac is covered in its exact form alone, with no bias from spare strings. -/
noncomputable section
namespace MoulinTables.Two
open Common Common.Negacyclic Finset Classical
open MoulinCores (Chal bits)

/-- The five primes, for `n₀ = m + 1` seeds. -/
def primes (m : ℕ) : Fin 5 → ℕ := if m + 1 < 2 ^ 15 then ![31, 37, 41, 43, 47] else ![41, 43, 47, 53, 59]
/-- Their product `M₀`. -/
def modulus (m : ℕ) : ℕ := ∏ i, primes m i
instance (m : ℕ) : NeZero (modulus m) := ⟨by unfold modulus primes; split <;> decide⟩
abbrev Fm (m : ℕ) := ZMod (modulus m)
/-- The ring of the wide part. -/
abbrev Ring (r : Row) := ZMod (2 ^ r.n)

/-! ## Scaling -/
section Scaling
variable {a : ℕ} (b : ℕ)
/-- A piece `ϱ` modulo `a` with its `υ`, scaled to the modulus `b`. Scaled values are not reduced here, so that `slip` and `off` are their errors. -/
def scaled (x : ZMod a × ZMod a) : ℕ := (b * x.1.val + x.2.val) / a
/-- A public value, scaled to the nearest integer. -/
def near (v : ZMod a) : ℕ := (2 * b * v.val + a) / (2 * a)
/-- The error of a scaled piece. -/
def slip (x : ZMod a × ZMod a) : ℝ := scaled b x - b * x.1.val / a
/-- The error of a rounding. -/
def off (v : ZMod a) : ℝ := near b v - b * v.val / a
end Scaling

/-- One piece of each drawn value: `r`, `γ` and `r̂`. The same type holds their `υ`. -/
abbrev Piece (r : Row) (m : ℕ) := (Fin 256 → Ring r) × (Fin 128 → Fp) × Fm m
/-- The opened values `e_u`, `e_Γ` and `e_o`. -/
abbrev Opened (r : Row) := (Fin 256 → Ring r) × (Fin 128 → Fp) × Dial
/-- What the adversary knows of an attempt: its pieces, their `υ` and the opened values. -/
structure Cover (r : Row) (m : ℕ) where (known spread : Fin m → Piece r m) (reply : Opened r)
/-- An attempt: the nonce, the hidden pieces with their `υ`, the coin and the mask `μ`. -/
structure Attempt (r : Row) (m : ℕ) extends Cover r m where (x : Pair) (hidden dither : Piece r m) (coin : ℕ × ℕ) (mask : Vec 5 Fq)
variable {r : Row} {m : ℕ}

/-- The weights of `c` on `Γ̂`. -/
def weight (c : Chal) (i : Fin 128) : ℤ := (if i = 0 then 1 else 2) * mul c (conj c) (i.castLE (by norm_num))
/-- The weighted sum `⟨c, û⟩ + ⟨c c*, Γ̂⟩` of values on 256 and 128 places. -/
def weigh {R : Type} [CommRing R] (c : Chal) (u : Fin 256 → R) (g : Fin 128 → R) : R := ∑ i, c i * u i + ∑ i, weight c i * g i
/-- The part of `T(c)` from one piece `x` with its `υ`. -/
def Piece.share (x υ : Piece r m) (c : Chal) : Fm m :=
  weigh c (fun i => scaled (modulus m) (x.1 i, υ.1 i)) fun i => scaled (modulus m) (x.2.1 i, υ.2.1 i)
/-- The part of `ϱ` from one piece. -/
def Piece.turn (x υ : Piece r m) : Dial := scaled (2 ^ 22) (x.2.2, υ.2.2)
/-- The errors of one scaled piece, as a fraction of the circle. -/
def Piece.error (x υ : Piece r m) (c : Chal) : ℝ :=
  weigh c (fun i => slip (modulus m) (x.1 i, υ.1 i)) (fun i => slip (modulus m) (x.2.1 i, υ.2.1 i)) / modulus m -
    slip (2 ^ 22) (x.2.2, υ.2.2) / 2 ^ 22
/-- The part of `v = T(c) + r̂` that the adversary knows. -/
def Cover.part (φ : Cover r m) (c : Chal) : Fm m := ∑ U, ((φ.known U).share (φ.spread U) c + (φ.known U).2.2) +
  weigh (R := Fm m) c (fun i => near (modulus m) (φ.reply.1 i)) (fun i => near (modulus m) (φ.reply.2.1 i)) + near (modulus m) φ.reply.2.2
/-- `v = T(c) + r̂`. -/
def Attempt.value (t : Attempt r m) (c : Chal) : Fm m := t.part c + t.hidden.share t.dither c + t.hidden.2.2
/-- The cell of `o = e_o + E_lo + ϱ`. -/
def Attempt.cell (t : Attempt r m) : ℕ :=
  (t.reply.2.2 + t.coin.1 + (∑ U, (t.known U).turn (t.spread U) + t.hidden.turn t.dither)).val / (2 ^ 22 / r.cells)
/-- The verdict bit `b_j`. -/
def Attempt.Passes (t : Attempt r m) (j : ℤ) : Prop := 0 ≤ (t.cell - j - r.k₀ - 1) % r.cells + r.k₀ - r.cells + 1 + t.coin.2
/-- The opened values `e_u` and `e_Γ` fit the nonce, the key and the pieces. -/
def Attempt.True (t : Attempt r m) (s : Pair) : Prop :=
  t.reply.1 = (fun i => (product t.x s i : Ring r)) - ∑ U, (t.known U).1 - t.hidden.1 ∧
  t.reply.2.1 = (fun i => (r.gain * gram s (i.castLE (by norm_num)) : Fp)) - ∑ U, (t.known U).2.1 - t.hidden.2.1

/-! ## The index of the verdict bit, for the modulus `p'` of the last table -/
variable (r m) (p' : ℕ)
/-- The bound on the sum of the errors of known scaled pieces. -/
def scatter : ℝ := 10.9 * √((m + 1) * (1 / 2 ^ 44 + 7450 / modulus m ^ 2))
/-- `Λ'/L`: level and margin, rounded up to a multiple of `2^-40`. -/
def lead : ℝ := ⌈2 ^ 40 * (r.level / r.circle + scatter m + 448 / modulus m)⌉ / 2 ^ 40
/-- The margin `η = Λ' - Λ`. -/
def margin : ℝ := r.circle * lead r m - r.level
variable {m} in
/-- `d'(v)`. -/
def digit (v : Fm m) : ℕ :=
  (∑ i, near p' ((v.val : ZMod (primes m i)) * ((modulus m / primes m i : ℕ) : ZMod (primes m i))⁻¹)) % p'
variable {m} in
/-- `arc(d'(v))`, before it is reduced. -/
def arc (v : Fm m) : ℤ := ⌈r.cells * ((digit p' v + 5 / 2) / p' + lead r m)⌉
/-- `ω₀` in two rounds. -/
def widest : ℝ := r.circle / r.cells + 2 * margin r m + 5 * r.circle / p'
/-- The rows in two rounds, with their bounds on the seeds and on `p'`. The claims do not read that `p'` is prime. -/
def Fits : Prop := r ≠ .three ∧ m + 1 ≤ mostSeeds ∧ 61 ≤ p' ∧ (r = .twoSmall → m + 1 < 2 ^ 15 ∧ 151 ≤ p')
variable {r m}
/-- The sum of the errors of the known scaled pieces is within its bound. -/
def Cover.Small (φ : Cover r m) (c : Chal) : Prop := |∑ U, (φ.known U).error (φ.spread U) c| ≤ scatter m
/-- The known error. -/
def Cover.error (φ : Cover r m) (c : Chal) : ℝ := ∑ U, (φ.known U).error (φ.spread U) c +
  (weigh c (fun i => off (modulus m) (φ.reply.1 i)) (fun i => off (modulus m) (φ.reply.2.1 i)) + off (modulus m) φ.reply.2.2) / modulus m
/-- `p̄ = exp(-Λ - ω)`. It reads no secret. -/
def Cover.rate (φ : Cover r m) (c : Chal) (v : Fm m) : ℝ :=
  Real.exp (-(r.circle * (lead r m + Int.fract (arc r p' v / r.cells - v.val / modulus m - lead r m) + φ.error c)))

/-! ## The claims -/
/-- **Lemma 4 in two rounds.** For each fit challenge, all pieces and uniform `υ` the errors are small but for `2^-340`, and then the known error is at
most `η/L`. -/
def KnownErrors : Prop := ∀ (r : Row) (m : ℕ) (c : Chal), Fit c → (∀ (a : Fin m → Piece r m) (e : Opened r),
    (unif (Fin m → Piece r m)).toOuterMeasure {υ | ¬ Cover.Small ⟨a, υ, e⟩ c} ≤ .ofReal (bits 340)) ∧
  ∀ φ : Cover r m, φ.Small c → |φ.error c| ≤ margin r m / r.circle
/-- The attempt with new hidden `υ` and a new coin, and with the hidden piece of `r̂` that gives the value `v`. -/
def Attempt.at (t : Attempt r m) (c : Chal) (v : Fm m) (υ : Piece r m) (E : ℕ × ℕ) : Attempt r m :=
  { t with hidden := (t.hidden.1, t.hidden.2.1, v - t.part c - t.hidden.share υ c), dither := υ, coin := E }
/-- **Lemma 5 in two rounds.** Fix the challenge, an attempt with true replies and the value `v`. The chance is over the coin and the hidden `υ`.
The claim also bounds `ω₀` by the value that Lemma 6 reads. That `v` is uniform, and that `Attempt.at` is the law of an attempt given `v`, is a step in the proof
of the theorem. -/
def Verdict : Prop := ∀ (r : Row) (m p' : ℕ) (s : Pair) (c : Chal) (t : Attempt r m) (v : Fm m), Fits r m p' → Fit c → ShortShift (shift c s) →
  t.Small c → t.True s → let rate := t.rate p' c v; let θ := logRatio r (shift c s) t.x; let ε := bits r.testBits; let ω₀ := widest r m p'
  let b := ((do pure (← unif (Piece r m), ← r.coin) : PMF (Piece r m × ℕ × ℕ)).toOuterMeasure
    {y | (t.at c v y.1 y.2).Passes (arc r p' v)}).toReal
  ω₀ ≤ r.mostWide ∧ (Real.exp (-r.level - ω₀) ≤ rate ∧ rate ≤ Real.exp (-r.level)) ∧ (-r.farEnd ω₀ ≤ θ → b ≤ rate * Real.exp θ * (1 + ε) ∧
    (θ ≤ r.level - bits 15 → rate * Real.exp θ * (1 - ε) ≤ b) ∧
    (r.level - bits 15 ≤ θ → θ ≤ r.topEnd → rate * Real.exp (r.level - bits 14) * (1 - ε) ≤ b))

end MoulinTables.Two
