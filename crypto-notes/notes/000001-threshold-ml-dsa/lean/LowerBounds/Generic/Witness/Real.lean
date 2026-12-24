import LowerBounds.Generic.Statement
/-! # Witness at the specification's sizes: the premises, the decoding condition and a small flooding term hold together

An encryption that keeps the plaintext in the clear and adds the largest noise allowed meets `CorrectOn` at any prime
modulus, so at 17 of 25 and 26,473 output bits, for any hedged signer, with `Bsm` as the specification takes it, every premise of
`Unforgeable` and of `Signs` hold together, and the flooding term is at most `Q / 2^197`. Such an
encryption has no secrecy, so the theorem then says nothing; the security rests on CPA. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact

/-- At the specification's `Bsm` the flooding term is at most `Q / (2^193 N)`. -/
theorem flood_small (N m B' M Q : ℕ) (hN : 0 < N) (hB : B' ≤ M) :
    (Q * m * ((2 * N) ^ N * B' / (2 * ((2 ^ 192 * N * m * (2 * N) ^ N * M : ℕ) : ℝ) + 1) : ℝ)) ≤ Q / (2 ^ 193 * N) := by
  have hN' : (0 : ℝ) < N := by exact_mod_cast hN
  have hB' : (B' : ℝ) ≤ M := by exact_mod_cast hB
  push_cast
  set Λ : ℝ := (2 * N) ^ N with hΛ
  have hΛ0 : 0 ≤ Λ := by positivity
  rw [mul_assoc, ← mul_div_assoc, ← mul_div_assoc, div_le_div_iff₀ (by positivity) (by positivity), mul_assoc]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
  have : (m : ℝ) * (Λ * B') * (2 ^ 193 * N) ≤ m * (Λ * M) * (2 ^ 193 * N) := by gcongr
  refine this.trans ?_
  have e : (m : ℝ) * (Λ * M) * (2 ^ 193 * N) = 2 * (2 ^ 192 * N * m * Λ * M) := by ring
  norm_num at e ⊢
  linarith

variable {S : Signer} {K : Type} [Fintype K] [Nonempty K]

/-- A noisy encryption in the clear, at any modulus. -/
def noisy (ρ : Params S K) (P B : ℕ) [NeZero P] : FHE (S.Γ.SK × K) S.Γ.PK ρ.m where
  n := 1
  P := P
  Pub := Unit
  Ct := S.Γ.SK × K
  keygen := PMF.pure ((), fun _ => 1)
  enc := fun _ x => PMF.pure x
  eval := fun _ mu _ x j _ =>
    (if circuit ρ mu x j then (((P + 1) / 2 : ℕ) : ZMod P) else 0) + (((ρ.N.factorial ^ 2 : ℕ) * B : ℤ) : ZMod P)

omit [Fintype K] [Nonempty K] in
theorem noisy_correct (ρ : Params S K) (P B : ℕ) [NeZero P] : CorrectOn ρ (noisy ρ P B) B := by
  intro pub dk hk k _ key ct hct msg j
  refine ⟨B, by simp, ?_⟩
  simp only [noisy, PMF.support_pure] at hk hct
  obtain ⟨-, rfl⟩ := hk
  subst hct
  show ∑ l : Fin 1, ((if circuit ρ (S.rep k.1 msg) (k.2, key) j then (((P + 1) / 2 : ℕ) : ZMod P) else 0) +
      (((ρ.N.factorial ^ 2 : ℕ) * B : ℤ) : ZMod P)) * 1 =
    (if circuit ρ (S.rep k.1 msg) (k.2, key) j then (((P + 1) / 2 : ℕ) : ZMod P) else 0) + (((ρ.N.factorial ^ 2 : ℕ) * B : ℤ) : ZMod P)
  simp

/-- The specification's sizes at 17 of 25. -/
def real (B' : ℕ) (encode : Option S.Γ.Sig → Fin 26473 → Bool) (prf : K → Bytes → S.Coins) (blank : S.Γ.SK × K) :
    Params S K :=
  ⟨25, 17, 26473, 2 ^ 192 * 25 * 26473 * (2 * 25) ^ 25 * B', encode, prf, blank⟩

omit [Fintype K] [Nonempty K] in
/-- All premises, the decoding condition and a small flooding term hold together at those sizes. -/
theorem real_witness (B' Q : ℕ) (encode : Option S.Γ.Sig → Fin 26473 → Bool) (prf : K → Bytes → S.Coins)
    (blank : S.Γ.SK × K) (out : Bytes × S.Γ.Sig) :
    let ρ := real B' encode prf blank
    ∃ (E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m) (B : Forger ρ E), Premises ρ E B' Q B ∧
      Margin ρ E B' ∧
      (Q * ρ.m * ((2 * ρ.N) ^ ρ.N * B' / (2 * ρ.Bsm + 1) : ℝ)) ≤ Q / 2 ^ 197 := by
  intro ρ
  obtain ⟨P, hP, hprime⟩ := Nat.exists_infinite_primes
    (4 * (ρ.N.factorial ^ 2 * B' + ρ.N * (2 * ρ.N) ^ ρ.N * ρ.Bsm) + 2 + 26)
  have : NeZero P := ⟨hprime.ne_zero⟩
  refine ⟨noisy ρ P B', ⟨(univ.filter fun i : Fin 25 => i.val < 16 : Finset (Fin 25)), fun _ => pure out⟩,
    ⟨noisy_correct ρ P B', hprime, ?_, (by decide : (univ.filter fun i : Fin 25 => i.val < 16).card + 1 = 17),
      fun _ => trivial⟩, ?_, ?_⟩
  · show 25 < P; omega
  · show _ < P; omega
  · refine (flood_small 25 26473 B' B' Q (by norm_num) le_rfl).trans ?_
    refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by norm_num)

end LowerBounds.Generic
