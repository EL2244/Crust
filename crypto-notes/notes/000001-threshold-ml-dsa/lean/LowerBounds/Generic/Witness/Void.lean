import LowerBounds.Generic.Witness.Real
import LowerBounds.Generic.Proof.Decode
/-! # Controls: the margin is what makes a signer

An encryption with an empty ciphertext meets the premises on unforgeability once the bound on its noise passes the modulus.
Under `Margin` it fails them as soon as one output bit is 1. -/
noncomputable section
namespace LowerBounds.Generic
open Classical Finset Common LowerBounds.Exact
variable {S : Signer} {K : Type} [Fintype K] [Nonempty K] (ρ : Params S K)

/-- An encryption whose ciphertext holds nothing and whose evaluation is zero. -/
def void (ρ : Params S K) (P : ℕ) [NeZero P] : FHE (S.Γ.SK × K) S.Γ.PK ρ.m where
  n := 0
  P := P
  Pub := Unit
  Ct := Unit
  keygen := PMF.pure ((), fun _ => 0)
  enc := fun _ _ => PMF.pure ()
  eval := fun _ _ _ _ _ _ => 0

omit [Fintype K] [Nonempty K] in
theorem void_correct (P : ℕ) (hP : P.Prime) (hN : ρ.N < P) [NeZero P] : CorrectOn ρ (void ρ P) P := by
  intro pub dk _ k _ key ct _ msg j
  have := Fact.mk hP
  have hf : ((ρ.N.factorial ^ 2 : ℕ) : ZMod P) ≠ 0 := by
    rw [Ne, ZMod.natCast_eq_zero_iff]
    intro h
    exact absurd ((Nat.Prime.dvd_factorial hP).1 (hP.dvd_of_dvd_pow h)) (by omega)
  set t : ZMod P := (if circuit ρ (S.rep k.1 msg) (k.2, key) j then (((P + 1) / 2 : ℕ) : ZMod P) else 0) with ht
  refine ⟨(((-t) / ((ρ.N.factorial ^ 2 : ℕ) : ZMod P)).val : ℕ), ?_, ?_⟩
  · rw [Nat.abs_cast]; exact_mod_cast (ZMod.val_lt _).le
  · show ∑ l : Fin 0, _ = t + (((ρ.N.factorial ^ 2 : ℕ) * ((((-t) / ((ρ.N.factorial ^ 2 : ℕ) : ZMod P)).val : ℕ) : ℤ) : ℤ) : ZMod P)
    rw [Int.cast_mul, Int.cast_natCast, Int.cast_natCast, ZMod.natCast_zmod_val, mul_div_cancel₀ _ hf]
    simp
    exact Finset.sum_empty

omit [Fintype K] [Nonempty K] in
theorem void_cpa (P : ℕ) [NeZero P] {σ : Type} (A : Unit → Game ((S.Γ.SK × K) × (S.Γ.SK × K) × σ)) (D : σ → Unit → Game Prop) :
    (void ρ P).cpa A D = 0 := by
  have : (void ρ P).cpaGame A D true = (void ρ P).cpaGame A D false := rfl
  simp [FHE.cpa, this]

omit [Fintype K] [Nonempty K] in
/-- **Control.** At 17 of 25 and 26,473 bits, the empty encryption modulo 29 meets all premises of `Unforgeable`, with a
flooding term of at most `Q / 2^197`. Its CPA term is 0 (`void_cpa`). -/
theorem void_meets (Q : ℕ) (encode : Option S.Γ.Sig → Fin 26473 → Bool) (prf : K → Bytes → S.Coins) (blank : S.Γ.SK × K) :
    let ρ := real 29 encode prf blank
    haveI : NeZero 29 := ⟨by norm_num⟩
    ∀ B : Forger ρ (void ρ 29), B.corrupt.card + 1 = 17 → Asks ρ _ B Q →
      Premises ρ (void ρ 29) 29 Q B ∧
      (Q * ρ.m * ((2 * ρ.N) ^ ρ.N * (29 : ℕ) / (2 * ρ.Bsm + 1) : ℝ)) ≤ Q / 2 ^ 197 := by
  intro ρ B hB hQ
  have hp : Nat.Prime 29 := by norm_num
  have hN : ρ.N < 29 := by show 25 < 29; omega
  refine ⟨⟨void_correct ρ 29 hp hN, hp, hN, hB, hQ⟩, ?_⟩
  refine (flood_small 25 26473 29 29 Q (by norm_num) le_rfl).trans ?_
  refine div_le_div_of_nonneg_left (Nat.cast_nonneg _) (by positivity) (by norm_num)

omit [Fintype K] [Nonempty K] in
/-- **Control.** Under the margin the empty encryption is not correct on a circuit with an output bit 1. -/
theorem void_fails (P B' : ℕ) [NeZero P] (h : Margin ρ (void ρ P) B') {pk x msg j}
    (hj : circuit ρ (S.rep pk msg) x j = true) (dk) : ¬ Good ρ (void ρ P) B' pk () dk x () := fun hg => by
  obtain ⟨e, he, h0⟩ := hg msg j
  have hz : |((ρ.N.factorial ^ 2 : ℕ) * e : ℤ)| ≤ (ρ.N.factorial ^ 2 * B' + ρ.N * (2 * ρ.N) ^ ρ.N * ρ.Bsm : ℕ) := by
    rw [abs_mul, Nat.abs_cast]; push_cast
    exact (mul_le_mul_of_nonneg_left he (by positivity)).trans (le_add_of_nonneg_right (by positivity))
  have := (read_bit P _ h (circuit ρ (S.rep pk msg) x j) _ hz).2 hj
  have h1 : (0 : ZMod P) = (if circuit ρ (S.rep pk msg) x j then (((P + 1) / 2 : ℕ) : ZMod P) else 0) +
      (((ρ.N.factorial ^ 2 : ℕ) * e : ℤ) : ZMod P) := h0
  rw [← h1, ZMod.val_zero] at this
  omega
end LowerBounds.Generic
