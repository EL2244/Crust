import SeedEngine.Statement.Link

/-! # The engine on seeds: the link from bits to leaves, and its two coins in order

A dealer's numbers, its numbers `N_t` and its quotients `k_t` are sums of bits. This file writes the leaves of these bits with
their exponents, and bounds the chance that a false tie passes both coins of the link, from sections 3 and 5 of
`proofs/seed-engine.md`. The coins are uniform here and come after the values that they test. That an opened coin shows only
after these values stand, and that no call reads it before, is not claimed in this file. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common
open scoped ENNReal

/-- The bits of a dealer: bit `i` of number `l`, the 23 bits of `N_t` and the 43 bits of `k_t`. -/
abbrev DealerBit (L B T : Type) : Type := (L × B) ⊕ (T × Fin 23) ⊕ (T × Fin 43)

section Dealer
variable {L B T : Type} [Fintype L] [Fintype B] [Fintype T] {n : ℕ} (q : ℕ) (wt : L → B → ℕ) (a : T → L → ℕ) (e : T → ℕ)

/-- The slack `ε_t` on the bits `β`, for the weights `wt` of bits in numbers, the factors `a` and the notes `e`. -/
def bitSlack (β : DealerBit L B T → Bool) (t : T) : ℤ :=
  slack q (∑ l, a t l * number (wt l) fun i => β (.inl (l, i))) (e t) (number gammaWeight fun i => β (.inr (.inl (t, i))))
    (number (fun i : Fin 43 => 2 ^ i.val) fun i => β (.inr (.inr (t, i))))

/-- The exponent `η` of the leaf of a bit. -/
def exponent (χ : T → ZMod n) : DealerBit L B T → ZMod n
  | .inl (l, i) => wt l i * ∑ t, χ t * a t l
  | .inr (.inl (t, i)) => -(gammaWeight i * χ t)
  | .inr (.inr (t, i)) => -(q * 2 ^ i.val * χ t)

/-- The exponent `y = Σ_t χ_t (e_t - q)` of the claimed product. -/
def claimed (χ : T → ZMod n) : ZMod n := ∑ t, χ t * (e t - q)

/-- The leaves of the dealer multiply to `w^y`. -/
def Multiplies {K : Type} [CommRing K] (w : K) (χ : T → ZMod n) (β : DealerBit L B T → Bool) : Prop :=
  ∏ i, leaf w (exponent q wt a χ i) (β i).toNat = w ^ (claimed q e χ).val
end Dealer

/-- **From the slacks to the leaves.** Modulo `n`, `Σ_t χ_t ε_t = Σ_i η_i β_i - y`. So for `w` of order `n` the leaves multiply to
`w^y` exactly if `Σ_t χ_t ε_t = 0`. -/
def Exponents : Prop := ∀ (L B T : Type) [Fintype L] [Fintype B] [Fintype T] (n q : ℕ) [NeZero n] (wt : L → B → ℕ) (a : T → L → ℕ)
  (e : T → ℕ) (χ : T → ZMod n) (β : DealerBit L B T → Bool),
    ∑ t, χ t * (bitSlack q wt a e β t : ZMod n) = ∑ i, exponent q wt a χ i * (β i).toNat - claimed q e χ ∧
    ∀ (K : Type) [Field K] [CharP K 2] (w : K), orderOf w = n →
      (Multiplies q wt a e w χ β ↔ ∑ t, χ t * (bitSlack q wt a e β t : ZMod n) = 0)

/-- **Both coins in order** (the term `ε_link` of Lemma 4). Let `q = 8380417`. Each dealer has at most `2²⁰` numbers with weights
that total less than `2²³`. The bits of the numbers and of `N_t`, the factors, the sides and the residues `ν` are fixed, and a tie
is false. Then the weights `λ` are drawn, then the dealers choose notes and the bits of quotients, and then the exponents `χ` are
drawn. All tested residues `Δ_t` are zero and the leaves of each dealer multiply to its claim with chance at most
`q⁻ʳ + (q + 1) 2⁴³ / n`. -/
def LinkCoins : Prop := ∀ (K D L B T : Type) [Field K] [CharP K 2] [Fintype D] [Fintype L] [Fintype B] [Fintype T] (r n : ℕ)
  [NeZero n] (w : K), orderOf w = n → ∀ (wt : D → L → B → ℕ) (a : D → L → T → ZMod 8380417) (side : T → ZMod 8380417)
    (ν : D → Fin r → ZMod 8380417) (bits : D → L × B → Bool) (bitsN : D → Fin r × Fin 23 → Bool)
    (note : (Fin r → T → ZMod 8380417) → D → Fin r → ZMod 8380417)
    (bitsK : (Fin r → T → ZMod 8380417) → D → Fin r × Fin 43 → Bool),
    Fintype.card L ≤ 2 ^ 20 → (∀ p l, ∑ i, wt p l i < 2 ^ 23) →
    (∃ ι, ∑ p, ∑ l, a p l ι * number (wt p l) (fun i => bits p (l, i)) ≠ side ι) →
      mean (unif (Fin r → T → ZMod 8380417)) (fun lam => mean (unif (Fin r → ZMod n)) fun χ =>
        ind ((∀ t, ∑ p, (ν p t + note lam p t) - ∑ ι, lam t ι * side ι = 0) ∧
          ∀ p, Multiplies 8380417 (wt p) (fun t l => hat (lam t) (a p l)) (fun t => (note lam p t).val) w χ
            (Sum.elim (bits p) (Sum.elim (bitsN p) (bitsK lam p))))) ≤
        1 / 8380417 ^ r + (8380417 + 1) * 2 ^ 43 / n

end SeedEngine
