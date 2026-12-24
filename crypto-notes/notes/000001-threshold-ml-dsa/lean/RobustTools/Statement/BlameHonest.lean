import RobustTools.Statement.Blame
/-! # Tools for robust signers on seeds: honest claims after a check that fails

Three further steps in the proof of Lemma B (c), on values: honest claims meet the identities between levels, a test on pads or covers
points to a corrupt party, and a false reply at a packed place has a false part if the tests on covers pass. -/
noncomputable section
namespace RobustTools
open Finset Function Classical Common
open SeedEngine (Points Slots Triple Nodes signed lag inner)

/-- **Honest claims meet the identities of step 3.** A party with the points `c` and the weights `L` claims `γ m = Σ_s L_s G_s(ν m)`. The first
`b` claims sum to its weighted inner products before the level, and the value at the coin of the polynomial through all claims is this
sum after the level. -/
def HonestLevel : Prop := ∀ (σ Λ : Type) [Fintype σ] [CommRing Λ] (ν : ℕ → Λ) (s₀ : σ) (b B : ℕ) (c : Triple σ Λ) (L : σ → Λ) (g : ℕ → Λ)
    (z : Λ), Nodes ν → 1 ≤ b → b ≤ 8 →
  let γ (m : ℕ) := ∑ s, L s * c.part ν b B (ν m) s
  ∑ m ∈ range b, γ m = ∑ s, L s * inner (b * B) (c.X s) (c.Y s) ∧
  ∑ m ∈ range (2 * b - 1), lag ν (2 * b - 1) m z * γ m = ∑ s, L s * inner B ((c.next ν b B s₀ g z).X s) ((c.next ν b B s₀ g z).Y s)

/-- **The tests on pads and covers point to a corrupt party.** Let honest messages be their terms plus what their senders claim, and let
honest ends agree. If the reply is false, a corrupt sender fails the test, or a pair or set that differs has a corrupt claimant. -/
def HonestPads : Prop :=
  (∀ (H A : Type) [LinearOrder H] [AddCommGroup A] (C S : Finset H) (m t : H → A) (pad : H → H → A),
    (∀ j ∈ S \ C, m j = t j + ∑ l ∈ S.erase j, signed j l (pad j l)) → (∀ j ∈ S \ C, ∀ l ∈ S \ C, pad j l = pad l j) →
    ∑ j ∈ S, m j ≠ ∑ j ∈ S, t j → (∃ j ∈ S ∩ C, m j ≠ t j + ∑ l ∈ S.erase j, signed j l (pad j l)) ∨
      ∃ j ∈ S ∩ C, ∃ l ∈ S, pad j l ≠ pad l j) ∧
  ∀ (H R σ : Type) [CommRing R] [Fintype σ] (π : Points H R) (T : Slots π σ) (C M : Finset H) (family : Finset (Finset H)) (m t : H → R)
    (w : H → Finset H → R) (s : σ), (∀ B ∈ family, B ⊆ M ∧ Fintype.card σ < #B) →
    (∀ j ∈ M \ C, m j = t j + T.cover M family (w j) j) → (∀ B ∈ family, ∀ j ∈ B \ C, ∀ l ∈ B \ C, w j B = w l B) →
    T.decode M m s ≠ T.decode M t s → (∃ j ∈ M ∩ C, m j ≠ t j + T.cover M family (w j) j) ∨
      ∃ B ∈ family, ∃ j ∈ B ∩ C, ∃ l ∈ B, w j B ≠ w l B

/-- **The parts of a bundle.** Let the true parts `y p` of the places share `τ p` in their slots with degree `2f`, among `2f + κ` or more senders.
If the terms from the claimed parts `y'` do not decode to the sum of the values in a slot, a claimed part is false. -/
def BundleParts : Prop := ∀ (H R σ I : Type) [CommRing R] [Fintype σ] [Fintype I] (π : Points H R) (T : Slots π σ) (f : ℕ) (M : Finset H)
    (slot : I → σ) (y y' : I → H → R) (τ : I → R) (s : σ), 2 * f + Fintype.card σ ≤ #M →
  (∀ p, π.Shares (T.a (slot p)) M (2 * f) (y p) (τ p)) →
  T.decode M (fun j => ∑ a, T.basis a (π.x j) * ∑ p with slot p = a, y' p j) s ≠ ∑ p with slot p = s, τ p → ∃ p, ∃ j ∈ M, y' p j ≠ y p j

end RobustTools
