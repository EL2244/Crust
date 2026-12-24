import LowerBounds.Aggregate.Statement.MLDSA
/-! # The size bound for keys under a common matrix

In `Size65` each signer has its own seed `ρ` and signs one listed message. Here signers may share the seed, and so the
matrix, and one key may sign at several places of the list. Two maps are fixed ahead. The map `who` names the key that
signs at each place, and `seed` names the seed `ρ` that each key uses. Places with one key have distinct messages.
The bound is that of `Size65`, with the same `p`. So a common matrix alone does not pass it, for stock signers whose keys
are equal or independent. Sums and shifts of keys, and keys that depend on the message, are not covered. The seeds are
uniform and set-up does not choose them. Key generation by FIPS 204 draws `ρ` with the key, so it gives no such keys.

Each place signs with fresh bytes `rnd`, as the hedged signer does. The exchange of `K` and `rnd` that covers the
deterministic signer holds only if `who` is injective. The aggregate names places, and the framing party for a place gets
the signatures of all other places, those of the same key among them. The premise on framing is asked of each place. A
list in which one message of a key vouches for its others, as a chain of hashes or the root of a batch does, fails it, and
the claim is silent there. The model is that of `Statement.lean`, `Statement/Hedged.lean` and `Statement/MLDSA.lean`, with
places for signers. -/
noncomputable section
namespace LowerBounds.Aggregate.MLDSA
open Classical Function Common

variable {N L : ℕ} {M : Type}

/-- The world as the places of the list see it: place `j` has the secret vectors of key `who j` and the seed of that
key. With both maps the identity this is the world itself. -/
def World.share (w : World N M) (who seed : Fin N → Fin N) : World N M :=
  { w with rho := fun j => w.rho (seed (who j)), s1 := fun j => w.s1 (who j), s2 := fun j => w.s2 (who j) }

/-- The coins of the scheme are a uniform world and any further coins. Keys and digests are those of the shared world.
The list of messages is fixed ahead, and no key signs one message twice. -/
structure Shared (A : Design M N L) {Ω₀ : Type} (e : A.Ω ≃ World N M × Ω₀) (who seed : Fin N → Fin N) : Prop where
  key : ∀ ω, A.key ω = ((e ω).1.share who seed).key
  digest : ∀ ω, A.digest ω = ((e ω).1.share who seed).digest
  msg : ∀ ω ω', A.msg ω = A.msg ω'
  apart : ∀ ω i j, i ≠ j → who i = who j → A.msg ω i ≠ A.msg ω j

/-- **Size of an aggregate under shared matrices and keys.** The claim of `Size65`, for any two maps. -/
def Size65Shared : Prop :=
  ∀ {M Ω₀ : Type} [Fintype M] [Fintype Ω₀] {N L : ℕ} (A : Design M N L) (e : A.Ω ≃ World N M × Ω₀)
    (who seed : Fin N → Fin N) (pick : Rho → M) (T Q QV R len : ℕ) (δ ε : ℝ), 0 < T → L ≤ 13107 → Injective pick →
    Shared A e who seed → A.Reads R → A.Sound signer pick T Q QV len δ ε →
    let p := 1 - δ - N * (ε + 1 / 2 ^ 54) - N * (N + 3) * (N + Q + R) / 2 ^ 255
    0 < p → Long T QV len 6140 p ∧
      (1 / 8 ≤ p → (QV = T → 8 * 767 * T ≤ len) ∧ (QV ≤ 2 ^ 64 * T → 8 * 759 * T ≤ len))
end LowerBounds.Aggregate.MLDSA
