import MoulinHelped.Statement
import Fips204.Statement.FromKeyOnly
/-! # Helped Moulin: from the game to FIPS 204's own algorithms

`Unforgeable` ends at key-only forgery with all of t shown, on ideal draws and a uniform matrix. The claims here carry it on, by
`Fips204.FromKeyOnly`, to existential forgery against the standard's key generation and Algorithms 2 and 3 on bytes, under the standard's
public key, with bounded loops and the hedged signer. H and G are random functions, and adversaries are classical. The game counts a
forgery on any string M'. The forger against the standard signs and forges under the empty context, asks for 2^38 signatures and solves
linear inequalities, which is work that is not counted. The limits of the main statement stay: channels are ideal, and the game's own verifier reads a decoded
forgery. The forms on bytes, strong forgery, secrecy, adaptive corruption and quantum adversaries are not carried. The bound says nothing from about 2^255
calls on for one key, and from 2^232 at 2^23 keys. The forger's chance voids it sooner (`MoulinHelped/Statement`). -/
noncomputable section
namespace MoulinHelped.ToStandard
open Common Finset MoulinMajority
open Fips204 (Target)

/-- The calls of H by the key-only forger. -/
def calls (n M : ℕ) : ℕ := n + 4522 * (M + 2)
/-- A claim on the forger and on the forger over the light simulator. -/
def Both (P : ((G : Setup) → ℕ → Adversary G Win → Ladder.KeyOnly .rom) → Prop) : Prop := P forger ∧ P lightForger
/-- **The count.** One call for each call of the adversary, and at most 4,522 for each move and for the first and the last step. -/
def ForgerCalls : Prop := Both fun F => ∀ G A n M, Classical G A n M → ∀ κ k, Law.Calls (fun _ => true) (F G κ A k) (calls n M)
/-- **From the standard's own algorithms.** -/
def Unforgeable : Prop := Both fun F => ∀ G A n M (τ : Target), Classical G A n M →
  forgery G A ≤ loss G (fun κ => τ.chance (F G κ A) + τ.loss (calls n M) + fixedPoint n M) + collision n M ∧
  ∀ κ, τ.Counts (F G κ A) (calls n M)
/-- **In numbers,** at 2^128 calls and the caps of `Classical` (2^64 attempts, 2^90 moves). Each key adds 2^-126, which is 2^-103 at 2^23 keys. The
term pays for a call at the standard's 256-bit seeds. The forger makes at most 2^128 + 2^103 calls and 2^38 requests. At this count guesses of the
challenge win with a chance over 2^-101 (by reading), so the forger's chance cannot be assumed as small as the added term. -/
def InNumbers : Prop := Both fun F => ∀ G A n M (τ : Target), Classical G A n M → n ≤ 2 ^ 128 →
  forgery G A ≤ G.maxRuns / 2 ^ 329 + G.maxRuns / 2 ^ 169 + ∑ κ ∈ range G.maxKeys, 1.07 * τ.chance (F G κ A) ^ (511 / 512 : ℝ) +
    G.maxKeys / 2 ^ 126 + 1 / 2 ^ 256 ∧ (∀ κ, τ.Counts (F G κ A) (calls n M)) ∧ calls n M + 1 + 2 ^ 38 ≤ 2 ^ 128 + 2 ^ 103
end MoulinHelped.ToStandard
