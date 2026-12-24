import MoulinCores.Statement.Engine.Joined
import Fips204.Statement.FromKeyOnly
/-! # Serac: from the game to FIPS 204's own algorithms

`Unforgeable` and `JoinedOnEngine` end at key-only forgery with all of t shown, on ideal draws and a uniform matrix. The claims here carry the end on, by
`Fips204.FromKeyOnly`, to existential forgery against the standard's key generation and Algorithms 2 and 3 on bytes, under the standard's
public key, with bounded loops and the hedged signer. H and G are random functions, and adversaries are classical. The game counts a
forgery on any string M'. The forger against the standard signs and forges under the empty context, asks for 2^38 signatures and solves
linear inequalities, which is work that is not counted. The limits of the earlier statements stay. `EndAtStandard` fits each bound that holds `endTerm` and grows with it.
The join is written out for `JoinedOnEngine` alone (the second kind), and not for the first kind, the specified engine, derived keys, many keys or quantum adversaries. -/
noncomputable section
namespace MoulinCores
open Common Common.KeyOnly Finset
open Fips204 (Target)

/-- Forgery against the standard's algorithms, with the loss of the step and the terms for collisions and for fresh inputs. -/
def standardTerm {p : Profile} (τ : Target) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ) : ℝ :=
  let n : ℝ := h + 64 * (m + 1)
  τ.chance (forger N C A) + τ.loss (h + 4 * m) + n ^ 2 * bits 512 + n * N.tries * bits 3072
/-- **The end term,** for each adversary of the ideal steps. -/
def EndAtStandard : Prop := ∀ (τ : Target) (p : Profile) (C : Finset p.Party) (N : Counts) (A : Adversary p (Bytes × Sig)) (h m : ℕ),
  A.Calls h m → endTerm C N A h m ≤ standardTerm τ C N A h m ∧ τ.Counts (forger N C A) (h + 4 * m)
namespace Run
open SeedEngine SeedEngine.Setting Wire Frame
/-- **The joined bound, from the standard's own algorithms.** The key-only forger makes at most `h + 4m + 12m'` calls. At `2^128` calls and the caps of
`JoinedOnEngine` this is under `2^132`, and the step loses at most `2^-123`, which lies under the floor from about `2^43` tests on. Guesses of the challenge win more often than this (by reading), so the forger's chance leads. -/
def EngineToStandard : Prop := ∀ (τ : Target) (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts)
  (d : Chains) (P : Opened → F.MailPlayer C C' (Bytes × Sig)) (h h' h'' m : ℕ) (a : ℝ), d.Serve p N → (∀ w, MailCalls (P w) h h' h'' m) →
  let m' := F.perMove * m; let y := standardTerm τ C N (joinedAdversary N X P) (h + 4 * m + 4 * m') (2 * m'); let q := h + 4 * m + 12 * m'
  (∀ (k b : ℕ) (ε : ℝ), Joined X k → F.rings.Ok ε → (∀ w, Names (P w) b) → onMessagesShown d.draw N X P ≤
    bound X.profile { hashes := h'', steps := m, salts := m, tests := m, names := b } k 1 + joinedBound p N a ((h' + m') * ε) y) ∧
  (∀ l, Joined X (Common.q ^ 11) → (F.setting C C').Sized l → l = 256 ∨ l = 260 → 2 ^ 256 ≤ residues F.short.check.Λ →
    2 ^ 256 ≤ residues F.long.check.Λ → F.rings.Ok (bits 252) → (∀ w, Names (P w) (2 ^ 62)) → Capped X h'' m → h' + m' ≤ 2 ^ 128 →
    onMessagesShown d.draw N X P ≤ 3 * bits 124 + joinedBound p N a (bits 124) y) ∧
  τ.Counts (forger N C (joinedAdversary N X P)) q ∧ (h ≤ 2 ^ 128 → m ≤ 2 ^ 120 → m' ≤ 2 ^ 128 → q ≤ 2 ^ 132 ∧ τ.loss q ≤ 1 / 2 ^ 123)
end Run
end MoulinCores
