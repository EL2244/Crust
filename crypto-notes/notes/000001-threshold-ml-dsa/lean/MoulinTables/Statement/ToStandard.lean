import MoulinTables.Statement.Fine
import Fips204.Statement.FromKeyOnly
/-! # Frazil: from the game to FIPS 204's own algorithms

`Unforgeable` and `UnforgeableOnEngine` end at key-only forgery with all of t shown, on ideal draws and a uniform matrix. The claims here carry the end on, by
`Fips204.FromKeyOnly`, to existential forgery against the standard's key generation and Algorithms 2 and 3 on bytes, under the standard's
public key, with bounded loops and the hedged signer. H and G are random functions, and adversaries are classical. The game counts a
forgery on any string M'. The forger against the standard signs and forges under the empty context, asks for 2^38 signatures and solves
linear inequalities, which is work that is not counted. The limits of the earlier statements stay. `EndAtStandard` fits each bound that holds `endTerm` and grows with it.
The join is written out for `UnforgeableOnEngine` alone, and not for the forms with chains, layers, digests, many keys or quantum adversaries. `Two/ToStandard` has two rounds. -/
noncomputable section
namespace MoulinTables
open Common Common.KeyOnly Finset
open MoulinCores (bits smoothFactor)
open Fips204 (Target)

/-- Forgery against the standard's algorithms, with the loss of the step at q calls and the term for collisions. -/
def standardTerm {p : Profile} (τ : Target) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (q h m : ℕ) : ℝ :=
  τ.chance (forger C C' Q A) + τ.loss q + (h + 2 ^ 18 * (m + 1)) ^ 2 * bits 512
/-- **The end term,** for each adversary of the ideal steps whose key-only forger makes at most q calls. `ForgerCalls` and `FineCalls` give such counts. -/
def EndAtStandard : Prop := ∀ (τ : Target) (p : Profile) (C C' : Finset p.Party) (Q : ℕ) (A : Adversary p (Bytes × Sig)) (q h m : ℕ),
  Asks (forger C C' Q A) q → endTerm C C' Q A h m ≤ standardTerm τ C C' Q A q h m ∧ τ.Counts (forger C C' Q A) q
namespace Run
open SeedEngine SeedEngine.Setting Wire Frame
/-- **The joined bound, from the standard's own algorithms.** With `s` signing moves, which are among the `m` moves by their definitions, the key-only forger makes at most `h + 1088 s` calls. At `2^128` calls of `H` and
`s ≤ 2^100` the step loses at most `2^-126`, and at the cap `2^120` of `EngineNumbers` at most `2^-124`. Guesses of the challenge win with about `2^-98` and `2^-96`
at these counts (two calls a guess among 2^225.3 challenges, argued and not proved), so the forger's chance leads. -/
def EngineToStandard : Prop := ∀ (τ : Target) (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : ℕ)
  (P : F.MailPlayer C C' (Bytes × Sig)) (k h h' h'' m b s : ℕ) (ε a : ℝ), Joined X k ε → N ≤ 2 ^ 65 → MailCalls P h h' h'' m b →
  P.Calls (Sum.elim (fun _ => false) Turn.signs) s →
  let m' := m + 6 * F.most * b; let A := Wire.translate C C'.1 N (translate X (through X P))
  let q := h + 1088 * s; let y := standardTerm τ C C'.1 N A q (h + 544 * m') (33 * m')
  onMessages N X P ≤ F.error k h'' m + 2 * (h' + m') * ε + floor N (h + 544 * m') (33 * m') +
      smoothFactor ^ (3 * N) * Real.exp (N * Row.three.loss) * y ^ (1 - 1 / 256 : ℝ) ∧
    onMessages N X P ≤ F.error k h'' m + 2 * (h' + m') * ε + floor N (h + 544 * m') (33 * m') + 2 ^ (0.19 + a / 256) * max y (bits a) ∧
    τ.Counts (forger C C'.1 N A) q ∧ (h ≤ 2 ^ 128 →
      (s ≤ 2 ^ 100 → q ≤ 2 ^ 128 + 2 ^ 111 ∧ τ.loss q ≤ 1 / 2 ^ 126) ∧ (s ≤ 2 ^ 120 → q ≤ 2 ^ 131 ∧ τ.loss q ≤ 1 / 2 ^ 124))
end Run
end MoulinTables
