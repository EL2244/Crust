import Ml87.Glaze.Groups.Statement.Reductions
-- A copy of `Ml87.Glaze.Joined.Statement.Session` for keys on small groups.
/-! # The joined form over the ideal check: unforgeability

The adversary is the network and the coordinator, and it corrupts fewer than `T` parties at the start. It starts pools and sessions in any order. It wins with a signature that the stock verifier accepts on a
message that no honest party approved. A command to move the key, which the parties refuse, makes it count as lost, and no forgery counts after it. This file covers lemmas A8 to A10 and A12 of
proofs/glaze-joined.md with lemma V (proofs/glaze-variants.md), the false total of lemma A7 (e), and the parts of Games 1, 2 and 4 that pads, the digest `e`,
contents, labels, masks and the key check need.

What stays ideal in this layer.
* The check of scores: coins and links in shares, the toss, and proofs of the relation (`Statement/Protocol`).
* The dealer draws copies, noises, the polynomial and pair keys and hands them out. It checks each listed set at each listed row of its size, and honest parties refuse other sets and rows. The matrix is uniform and apart from its seed.
* Hashes are random oracles on typed inputs with classical calls. Honest parties draw exactly, in real arithmetic, and a step runs whole on the latest state.
* The figures `Z`, `tail`, `fail` and `rare` enter as bounds on named probabilities (`Setting.Fits`), and `R` is the inverse of the chance that a deal passes.
* The reductions draw exactly. Their hash calls are counted, and their time is not. The claims hold for each sampler of heavy draws that covers the weights up to a remainder `spill`.

The claims hold for each party `j`, which only names the view that the simulator follows. The cap on the pick loop is a factor here, where lemma A12 (d) of
proofs/glaze-joined.md pays a term from a measured share of admissible challenges. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest Real

namespace Numbers
variable (n : Numbers)
/-- All oracle calls, and all calls of the game on blocks. -/
def calls : ℕ := n.q + 2 ^ 12 * (n.qM + 1)
def moves : ℕ := 2 ^ 5 * n.Qa + 1
def counts : Test.Counts := ⟨n.Qa, n.Qs, n.L⟩
/-- The figures of the core for at most `m` honest signers. -/
def figures (m : ℕ) : Figures := ⟨m, es, n.Z, n.α, exp (n.α * price n.α m), n.tail, n.rare, 2⁻¹ ^ 110⟩
/-- Collisions and late preimages, guessed seeds and pair keys, matrices that do not smooth, challenge inputs that are not fresh, false totals that fit the link, failed honest proofs, wraps modulo `P`
and releases on the rare set of nonces. -/
def small (m : ℕ) : ℝ := n.calls ^ 2 / 2 ^ 508 + (m + 1 + m.choose 2) * n.calls / 2 ^ 256 + (m + 1) * (2⁻¹ ^ 290 + freshTerm (n.figures m) n.counts n.calls n.moves) +
  n.Qa * (1 / (prime : ℝ) ^ 4 + m * es ^ 2 * n.fail + es ^ m * (n.tail + n.rare))
/-- The bound, where `x` is the advantage of the key-only forger. -/
def bound (m : ℕ) (x : ℝ) : ℝ := n.small m + (n.Z * es ^ m) ^ n.Qa * exp (n.Qs * price n.α m) *
  (loopFactor (n.figures m) n.L ^ n.Qa * n.R * (x + n.Qa * n.spill + (n.calls + 2 ^ 12 * (n.L + 2) * n.moves + 4) ^ 2 / 2 ^ 513)) ^ (1 - 1 / n.α)
end Numbers
variable {Γ : Setting} (n : Numbers) (C : Finset (Party Γ.ρ)) (U : PieceSet Γ.ρ) (j : Party Γ.ρ) (A : Adversary (scheme Γ) (Forgery (types Γ)))
/-- The key-only forger, which gets the public key with `t` and all known values. -/
def forger : Deal Γ.ρ → Public → P (Bytes × Sig) := (Γ.test U n.Z).forger n.counts (simulate U n.Z j n.Qa n.Qs (fill (model Γ n.Qa n.Qs) C A))
/-- The keys that the core calls good: the matrix has even cosets, and the deal passed the check. -/
def Good (Γ : Setting) (d : Deal Γ.ρ) (k : Key) : Prop := Smoothing.Even (2⁻¹ ^ 110) (√32 * 941) 941 k.1.2 ∧ Γ.Δ.pass d ∧ k.2 = d.secret

/-- **The joined form meets the premises of the core**, with heavy draws that cover the weights (lemmas A11 (a) and A12 (a) to (c)). -/
def Meets : Prop := ∀ (Γ : Setting) (n : Numbers) (U : PieceSet Γ.ρ), Γ.Fits n → Γ.Covered n.Z 0 → (Γ.test U n.Z).Meets (Good Γ) (n.figures Γ.ρ.m)
/-- A claim for all settings, corrupt sets `C` inside a set `U` of `T - 1` parties, and adversaries within the counts. -/
def Each (claim : ∀ (Γ : Setting) (_ : Numbers) (_ : Finset (Party Γ.ρ)) (_ : PieceSet Γ.ρ) (_ : Party Γ.ρ) (_ : Adversary (scheme Γ) (Forgery (types Γ))), Prop) : Prop :=
  ∀ Γ n C U j A, Γ.Fits n → C ⊆ U.1 → Counted n A → claim Γ n C U j A
/-- **Forgery reduces to key-only forgery.** -/
def ToKeyOnly : Prop := Each fun Γ n C U j A => advantage n C A ≤ n.bound Γ.ρ.m (keyOnly (shownDeal U) (forger n C U j A))
/-- The forger makes at most `(1024 (L + 1) + 2) Qa` hash calls beside those of the run. -/
def ForgerCounts : Prop := Each fun _ n C U j A => ∀ o k, Law.Calls (fun _ => true) (forger n C U j A o k) (n.calls + (1024 * (n.L + 1) + 2) * n.Qa)

end Glaze.Game.Joined
