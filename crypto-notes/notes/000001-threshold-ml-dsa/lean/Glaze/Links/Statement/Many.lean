import Glaze.Lasting.Statement.Columns

/-!
# Digits on many links

A link gives a verifier new secret digits toward one prover, one for each column, and a failed test ends the link. A pair may
make up to `q` links. This file holds Lemma M2 on links for rows: how many columns a prover can come to know on some link,
and what it gains by choosing links and columns. The game is that of `Lasting.Statement.Columns`, with a link for a pair and
*ended* for *marked*.

What the model takes and leaves. The list in `Lasting.Statement.Columns` holds, with these changes.
* Digits are uniform and independent across links and columns, and all else reads them through verdicts alone. The file proofs/glaze-lasting-links.md takes this
  from its Lemma M1, which is not in Lean. That lemma rests on ideal transfers, random oracles and a fresh value for each
  meeting. It fails if a process is copied, if this value repeats, or if the stored half of the transfers is read.
* `q` bounds the starts of links of each pair, failed and stalled ones too, over all processes, restarts, stores and set-ups. It
  is a premise on the callers, which no party keeps. A link that has not started is one that no test has named.
* The strategy may test all links of a pair side by side, in any order. In the protocol a new start ends the older link, which
  is the case of a strategy that never returns to it.
* A run reads one link for each prover, and the verdicts before the fresh value name it. The bound is false if the link may be
  named after the value shows (`Witness.Many`).
* All bounds are counts against strategies of any power, and no reduction or named problem occurs. The bounds on known columns
  price an online guess of digits, far under the 192-bit level, and Theorem M5 of that file puts its factor `R` on them. The
  bound `φ ε` is for one fresh value, so the count of runs or hash calls is a further factor.
* Not in Lean: part (a) for samples on many links, Lemmas M1, M3 and M4, Theorem M5, any game of sessions, quantum queries and
  adaptive corruption.
-/

noncomputable section

namespace Glaze.Links

open Finset Glaze.Lasting
open scoped Classical

/-- A link: a verifier, a prover and a number below `q`. -/
abbrev Link (V f q : ℕ) : Type := Fin V × Fin f × Fin q

/-- All digits, for `n` columns of `b` bits on each link. -/
abbrev Digits (V f q n b : ℕ) : Type := Link V f q → Fin n → Fin (2 ^ b)

/-- The function `f̂` with the base `K`: it takes the value `2^g` at `K^g` and is a line between these points. -/
def hull (K q : ℝ) : ℝ :=
  let g := ⌊Real.logb K q⌋₊
  2 ^ g * (1 + (q - K ^ g) / (K ^ (g + 1) - K ^ g))

/-- The factor `φ_q`. -/
def phiMany (V f q n b : ℕ) : ℝ := 1 + V * ((theta n b * hull (2 ^ b) q) ^ f - 1)

/-- **Lemma M2 (a), on rows.** The chance that some link that has not ended ever has `g` known columns is at most
`V f q 2^(-g b)`. The file proofs/glaze-lasting-links.md takes `V = m`, `f = T - 1` and `g = d + 1`. -/
def ManyKnownClaim : Prop :=
  ∀ (V f q n b g : ℕ) (σ : List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))),
    chance (fun Δ : Digits V f q n b => ∃ t p, p ∉ (play σ Δ start t).marked ∧ g ≤ ((play σ Δ start t).known p).card) ≤
      V * f * q / 2 ^ (g * b)

/-- **Lemma M2 (b).** After `t₀` tests by `σ`, the verdicts `h` name a verifier `v h`, a set `S h` of provers, a link `pin h j` for
each prover and, for each family `J` of columns, an event `B h J` of chance at most `ε` on a fresh value. The value shows, and
`τ` plays on with it in view. The chance that at some later time none of the named links has ended, and that the event of
the family of their known columns holds, is at most `φ_q ε`. The proof in proofs/glaze-lasting-links.md uses `ϑ (1 - 1/(2^b - 1)) > 1`, and the
claim does not need it. -/
def ManyClaim : Prop :=
  ∀ (V f q n b : ℕ) (Fresh : Type) [Fintype Fresh] (ε : ℝ) (σ : List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))) (t₀ : ℕ)
    (v : List Bool → Fin V) (S : List Bool → Finset (Fin f)) (pin : List Bool → Fin f → Fin q)
    (B : List Bool → (Fin f → Finset (Fin n)) → Fresh → Prop)
    (τ : Fresh → List Bool → Test (Link V f q) (Fin n) (Fin (2 ^ b))), 1 ≤ b → (∀ h J, chance (B h J) ≤ ε) →
    chance (fun ω : Digits V f q n b × Fresh =>
      let s₀ := play σ ω.1 start t₀
      let h := s₀.verdicts
      ∃ t, let s := play (τ ω.2) ω.1 s₀ t
        (∀ j ∈ S h, (v h, j, pin h j) ∉ s.marked) ∧
          B h (fun j => if j ∈ S h then s.known (v h, j, pin h j) else ∅) ω.2) ≤
      phiMany V f q n b * ε

/-- **The figures** for digits of 11 bits. At one link `φ_q` is the first value of `φ` for one set-up. At 17 of 25 it is under
`2^12.9` and `2^24.7` for `2^10` and `2^20` links on 31 columns, and under `2^38.3` for `2^30` links on 32 columns. At `2^20` links it is under
`2^41.7` for `N ≤ 32`. At 17 of 25 nine known columns have chance under `2^-71.8` at `2^20` links, and ten under `2^-72.8` at `2^30`. -/
def ManyFigures : Prop :=
  (∀ V f n b, phiMany V f 1 n b = 1 + V * (theta n b ^ f - 1)) ∧
  phiMany 9 16 (2 ^ 10) 31 11 < 2 ^ (12.9 : ℝ) ∧ phiMany 9 16 (2 ^ 20) 31 11 < 2 ^ (24.7 : ℝ) ∧
  phiMany 9 16 (2 ^ 30) 32 11 < 2 ^ (38.3 : ℝ) ∧
  (∀ N T : ℕ, 1 ≤ T → T ≤ N → N ≤ 32 → phiMany (N - T + 1) (T - 1) (2 ^ 20) 31 11 < 2 ^ (41.7 : ℝ)) ∧
  (9 * 16 * 2 ^ 20 / 2 ^ (9 * 11) : ℝ) < 2 ^ (-71.8 : ℝ) ∧ (9 * 16 * 2 ^ 30 / 2 ^ (10 * 11) : ℝ) < 2 ^ (-72.8 : ℝ)

end Glaze.Links

end
