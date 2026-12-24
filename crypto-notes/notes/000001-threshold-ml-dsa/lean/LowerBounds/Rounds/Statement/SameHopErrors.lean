import LowerBounds.Rounds.Statement.Covering
import LowerBounds.Rounds.Statement.Answers
/-! # The same hop, with its errors

`SameHopLast` takes the chance of a silent owner as a bare premise, and `EverySilent` and `EverySplit` speak of one run in
which nothing fails. This file writes out the adversary behind that premise, and gives the counts of Corollary 17 for a
protocol that may fail. The counts are of distinct points that one party answers (`Statement/Answers`): what it sends on
some link depends on the value there. They give no bound in bytes. The error is $n^2 \eta$, a union over the owner and the
assembler, where Theorem 15 has $N \varepsilon'$. As in `SameHop`, ticks are whole, hosts sleep before the proposal, no helper stands beside the parties,
and a session reads the row of its own block. The bounds are unions over all silent sets, so they have content only when
the errors are below one over the number of these sets. Numbered results are those of `proofs/lower-bounds/rounds.md`. -/
noncomputable section
namespace LowerBounds.Rounds
open Classical Function Finset LowerBounds.Oracle

namespace Network
variable {n : ℕ} {Ω Key St Msg M W Y C Z : Type} (N : Network n Ω Key St Msg M W Y C Z)
  (own : Key → W → Finset (Fin n)) (f : ℕ) (μ : M)

/-- The view as an adversary runs it that holds all parties but `h`. Party `h` follows the protocol at every tick. It
runs the other parties by the protocol, keeps those of `B` silent from tick 2, and drops what `h` sends at tick 2, the
only message of `h` from its last vote on that could reach an output at tick 3. -/
def deaf (ω : Ω) (B : Finset (Fin n)) (h : Fin n) : Tree (Fin n) W Y (Config n St Msg) :=
  ((N.upTo μ (Speaks ∅ (B.erase h)) (N.init ω) 3).map fun x =>
    { x with sent := fun g b => if g = h then none else x.sent g b }).bind (N.tick μ (Speaks ∅ (B.erase h) 3))
/-- The chance that one of its parties holds, at tick 3, a certificate under a key that `h` owns ($\varepsilon_b$ of section 9).
This is no forgery, since `h` voted for the block, and no level or hard problem bounds it. It is a property of the design,
small when each key needs a message that each owner sends at its last vote or later. If all parties own the key, it is
the chance of the certificate itself, and the claims with $\varepsilon_b$ add nothing. -/
def unheard [Fintype Ω] [Fintype W] [Fintype Y] (B : Finset (Fin n)) (h : Fin n) : ℝ :=
  pr fun x : Ω × (W → Y) => ∃ a, a ≠ h ∧ a ∉ B ∧
    ((N.fmt (N.key x.1)).owned (own (N.key x.1)) h).Valid x.2 (N.out (((N.deaf μ x.1 B h).run x.2).st a))

/-- Party `h` answers `w` in the view up to the output of `a`. -/
def AnswersHop (ω : Ω) (R : W → Y) (B₀ B₁ : Finset (Fin n)) (a h : Fin n) (w : W) : Prop :=
  N.Answers μ (fun r h => Speaks B₀ B₁ r h ∧ (r ≤ 2 ∨ h = a)) (N.init ω) 4 R h w

variable [Fintype W]
/-- The points that `h` answers before tick `t`, when `B₀` is silent from tick 1 and nobody else is silent. -/
def answered (ω : Ω) (R : W → Y) (B₀ : Finset (Fin n)) (t : ℕ) (h : Fin n) : Finset W :=
  {w | N.Answers μ (Speaks B₀ ∅) (N.init ω) t R h w}
/-- The set $X$ of Theorem 15: the points with at least `n - f` owners that all owners but at most one answer before
tick 3, in the run with nobody silent. -/
def ready (ω : Ω) (R : W → Y) : Finset W :=
  {w | n ≤ (own (N.key ω) w).card + f ∧ ∃ a, ∀ h ∈ own (N.key ω) w, h ≠ a → w ∈ N.answered μ ω R ∅ 3 h}
end Network

/-- **A silent owner is a dropped vote.** A certificate forms under a key that a silent party owns with at most the summed
chances of the adversaries that drop that party's last vote. This is a union over the owners. So `ε` of `SameHopLast` is at most `j` times the largest of them. -/
def SilentOwner : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Fintype W] [Fintype Y]
    (N : Network n Ω Key St Msg M W Y C Z) (own : Key → W → Finset (Fin n)) (f : ℕ) (μ : M) (B₁ : Finset (Fin n)),
    pr (fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w ∧ ¬Disjoint (own (N.key x.1) w) B₁) ≤
      ∑ h ∈ B₁, N.unheard own μ B₁ h

/-- **Silence at the last votes, with both errors (Theorem 15).** Let a uniform set of `j` parties be silent from tick 2.
A certificate forms in the same hop with chance at most
$\mathbb{E}\lvert X \rvert \binom{f}{j} / \binom{n}{j} + j \varepsilon_b + n^2 \eta$. -/
def SilenceMean : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (own : Key → W → Finset (Fin n)) (f j q : ℕ) (μ : M) (η εb : ℝ),
    j ≤ n → (∀ ω R B₀ B₁ a, ((N.hop μ ω B₀ B₁ a).tr R).length ≤ q) →
    0 ≤ η → (∀ B₀ B₁ a h, a ≠ h → N.bypass own μ q B₀ B₁ a h ≤ η) →
    (∀ B ∈ powersetCard j (univ : Finset (Fin n)), ∀ h ∈ B, N.unheard own μ B h ≤ εb) →
    (∑ B₁ ∈ powersetCard j (univ : Finset (Fin n)),
        pr fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w) / n.choose j ≤
      (∑ x : Ω × (W → Y), ((N.ready own f μ x.1 x.2).card : ℝ)) / Fintype.card (Ω × (W → Y)) * f.choose j / n.choose j +
        j * εb + n ^ 2 * η

/-- **One step, with errors (Corollary 17).** Let a certificate form with chance at least $1 - \varepsilon_c$ for each set
of `j` parties silent from tick 2. Except with chance $\binom{n}{j}(\varepsilon_c + j \varepsilon_b + n^2 \eta)$, the set
$X$ has Schönheim's number of points, and some party answers `(n - f - 1)/n` times that number before tick 3. -/
def EverySilentChance : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (own : Key → W → Finset (Fin n)) (f j q : ℕ) (μ : M) (η εb εc : ℝ),
    (∀ ω R B₀ B₁ a, ((N.hop μ ω B₀ B₁ a).tr R).length ≤ q) →
    0 ≤ η → (∀ B₀ B₁ a h, a ≠ h → N.bypass own μ q B₀ B₁ a h ≤ η) →
    (∀ B ∈ powersetCard j (univ : Finset (Fin n)), ∀ h ∈ B, N.unheard own μ B h ≤ εb) →
    (∀ B₁ ∈ powersetCard j (univ : Finset (Fin n)),
      1 - εc ≤ pr fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ ∅ B₁ x.1 x.2 a w) →
    1 - n.choose j * (εc + j * εb + n ^ 2 * η) ≤ pr fun x : Ω × (W → Y) =>
      schonheim n f j ≤ (N.ready own f μ x.1 x.2).card ∧
        ∃ h, (n - f - 1) * schonheim n f j ≤ n * (N.answered μ x.1 x.2 ∅ 3 h).card

/-- One of the two counts for both steps, in one run: some party answers a share `1/n` of the first of Schönheim's numbers
before tick 2 with nobody silent, or, with some set `B₀` silent from tick 1, a party outside it answers a share
`(n - f - 1)/(n - j₀)` of the second before tick 3. -/
def Network.Loaded {n : ℕ} {Ω Key St Msg M W Y C Z : Type} [Fintype W] (N : Network n Ω Key St Msg M W Y C Z)
    (f j₀ j₁ : ℕ) (μ : M) (ω : Ω) (R : W → Y) : Prop :=
  (∃ h, schonheim (n - 1) f j₀ ≤ n * (N.answered μ ω R ∅ 2 h).card) ∨
    ∃ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∃ h ∉ B₀,
      (n - f - 1) * schonheim (n - j₀) (f - j₀) j₁ ≤ (n - j₀) * (N.answered μ ω R B₀ 3 h).card

/-- **Both steps, in Schönheim's form.** If each split leaves a certificate at a point that all its owners but the assembler
answer, one of the two counts holds. -/
def EverySplitSharp : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype W] (N : Network n Ω Key St Msg M W Y C Z)
    (own : Key → W → Finset (Fin n)) (f j₀ j₁ : ℕ) (μ : M) (ω : Ω) (R : W → Y),
    (∀ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∀ B₁ ∈ powersetCard j₁ B₀ᶜ, ∃ a w, N.Forms own f μ B₀ B₁ ω R a w ∧
      ∀ h ∈ own (N.key ω) w, h ≠ a → N.AnswersHop μ ω R B₀ B₁ a h w) →
    N.Loaded f j₀ j₁ μ ω R

/-- **Both steps, with errors (Corollary 17).** Let a certificate form with chance at least $1 - \varepsilon_c$ for each
split of `j₀` parties other than the leader, silent from tick 1, and `j₁` others, silent from tick 2. Except with chance
$\binom{n-1}{j_0} \binom{n-j_0}{j_1} (\varepsilon_c + n^2 \eta)$, one of the two counts holds. A party that is silent
from tick 1 answers nothing, so `η` also covers a key that it owns. -/
def EverySplitChance : Prop :=
  ∀ (n : ℕ) (Ω Key St Msg M W Y C Z : Type) [Fintype Ω] [Nonempty Ω] [Fintype W] [Fintype Y] [Nonempty Y]
    (N : Network n Ω Key St Msg M W Y C Z) (own : Key → W → Finset (Fin n)) (f j₀ j₁ q : ℕ) (μ : M) (η εc : ℝ),
    (∀ ω R B₀ B₁ a, ((N.hop μ ω B₀ B₁ a).tr R).length ≤ q) →
    0 ≤ η → (∀ B₀ B₁ a h, a ≠ h → N.bypass own μ q B₀ B₁ a h ≤ η) →
    (∀ B₀ ∈ powersetCard j₀ (univ.erase N.coord), ∀ B₁ ∈ powersetCard j₁ B₀ᶜ,
      1 - εc ≤ pr fun x : Ω × (W → Y) => ∃ a w, N.Forms own f μ B₀ B₁ x.1 x.2 a w) →
    1 - (n - 1).choose j₀ * (n - j₀).choose j₁ * (εc + n ^ 2 * η) ≤
      pr fun x : Ω × (W → Y) => N.Loaded f j₀ j₁ μ x.1 x.2

end LowerBounds.Rounds
