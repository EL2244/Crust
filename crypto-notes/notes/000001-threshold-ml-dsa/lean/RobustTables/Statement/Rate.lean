import RobustTables.Statement.Progress
import MoulinTables.Statement.Rate

/-! # Robust Frazil: how often tested positions pass

This file states a weaker count than Theorem 4 (e) in proofs/frazil-robust.md, for passes of the verdict, on the protocol itself. The run is that of `Progress`, with all
its ideal tools and departures, but `H` is a random oracle. The counts `h`, `h'` and `m` are those of the coordinator and the cheaters together, and work is not bounded. The cheaters
may know the whole key, and may read a nonce from its commitment. The rule for the next step may read the books and list the stock in any order. It is fixed before `H` is drawn,
and the cheaters name no message. So messages that cheaters or clients choose after their own calls of `H` are not covered. The claims hold for each sampler of the noise.

**What is counted.** The claims count the ends `signed` and `missed` in the books. By `Progress` these are passes on true values, but for `slip`. A list that ends with an event or
stalls counts no test and no pass. The number 0.56 is the lower bound on `p_t` in `MoulinTables.PassRate`.

**Long lists rest on a computed share.** Attempts that lists with no pick skip stand as a term. `FewBlank` bounds it by the share of admitted challenges, which programs give as 0.69.
Lean proves 0.135 alone, and no better bound follows from the mean and the variance of the filter's sum alone. At 0.135 all conclusions together are met by books with no pass from `n₁ = 6`
on, which is the list that section 7 of proofs/frazil-robust.md charges. So for lists of six or more no count of passes or of listed attempts is proved in
numbers. Full lists of five or fewer keep content, and lists of mixed lengths up to three. A
proved share of 0.2 would give it to full lists of up to 16 positions.

**The cap.** The small terms count `L = min Q (β n)` times. Here `β` bounds `b - a`, so `L` is the most attempts outside audits that `n` steps can commit under the cap `Q` of the key, whatever number they do.
In `FewFoul` the same letter bounds `b`.

**Against proofs/frazil-robust.md.** No claim here bounds signatures from below or joins `Spends`, `Chosen` or `FewFoul`. The file `Verified` joins `FewFoul`.
A profile that never signs meets all claims here. No audit is asked for, and with `a = 0` one cheater can turn each pass into a miss with no event. No claim
here says that a position is tested, and a rule that rests meets all claims. Theorem 4 (e) charges
`p_t (1 - p_f)`, about 0.017, for an attempt that cheaters can drop or leave. Here the chance of a pass given all that cheaters know is bounded by 1, so such an attempt costs `1 - 0.56`. This
coordinator never keeps a batch and a list open together, so an event costs a batch or a list and not both. In Theorem 4 (e) it can lose both, which would cost
`0.44 β + n₁` here, and specs/frazil-robust.md starts the next list beside (Z1). No claim
covers these. There is no stock at the start, late parties do not return, and batches are not counted. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables Finset Function Classical
open MoulinCores (bits)
open scoped ENNReal
namespace Firm
variable {p : Profile} {X : Firm p}

/-! ## Counts on a list of `n` positions -/
namespace Ending
/-- The live positions whose bodies opened, in a list with no event. -/
def tested (n : ℕ) : Ending p → ℕ | signed i .. | missed i _ => min (i + 1) n | refused => n | unpicked r _ => min r n | _ => 0
/-- One position passed, in a list with no event. Verify may have refused the signature. -/
def passed (_ : ℕ) : Ending p → ℕ | signed .. | missed .. => 1 | _ => 0
/-- The list gave a signature with no event. -/
def wins (_ : ℕ) : Ending p → ℕ | signed .. => 1 | _ => 0
/-- The release passed, Verify refused it, and nobody was named. -/
def misses (_ : ℕ) : Ending p → ℕ | missed .. => 1 | _ => 0
/-- The attempts that leave the stock. -/
def spent (n : ℕ) : Ending p → ℕ | signed i .. | missed i _ => min (i + 1) n | _ => n
/-- The attempts that a list with no pick spends with no test. -/
def skipped (n : ℕ) : Ending p → ℕ | unpicked r _ => n - r | _ => 0
/-- The list ended with no pick. -/
def blank (_ : ℕ) : Ending p → ℕ | unpicked .. => 1 | _ => 0
end Ending
/-- The sum of a count over all lists. -/
def Books.count (B : Books p) (c : ℕ → Ending p → ℕ) : ℕ := (B.lists.map fun y => c y.1.positions.length y.2.2).sum
/-- Each batch gives at most `β` attempts, which is `b - a` in proofs/frazil-robust.md, and each list has at most `n₁` positions. -/
def Sized (X : Firm p) (next : Books p → Turn p) (β n₁ : ℕ) : Prop :=
  (∀ B b a, next B = .batch b a → (X.attempts b).length ≤ a + β) ∧ ∀ B l plan, next B = .list l plan → l.positions.length ≤ n₁
/-- A batch that gives attempts starts only while at most `σ` attempts are in stock. The rule of proofs/frazil-robust.md is `σ = n₁ - 1`. Kits or coins can run
out beside more than `σ` attempts, also with no
cheater, so a rule that goes on needs batches that give kits or coins alone. A batch that audits all its attempts stands in for one, which specs/frazil-robust.md does not
make in this way, and these attempts count against the cap. Attempts that idle after an
event stay in stock and count against `σ`, so a rule with small sets of preparers can halt. A rule that halts meets the claims. The bound with kept batches is not claimed. -/
def Starts (X : Firm p) (next : Books p → Turn p) (σ : ℕ) : Prop := ∀ B b a, next B = .batch b a → a < (X.attempts b).length → B.attempts.length ≤ σ
/-- A short key under a matrix that spreads the candidates. Under a key that fails its test nothing runs. -/
def Usable (key : Key) : Prop := Spread key.1.2 ∧ size key.2.1 ≤ 4 ∧ size key.2.2 ≤ 4
/-- The books at the end of a run, where `H` is a random oracle. -/
def ran (C : Finset p.Party) (Z : X.Cheats) (C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n : ℕ) : PMF (Books p) :=
  law ((·.1.1) <$> closed ν (played C C' Q key (together C Z Q next n))) fun _ => none
/-- The mean of a count. -/
def meanCount (μ : PMF (Books p)) (c : Books p → ℕ) : ℝ≥0∞ := mean μ fun B => c B
/-- The terms for each of the `L = min Q (β n)` attempts: ends that are not sound, coins and kits that show too early, and points that are not fresh or kits with large known errors. They are small
only for a large `𝔽` and a small `ε`. The tags alone cost one pass at `L (h' + 17 m) = 2^126`. On the proved counts among 25 holders this is at `L = 2^55.7` if cheaters make
no call (code/calc/variants/frazil_robust_lean_figures.py). At `L = 2^64` and `h' = 2^80` the terms cost at least `2^18` passes. The claims at the rate 0.56 are empty from `h' + 17 m = 2^125.2` on, under each cap. The oracles beside `H` are hash
functions too, so `2^128` calls of these are not covered. -/
def drift (X : Firm p) (ε : ℝ) (h h' m : ℕ) : ℝ := 2 * (X.slip ε h' m + (3 * h' + 34 * m) * ε) + (h + 2 ^ 16 * m + 1) * bits 335
end Firm
open Firm

/-- **Tested positions pass at the rate 0.56,** but for the attempts that cheaters can drop or leave: a batch or a list for each event, the stock that is left at the end, and the rest of
lists with no pick. Under a key that fails its test nothing runs. In proved numbers the last of these terms can cover all tested positions from `n₁ = 6` on. -/
def TestedPass : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m β n₁ : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → Usable key → X.Sized next β n₁ →
  let μ := ran C Z C' Q ν key next n
  ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.tested) ≤ meanCount μ (·.count Ending.passed) +
    ENNReal.ofReal 0.44 * (p.f * max β n₁ + meanCount μ (·.attempts.length) + meanCount μ (·.count Ending.skipped)) + .ofReal ((min Q (β * n) : ℕ) * X.drift ε h h' m)
/-- **The same from key generation on,** for a uniform matrix and a stock key. The cheaters and the rule may depend on the whole key. -/
def TestedPassDrawn : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : Key → X.Cheats) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair)
  (next : Key → Books p → Turn p) (n h h' m β n₁ : ℕ), X.Fine C C' ε → (∀ k, (together C (Z k) Q (next k) n).Calls h h' m ∧ X.Sized (next k) β n₁) →
  let μ := (ideal Stock.key).bind fun k => ran C (Z k) C' Q ν k (next k) n
  ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.tested) ≤ meanCount μ (·.count Ending.passed) +
    ENNReal.ofReal 0.44 * (p.f * max β n₁ + meanCount μ (·.attempts.length) + meanCount μ (·.count Ending.skipped)) + .ofReal ((min Q (β * n) : ℕ) * (X.drift ε h h' m + bits 300))
/-- **Little stock is left** under the rule on starts, at each end of a run. -/
def StockLeft : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n β n₁ σ : ℕ) (ε : ℝ), X.Ok ε → X.Sized next β n₁ → X.Starts next σ → ∀ B ∈ (ran C Z C' Q ν key next n).support, B.attempts.length ≤ σ + β
/-- **The count of listed attempts for `s` passes.** The rule lists only while fewer than `s` positions have passed. An event on a list costs `n₁`: 0.56 for each attempt that it spends
and 0.44 for the choice. An event on a batch costs `0.44 β`, and the stock that is left costs `0.44 (σ + β)`. So the count is `s/0.56 + 0.79 (σ + β) + f max(0.79 β, 1.79 n₁)`, where
Theorem 4 (e) of proofs/frazil-robust.md, read for passes, has `(n + f)/p_t + f n₁` and a term for attempts that no live position tests. At `f = 8`, `β = 35`, `n₁ = 9` and `σ = 8` this is `1.79 s + 254` against
`1.79 s + 108`, and the events cost 123 passes, where an event on a
batch and a list together would give 195. Attempts that lists with no pick skip stand as a term, at `1/0.56` each, where that theorem leaves such lists out.
`FewBlank` and `SkippedFew` make it
small at the share that programs give. In proved numbers it allows any count from `n₁ = 6` on. The claim does not say that `s` passes are reached. -/
def ListedAttempts : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m β n₁ σ s : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → Usable key → X.Sized next β n₁ → X.Starts next σ →
  (∀ B l plan, next B = .list l plan → B.count Ending.passed < s) → let μ := ran C Z C' Q ν key next n
  ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.spent) ≤
    ENNReal.ofReal (s + 0.44 * (σ + β) + p.f * max (0.44 * β : ℝ) n₁ + (min Q (β * n) : ℕ) * X.drift ε h h' m) + meanCount μ (·.count Ending.skipped)
/-- **The same for `s` signatures.** The rule lists only while fewer than `s` lists have given a signature. It counts lists that signed with no event, on any messages.
Releases that miss stand as a term, which no claim here bounds, so it says nothing if all passes miss. -/
def ListedSigned : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m β n₁ σ s : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → Usable key → X.Sized next β n₁ → X.Starts next σ →
  (∀ B l plan, next B = .list l plan → B.count Ending.wins < s) → let μ := ran C Z C' Q ν key next n
  ENNReal.ofReal 0.56 * meanCount μ (·.count Ending.spent) ≤ ENNReal.ofReal (s + 0.44 * (σ + β) + p.f * max (0.44 * β : ℝ) n₁ + (min Q (β * n) : ℕ) * X.drift ε h h' m) +
    meanCount μ (·.count Ending.misses) + meanCount μ (·.count Ending.skipped)
/-- **Lists with no pick.** Each position has no admitted challenge among 16 fresh ones with the chance `(1 - challengeShare)^16`. Programs give the share as 0.69, so that this
chance is `7 · 10^-9`. Lean proves a share of 0.135 alone. This gives 0.098 for a position, so in proved numbers this claim is empty from `n₁ = 11` on, and the counts of passes
that use it from `n₁ = 6` on. -/
def FewBlank : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε : ℝ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m β n₁ : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → Spread key.1.2 → X.Sized next β n₁ →
  let μ := ran C Z C' Q ν key next n
  meanCount μ (·.count Ending.blank) ≤ ENNReal.ofReal (n₁ * (1 - challengeShare) ^ 16) * meanCount μ (·.lists.length) + .ofReal ((min Q (β * n) : ℕ) * X.drift ε h h' m)
/-- **A list with no pick skips at most `n₁` attempts.** With `FewBlank` this is `n₁² (1 - challengeShare)^16` for each list, and `n₁ L` times the drift. In proved numbers this is 0.88 at
`n₁ = 3`, 2.5 at 5 and 3.5 at 6, where `0.56 n₁` is 1.68, 2.8 and 3.36. -/
def SkippedFew : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n β n₁ : ℕ) (ε : ℝ), X.Ok ε → X.Sized next β n₁ →
  ∀ B ∈ (ran C Z C' Q ν key next n).support, B.count Ending.skipped ≤ n₁ * B.count Ending.blank

end RobustTables
