import RobustTables.Statement.Rate

/-! # Robust Frazil: how often tested positions give a signature, but for the count of hints

This file joins `RobustTables/Statement/Rate` with `FewFoul` and with caps on widths and digits, as in `MoulinTables/Statement/Rate`. A list counts if it gave a signature, or if its release missed and Verify
accepts the signature of the true values with any number of hints. So `z` is short and the hints repair `w₁`.

**Not claimed:** that at most 55 hints are set, which rests on the ranking of offsets. The claim holds for each ranking, also one under which the stock verifier refuses most of these
lists. So no claim bounds from below the signatures that it accepts.

**Lists of three or more rest on a computed share.** At the proved share 0.135 of admitted challenges, the term for skipped attempts lets the count zero meet the claim from `n₁ = 3`
on. Programs give the share as 0.69, and a proved share of 0.3 would give content to all lists of up to 16 positions at the least `wideLoss` and one audited of 36.

**Against proofs/frazil-robust.md.** That file has one number `p_t p_f` for a clean attempt. Here the rate 0.56 loses `lowMiss`, which depends on `t₀`, and each
attempt that a batch makes costs
`wideLoss F^N` for noise that is too wide. Each attempt that is not clean costs 1, where that file has `p_t`. An audit and a capped sampler are premises here. At `f = 8`, one audited
of 36, `n₁ = 9` and `σ = 8`, `s` lists that count cost about `1.99 s + 875` listed attempts beside skipped ones, if batches of kits make no attempts, which no witness has. A batch that
audits all 36 attempts costs `36 wideLoss` more. Theorem 4 (e) of that file gives `1.77 n + 387` for `n` signatures at `p_t = 0.583` and
`p_f = 0.97`. The other limits of `RobustTables/Statement/Rate` stand: the drift counts for each of `min Q (β n)` attempts, an attempt that cheaters drop or leave costs `1 - r`, messages read the books alone, and a rule
that rests meets the claim. -/
noncomputable section
namespace RobustTables
open Common Common.KeyOnly MoulinTables Finset Function Classical
open MoulinCores (Chal bits)
open scoped ENNReal
namespace Firm
variable {p : Profile} {X : Firm p}

/-- Each place of `c t₀` lies within 170,000 of `Δ₂ x₂`. -/
def NearLow (key : Key) (x : Pair) (c : Chal) : Prop := ∀ i, |(scale c (Common.low key.pub.2) i : ℤ) - Row.three.step₂ * x.2 i| < 170000
/-- The chance that this fails, for a new nonce and an admitted challenge. -/
def lowMiss (key : Key) : ℝ :=
  ((do pure (← Row.three.table, ← given ballLaw Admitted) : PMF (Pair × Chal)).toOuterMeasure {y | ¬ NearLow key y.1 y.2}).toReal
/-- The list gave a signature, or Verify accepts the signature of the true values at the position that passed, with any number of hints. Each missed list that counts holds a
string that the stock verifier refused. -/
def Ending.Verified (key : Key) (V : Vault p) (l : Listing p) (e : Name → Vec 5 Fq) : Ending p → P Prop
  | signed .. => pure True
  | missed i _ => match l.positions[i]?, V.shift l i with
    | some x, some y => do
      let mu ← digest call key.pub.pk l.msg
      let h ← each 16 fun j => challengeOf call mu (p.candidate key.1.2 x.commit y j)
      let j := (firstRank fun j => (h j).2).getD 0
      verify call key.pub.pk l.msg (p.assemble key.pub x y j (h j).1 (h j).2 (e x.attempt) ((V.nonces x.attempt).mask + modq (scale (h j).2 key.2.1)))
    | _, _ => pure False
  | _ => pure False
/-- The number of such lists. -/
def Books.verified (B : Books p) (key : Key) (V : Vault p) : P ℕ := (·.countP fun t => decide t) <$> B.lists.mapM fun y => y.2.2.Verified key V y.1 y.2.1
/-- The books at the end of a run with this number, where `H` is a random oracle. -/
def ranVerified (C : Finset p.Party) (Z : X.Cheats) (C' : Finset p.Party) (Q : ℕ) (ν : Shares → PMF Pair) (key : Key) (next : Books p → Turn p) (n : ℕ) :
    PMF (Books p × ℕ) := law (do let r ← closed ν (played C C' Q key (together C Z Q next n)); (r.1.1, ·) <$> r.1.1.verified key r.2.2.2) fun _ => none
/-- The sampler lies within the factor `F` of the exact draw after a move of at most one half, and the widths and digits meet the caps. The first cap is wider than that of
`MoulinTables.Profile.Priced`. With the least widths of a profile it holds for `T₁ ≤ 3.5 (T₁ - f)`, which all eight profiles of specs/frazil-robust.md meet. It fails at all widths from
`T₁ = 3.51 (T₁ - f)` on, so for panels of `f + 1` members from `f = 3` on. The last cap needs 11 digits at 17 terms. -/
def Capped (X : Firm p) (ν : Shares → PMF Pair) (F : ℝ) : Prop :=
  (p.T₁ * p.dev.1 ^ 2 ≤ 100400 ^ 2 ∧ p.T₂ * p.dev.2 ^ 2 ≤ 10500 ^ 2 ∧ digitError X.digits p.T₂ ≤ 36000) ∧ ∃ μ : PMF Shift, Under 17 p.dev ν μ F ∧
  ∀ δ ∈ μ.support, (∀ i, |δ.1 i| ≤ 1 / 2) ∧ ∀ i, |δ.2 i| ≤ 1 / 2
/-- The price of noise that is too wide, for each attempt, by the summed deviation of the first panel. With the least widths it is 0.026 for `T₁ ≤ 3.07 (T₁ -
f)`. The profiles of specs/frazil-robust.md pay 0.071 at `f = 5` (`T₁ = 7`), 0.049 at `f = 7` (`T₁ = 10`) and 0.026 at all other `f`. -/
def wideLoss (p : Profile) : ℝ := if p.T₁ * p.dev.1 ^ 2 ≤ 94000 ^ 2 then 0.026 else if p.T₁ * p.dev.1 ^ 2 ≤ 98000 ^ 2 then 0.049 else 0.071
/-- The premise of `FewFoul` on batches, for at most `b₀` attempts in a batch. -/
def Audited (X : Firm p) (next : Books p → Turn p) (ρ : ℝ) (b₀ : ℕ) : Prop :=
  ∀ B b a, next B = .batch b a → let n := (X.attempts b).length; n ≤ b₀ ∧ (n = 0 ∨ 1 ≤ a) ∧ (n - a : ℝ) ≤ ρ * a
end Firm
open Firm

/-- **Tested and listed attempts give signatures but for the count of hints,** at the rate `r = 0.56 - lowMiss`, for each ranking. The first part has the terms of `TestedPass` at this rate. The
second part has those of `ListedAttempts`: an event costs `max((1 - r) β, n₁)` and a skipped attempt costs 1. Both parts lose noise that is too wide and attempts that are not clean.
Audited attempts and lost batches pay for noise too. So the net rate is about `r - wideLoss F^N b/(b - a)`. At one audited of 36 and `r = 0.53` this is 0.50, 0.48 or 0.46, and nothing is left
from `b/(b - a) = 21`, 11 or 8 on. The drift counts twice, so the claim is empty from `h' + 17 m = 2^124.2` on. Each further attempt that the cap allows costs twice `levy`. The second part has no rule to stop and no rule on starts.
The stock that is left stands as a mean, which `StockLeft` bounds. No count for `n` messages and no form over drawn keys is claimed. -/
def VerifiedOften : Prop := ∀ (p : Profile) (X : Firm p) (C C' : Finset p.Party) (Z : X.Cheats) (Q : ℕ) (ε ρ F : ℝ) (ν : Shares → PMF Pair) (key : Key)
  (next : Books p → Turn p) (n h h' m β n₁ b₀ : ℕ), X.Fine C C' ε → (together C Z Q next n).Calls h h' m → Usable key → X.Sized next β n₁ → X.Capped ν F →
  X.luck ε < 1 → 0 ≤ ρ → X.Audited next ρ b₀ →
  let μ := ranVerified C Z C' Q ν key next n; let books := μ.map (·.1); let r := 0.56 - lowMiss key
  let rest := mean μ (·.2) + ENNReal.ofReal (wideLoss p * F ^ p.N) * meanCount books (·.tries) +
    .ofReal (p.f * (ρ + b₀ * X.luck ε) / (1 - X.luck ε) + 2 * ((min Q (β * n) : ℕ) * X.drift ε h h' m + (Q - β * n : ℕ) * levy ε h' m))
  ENNReal.ofReal r * meanCount books (·.count Ending.tested) ≤
    rest + ENNReal.ofReal (1 - r) * (p.f * max β n₁ + meanCount books (·.attempts.length) + meanCount books (·.count Ending.skipped)) ∧
  ENNReal.ofReal r * meanCount books (·.count Ending.spent) ≤
    rest + ENNReal.ofReal (1 - r) * meanCount books (·.attempts.length) + .ofReal (p.f * max ((1 - r) * β) n₁) + meanCount books (·.count Ending.skipped)
/-- **The rate is at least 0.53 under each key.** -/
def LowMissSmall : Prop := ∀ key : Key, lowMiss key ≤ 0.03
/-- **The loss is smaller in the mean** over a uniform matrix and a stock key, with keys that fail the test among them. No other claim uses this. The counts depend on the key, so a rate of
0.555 does not follow, and 0.53 is the only rate in use. -/
def LowMissRare : Prop := mean (ideal Stock.key) (fun k => .ofReal (lowMiss k)) ≤ .ofReal 0.005

end RobustTables
