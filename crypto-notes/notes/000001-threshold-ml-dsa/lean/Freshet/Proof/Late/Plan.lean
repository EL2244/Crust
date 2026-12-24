import Freshet.Statement.Late
import ShortLived.Proof.Swap
import ShortLived.Proof.Defer
/-! # The plan of the core's bound with one term of MLWE

Each step is a proposition with a module of its own, and `Freshet.Proof.Late.Top` joins them. The games, in order:
1. `chance S consentAnswer`: the real game.
2. `setGame`: a binding sets its point to a fresh value (step `Sets`).
3. `aheadGame`: the set values and the challenges are drawn at the start (step `Ahead`, exact), a win needs challenges that
   fit the budget (step `Budget`), and the Gaussians are exact (step `Laws`).
4. `Swap.real`: the simulated signer on real hints (step `Keeps`). `Swap.swap` takes the key out.
5. `idealAt`: under a uniform key, the forged point is unset or is the point of one slot that did not answer (step `Split`).
   That slot shows a uniform image (step `Ratio`) and leaves its point to `H` (step `Unsets`), and an unset point solves
   SelfTargetMSIS (step `Ends`). -/
noncomputable section
namespace Freshet.Core.Late
open Common Common.Ladder ShortLived ShortLived.Steps Classical Finset Function
open scoped ENNReal

/-! ## The two halves -/
section
variable {S : Signer}
/-- The run of the core's simulated signer on an image and hints. -/
def lateRun (𝒜 : Adversary S) : Swap.Run S := fun a x t hs => do
  let r ← (𝒜 a).serve (simStep S a ⟨fun o => (t + o, t), x.1, x.2, kept S x.2,
    fun k => if h : k < S.cap then hs ⟨k, h⟩ else 0⟩ none) .empty
  test S a x.2 r.1 r.2
theorem toKey_eq (W : Widths) (𝒜 : Adversary S) : toKey W 𝒜 = Swap.key W (lateRun 𝒜) := rfl
/-- From the real game to the simulated signer on real hints. -/
def RealHalf : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ (𝒜 : Adversary S) (q : ℕ),
  (∀ a, (𝒜 a).Calls Move.isHash q) → chance S consentAnswer 𝒜 ≤
    fresh S q + overBudget S + S.cap ^ 2 / 2 ^ 384 + (1 + eS) ^ (S.cap + 1) * Pr (Swap.real W (lateRun 𝒜))
/-- The guess, under a uniform key. -/
def Guess : Prop := ∀ (S : Signer) (W : Widths) (e δ : ℝ), 0 ≤ e → RawNear W e δ → 0 ≤ δ → ∀ (𝒜 : Adversary S) (q : ℕ),
  (∀ a, (𝒜 a).Calls Move.isHash q) → Pr (Swap.dummy W (lateRun 𝒜)) ≤ World.rom.stmsis65 (toSis W none 𝒜) + δ +
    (1 + e) * (∑ n ∈ range S.cap, World.rom.stmsis65 (toSis W (some n) 𝒜) + fresh S q)
theorem bound_of (hR : RealHalf) (hG : Guess) : Bound := by
  intro S W eS μ e δ fit he near hδ 𝒜 q hq
  have h1 := hR S W eS μ fit 𝒜 q hq
  have h2 := Swap.swap (lateRun 𝒜) fit
  have e0 : 0 ≤ endFactor S W eS := by
    unfold endFactor keyFactor
    have : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
    positivity
  have h3 := mul_le_mul_of_nonneg_left (hG S W e δ he near hδ 𝒜 q hq) e0
  rw [toKey_eq]
  linarith
end

/-! ## From the real game to real hints -/
variable (S : Signer)
/-- The real signer's state and the points set so far. -/
structure Setting (S : Signer) where (st : State S) (table : Bytes → Option Out)
/-- The test on the real signer's state, with one more clause ok. -/
def testR {S : Signer} (h : Bytes → Prg Out) (a : Rho × Mat) (ok : Prop) (out : Bytes × Salt × Sig) (st : State S) : Prg Prop :=
  match st.t with
  | none => pure False
  | some t => do
    let pass ← accepts h 55 (PK.of a t) (formatted out.2.1 out.1) out.2.2
    let mu ← digest h (PK.of a t) (formatted out.2.1 out.1)
    pure (pass ∧ ok ∧ (∀ k e b, st.slots k = some e → e.answered → e.bound = some b → b.mu ≠ mu) ∧
      ∀ k j e e' b b', st.slots k = some e → st.slots j = some e' → e.bound = some b → e'.bound = some b' →
        b.mu = b'.mu → b.w1 = b'.w1 → k = j)
/-- The real signer, but that a binding takes the value at its point and its challenge from pick. -/
def setWith (a : Rho × Mat) (pick : ℕ → Prg (Out × (Fin 256 → ℤ))) :
    (x : Move S.X S.Off) → Setting S → Prg (x.Reply × Setting S)
  | .hash x, g => (·, g) <$> look g.table x
  | .bind k msg w1, g => match g.st.t, g.st.slots k with
    | some t, some ⟨y, r, none, b⟩ => do
        let salt ← sample (unif Salt)
        let mu ← digest (look g.table) (PK.of a t) (formatted salt msg)
        let v ← pick k
        pure (some salt, ⟨{ g.st with slots := update g.st.slots k (some ⟨y, r, some ⟨msg, w1, salt, mu, v.2⟩, b⟩) },
          update g.table (mu ++ w1Encode w1) (some v.1)⟩)
    | _, _ => pure (none, g)
  | x, g => (fun r => (r.1, ⟨r.2, g.table⟩)) <$> step S a x g.st
/-- Each binding sets its point to a fresh uniform value. -/
def setGame (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let r ← (𝒜 a).serve (setWith S a fun _ => do
    let out ← sample (unif Out); pure (out, sampleInBall (← call (take 48 out)))) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  testR (look r.2.table) a True r.1 r.2.st
/-- The set values and the challenges are drawn at the start. If `fit` holds, a win needs challenges that fit the budget. -/
def aheadGame (fit : Prop) (𝒜 : Adversary S) : Prg Prop := do
  let a ← sample (unif (Rho × Mat)); let s ← sample S.share
  let x ← ahead S
  let r ← (𝒜 a).serve (setWith S a fun k => pure (x.1 k, x.2 k)) ⟨⟨s, none, 0, fun _ => none⟩, fun _ => none⟩
  testR (look r.2.table) a (fit → Fits S.B (List.ofFn fun k : Fin S.cap => x.2 k)) r.1 r.2.st
def Sets : Prop := ∀ (S : Signer) (𝒜 : Adversary S) (q : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) →
  chance S consentAnswer 𝒜 ≤ Pr (setGame S 𝒜) + fresh S q
def Ahead : Prop := ∀ (S : Signer) (𝒜 : Adversary S), Pr (setGame S 𝒜) = Pr (aheadGame S False 𝒜)
def Budget : Prop := ∀ (S : Signer) (𝒜 : Adversary S),
  Pr (aheadGame S False 𝒜) ≤ Pr (aheadGame S True 𝒜) + (overBudget S + S.cap ^ 2 / 2 ^ 384)
def Laws : Prop := ∀ (S : Signer) (W : Widths) (eS μ : ℝ), S.Fit W eS μ → ∀ 𝒜 : Adversary S,
  Pr (aheadGame S True 𝒜) ≤ (1 + eS) ^ (S.cap + 1) * Pr (aheadGame (Plan.exact S W) True 𝒜)
def Keeps : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S),
  Pr (aheadGame (Plan.exact S W) True 𝒜) ≤ Pr (Swap.real W (lateRun 𝒜))
theorem realHalf_of (h1 : Sets) (h2 : Ahead) (h3 : Budget) (h4 : Laws) (h5 : Keeps) : RealHalf := by
  intro S W eS μ fit 𝒜 q hq
  have k0 : 0 ≤ (1 + eS) ^ (S.cap + 1) := pow_nonneg (by linarith [fit.widths.1]) _
  have := (h4 S W eS μ fit 𝒜).trans (mul_le_mul_of_nonneg_left (h5 S W 𝒜) k0)
  linarith [h1 S 𝒜 q hq, h2 S 𝒜, h3 S 𝒜]

/-! ## The guess under a uniform key -/
variable {S}
/-- A run under a uniform key at the matrix a, with real hints on a share that the key does not hold. -/
def idealAt (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat)
    (host : Fixed → (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim)) (fin : Bytes × Salt × Sig → Sim → Prg Prop) : ℝ≥0∞ :=
  oddsAt (do
    let x ← ahead S; let t ← sample (unif (Vec 6 Fq))
    let y ← sample (Hints.realHints W fun k : Fin S.cap => x.2 k)
    let r ← (𝒜 a).serve (host ⟨fun o => (t + o, t), x.1, x.2, x.2, fun k => if h : k < S.cap then y.2 ⟨k, h⟩ else 0⟩) .empty
    fin r.1 r.2) fun _ => none
/-- The signature passes, and its point meets P. -/
def passes (a : Rho × Mat) (P : Sim → Bytes × Vec 6 (ZMod 16) → Prop) (out : Bytes × Salt × Sig) (st : Sim) : Prg Prop :=
  match st.t with
  | none => pure False
  | some t => do
    let ok ← accepts (look st.table) 55 (PK.of a t.1) (formatted out.2.1 out.1) out.2.2
    let x ← recompute (look st.table) (PK.of a t.1) (formatted out.2.1 out.1) out.2.2
    pure (ok ∧ P st (x.1, x.2.1))
/-- The point was not set. -/
def Unset (st : Sim) (b : Bytes × Vec 6 (ZMod 16)) : Prop := st.table (b.1 ++ w1Encode b.2) = none
/-- The point is that of slot n alone, which did not answer. -/
def Only (n : ℕ) (st : Sim) (b : Bytes × Vec 6 (ZMod 16)) : Prop :=
  (∃ z, st.slots n = some ⟨z, some b, false⟩) ∧ ∀ k z c, st.slots k = some ⟨z, some b, c⟩ → k = n
/-- Slot n shows a uniform image and never answers, but its point is still set. -/
def midStep (a : Rho × Mat) (n : ℕ) (p : Fixed) : (x : Move S.X S.Off) → Sim → Prg (x.Reply × Sim)
  | .bind k msg w1, st => simStep S a p none (.bind k msg w1) st
  | x, st => simStep S a p (some n) x st
/-- The run of Swap.dummy at one matrix. -/
def dummyAt (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat) : ℝ≥0∞ := oddsAt (do
  let x ← ahead S; let t ← sample (unif (Vec 6 Fq))
  let y ← sample (Hints.realHints W fun k : Fin S.cap => kept S x.2 k); lateRun 𝒜 a x t y.2) fun _ => none
def Split : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat), dummyAt W 𝒜 a ≤
  idealAt W 𝒜 a (simStep S a · none) (passes a Unset) + ∑ n ∈ range S.cap, idealAt W 𝒜 a (simStep S a · none) (passes a (Only n))
def Ratio : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S) (a : Rho × Mat) (κ : ℝ≥0∞) (n : ℕ), n < S.cap →
  RatioLe κ ((gauss₂ W.y1 W.y2).map (Common.image a.2)) (unif (Vec 6 Fq)) →
  idealAt W 𝒜 a (simStep S a · none) (passes a (Only n)) ≤ κ * idealAt W 𝒜 a (midStep a n) (passes a (Only n))
def Unsets : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S) (q : ℕ), (∀ a, (𝒜 a).Calls Move.isHash q) →
  ∀ (a : Rho × Mat) (n : ℕ), n < S.cap → idealAt W 𝒜 a (midStep a n) (passes a (Only n)) ≤
    idealAt W 𝒜 a (simStep S a · (some n)) (passes a Unset) + .ofReal ((q + 5 * S.cap + 8) * (1 / 2 ^ 384 + 3 / 2 ^ 512))
def Ends : Prop := ∀ (S : Signer) (W : Widths) (𝒜 : Adversary S) (g : Option ℕ),
  mean (unif (Rho × Mat)) (fun a => idealAt W 𝒜 a (simStep S a · g) (passes a Unset)) ≤
    .ofReal (World.rom.stmsis65 (toSis W g 𝒜))
theorem guess_of (h1 : Split) (h2 : Ratio) (h3 : Unsets) (h4 : Ends) : Guess := by
  intro S W e δ he near hδ 𝒜 q hq
  have pos : ∀ g, 0 ≤ World.rom.stmsis65 (toSis W g 𝒜) := fun g => ENNReal.toReal_nonneg
  set ε : ℝ := (q + 5 * S.cap + 8) * (1 / 2 ^ 384 + 3 / 2 ^ 512) with hε
  have ε0 : 0 ≤ ε := by positivity
  have e0 : Pr (Swap.dummy W (lateRun 𝒜)) = (mean (unif (Rho × Mat)) (dummyAt W 𝒜)).toReal := by
    rw [Steps.pr_eq, Swap.dummy, oddsAt_sample]; rfl
  have fr : fresh S q = ∑ _n ∈ range S.cap, ε := by rw [sum_const, card_range, nsmul_eq_mul, fresh, hε]; ring
  rw [e0, fr, ← sum_add_distrib]
  refine ENNReal.toReal_le_of_le_ofReal (add_nonneg (add_nonneg (pos _) hδ)
    (mul_nonneg (by linarith) (sum_nonneg fun n _ => add_nonneg (pos _) ε0))) ?_
  let bad : Mat → ℝ≥0∞ := fun A =>
    if RatioLe (.ofReal (1 + e)) ((gauss₂ W.y1 W.y2).map (Common.image A)) (unif (Vec 6 Fq)) then 0 else 1
  have one : ∀ a, dummyAt W 𝒜 a ≤ idealAt W 𝒜 a (simStep S a · none) (passes a Unset) + bad a.2 +
      .ofReal (1 + e) * ∑ n ∈ range S.cap, (idealAt W 𝒜 a (simStep S a · (some n)) (passes a Unset) + .ofReal ε) := fun a => by
    by_cases c : RatioLe (.ofReal (1 + e)) ((gauss₂ W.y1 W.y2).map (Common.image a.2)) (unif (Vec 6 Fq))
    · refine (h1 S W 𝒜 a).trans (add_le_add le_self_add ?_)
      rw [mul_sum]
      exact sum_le_sum fun n hn => (h2 S W 𝒜 a _ n (mem_range.1 hn) c).trans
        (mul_le_mul_right (h3 S W 𝒜 q hq a n (mem_range.1 hn)) _)
    · refine le_trans (mean_ind_le_one _ _) (le_trans ?_ le_self_add)
      rw [show bad a.2 = 1 from if_neg c]; exact le_add_self
  refine (mean_mono _ fun a _ => one a).trans ?_
  rw [mean_add, mean_add, mean_mul, mean_sum, ENNReal.ofReal_add (add_nonneg (pos _) hδ)
    (mul_nonneg (by linarith) (sum_nonneg fun n _ => add_nonneg (pos _) ε0)), ENNReal.ofReal_add (pos _) hδ,
    ENNReal.ofReal_mul (p := 1 + e) (by linarith), ENNReal.ofReal_sum_of_nonneg fun n _ => add_nonneg (pos _) ε0]
  refine add_le_add (add_le_add (h4 S W 𝒜 none) ?_) (mul_le_mul_right (sum_le_sum fun n _ => ?_) _)
  · rw [mean_unif_prod]
    simp only [mean_const]
    exact near
  · rw [mean_add_const, ENNReal.ofReal_add (pos _) ε0]
    exact add_le_add (h4 S W 𝒜 (some n)) le_rfl
end Freshet.Core.Late
