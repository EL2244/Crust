import Pingo.Statement.CompletesExact

/-! # Pingo: how often an honest signer refuses

`Statement/Completes` lists the reasons why an honest run stops. This file bounds one of them in a run, a masked value that does not fit,
and gives three facts on single attempts. Draws are exact and parts pass the key check.
* *Entries.* Given each event on the nonce, the score, `u` and the radius, such as the window, the test of Entries fails with a chance of
  at most `2⁻¹⁵⁹` over the draws of steps 3, 5, 7 and 8, under each matrix (`EntriesFail`). The equations and the table of lemma B stay in
  `Squares.CompleteExact`. With uniform tapes the vault refuses to prove with a chance of at most `2⁻¹⁵⁹ + 2⁻⁵⁰` (`VaultRefuses`). The second
  term is twice that of `proofs/pingo.md`, since `prove` tests the masked `κ` again.
* *Lengths.* On random oracles the printed network stops at Roots, or meets a refusal at Prove for a length, with a chance of at most
  `(T + 1) T (T + n + n k) 2⁻⁵¹` for `n` blocks of `k` attempts (`Overlong`). At the caps of a pool this lies below `2⁻²⁹` for five signers and `2⁻²⁵`
  for seventeen. The term `n k` is a union over all attempts, though a block proves one, and the factor `T + 1` counts calls at one
  point. The figure `2⁻⁵¹` for up to 311 masked values is that of the rows with five signers, and larger sets have far less.
* *The window.* The coin alone, with no scores, lies in the window with the chance `ρ₀^v₀ - ρ₀^v₁` within `1 ± ε` (`AllWindows`), which lies
  between 0.34 and 0.35 on the first row (`FirstWindow`). This bounds no reason to stop.

**Model and premises.** Those of `Statement/Completes`: one pool and one message from the set-up, ideal seeds and coins, and corrupt
parties that run their code. `AllPass` asks the key check of all sets of `T'` parties, which leaves out the rows on small families.

**Not joined.** In `EntriesFail` and `VaultRefuses` the string of the toss is fixed, the challenge reads the nonce alone, and string, challenge
and names read no tape. In a run these values are answers of oracles on digests of the masked leaves. The step that makes them independent
of the coins that round the direction is a part of the proof of `Middle`, and it is not made for the printed network. So no claim
bounds the chance that Entries fails in a run. That some radius in the support fails is a far more frequent event, so the reasons of
`Statement/Completes` do not sum to a bound. The chances of a void rotation, of an attempt with no pick, of the window with the scores and of
the format are not joined to a run either, and a design that never signs still meets all claims. -/
noncomputable section
namespace Pingo.Honest
open Classical Finset
open Common Common.Threshold
open Pingo.Coin (rows shown)
open scoped ENNReal
variable {Γ : Family}

/-- The family lies on a row and draws exactly, and its strings fit. -/
def Exactly (Γ : Family) : Prop := Γ.row ∈ rows ∧ Γ.draws = exact Γ.row Γ.tw ∧ Γ.tw.Fit
/-- The secrets of one attempt, drawn as steps 3, 5 and 7 draw them. The challenge may read the nonce. -/
def attempt (A : Mat) (x : Part) (w : Γ.tw.W) (c : Nonce → Challenge) (salt : Salt) : PMF (Secret Γ) := do
  let a ← Γ.draws.fix; let y ← Γ.draws.commit A x w a.1 a.2; let n ← Γ.draws.score x (c y.1) y.2
  pure ⟨a.1, salt, n.2, y.1, n.1⟩
/-- The test of Entries passes at the radius `ϱ`. It reads no bit sum. -/
def Enters (x : Part) (P : Relation.Public) (a : Secret Γ) (ϱ : ℤ) : Prop :=
  (⟨x.kappa, fun t => a.leaf (.dir t), a.leaf .u, ϱ, a.score, 0⟩ : Squares.Secrets).Passes Γ.row P
/-- The part passes the key check, the rotation is not void, and each challenge is admissible. -/
def Usable (x : Part) (w : Γ.tw.W) (c : Nonce → Challenge) : Prop := x.Passes Γ.row ∧ ¬ Γ.tw.void w ∧ ∀ y, JointTest.Fit (c y)

/-- An event on the nonce, the score, `u` and the radius. -/
abbrev Event := Nonce → ℤ → ℤ → ℤ → Prop
/-- The draws of an attempt and its radius meet `W`. -/
def meeting (A : Mat) (x : Part) (w : Γ.tw.W) (c : Nonce → Challenge) (salt : Salt) (W : Event) : PMF Prop := do
  let a ← attempt A x w c salt; let ϱ ← Γ.draws.radius a.held
  pure (W a.nonce a.score (a.leaf .u) ϱ)
/-- They meet `W`, and the test of Entries fails. -/
def failing (A : Mat) (x : Part) (w : Γ.tw.W) (c : Nonce → Challenge) (salt : Salt) (o : Coin.Score) (W : Event) : PMF Prop := do
  let a ← attempt A x w c salt; let ϱ ← Γ.draws.radius a.held
  pure (W a.nonce a.score (a.leaf .u) ϱ ∧ ¬ Enters x (publicOf (c a.nonce) w o) a ϱ)
/-- The vault of place `j` refuses to prove in block `b`. The tapes are uniform, the names may read the secrets of the attempt, and the
score is sent under its mask. -/
def refusing (g : Table Γ) (bad : Party Γ → Prop) (z : Ideal Γ) (part : Finset (Party Γ) → Part) (L : Layout Γ) (j : Place Γ) (b : Serial)
    (A : Mat) (w : Γ.tw.W) (c : Nonce → Challenge) (salt : Salt) (name : Secret Γ → Name Γ) : PMF Prop := do
  let T ← unif (Tapes Γ); let a ← attempt A (part (L.team b)) w c salt; let n := { name a with b }
  let P := publicOf (c a.nonce) w (shown a.score (Coin.mask j (bitsAt T L n.pid b n.k j)))
  let r ← fixed g ((prove part L j n P a).serve ((scheme Γ).link bad (L.S j)) { z with tapes := T })
  pure (r.1 = none)

/-- **The test of Entries rarely fails on the draws of the protocol**, given each event on the other values. -/
def EntriesFail : Prop := ∀ (Γ : Family) A x w c salt o W, Exactly Γ → Usable x w c →
  failing (Γ := Γ) A x w c salt o W True ≤ 2⁻¹ ^ 159 * meeting (Γ := Γ) A x w c salt W True
/-- **The vault refuses rarely**, at each table. -/
def VaultRefuses : Prop := ∀ (Γ : Family) g bad z part (L : Layout Γ) j b A w c salt name, Exactly Γ → Usable (part (L.team b)) w c →
  refusing g bad z part L j b A w c salt name True ≤ 2⁻¹ ^ 159 + 2⁻¹ ^ 50

variable (J : Job Γ)
/-- The run stops at Roots, or a block is refused at Prove and some slot with no void rotation has a radius at which Entries passes and a
masked value does not fit. This holds at each refusal for a length. -/
def End.Stuck (e : End Γ) (r : Report Γ) : Prop := (∃ pid m, r.made = .unfit pid m) ∨
  ∃ x b u k c π i, r.made = .ready x ∧ (b, .refused u k c π) ∈ r.tried ∧ ¬ Γ.tw.void (e.twist J x b k i) ∧
    ∃ a ∈ ((e.state (J.party b i)).vault 0).att b k, ∃ ϱ ∈ (Γ.draws.radius a.held).support,
      Enters (e.part J b (J.seat b i)) (e.shows J x b k u c i) a ϱ ∧
      Failing e.ideal.tapes J.L (J.seat b i) (e.part J b (J.seat b i)) (End.name J x b k u c i) (e.shows J x b k u c i) a ϱ
/-- The chance on random oracles that the run meets `E` at some table that extends its last one. The key is not read. -/
def Job.chance (C : Finset (Party Γ)) (E : End Γ → Report Γ → Prop) : ℝ≥0∞ :=
  (lawWith (rom Γ).answer (J.run C) fun _ => none).toOuterMeasure
    {r | ∃ g, (∀ z v, r.2 z = some v → g z = v) ∧ E (End.of g r.1 0) r.1.1.1}
/-- **An honest run rarely stops for a length.** -/
def Overlong : Prop := ∀ (Γ : Family) (J : Job Γ) (C : Finset (Party Γ)), Exactly Γ → J.Fit C → J.Deals →
  (∀ d ∈ Γ.deal.support, AllPass Γ.row d.swap) →
  J.chance C (End.Stuck J) ≤ ((Γ.row.T + 1) * Γ.row.T * (Γ.row.T + J.L.blocks + J.L.blocks * J.L.size) : ℕ) * 2⁻¹ ^ 51

/-- **The coin alone in the window**, on all sixteen rows. -/
def AllWindows : Prop := ∀ ρ ∈ rows, let x := Coin.rho ^ ρ.v0 - Coin.rho ^ ρ.v1
  (ρ.coinLaw.toOuterMeasure {e | ρ.InWindow e}).toReal ∈ Set.Icc ((1 - Coin.eps) * x) ((1 + Coin.eps) * x)
/-- **The coin alone passes the window of the first row** with a chance between 0.34 and 0.35. -/
def FirstWindow : Prop := ∀ ρ ∈ rows.head?, (ρ.coinLaw.toOuterMeasure {e | ρ.InWindow e}).toReal ∈ Set.Icc 0.34 0.35
end Pingo.Honest
