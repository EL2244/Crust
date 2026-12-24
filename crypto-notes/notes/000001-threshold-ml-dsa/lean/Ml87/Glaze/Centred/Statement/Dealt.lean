import Ml87.Glaze.Centred.Statement.Offered
import Ml87.Glaze.Centred.Statement.List
import Ml87.Glaze.Centred.Game.Statement.Series
-- A copy of `Glaze.Centred.Statement.Dealt` at the constants of ML-DSA-87.
/-! # The centred row: Theorem N, for a dealt key

One game holds the steps of `Statement/Names`, a dealer that reads its draws from seeds, and draws of the signers by programs in fixed point. The coins are ideal (`OverCoins`) or come from the
lattice engine on real messages (`OnMessages`). The adversary has honest parties install any strings as files at any time, and for each pool it chooses any listed set, row and installed file,
or a listed plain row. It is classical, corruption is static, and it wins with a valid signature on a message that no honest party approved. A command to move the key, which the parties refuse, makes it count as lost, and no forgery counts after it. `Closed` and `InNumbers` fix the list, the key check in
integers, the steering, the programs and the sampler of heavy draws.

All that `Game/Statement/All` and `Statement/Names` keep ideal stays ideal. The dealer hands out pieces and estimates, or their seeds, and parties form their rests, where the specification hands out
entries alone. The cut is free, and the solvers run it. `Row.cut` is one cut. `R` is the inverse of the chance that a deal passes the check. Section 4 of
proofs/glaze-centred.md measures it at `T = N` and fits it at `T < N`, and no claim bounds it. The end problems are SelfTargetMSIS
of ML-DSA-87 with two calls of the hash, and MLWE at the widths of the key, 1 and 0.663 or 1 and 1, if `T = N`, or on a grid near them if `T < N`. This MLWE is narrower than the instance of ML-DSA-87, so no bound reaches category 5, and no security level is claimed.
The loss on the lattice terms is 0.5 bit beside `log₂ R`, for all lists and corrupt sets, and at `T < N` the step to the grid adds up to 0.02 bit inside
`hardness`. With the factor 1.0003 and the term `2⁻¹⁹⁹` of `InNumbers` this is under 0.54 bit in all, read at `2⁻¹⁹²` or more. Theorem N of
proofs/glaze-centred.md has under 0.5 bit for `T - 1` corrupt parties, and under 0.46 bit on a list of centred rows. Work is not counted. A solver draws about
`2³³` entries for a call of `G`
and makes a deal for a call under a seed of the dealer, so the lattice terms have content only under about `2¹⁵⁹` and `2¹⁵⁰` such calls, less `log₂ R` bits, if `2¹⁹²` steps are the yardstick. It runs 4,096 steerings for an install. -/
noncomputable section
namespace Glaze.Game.Dealt
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine Named
open Finset hiding image
open Generated
variable {Γ : Setting} (D : Draws Γ.Δ Γ.R) (oneKey : Bool) (d : ℕ)

/-- The dealer of `Game/Statement/Seeded`, with at most `d` deals. -/
def dealer : Code₄ Γ.ρ ((types Γ).Pub × (Party Γ.ρ → (scheme₇ D).State × SeedList Γ.ρ) × Ideal Γ) :=
  (fun x => (x.1, fun i => ((signing D).load (x.2.1 i).1, (x.2.1 i).2), x.2.2)) <$> setup₄ Γ oneKey d
/-- **Glaze with a list, files and names**, over ideal coins. -/
abbrev protocol : Above Γ where
  ν | .inl z => laws₇ z | .inr z => z.law
  S := reseeded (scheme₇ D) (dealer D oneKey d)
  setup := (reseeded (scheme₇ D) (dealer D oneKey d)).setup
  step := (reseeded (scheme₇ D) (dealer D oneKey d)).step
def model (n : Numbers) (Qr : ℕ) : Model (protocol D oneKey d).scheme := sameModel (S := scheme₇ D) (model₇ D n.Qa n.Qs Qr)
variable {D oneKey d} (C : Finset (Party Γ.ρ)) (n : Numbers) (Qr : ℕ)
/-- The adversary of the game with an ideal dealer, as `Game.unseeded`. -/
def unseeded {α : Type} (A : Adversary (protocol D oneKey d).scheme α) : Adversary (scheme₇ D) α := fun (pub, st) => do
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve (passing (setup := dealer D oneKey d) Ora₄.law)
    (written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ (·.1.1.1.1.2.2.key)) s κ)
/-- The key-only forger: seeds, names and programs give way, and then the simulators of `Unforgeable` run. -/
def forging (U : PieceSet Γ.ρ) (j) (A : Adversary (protocol D oneKey d).scheme (Forgery (types Γ))) :=
  solver C n.unnamed Qr U j (D.recast (unnamed C n.Qa n.Qs Qr (unseeded C A)))
/-- The bound around the advantages `x` at the end, for programs with the bound `e` on their centres. -/
def bound (d : ℕ) (e x : ℝ) : ℝ :=
  seedLoss n d Γ.ρ.N + nameLoss n + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (n.unnamed.inPrint Qr x)

/-- **Seeds cost only their guesses.** -/
def Seeds : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) oneKey d C (n : Numbers) Qr (A : Adversary (protocol D oneKey d).scheme _),
  Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → Moves n.q n.qM A →
  OnEngine.advantage (model D oneKey d n Qr) C A ≤ OnEngine.advantage (P := above D) (model₇ D n.Qa n.Qs Qr) C (unseeded C A) + seedLoss n d Γ.ρ.N ∧
  Moves (P := above D) n.q n.qM (unseeded C A)
/-- **Theorem N over ideal coins**, for all rules of steering, sound dealers and programs that meet the table of precisions. -/
def OverCoins : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) e oneKey d C (n : Numbers) Qr (U : PieceSet Γ.ρ) j (A : Adversary (protocol P.draws oneKey d).scheme _),
  Γ.Specified n.unnamed → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → C ⊆ U.1 → Moves n.q n.qM A → n.unnamed.total ≤ 2 ^ 180 → let B := forging C n Qr U j A
  OnEngine.advantage (model P.draws oneKey d n Qr) C A ≤ bound C n Qr d e (hardness U B) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.unnamed.total + 2 ^ 22 * n.Qa)
/-- **Theorem N on the engine with real messages**, for `r` runs of the engine, `m` messages to its honest parties and `q` calls of `G`. -/
def OnMessages : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) e oneKey d C R (n : Numbers) Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r (U : PieceSet Γ.ρ) j
  (A : OnWire.Attacker (model P.draws oneKey d n Qr) Φ) m q,
  Γ.Specified n.unnamed → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.unnamed.total ≤ 2 ^ 180 → let B := forging C n Qr U j (OnWire.reduce r A)
  OnWire.forgery r A ≤ OnWire.total r A m q (bound C n Qr d e (hardness U B)) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.unnamed.total + 2 ^ 22 * n.Qa)

/-! ## All choices made -/
/-- The proved figures, a loop of `2¹⁶ - 2` rounds, and the counts. -/
def _root_.Glaze.Game.Numbers.proved (R : ℝ) (Qa Qs q qM : ℕ) : Numbers :=
  ⟨R, 1 + 0.23 / 2 ^ 72, 2⁻¹ ^ 212, 2⁻¹ ^ 169, 2⁻¹ ^ 185, 5975, Qa, Qs, 2 ^ 16 - 2, q, qM, 2⁻¹ ^ 272⟩
/-- A claim for each class, list that passes CheckList, cut, and starting values of the programs with 21 bits, with the draws of the code. -/
def AtLists (claim : ∀ (Γ : Setting) (_ : Draws Γ.Δ Γ.R), Prop) : Prop := ∀ reciprocal root, Starts reciprocal root → ∀ ρ ∈ rows, ∀ L : Listing ρ, L.Checks →
  ∀ cut, claim (L.setting cut) ((L.dealer cut).code reciprocal root).draws
/-- **Theorem N with all choices made.** Here `1/R` is the chance that a deal passes KeyCheck on all rests. -/
def Closed : Prop := AtLists fun Γ D => ∀ (R : ℝ) Qa Qs q₀ qM, let n := Numbers.proved R Qa Qs q₀ qM
  ((deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d}).toReal * R = 1 → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.unnamed.total ≤ 2 ^ 180 →
  ∀ oneKey d C cap Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (model D oneKey d n Qr) Φ) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM → let B := forging C n Qr U j (OnWire.reduce r A)
  OnWire.forgery r A ≤ OnWire.total r A m q (bound C n Qr d (2 ^ (-44.4 : ℝ)) (hardness U B)) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.unnamed.total + 2 ^ 22 * Qa)
open MoulinUnaided.EngineWire (naming guesses) in
/-- The advantages in the terms of the engine and its channels: `8192 + 262 r` against ring-LWE and module-LWE of the engine, one against the PRF under all keys and one against the hash.
Each bracket is a term less its part that is no advantage. -/
def engineAdvantages {P : Above Γ} {M : Model P.scheme} {C R} {Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)} (r : ℕ)
    (A : OnWire.Attacker M Φ) (m q : ℕ) : ℝ := let K := (draw (M := M)).after layout; let ν := naming OnWire.limits (setup Γ C R)
  (MoulinUnaided.Engine.Shared.trapdoorTerms ν (rules r) K (OnWire.compile A) - 128 * ν.cover.card / 2 ^ 294) +
    Moulin.Engine.factor r * (MoulinUnaided.Engine.Shared.hidingTerms ν (rules r) K (OnWire.compile A) - r * 2 ^ (-135 : ℝ)) +
    (OnWire.cost (rules r) ((rest C R M).after layout) A m q - guesses Φ m q)
/-- **The bound in numbers**, at `2¹²⁸` calls in all, `2⁷²` attempts and messages, `2⁶⁴` answered blocks, runs and first steps of pools, `2¹⁸⁰` calls of `G`, 256 deals, tags of 256 bits and `R ≤ 2`. -/
def InNumbers : Prop := AtLists fun Γ D => ∀ (R : ℝ) Qa Qs q₀ qM, let n := Numbers.proved R Qa Qs q₀ qM
  ((deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d}).toReal * R = 1 → R ≤ 2 → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.unnamed.total ≤ 2 ^ 128 →
  ∀ oneKey C cap Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C cap)) r (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (model D oneKey 256 n Qr) Φ) m q,
  C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 →
  OnWire.forgery r A ≤ 2⁻¹ ^ 63 + engineAdvantages r A m q +
    1.0003 * (2 ^ (0.5 : ℝ) * R * max (2⁻¹ ^ 192) (hardness U (forging C n Qr U j (OnWire.reduce r A)) + 2⁻¹ ^ 199))

end Glaze.Game.Dealt
