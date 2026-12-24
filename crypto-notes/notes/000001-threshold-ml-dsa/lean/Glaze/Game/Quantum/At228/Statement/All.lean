import Glaze.Game.Quantum.At228.Statement.EngineWire
import Glaze.Game.Quantum.At228.Statement.Fixed

/-! # Glaze on the engine, with seeds and samplers, at 228 bits

Each declaration is the one of the same name in `Glaze/Game/Statement/All`, at the parameters for 228 bits that `At228/Main` lists. All other names are those of that file, and its remarks on the model, on what stays ideal and on cost hold here. `Statement/Parted` has no form at this set. So each solver draws about `2³³` entries for a call of `G`, and the lattice terms have content only at fewer calls of `G` than the cap, under about `2¹⁶⁰` by estimate. -/
namespace Glaze.Game.At228.OnEngine
export Glaze.Game.OnEngine (Above Moves setup)
end Glaze.Game.At228.OnEngine
noncomputable section
namespace Glaze.Game.At228.All
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
variable {Γ : Setting} (D : Draws Γ.ρ Γ.R) (oneKey : Bool) (d : ℕ)

/-- The dealer of `Statement/Seeded`, with at most `d` deals. Each party starts with no drawn value. -/
def dealer : Code₄ Γ.ρ ((types Γ).Pub × (Party Γ.ρ → (Draws.scheme D).State × SeedList Γ.ρ) × Ideal Γ) :=
  (fun x => (x.1, fun i => (((x.2.1 i).1, {}), (x.2.1 i).2), x.2.2)) <$> setup₄ Γ oneKey d
/-- Glaze over ideal coins, with this dealer and the draws `D`. -/
abbrev protocol : Above Γ where
  ν | .inl z => (glaze Γ).ν z | .inr z => z.law
  S := reseeded (Draws.scheme D) (dealer D oneKey d)
  setup := (reseeded (Draws.scheme D) (dealer D oneKey d)).setup
  step := (reseeded (Draws.scheme D) (dealer D oneKey d)).step
/-- The caps of `model₃`. -/
def model (n : Numbers) (Qr : ℕ) : Model (protocol D oneKey d).scheme := sameModel (S := (Draws.scheme D)) ((Draws.model D) n.Qa n.Qs Qr)
variable {D oneKey d}
/-- The adversary of the game with an ideal dealer, as `At228.unseeded`. -/
def unseeded (C : Finset (Party Γ.ρ)) {α : Type} (A : Adversary (protocol D oneKey d).scheme α) : Adversary (Draws.scheme D) α := fun (pub, st) => do
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve (passing (setup := dealer D oneKey d) Ora₄.law)
    (written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ (·.1.1.1.2.2.key)) s κ)

/-- **Seeds cost only their guesses**, also beside other draws. -/
def Seeds : Prop := ∀ (Γ : Setting) (D : Draws Γ.ρ Γ.R) oneKey d C (n : Numbers) Qr (A : Adversary (protocol D oneKey d).scheme _),
  Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → Moves n.q n.qM A →
  OnEngine.advantage (model D oneKey d n Qr) C A ≤ (Draws.advantage D) C n Qr (unseeded C A) + seedLoss n d Γ.ρ.N ∧ (Draws.Counted D) n (unseeded C A)
/-- A claim for all routines `P` that meet the table of precisions with the bound `e` on the centres, and all adversaries with `r` runs of the engine, `m`
messages to its honest parties (at most the cap `R` on tosses) and `q` calls of `G`. `B` is the forger over ideal coins, an ideal dealer and exact draws, and
`Bound x` puts the terms of the engine and its channels, the loss for seeds, and the samplers' term, factor and power around `x`. -/
def Joining (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_Qr : ℕ) (_B : Adversary (scheme₃ Γ) (Forgery (types Γ)))
    (_Bound : ℝ → Prop), Prop) : Prop :=
  ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e oneKey d C R (n : Numbers) Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
    (A : OnWire.Attacker (model P.draws oneKey d n Qr) Φ) m q, Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
    MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM → claim Γ C n Qr ((Draws.recast P.draws) (unseeded C (OnWire.reduce r A))) fun x =>
      OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) x)
/-- **The three steps around each bound** on the chance over ideal coins. -/
def Around : Prop := Joining fun _ C n Qr B Bound => Counted₃ n B ∧ ∀ x, advantage₃ C n Qr B ≤ x → Bound x
/-- **Unforgeability**, around the bound in print. -/
def Secure : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) e oneKey d C R (n : Numbers) Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (model P.draws oneKey d n Qr) Φ) m q,
  Γ.Specified n → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 180 → let B := solver C n Qr U j ((Draws.recast P.draws) (unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N +
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (Numbers.inPrint n Qr (hardness U B))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)
/-- **At `T < N` the bound also ends at MLWE with continuous errors.** -/
def Continuous : Prop := Joining fun Γ C n Qr A Bound => ∀ (U : PieceSet Γ.ρ) j, Γ.Specified n → C ⊆ U.1 → n.total ≤ 2 ^ 180 → Γ.ρ.T < Γ.ρ.N →
  Bound (Numbers.inPrint n Qr (hardnessContinuous U (solver C n Qr U j A)))
/-- **The bound in print**, at the precision of Table 9 of proofs/glaze.md. -/
def Printed : Prop := ∀ (Γ : Setting) (P : Routine Γ.ρ Γ.R) oneKey d C R (n : Numbers) Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (model P.draws oneKey d n Qr) Φ) m q,
  Γ.Specified n → P.Meets (2⁻¹ ^ 44) → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM → n.total ≤ 2 ^ 180 →
  let B := solver C n Qr U j ((Draws.recast P.draws) (unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + (2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
    1.053 * (n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ) +
    2 ^ (0.56 : ℝ) * n.R * max (2⁻¹ ^ 192) (hardness U B + n.Qa * n.spill + (n.total + 2 ^ 102) ^ 2 / 2 ^ 513)))
/-- **The small terms** sum to under `2⁻⁶⁵`, at `2¹²⁸` calls, `2⁷²` attempts and messages, `2⁶⁴` runs and first steps of pools, `2¹⁸⁰` calls
of `G`, 256 deals and tags of 256 bits. These are the terms of `Printed` that are no advantages and stand outside the maximum. The argument gives `2⁻¹⁰¹` of this, and the terms for each run or pool lead. -/
def Figure : Prop := ∀ (G : Moulin.Engine.Setup) (Φ : MoulinUnaided.EngineWire.Suite G) (n : Numbers) (Qr r m q : ℕ), ∀ N ≤ 20, n.total ≤ 2 ^ 128 →
  n.Qa ≤ 2 ^ 72 → Qr ≤ 2 ^ 64 → r ≤ 2 ^ 64 → m ≤ 2 ^ 72 → q ≤ 2 ^ 180 → Fintype.card Φ.Tag = 2 ^ 256 → 1 ≤ n.R → n.R ≤ 2 →
  (128 * #(MoulinUnaided.EngineWire.naming OnWire.limits G).cover / 2 ^ 294 : ℝ) + Moulin.Engine.soundnessError r + MoulinUnaided.EngineWire.guesses Φ m q +
    Moulin.Engine.factor r * (r * 2 ^ (-135 : ℝ) + seedLoss n 256 N + 2⁻¹ ^ 219 + n.Qa / 2 ^ 204 +
      1.053 * (n.total / 2 ^ (229.1 : ℝ) + Qr / 2 ^ (130.7 : ℝ) + n.Qa / 2 ^ 162) ^ (1 - 1 / 16384 : ℝ)) ≤ 2⁻¹ ^ 65

end Glaze.Game.At228.All
