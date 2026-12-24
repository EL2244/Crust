import Ml87.Glaze.Centred.Game.Statement.EngineWire
import Ml87.Glaze.Centred.Game.Statement.Fixed
-- A copy of `Glaze.Centred.Game.Statement.All` at the constants of ML-DSA-87.
/-! # Glaze on the engine, with seeds and samplers

One game holds three steps away from `scheme₃`: the coins come from the lattice engine on real messages (`Statement/EngineWire`), the dealer
reads its draws from seeds (`Statement/Seeded`), and the three draws of a signer come from samplers in fixed point (`Statement/Fixed`). The
adversary is the network of both halves and calls all oracles, those of the deal among them. It is classical, corruption is static, and it
wins with a valid signature on a message that no honest party approved.

**Still ideal.** Glaze's hashes, the expansions of the deal and `G` are random oracles, and those for pieces and noises answer with exact Gaussian
draws. A trusted dealer deals one key, delivers in secret and erases, and only listed sets sign, at listed rows. Coins from the engine carry no file, so only orders with an empty file make a pool here. Masks and the words of the samplers
are uniform, with no seeds of blocks, and the number of tries is not shown. The engine's nonces, private coins, store of honest outputs, reference
string with the escrow matrices and keys of honest pairs are drawn apart from the deal, and the network names each pool. The specification derives
string, keys and names from the public key, the pair keys and the last digest (lemma F). The adversary names the pad of the key step, and openings
have no pads. Steps run whole on the latest state, parties form their rests again at each pool, and the argument is at 192 bits. The rows of
Table 9 on the key and on masks are outside. The headers of `Whole`, `Key` and the three files give the details.
**End problems.** SelfTargetMSIS of ML-DSA-87, in the form with two calls of the hash, and MLWE at the deviations 1 and 0.663, or 1 and 1, if `T = N`, or on a grid near them (`Statement/Grid`).
This MLWE is not the instance of ML-DSA-87. Beside them stand
`8192 + 262 r` advantages against ring-LWE and module-LWE of the engine (`2⁷²` at `r = 2⁶⁴`), one against the PRF and one against the hash of the channels.
**Free numbers.** The bound says nothing at `d = 0`, where three calls forge (`Witness/All`), at `n.Qa · n.spill ≥ 1`, or with short tags. At `n.R = 2` the
term for deals is `2^-d`. Plain heavy draws leave a bound over 0.3 at `2⁷²` attempts. `Centred/Statement/Dealt` fixes dealer, rotation and heavy
draws, and sums the terms at caps on all counts.
**Work** is not counted. The solvers for the lattice problems run the compiler and the engine's simulator, and those for the PRF and the hash run
the real game. Each draws about `2³³` entries for a call of `G`, so `2¹⁶¹` at `2¹²⁸` calls, and makes a deal for a call of `whole`. At 17 of 25 this is `2^33.8` draws and,
as written, `2^41.9` additions, which passes `2¹⁹²` from about `2¹⁵⁰` calls on. No count of a solver holds `q`. The solvers for the engine, the PRF and the hash also
run the dealer, whose check of all sets of 17 takes `2^56.3` additions (with zero terms skipped) for a deal there, and the samplers. These are programs only at written instances.
`Witness/WireSigns` shows that an honest run signs in this game with a positive chance, on each row, at exact draws, with the deal from one key and no
corrupt party. No rate is shown, and no run with samplers. -/
noncomputable section
namespace Glaze.Game.All
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest OnEngine
open Finset hiding image
variable {Γ : Setting} (D : Draws Γ.Δ Γ.R) (oneKey : Bool) (d : ℕ)

/-- The dealer of `Statement/Seeded`, with at most `d` deals. Each party starts with no drawn value. -/
def dealer : Code₄ Γ.ρ ((types Γ).Pub × (Party Γ.ρ → D.scheme.State × SeedList Γ.ρ) × Ideal Γ) :=
  (fun x => (x.1, fun i => (((x.2.1 i).1, {}), (x.2.1 i).2), x.2.2)) <$> setup₄ Γ oneKey d
/-- Glaze over ideal coins, with this dealer and the draws `D`. -/
abbrev protocol : Above Γ where
  ν | .inl z => (glaze Γ).ν z | .inr z => z.law
  S := reseeded D.scheme (dealer D oneKey d)
  setup := (reseeded D.scheme (dealer D oneKey d)).setup
  step := (reseeded D.scheme (dealer D oneKey d)).step
/-- The caps of `model₃`. -/
def model (n : Numbers) (Qr : ℕ) : Model (protocol D oneKey d).scheme := sameModel (S := D.scheme) (D.model n.Qa n.Qs Qr)
variable {D oneKey d}
/-- The adversary of the game with an ideal dealer, as `Game.unseeded`. -/
def unseeded (C : Finset (Party Γ.ρ)) {α : Type} (A : Adversary (protocol D oneKey d).scheme α) : Adversary D.scheme α := fun (pub, st) => do
  let s ← sample (Common.unif _); let κ ← sample (Common.unif _)
  Prod.fst <$> (A (pub, fun i => (st i).map (·, handed oneKey s i))).serve (passing (setup := dealer D oneKey d) Ora₄.law)
    (written oneKey C pub.1.1 (fun i => (st i).elim ⟨0, 0⟩ (·.1.1.1.2.2.key)) s κ)

/-- **Seeds cost only their guesses**, also beside other draws. -/
def Seeds : Prop := ∀ (Γ : Setting) (D : Draws Γ.Δ Γ.R) oneKey d C (n : Numbers) Qr (A : Adversary (protocol D oneKey d).scheme _),
  Γ.ρ ∈ rows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → Moves n.q n.qM A →
  OnEngine.advantage (model D oneKey d n Qr) C A ≤ D.advantage C n Qr (unseeded C A) + seedLoss n d Γ.ρ.N ∧ D.Counted n (unseeded C A)
/-- A claim for all routines `P` that meet the table of precisions with the bound `e` on the centres, and all adversaries with `r` runs of the engine, `m`
messages to its honest parties (at most the cap `R` on tosses) and `q` calls of `G`. `B` is the forger over ideal coins, an ideal dealer and exact draws, and
`Bound x` puts the terms of the engine and its channels, the loss for seeds, and the samplers' term, factor and power around `x`. -/
def Joining (claim : ∀ (Γ : Setting) (_ : Finset (Party Γ.ρ)) (_ : Numbers) (_Qr : ℕ) (_B : Adversary (scheme₃ Γ) (Forgery (types Γ)))
    (_Bound : ℝ → Prop), Prop) : Prop :=
  ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) e oneKey d C R (n : Numbers) Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
    (A : OnWire.Attacker (model P.draws oneKey d n Qr) Φ) m q, Γ.ρ ∈ rows → Γ.Δ.OnRows → Γ.Δ.Sound n.R → #C < Γ.ρ.T → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e →
    MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM → claim Γ C n Qr (P.draws.recast (unseeded C (OnWire.reduce r A))) fun x =>
      OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N + redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) x)
/-- **The three steps around each bound** on the chance over ideal coins. -/
def Around : Prop := Joining fun _ C n Qr B Bound => Counted₃ n B ∧ ∀ x, advantage₃ C n Qr B ≤ x → Bound x
/-- **Unforgeability**, around the bound in print. -/
def Secure : Prop := ∀ (Γ : Setting) (P : Routine Γ.Δ Γ.R) e oneKey d C R (n : Numbers) Qr (Φ : MoulinUnaided.EngineWire.Suite (setup Γ C R)) r
  (U : PieceSet Γ.ρ) j (A : OnWire.Attacker (model P.draws oneKey d n Qr) Φ) m q,
  Γ.Specified n → 0 ≤ e → e ≤ 2⁻¹ ^ 42 → P.Meets e → C ⊆ U.1 → MoulinUnaided.EngineWire.Bounded A m q → OnWire.Counted A n.q n.qM →
  n.total ≤ 2 ^ 180 → let B := solver C n Qr U j (P.draws.recast (unseeded C (OnWire.reduce r A)))
  OnWire.forgery r A ≤ OnWire.total r A m q (seedLoss n d Γ.ρ.N +
    redrawn (n.Qa * honest C) (2⁻¹ ^ 209) 16384 (price e) (n.inPrint Qr (hardness U B))) ∧
  ∀ o k, Law.Calls (fun _ => true) (B o k) (n.extracted.realized.calls + (64 * (n.L + 1) + 2) * n.Qa)

end Glaze.Game.All
