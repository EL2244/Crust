import Ml87.Glaze.Joined.Statement.Whole
import Ml87.Glaze.Joined.Statement.Seeds
import Ml87.Glaze.Joined.Statement.Early
import Ml87.Glaze.Joined.Statement.Heavy
-- A copy of `Glaze.Joined.Statement.Dealt` at the constants of ML-DSA-87.
/-! # The joined form under a dealt key: Theorem A over the ideal session

One game holds the protocol with its argument, parties that install files and name them, and a dealer that reads its draws from seeds. The adversary is the network and the coordinator, calls all oracles and corrupts
fewer than `T` parties at the start. It has parties install any strings as files, and it wins with a signature that the stock verifier of ML-DSA-87 accepts on a message that no honest party approved. `ToBoard` takes
this game to the one over the board, over any session that deals at List. `OverSession` ends it over the ideal session, `Closed` fixes list, key check and rotation, and `InNumbers` sums the terms at caps on all counts.

**Still ideal.** The session (`early`): the terms of Theorem A in proofs/glaze-joined.md for the engine, its channels and its trapdoors (`Adv_MPC` and `η`) are
in no claim here. It gives the network less than the engine's
functionality does, since shares are named before the values are drawn and links are not picked, so the engine's theorem does not realize it: `Statement/Secure` has the claims on the engine. Hashes are random oracles on typed inputs, with classical calls.
The private draws of honest parties are exact and have no seeds, and the hedge is outside. A trusted dealer deals one key, delivers in secret and erases. Steps run whole on the latest state. One command to move the key,
to one honest party with nobody corrupt, makes the key count as lost, though the party refuses it. `Statement/Refused` has the same bounds with no such loss.
**Against proofs/glaze-joined.md.** The cap on attempts counts requests, refused ones too. The figures are those of `Statement/Figures`, the order is 5,975, and
the loop has `2²⁴ - 2` rounds with no measured share. At the caps the attempts cost `2^-85.8`, where that file prints `2^-89.6`. The step to the grid stands
inside `hardness`, at 0.02 bit, or at half a bit on the narrower key (`GridCost`). With it the loss beside `log₂ R` is 0.55 or 1.03 bits. The bounds do not
reach category 5 (`Main`).
**The rate `R`** is free. `TestsMet` shows some finite rate, and the 0.03 bit of that file is an estimate by sampling, so the terms have content only as far as
that estimate holds. The cut and the further test are free too. The
chance `(1 - 1/R)^d` that no deal passes is 1 at `d = 0`, and at `R = 1.021` it needs `d ≥ 12` to fall under `2⁻⁶⁴`. `InNumbers` is no figure for the protocol as built, which runs on the engine (`Statement/Secure`).
**Work** is not counted, but for the solver's calls of the hash. `Statement/Whole` says what the solver does below the board. Above it, it extracts for each party, member and block, runs the installs, and answers a
call of the dealer's oracles `stream` or `whole` with up to `2^41.9` steps, which passes `2¹⁹²` from about `2¹⁵⁰` calls on. It may make `2³⁴ Qa` calls whatever `q` is. `OverSession` leaves rules, heavy draws, cut and
shape free. `Closed` writes rules, shape and heavy draws, with the sampler of `Statement/Heavy` at `2¹⁹` rounds, which keeps two draws with no program. The cut stays free, and the solver runs it. -/
noncomputable section
namespace Glaze.Game.Joined
open Common hiding Vec
open Common.Threshold Common.KeyOnly JointTest
open Finset hiding image
variable {Γ : Setting} {S : Session Γ} {α : Type}

/-- The protocol of `Statement/Extract`, as a protocol under the layer of names. -/
abbrev argued (Γ : Setting) (S : Session Γ) : Below Γ where
  RO := Typed₃ Γ
  ν | .inl (.inl z) => z.law | .inl (.inr z) => z.law | .inr z => z.law
  In := In₃ Γ
  Out := Said₃ Γ
  State := State₂ Γ × Kept
  Shared := S.State
  Ask := S.Net ⊕ Run Γ
  Ans := S.Ans₃
  setup := (scheme₃ Γ S).setup
  step := (scheme₃ Γ S).step
  ideal := (scheme₃ Γ S).ideal
  list id T B := (.list id T B, fun _ => none)
  listed x := match x.1 with | .list id _ B => some (id, B) | _ => none
  answer x := match x.1 with | .answer id b .. => some (id, b) | _ => none
  responds y := ∃ z, y.1 = .inner (.response z)
  refused := (.inner .refused, none)
  reads _ _ _ := ⟨rfl, rfl⟩
/-- It starts from the dealt key, with no pool and no file. -/
def begins (Γ : Setting) (S : Session Γ) : Begins (scheme₇ (argued Γ S)) where
  load s := (((s, fun _ => none), 0, fun _ => none), s.1.1, fun _ => none)
  key s := s.1.1.1.2.2.key
  first := S.start
  setup := rfl
  loads _ := rfl
/-- **The joined form**, where the dealer makes at most `d` deals. -/
abbrev protocol (Γ : Setting) (S : Session Γ) (oneKey : Bool) (d : ℕ) := (begins Γ S).seeded oneKey d
variable {oneKey : Bool} {d : ℕ} (n : Numbers) (C : Finset (Party Γ.ρ))
/-- **The chance of a forgery.** -/
def forgery (A : Adversary (protocol Γ S oneKey d) (Forgery (types Γ))) : ℝ :=
  seededAdvantage (model₇ (argued Γ S) n.Qa n.Qs) (.random (laws₇ (argued Γ S))) C A
/-- The adversary over the board, with an ideal dealer and files that it names. -/
def lowered (A : Adversary (protocol Γ S oneKey d) α) : Adversary (scheme₂ Γ realTest S) α := extracting C n.Qa n.Qs (unnamed C n.Qa n.Qs (unseeded C A))
/-- What seeds, names and the argument cost. -/
def upperLoss (d N : ℕ) : ℝ := seedLoss n d N + nameLoss n + proofLoss n.unnamed N

/-- **The caps agree.** The model under the layer of names is that of `Statement/Extract`. -/
def SameCaps : Prop := ∀ (Γ : Setting) (S : Session Γ) n C A, (argued Γ S).advantage n C A = advantage₃ n C A
/-- **From the protocol to the board**, over each session that deals at List and keeps one order under a name. -/
def ToBoard : Prop := ∀ (Γ : Setting) (S : Session Γ) oneKey d (n : Numbers) C (A : Adversary (protocol Γ S oneKey d) (Forgery (types Γ))),
  Γ.OnLines → Γ.Sound n.R → Γ.R.NearHaar → S.late = false → S.OneOrder → #C < Γ.ρ.T → Moves n A →
  forgery n C A ≤ advantage₂ n C (lowered n C A) + upperLoss n d Γ.ρ.N ∧ Counted₂ n.unnamed.extracted (lowered n C A)

/-! ## Over the ideal session -/
/-- One count for the oracle calls of the adversary, the honest parties and the simulators. The tries of the honest work and the calls of the pick loop are outside it. -/
def Numbers.total : ℕ := n.q + 2 ^ 23 * (n.qM + 1) + 2 ^ 21 * n.Qa
/-- The bound in the form of proofs/glaze-joined.md, where `x` is the sum of the lattice advantages under the price of the step to the grid (`hardness`). -/
def Numbers.inPrint (x : ℝ) : ℝ := let Q : ℝ := n.total
  Q / 2 ^ (192.5 : ℝ) + n.Qa / 2 ^ (157.8 : ℝ) + 2 ^ (0.528 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + n.Qa * n.spill + (Q + 2 ^ 114) ^ 2 / 2 ^ 513)
/-- The key-only forger. -/
def solverOver (U : PieceSet Γ.ρ) (j : Party Γ.ρ) (A : Adversary (protocol Γ (early Γ) oneKey d) (Forgery (types Γ))) : Deal Γ.ρ → Public → P (Bytes × Sig) :=
  solver n.unnamed.extracted.delayed C U j (delay C (lowered n C A))
/-- **Theorem A over the ideal session.** The corrupt parties `C` lie in a set `U` of `T - 1` parties, and the solver makes at most `2³⁴ Qa` hash calls beside the total. -/
def OverSession : Prop := ∀ (Γ : Setting) oneKey d (n : Numbers) C (U : PieceSet Γ.ρ) j (A : Adversary (protocol Γ (early Γ) oneKey d) (Forgery (types Γ))),
  Γ.Specified n → C ⊆ U.1 → Moves n A → n.total ≤ 2 ^ 180 → let B := solverOver n C U j A
  forgery n C A ≤ seedLoss n d Γ.ρ.N + n.inPrint (hardness U B) ∧ ∀ o k, Law.Calls (fun _ => true) (B o k) (n.total + 2 ^ 34 * n.Qa)
/-- The figures of the proof, for the rate `R` of the key check and the given counts. -/
def Numbers.proved (R : ℝ) (Qa Qs q qM : ℕ) : Numbers :=
  { R, Z := 1 + 0.305 / 2 ^ 72, tail := 2⁻¹ ^ 191, fail := 2⁻¹ ^ 161, rare := 2⁻¹ ^ 195, α := 5975, Qa, Qs, L := 2 ^ 24 - 2, q, qM, spill := 2⁻¹ ^ 272 }
/-- The setting of a list, with the sampler of heavy draws at `2¹⁹` rounds. -/
abbrev Listing.written {ρ : Row} (L : Listing ρ) (cut : Cut ρ) (more : Deal ρ → Prop) : Setting := L.setting cut more fun t => Heavy.sampler (lineAt ρ t) (2 ^ 19)
/-- A claim for the setting of a list: a list that passes CheckList, the key check in integers with any further test, and the rotation and the steering of the specifications. No premise is left
but the rate `R` of the dealer's check and the caps. -/
def ForLists (cap : ℕ) (claim : ∀ (_ : Numbers) (_d _N : ℕ) (_win _x : ℝ), Prop) : Prop := ∀ ρ ∈ keys, ∀ L : Listing ρ, L.Checks → ∀ cut more,
  let Γ := L.written cut more
  ∀ oneKey d (R : ℝ) Qa Qs q qM C (U : PieceSet ρ) j (A : Adversary (protocol Γ (early Γ) oneKey d) _), let n := Numbers.proved R Qa Qs q qM
  ((deal ρ).toOuterMeasure {x | Γ.Δ.pass x}).toReal * R = 1 → C ⊆ U.1 → Moves n A → Qa ≤ 2 ^ 72 → Qs ≤ 2 ^ 64 → n.total ≤ cap →
  claim n d ρ.N (forgery n C A) (hardness U (solverOver n C U j A))
/-- **The same for the setting of a list.** -/
def Closed : Prop := ForLists (2 ^ 180) fun n d N win x => win ≤ seedLoss n d N + n.inPrint x
/-- **The same in numbers**, for at most `2¹²⁸` calls in all and at most `2¹⁰⁰` deals. The third term is the chance that no deal passes. -/
def InNumbers : Prop := ForLists (2 ^ 128) fun n d _ win x => d ≤ 2 ^ 100 →
  win ≤ 1 / 2 ^ 64 + n.R / 2 ^ 127 + (1 - 1 / n.R) ^ d + 2 ^ (0.528 : ℝ) * n.R * max (2⁻¹ ^ 192) (x + 2⁻¹ ^ 199)

end Glaze.Game.Joined
