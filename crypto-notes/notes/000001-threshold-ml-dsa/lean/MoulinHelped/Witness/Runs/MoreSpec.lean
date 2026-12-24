import Moulin.Proof.Chain.WitSpec
import MoulinHelped.Witness.Runs.Spec
/-! # Sharper witnesses

WholeKey, WholeHand, KeyBeside and DealtTo: key generation and resharing give consistent keys, also beside a corrupt
party and at a party that is no dealer. Verifies: a session gives a signature that the verifier accepts, which counts
as a win only once the session is struck from the list. KeyWins: the key and each share count as wins. Judged:
decoding blames a corrupt party after a misfit. The matrices are 0 and H is constant, so the challenge is 0. Nothing
is said on how often a session signs. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness.More
open Classical Finset MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora)
variable {G : Setup}

/-- At the table g, the verdict on the win x at the state s is b. -/
def Gives (g : Oracles) (onMu : Bool) (x : Win) (s : State G) (b : Bool) : Prop := fixed g (adversaryWins onMu x s) = PMF.pure b
/-- The key's committee has an honest party, each honest party has reported the key, and the shares are consistent with
the secret key 0. -/
def Holds (g : Oracles) (s : State G) (key : KeyInfo) : Prop := (G.members key.committee \ G.corrupt).Nonempty ∧
  (∀ j ∈ G.members key.committee \ G.corrupt, (j, key) ∈ s.reports) ∧ s.Consistent (g (Ora.a key.rho)) key 0
/-- The run a has committed in the key generation that names the key. -/
def MadeBy (w : World G) (key : KeyInfo) (a : PrepRun G) : Prop :=
  a.transcript.task = .keygen key.committee ∧ a.result.isSome ∧ ∃ I ∈ a.transcript.sid, (w.committed.map (·.1))[key.runNo]? = some I
/-- Each honest party of the key's committee has such a run. -/
def Made (w : World G) (key : KeyInfo) : Prop := ∀ j ∈ G.members key.committee \ G.corrupt, ∃ a ∈ w.runs, a.party = j ∧ MadeBy w key a

/-- The first commit of a key generation at three honest parties is sound, and the key that each party then reports is
consistent. -/
def WholeKey : Prop := ∃ (G : Setup) (g : Oracles) (z y z' : Play G) (x : Move G) (ys : List (Move G)) (key : KeyInfo),
  G.Ok ∧ G.n = 3 ∧ G.corrupt = ∅ ∧ Reached g z ∧ Path Task.plan g z [x] y ∧ Path Task.plan g y ys z' ∧ z.1.committed = [] ∧ y.1.committed ≠ [] ∧
  (∃ a ∈ y.1.runs, MadeBy y.1 key a ∧ (a.transcript.task.plan.trace a.transcript).isSome ∧ y.1.Sound Task.plan a.transcript) ∧
  Made z'.1 key ∧ Holds g z'.2.1 key

/-- The sum of what the rounding parties told the coordinator in round 3 of the session of d. -/
def dy (w : World G) (d : Transcript G) (n : ℕ) : Fq :=
  ∑ i ∈ d.task.rounders, (w.peerRun d i).elim 0 fun a => a.log.reverse[2]?.elim 0 fun y => (y.2.toCoordinator n).2
/-- Party j has sent the six messages of the session d. Its shares of w lie on the polynomial cw, and its shares of z on
cz. -/
def Waved (s : State G) (d : Transcript G) (A : Mat) (img : ℕ → Vec 6 Fq) (cw cz : ℕ → Vals) (j : Party G) : Prop :=
  ∃ a ∈ s.runs, a.party = j ∧ a.transcript.task = d.task ∧ d.past <:+ a.transcript.past ∧ a.log.length = 6 ∧
    (∃ y ∈ a.log.reverse[1]?, y.1.step = .w A img ∧ y.2.toCoordinator = curve d.task.f cw (G.point j)) ∧
    ∃ y ∈ a.log.head?, y.2.toCoordinator = curve d.task.f cz (G.point j)
/-- A session on one attempt gives a signature that Verify accepts. The verdict refuses it as a forgery. -/
def Verifies : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (no : ℕ) (y : Party G × KeyInfo × Vals) (S : Finset (Party G))
  (K τ : ℕ) (d : Transcript G) (m mu : Bytes) (A : Mat) (img : ℕ → Vec 6 Fq) (cw cz : ℕ → Vals) (x : ℕ → Moulin.Fp) (p : Pick),
  let s := z.2.1; let key := y.2.1; let t : Task G := .batch S key K
  let σ : Sig := ⟨p.ct, fun k => (cz 0 k).2 + dy z.1 d (2816 * candidateOf t (d.reply 3) τ + k) + (rounded t x 0).1 k +
    Chain.shiftOf p.k k, fun _ => false⟩
  G.Ok ∧ Reached g z ∧ s.stored[no]? = some y ∧ t.Ok ∧ d.task = t ∧ (∃ r ∈ d.past.head?, r.request = ([τ], m)) ∧
  (key.keyNo, d, m, mu) ∈ s.sessions ∧ s.Signed d ∧ (∀ j ∈ S, Waved s d A img cw cz j) ∧
  (∀ j ∈ S, ∃ b ∈ z.1.peerRun d j, 3 ≤ b.log.length ∧ ∃ κ ∈ b.result, κ.revealed τ = some x) ∧
  fixed g (pickOffset t.row hash A mu (enc' 14 fun k => (cw 0 k).2 + img τ k)) = PMF.pure (some p) ∧
  ∀ onMu, Gives g onMu (.forged no m σ) s false ∧
    Gives g onMu (.forged no m σ) { s with sessions := s.sessions.filter (· ≠ (key.keyNo, d, m, mu)) } true

/-- A resharing moves the key from the parties S to committee ρ, and the shares are consistent on both sides. -/
def WholeHand : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (S : Finset (Party G)) (ρ no : ℕ),
  G.Ok ∧ Reached g z ∧ (Task.reshare S key ρ).Ok ∧ Holds g z.2.1 key ∧ Holds g z.2.1 { key with runNo := no, committee := ρ } ∧
  ∀ j ∈ (S ∪ G.members ρ) \ G.corrupt, ∃ a ∈ z.2.1.runs, a.party = j ∧ a.transcript.task = .reshare S key ρ ∧ a.own.1 = no

/-- Naming the key, or a party's share mod P or mod q, wins. -/
def KeyWins : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (no : ℕ) (j : Party G) (key : KeyInfo) (v : Vals),
  G.Ok ∧ Reached g z ∧ Holds g z.2.1 key ∧ z.2.1.stored[no]? = some (j, key, v) ∧ ∀ onMu,
    Gives g onMu (.key no 0) z.2.1 true ∧ Gives g onMu (.shareModP no (both fun k => (v k).1)) z.2.1 true ∧
    Gives g onMu (.shareModQ no fun k => (v k).2) z.2.1 true

/-- A key is made by a committee with one corrupt party. -/
def KeyBeside : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo),
  G.Ok ∧ Reached g z ∧ #(G.members key.committee ∩ G.corrupt) = 1 ∧ Made z.1 key ∧ Holds g z.2.1 key

/-- A party that does not deal holds the entry that an honest dealer sent to it. -/
def DealtTo : Prop := ∃ (G : Setup) (g : Oracles) (z : Play G) (key : KeyInfo) (i j : Party G), let t : Task G := .keygen key.committee
  G.Ok ∧ Reached g z ∧ Made z.1 key ∧ Holds g z.2.1 key ∧ i ∉ G.corrupt ∧ j ∉ G.corrupt ∧ j ∉ t.dealers ∧ t.Unseeded true i j ∧
  ∃ a ∈ z.1.runs, a.party = j ∧ MadeBy z.1 key a ∧ ∃ b ∈ z.1.peerRun a.transcript i, ∃ y ∈ b.log.reverse[1]?,
    y.2.deal true j ≠ 0 ∧ a.own.1.received true i = y.2.deal true j

/-- One set fails with a misfit alone, and the planner names a corrupt party. -/
def Judged : Prop := ∃ (G : Setup) (B : Cheaters G) (n : ℕ), G.Ok ∧ 0 < odds B n fun y => ∃ S x, y.2.2.1 = [(S, x)] ∧
  x.misfit.isSome ∧ x.blamed = [] ∧ x.disputes = [] ∧ x.silent = [] ∧ ∃ i ∈ G.corrupt, y.2.1.blamed = [i]

/-- All further witnesses over ideal channels. -/
def All : Prop := WholeKey ∧ Verifies ∧ WholeHand ∧ KeyWins ∧ KeyBeside ∧ DealtTo ∧ Judged
end MoulinHelped.Witness.More
