import ExactSeeds.Joined.Statement.Part
/-! # The signer on the engine: runs in turn on one batch

After one batch the coordinator asks for runs in turn, each on the next `m` attempts and the next `g` gates, up to the first signature. It also
plays the corrupt parties, as in `Statement.Beside`, and there may be none. With `m = g = 1` this is the schedule of one attempt at a time.

**Limits.** One batch gives one signature on one message. Each run takes new gates and, if the profile has one, a new round of approval. The specification lets a later
run take a gate that an earlier run has not spent, name an earlier round of approval, and use kept parts that a later batch carries, and
the priced schedules do so. So `t` runs of one attempt need `t` gates, and `Completes.Rates` shows the bound for such runs on fewer gates. The parties have no
rule of one run in work. The coordinator sends the reply that closes a run before the next start, where the specification sends the start
in its place, and it does not verify its output. It does not skip an attempt with no output: this run is refused, the later ones are
started under wrong numbers and never closed, and the loss pays for this case in full. The batches of the instances have larger stocks
than the specification's, at which this term is far larger (computed, not claimed). The loss also pays for the coins of all rounds, and not only of those with a
level. The limits of `Statement.Part` on models stand. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
open Shares.Engine (Mem)
open Completes (gated rate)
open LowerBounds.Exact (fixedHash)
open scoped BigOperators

namespace Setup
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session) (m g : ℕ)
  (book : G.H → J.Book) (d : G.Dg)
/-- The request for run `n`: the `m` attempts from `n m` on, and the `g` gates from `n g` on. -/
def Session.turn (n : ℕ) : RunReq Γ.N :=
  ⟨x.msg, x.O, x.S, (List.range m).map fun i => (0, n * m + i), (List.range g).map fun i => (0, n * g + i), false⟩
/-- `Session.stepsBeside` for run `n` of each party. -/
def Session.stepsTurn (n : ℕ) : ℕ → G.Sight → G.Sent → J.Caller (Option Sig)
  | 0, _, _ => pure none
  | left + 1, u, y =>
    match u.step pk.2 with
    | .stop => pure none
    | .release a => pure (some (assemble pk.1.2 pk.2 (u.seen a).tops (u.seen a).ct (u.seen a).c
        fun i => y.1.on a (.plain .long (.release i))))
    | _ => do
      let o ← toAll (u.req.O \ C) fun v => .reply v n y.1 (if u.check pk.2 = none then none else some (y.2 v))
      let ch ← Protocol.challenges Γ (fun z => pure (H z)) pk u.req (u.view ++ [u.said pk.2 y.1])
      let v := u.next pk.2 y.1 ch (← call (R := J.Answers) (.inl (.inr (.chain (u.round + 1) u.g y.1))))
      stepsTurn n left v (x.gatherBeside C pk book v o)
/-- Run `n`, after a batch with the last digest `d`. The coordinator allows it at most `8 + m (levels + 7)` rounds of replies. -/
def Session.runTurn (n : ℕ) : J.Caller (Option Sig) := do
  let r := x.turn m g n
  let mem : G.Mem noRule := { Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some d }
  let o ← toAll (x.O \ C) (.run · (mem.naming r))
  if ∃ j ∈ x.O \ C, o j = .refused then pure none else do
    let u := mem.first r (← call (R := J.Answers) (.inl (.inr (.name (mem.naming r)))))
    let o ← if Γ.approval then toAll (x.O \ C) fun v => .approved v n (∑ j ∈ x.S.erase v,
        if j ∈ C then x.streams.mac u.g j v else match o j with | .macs y => y v | _ => 0) else pure o
    x.stepsTurn H C pk book n (8 + r.attempts.length * (G.levels u.one + 7)) u (x.gatherBeside C pk book u o)
/-- At most `left` runs from run `n` on, up to the first signature. -/
def Session.turns : ℕ → ℕ → J.Caller (Option Sig)
  | 0, _ => pure none
  | left + 1, n => do (← x.runTurn H C pk m g book d n).elim (turns left (n + 1)) fun σ => pure (some σ)
/-- One batch, and at most `t` runs in turn. -/
def Session.signInTurn (t : ℕ) (lead : G.H) (salt : J.E.H → J.E.Dg) : J.Caller (Option Sig) := do
  match ← x.prepareBeside C lead salt with
  | some book => x.turns H C pk m g book ((book lead).out.elim (Classical.arbitrary _) (J.digest ·.digest)) t 0
  | none => pure none
/-- The session fits as if no holder were corrupt, its batch holds the attempts and gates of `t` runs, and each run keeps to the cap. -/
structure Session.Turns (k m g t : ℕ) : Prop extends x.Lays ∅ k where
  sizes : (0 < m ∧ t * m ≤ k ∧ m ≤ G.most) ∧ (0 < g ∧ t * g ≤ x.y.r.gates ∧ g ≤ G.most) ∧ 0 < t ∧ t * m ≤ 2 ^ 16 ∧ t * g ≤ 2 ^ 16
/-- The three terms at the counts `n`, a written bound on the chance that the coin of a level meets a node in the batch, the chance that one of the attempts gives
no output, which `Session.loss` leaves out, and a written bound on the chance that a coin meets a node in some round of `t` runs. -/
def Session.turnsLoss (n : Counts) (m t k' : ℕ) : ℝ :=
  J.term n k' + (Prep.Design.program x.y).nodeChance.toReal + short x.y (t * m) +
    (t * (7 + m * (G.levels (m == 1) + 7)) : ℕ) * (15 / Fintype.card (G.K .two) + 15 / Fintype.card (G.K .short))
end Setup

/-- **Honest parties sign in turns.** The result is the first signature among `t` loops on `m` attempts and `g` gates, within the loss. -/
def SignsInTurn : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat)
    (s : Pair) (x : J.Session) (lead : G.H) (salt : J.E.H → J.E.Dg) (k m g t k' : ℕ) (n : Counts), J.Fits a.2 C k' → G.Fits C k' →
    x.Turns k m g t → size s.1 ≤ 4 → size s.2 ≤ 4 → Setup.Keeps (x.signInTurn H C (a, image a.2 s) m g t lead salt) n →
  statDist (Setup.outcome H C a s (x.signInTurn H C (a, image a.2 s) m g t lead salt))
    (Completes.expected H a s x.msg fun mu => firstSome (gated (fixedHash H) Γ.σ a.2 s mu m g) t) ≤ x.turnsLoss n m t k'
/-- **A signature comes out in turns at the cap.** There is a matrix that meets the premise on its terms such that each set of at most four
corrupt holders among nine, all online and following the code, has a set-up at the cap 16. One batch of 32 attempts and at most `t` runs on `m`
attempts and `g` gates each keep to counts within the caps, at which the loss is under `2⁻⁶³`, and give a signature at the rate for `p = 0.176`,
for every hash and message and each short key with `s₁ = 0`. `Completes.Rates` has numbers. -/
def CanSignInTurn : Prop := ∃ (Γ : Profile) (A : Mat), Further.Regular Γ.setting.B A ∧ ∀ C : Finset (Fin Γ.N), #C ≤ 4 →
  ∃ (G : Engine Γ) (J : Setup Γ G), J.AtCap A C ∧ ∀ msg, ∃ x : J.Session, x.msg = msg ∧ C ⊆ x.O ∧
    ∀ m g t, 1 ≤ g → g ≤ m → m ≤ 16 → 1 ≤ t → t * m ≤ 32 → x.Turns 32 m g t ∧
      (∀ H pk lead salt, ∃ n : Counts, Setup.Keeps (x.signInTurn H C pk m g t lead salt) n ∧ n.Capped J ∧
        x.turnsLoss n m t (q ^ 11) < 1 / 2 ^ 63) ∧
      ∀ (H : Bytes → Out) (rho : Rho) (s : Pair) lead salt, s.1 = 0 → size s.2 ≤ 4 →
        rate 0.176 m g t ≤ x.gets H C (rho, A) s (x.signInTurn H C ((rho, A), image A s) m g t lead salt)
end ExactSeeds.Joined
