import ExactSeeds.Joined.Statement.Claims
import SeedEngine.Statement.Honest
/-! # The signer on the engine: honest parties sign

An honest coordinator drives the parties of `Statement.Parties` through one batch on the engine and one run on its outputs. It adds the
messages of each round, and it follows the chains of digests by its own calls of the oracles. All preparers are honest here. The
result is that of the standard's loop, in which a pass also fails if a part overflows its slots. If an attempt of the batch gives no
output, the parties refuse the run. `Statement.Beside` adds corrupt parties that follow the code, and
`Statement.Carries` adds a carried part and an earlier round of approval. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
open Shares.Engine (Mem Sight)
open SeedEngine.Setting (real)
open scoped BigOperators

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)
/-- The known streams and points, the order of the batch, the input that names it for each list of salts, the string for the reply
to a round, the online parties, the approvers and the message. -/
structure Session where
  (table : J.E.Table) (streams : G.Streams) (key : G.H → G.Wires) (y : J.D.Order) (name : (J.E.H → J.E.Dg) → J.E.Name)
  (write : ℕ → J.E.Msg → J.E.Str) (O S : Finset G.H) (msg : Bytes)
variable {J} (H : Bytes → Out) (pk : Online.Key) (x : J.Session)
/-- One ask for each member of `P`, in turn. -/
def toAll (P : Finset G.H) (y : G.H → J.Ask) : J.Caller (G.H → J.Answer) :=
  each Γ.N fun j => if j ∈ P then call (R := J.Answers) (.inr (y j)) else pure .refused
def Answer.engine : J.Answer → J.E.Sent | .batch m => m | _ => .stop
/-- The rounds of the batch from round `r + 1` on, with the newest digest `g` and the messages `o`, and then Verdict. The result is the last
digest. -/
def Session.rounds : ℕ → ℕ → J.E.Dg → (G.H → J.Answer) → J.Caller J.E.Dg
  | 0, _, g, o => (fun _ => g) <$> toAll (J.preparers x.y) fun v => .verdict v 0 (∑ j, (o j).engine.toward (J.holder v))
  | left + 1, r, g, o => do
    let e := x.write (r + 1) ((Prep.Design.program x.y).keep (r + 1) (∑ j, (o j).engine.msg))
    let y : J.E.Dg × J.E.Coins × J.E.Tail ← call (R := J.Answers) (.inl (.inl (.chain (r + 1) g e)))
    rounds left (r + 1) y.1 (← toAll (J.preparers x.y) (.round · 0 e))
/-- The batch: salts, the name, Join and the rounds. -/
def Session.batch : J.Caller J.E.Dg := do
  let P := J.preparers x.y
  let salts ← toAll P .draw
  let name := x.name fun j => match salts (J.holder.symm j) with | .salt g => g | _ => Classical.arbitrary _
  let rid : J.E.Dg ← call (R := J.Answers) (.inl (.inl (.name name)))
  let b ← toAll P (.start · name)
  let o ← toAll P fun v => .join v 0 (∑ j ∈ P.erase v, match b j with | .named _ m => m (J.holder v) | _ => 0)
  x.rounds (Prep.Design.program x.y).last 0 rid o
/-- The sum of the messages of a round of the run. -/
def gather (o : G.H → J.Answer) : G.Sent := ∑ j, match o j with | .sent y => y | _ => 0
/-- The rounds of the run, from the view `u` and the sum `y` of its messages. The number bounds the rounds, and a run that reaches it gives no signature. True
replies end a run before the bound that `Session.run` sets unless a coin meets a node (`Shares.Proof.Setup.course`). -/
def steps : ℕ → G.Sight → G.Sent → J.Caller (Option Sig)
  | 0, _, _ => pure none
  | left + 1, u, y =>
    match u.step pk.2 with
    | .stop => pure none
    | .release a => pure (some (assemble pk.1.2 pk.2 (u.seen a).tops (u.seen a).ct (u.seen a).c
        fun i => y.1.on a (.plain .long (.release i))))
    | _ => do
      let o ← toAll u.req.O fun v => .reply v 0 y.1 (if u.check pk.2 = none then none else some (y.2 v))
      let ch ← Protocol.challenges Γ (fun z => pure (H z)) pk u.req (u.view ++ [u.said pk.2 y.1])
      steps left (u.next pk.2 y.1 ch (← call (R := J.Answers) (.inl (.inr (.chain (u.round + 1) u.g y.1))))) (gather o)
/-- The known streams, the approval and the batch. -/
def Session.prepare : J.Caller J.E.Dg := do
  let _ ← call (R := J.Answers) (.inr (.fix (fun _ => x.table) x.streams x.key))
  let _ ← toAll x.S (.approve · x.msg)
  x.batch
/-- The request for a run on all attempts and gates of the batch. -/
def Session.request : RunReq Γ.N :=
  ⟨x.msg, x.O, x.S, (List.range x.y.r.attempts.length).map (0, ·), (List.range x.y.r.gates).map (0, ·), false⟩
/-- The run, after a batch with the last digest `g`. The coordinator allows at most `8 + k (levels + 7)` rounds of replies for `k` attempts. -/
def Session.run (g : J.E.Dg) : J.Caller (Option Sig) := do
  let r := x.request
  let m : G.Mem noRule := { Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some (J.digest g) }
  let o ← toAll x.O (.run · (m.naming r))
  if ∃ j ∈ x.O, o j = .refused then pure none else do
    let u := m.first r (← call (R := J.Answers) (.inl (.inr (.name (m.naming r)))))
    let o ← if Γ.approval then toAll x.O fun v => .approved v 0 (∑ j ∈ x.S.erase v, match o j with | .macs y => y v | _ => 0)
      else pure o
    steps H pk (8 + r.attempts.length * (G.levels u.one + 7)) u (gather o)
/-- One batch, and one run on its outputs. -/
def Session.sign : J.Caller (Option Sig) := x.prepare >>= x.run H pk
/-- The inputs name the order with any salts, replies to the rounds of the batch read as they were written, no place is packed, no
preparer is corrupt, the sets fit the profile, and the batch makes `k ≥ 1` attempts on new parts and at least as many gates, within a cap on a run of at most `2¹⁶`. -/
structure Session.Fits (C : Finset G.H) (k : ℕ) : Prop where
  parse : ∀ ν, ∃ z, J.X.parse (x.name ν) = some z ∧ (∀ j ∈ z.prog.targets, z.salt j = ν j) ∧
    J.π.get z.prog = some x.y ∧ J.online (x.name ν) = if Γ.fixed then some x.O else none
  read : ∀ r m, 1 ≤ r → r ≤ (Prep.Design.program x.y).last → (Prep.Design.program x.y).keep r m = m →
    J.X.read (Prep.Design.program x.y) r (x.write r m) = some m
  unpacked : ∀ p, x.y.frame.bundle p = none
  honest : Disjoint (J.preparers x.y) C
  sets : #(J.preparers x.y) = Γ.M ∧ x.O ⊆ J.preparers x.y ∧ #x.O = Γ.T ∧ x.S ⊆ x.O ∧ #x.S = Γ.approvers
  attempts : x.y.r.attempts = (List.range k).map (fun i => ((0, i), (0, i))) ∧ k ≤ x.y.r.kept ∧ k ≤ x.y.r.fresh
  sizes : 0 < k ∧ k ≤ x.y.r.gates ∧ x.y.r.gates ≤ G.most ∧ G.most ≤ 2 ^ 16
/-- The output of a coordinator, the pairs that were given and the signed messages. -/
def outcome (C : Finset G.H) (a : Rho × Mat) (s : Pair) (P : J.Caller (Option Sig)) : PMF Completes.Outcome :=
  ((real J.X).law (play H C a s P)).map fun r => (r.1, {y | r.2.Given H C a s y.1 y.2}, {m | r.2.Signed C m})
/-- The three terms at the counts `n`, and written bounds on the chances that the coin of a level meets a node in the batch and in `k` attempts. -/
def Session.loss (n : Counts) (k k' : ℕ) : ℝ :=
  J.term n k' + (Prep.Design.program x.y).nodeChance.toReal + k * G.nodeChance
/-- The chance, over uniform openings, that one of the first `k` attempts of an order gives no output. -/
def short (y : J.D.Order) (k : ℕ) : ℝ :=
  ((Batch.openings J.D.batch y.r).toOuterMeasure {o | ¬ ∀ i < k, o.Gives J.D.batch 0 y.r .low i}).toReal
end Setup
/-- The output is a signature on `msg` that the stock verifier accepts, the pair was given, and the message is signed. -/
def Delivered (H : Bytes → Out) (a : Rho × Mat) (s : Pair) (msg : Bytes) (o : Completes.Outcome) : Prop :=
  ∃ σ, o.1 = some σ ∧ (msg, σ) ∈ o.2.1 ∧ msg ∈ o.2.2 ∧ accepts (LowerBounds.Exact.fixedHash H) 55 (.of a (image a.2 s)) msg σ = pure True
/-- The chance of this event in one batch and one run. -/
def Setup.Session.delivers {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (x : J.Session) (H : Bytes → Out) (C : Finset G.H)
    (a : Rho × Mat) (s : Pair) : ℝ :=
  ((Setup.outcome H C a s (x.sign H (a, image a.2 s))).toOuterMeasure {o | Delivered H a s x.msg o}).toReal

/-- **Honest parties sign.** If all `k` attempts give output, which uniform openings decide, the result is that of `k` passes of the
standard's loop, and else there is none. The distance is at most the three terms at the counts of the coordinator, and written bounds on the chances
that the coin of a level meets a node. -/
def Signs : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (k k' : ℕ) (n : Counts), J.Fits a.2 C k' → G.Fits C k' → x.Fits C k → size s.1 ≤ 4 → size s.2 ≤ 4 →
    Setup.Keeps (x.sign H (a, image a.2 s)) n →
  statDist (Setup.outcome H C a s (x.sign H (a, image a.2 s))) (do
      let o ← Batch.openings J.D.batch x.y.r
      if ∀ i < k, o.Gives J.D.batch 0 x.y.r .low i then
        Completes.expected H a s x.msg fun mu => firstSome (Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu) k
      else pure (none, ∅, ∅)) ≤
    J.term n k' + (Prep.Design.program x.y).nodeChance.toReal + k * G.nodeChance
/-- **The stock verifier accepts** the output, and the game counts it as given, but for the same loss. -/
def Accepted : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (k k' : ℕ) (n : Counts), J.Fits a.2 C k' → G.Fits C k' → x.Fits C k → size s.1 ≤ 4 → size s.2 ≤ 4 →
    Setup.Keeps (x.sign H (a, image a.2 s)) n →
  ((Setup.outcome H C a s (x.sign H (a, image a.2 s))).toOuterMeasure {o | o.1 ≠ none ∧ ¬ Delivered H a s x.msg o}).toReal ≤
    x.loss n k k'
/-- **The rate.** A signature comes out at least as often as one stock pass signs, less the terms for overflows and for the matrix, the
chance that an attempt gives no output, and the loss. `Further.Often` bounds the chance of a stock pass from below. -/
def Releases : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (k k' : ℕ) (n : Counts) (mu : Bytes), J.Fits a.2 C k' → G.Fits C k' → x.Fits C k → size s.1 ≤ 4 → size s.2 ≤ 4 →
    Setup.Keeps (x.sign H (a, image a.2 s)) n → digest (LowerBounds.Exact.fixedHash H) (.of a (image a.2 s)) x.msg = pure mu →
  Further.chance H a.2 s mu - (0.195356 * Γ.σ.delta + wide Γ.setting.B a.2) - Setup.short x.y k - x.loss n k k' ≤
    x.delivers H C a s
/-- **A signature comes out.** At the design's slots there are a matrix and a set-up with at most `2²⁸` places that meets all premises, in
which one batch of 32 attempts and one run of honest parties give a signature with chance at least 0.176, for every hash and message
and each short key with `s₁ = 0`. -/
def CanSign : Prop := ∃ (Γ : Profile) (G : Engine Γ) (A : Mat) (J : Setup Γ G), Γ.σ = design ∧ 1 ≤ Γ.f ∧ G.Fits ∅ (q ^ 11) ∧
  J.Fits A ∅ (q ^ 11) ∧ Fintype.card J.E.Place ≤ 2 ^ 28 ∧ ∀ msg, ∃ x : J.Session, x.msg = msg ∧ x.Fits ∅ 32 ∧
    ∀ (H : Bytes → Out) (rho : Rho) (s : Pair), s.1 = 0 → size s.2 ≤ 4 → 0.176 ≤ x.delivers H ∅ (rho, A) s
/-- **The premises can be met,** at the design's slots and ring sizes and with at most `2²⁸` places. For each corrupt set there is a session
of 32 attempts, which fits as if no holder were corrupt. Its batch has 151 rounds before Verdict, and all attempts give output but for
`7 · 2⁻⁷⁰`. -/
def PremisesMet : Prop := ∃ Γ : Profile, Γ.σ = design ∧ 1 ≤ Γ.f ∧ Γ.carry = true ∧ ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (J : Mat → Setup Γ G), G.Fits C (q ^ 11) ∧ G.Sized ∧ ∀ A, (J A).Fits A C (q ^ 11) ∧ (J A).E.Paired 256 ∧
    (J A).E.Rings 256 (J A).X.used ∧ (J A).X.width ≤ 2 ^ 32 ∧ Fintype.card (J A).E.Place ≤ 2 ^ 28 ∧ ∃ x : (J A).Session,
      x.Fits ∅ 32 ∧ Setup.short x.y 32 ≤ 7 / 2 ^ 70 ∧ (Prep.Design.program x.y).last = 151 ∧
      (Prep.Design.program x.y).nodeChance ≤ 1 / 2 ^ 240
end ExactSeeds.Joined
