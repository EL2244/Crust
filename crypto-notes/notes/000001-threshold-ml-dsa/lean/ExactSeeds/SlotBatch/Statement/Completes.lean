import ExactSeeds.SlotBatch.Statement.Claims
import SeedEngine.Statement.Honest
/-! # The signer on slots: honest parties sign

An honest coordinator drives the parties of `Statement.Parties` through one batch on the packed engine and one run on its outputs, as in
`Joined.Statement.Completes`. At a packed place of the batch or of the run it interpolates the points of the bundle at the slot of the place,
and at other places it adds the messages. All preparers are honest here. A pass also fails if a part overflows its test slots. If an attempt
gives no output, the parties refuse the run. If all holders prepare, as in the instance of `Statement.Met`,
no holder is corrupt. `Statement.Beside` adds corrupt parties that follow the code.
Carried parts are not covered. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine Wire)
open SlotRuns.Engine (Mem Sight)
open SeedEngine.Setting (real)
open scoped BigOperators

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)
/-- The known streams and points, the order of the batch, the input that names it for each list of salts, the string for the reply
to a round, the value of a packed place in the element of its slot, the online parties, the approvers, the message and the slots
of the run. -/
structure Session where
  (table : J.E.Table) (streams : G.Streams) (key : G.H → G.Wires) (y : J.D.Order) (name : (J.E.H → J.E.Dg) → J.E.Name)
  (write : ℕ → J.E.Msg → J.E.Str) (back : (p : J.E.Place) → (b : J.E.Bundle) → (J.E.carrier b).T → (J.E.kind (J.E.sort p)).V)
  (O S : Finset G.H) (msg : Bytes) (plan : G.Plan)
variable {J} (H : Bytes → Out) (pk : Online.Key) (x : J.Session)
/-- One ask for each member of `P`, in turn. -/
def toAll (P : Finset G.H) (y : G.H → J.Ask) : J.Caller (G.H → J.Answer) :=
  each Γ.N fun j => if j ∈ P then call (R := J.Answers) (.inr (y j)) else pure .refused
def Answer.engine : J.Answer → J.E.Sent | .batch m => m | _ => .stop
/-- The reply to a round of the batch. -/
def Session.reply (o : G.H → J.Answer) : J.E.Msg :=
  let P := Prep.Design.program x.y
  fun
  | .prog p => ((P.bundle p).map fun b => x.back p b ((J.E.carrier b).slots.decode P.preparers
      (fun j => (o (J.holder.symm j)).engine.msg (.bundle b)) (P.maskSlot p))).getD (∑ j, (o j).engine.msg (.prog p))
  | y => ∑ j, (o j).engine.msg y
/-- The rounds of the batch from round `r + 1` on, with the newest digest `g` and the messages `o`, and then Verdict. The result is the last
digest. -/
def Session.rounds : ℕ → ℕ → J.E.Dg → (G.H → J.Answer) → J.Caller J.E.Dg
  | 0, _, g, o => (fun _ => g) <$> toAll (J.preparers x.y) fun v => .verdict v 0 (∑ j, (o j).engine.toward (J.holder v))
  | left + 1, r, g, o => do
    let e := x.write (r + 1) ((Prep.Design.program x.y).keep (r + 1) (x.reply o))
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
/-- The reply to a round of the run on the view `u`, and the sums of Verdict. -/
def gather (u : G.Sight) (o : G.H → J.Answer) : G.Msg × (G.H → G.Ver) :=
  let sent (j : G.H) : G.Sent := match o j with | .sent y => y | _ => 0
  let sum := ∑ j ∈ u.req.O, sent j
  (fun a => fun
    | .plain c y => if (a, y) ∈ u.packed pk.2 c then G.coord c (u.pos pk.2 c (a, y)).2 ((G.slots c).decode u.req.O
        (fun j => (sent j).2.2 c (u.pos pk.2 c (a, y)).1) (u.home c (a, y))) else sum.1 a (.plain c y)
    | y => sum.1 a y, sum.2.1)
/-- The rounds of the run, from the view `u` and the reply `y` to its messages. The number bounds the rounds, and a run that reaches it gives no signature. True
replies end a run before the bound that `Session.run` sets unless a coin meets a node (`SlotRuns.Proof.Setup.course`). -/
def steps : ℕ → G.Sight → G.Msg × (G.H → G.Ver) → J.Caller (Option Sig)
  | 0, _, _ => pure none
  | left + 1, u, y =>
    match u.step pk.2 with
    | .stop => pure none
    | .release a => pure (some (assemble pk.1.2 pk.2 (u.seen a).tops (u.seen a).ct (u.seen a).c
        fun i => y.1.on a (.plain .long (.release i))))
    | _ => do
      let o ← toAll u.req.O fun v => .reply v 0 y.1 (if u.check pk.2 = none then none else some (y.2 v))
      let ch ← Protocol.challenges Γ (fun z => pure (H z)) pk u.req (u.view ++ [u.said pk.2 y.1])
      let v := u.next pk.2 y.1 ch (← call (R := J.Answers) (.inl (.inr (.chain (u.round + 1) u.g y.1))))
      steps left v (gather pk v o)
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
  let o ← toAll x.O (.run · (m.naming r x.plan))
  if ∃ j ∈ x.O, o j = .refused then pure none else do
    let u := m.first r x.plan (← call (R := J.Answers) (.inl (.inr (.name (m.naming r x.plan)))))
    let o ← if Γ.approval then toAll x.O fun v => .approved v 0 (∑ j ∈ x.S.erase v, match o j with | .macs y => y v | _ => 0)
      else pure o
    steps H pk (8 + r.attempts.length * (G.levels u.one + 7)) u (gather pk u o)
/-- One batch, and one run on its outputs. -/
def Session.sign : J.Caller (Option Sig) := x.prepare >>= x.run H pk
/-- The inputs name the order with any salts, replies to the rounds of the batch read as they were written, joined values read back,
no preparer is corrupt, the sets fit the profile, and the batch makes `k ≥ 1` attempts on new parts and at least as many gates, within a cap on a run of at most `2¹⁶`. Each sharing
that the run may read is one of the key that the holders keep, or one that the batch gives out. -/
structure Session.Fits (C : Finset G.H) (k : ℕ) : Prop where
  parse : ∀ ν, ∃ z, J.X.parse (x.name ν) = some z ∧ (∀ j ∈ z.prog.targets, z.salt j = ν j) ∧
    J.π.get z.prog = some x.y ∧ J.online (x.name ν) = if Γ.fixed then some x.O else none
  read : ∀ r m, 1 ≤ r → r ≤ (Prep.Design.program x.y).last → (Prep.Design.program x.y).keep r m = m →
    J.X.read (Prep.Design.program x.y) r (x.write r m) = some m
  back : let P := Prep.Design.program x.y
    ∀ p b, P.bundle p = some b → ∀ τ : J.E.Replies, x.back p b (P.joined b (fun p' => (J.E.kind _).up (τ p')) (P.maskSlot p)) = τ p
  held : let m : G.Mem noRule := { Mem.start G noRule with reqs := [x.y.r] }
    ∀ c w t, (m.first x.request x.plan (Classical.arbitrary _)).Needs c w t → if Wire.batch c w = none then J.keyed c w t
      else ∃ o ∈ J.address c w, (Prep.Design.program x.y).out (ring c) (o, J.slot t) ≠ none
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
/-- The chance, over the openings of uniform residues, that one of the first `k` attempts of an order gives no output. -/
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

/-- **Honest parties sign.** If all `k` attempts give output, which the openings of uniform residues decide, the result is that of `k` passes of the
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
end ExactSeeds.SlotBatch.Joined
