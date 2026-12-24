import ExactSeeds.SlotBatch.Statement.Met
/-! # The signer on slots: honest parties sign beside corrupt ones that follow the code

This is `Joined.Statement.Beside` on slots. The coordinator of `Statement.Completes` also plays the corrupt preparers and online parties, and runs
the honest code for them on the known streams. Their points of bundles and their covers enter the interpolation beside those of the
honest parties. Carried parts are not covered. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine)
open SlotRuns.Engine (Mem message)
open SeedEngine.Setting (Hash advance)
open scoped BigOperators

namespace Setup
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session)
/-- Code of the engine that calls the oracle of batches. -/
def hashing {α : Type} (p : Prog J.E.Hash (Hash.Ans J.E) α) : J.Caller α := p.via fun z => call (R := J.Answers) (.inl (.inl z))
/-- The run of a preparer on the request `z` with the view `v`. It carries nothing. -/
def live (z : J.E.Request) (v : J.E.View) : J.E.Live := ⟨z, (), fun _ _ => none, 0, 0, v, 0, fun _ => none⟩
/-- All preparers send. An honest one answers the ask `y j`, and a corrupt one runs the honest code on the known streams. -/
def Session.sendAll (z : J.E.Request) (v : J.E.View) (y : G.H → J.Ask) : J.Caller (G.H → J.E.Sent) :=
  each Γ.N fun j => if j ∈ J.preparers x.y then
    if j ∈ C then Prod.fst <$> hashing ((live z v).send J.X x.table (J.holder j) ())
    else Answer.engine <$> call (R := J.Answers) (.inr (y j)) else pure .stop
/-- The rounds of the batch from the view `v` and the messages `o` on, and then Verdict. The view moves as it does at the holder `lead`. -/
def Session.roundsBeside (lead : G.H) (z : J.E.Request) : ℕ → J.E.View → (G.H → J.E.Sent) → J.Caller (Option J.E.View)
  | 0, v, o => (fun _ => some v) <$> toAll (J.preparers x.y \ C) fun w => .verdict w 0 (∑ j, (o j).toward (J.holder w))
  | left + 1, v, o => do
    let e := x.write (v.len + 1) (z.prog.keep (v.len + 1) (x.reply fun j => .batch (o j)))
    match ← hashing (advance call J.X z.prog (J.holder lead) v (o lead).msg e) with
    | some v => roundsBeside lead z left v (← x.sendAll C z v (.round · 0 e))
    | none => pure none
/-- The known streams, the approvals and the batch, with the salts `salt` for corrupt holders. The result is the book that a corrupt
preparer would keep. -/
def Session.prepareBeside (lead : G.H) (salt : J.E.H → J.E.Dg) : J.Caller (Option (G.H → J.Book)) := do
  let P := J.preparers x.y
  let _ ← call (R := J.Answers) (.inr (.fix (fun _ => x.table) x.streams x.key))
  let _ ← toAll (x.S \ C) (.approve · x.msg)
  let salts ← toAll (P \ C) .draw
  let name := x.name fun j => match salts (J.holder.symm j) with | .salt g => g | _ => salt j
  let rid : J.E.Dg ← call (R := J.Answers) (.inl (.inl (.name name)))
  let b ← toAll (P \ C) (.start · name)
  (J.X.parse name).elim (pure none) fun z => do
    let o ← x.sendAll C z ⟨rid, []⟩ fun v => .join v 0 (∑ j ∈ P.erase v,
      if j ∈ C then x.table.join rid (J.holder j) (J.holder v) else match b j with | .named _ m => m (J.holder v) | _ => 0)
    let v ← x.roundsBeside C lead z z.prog.last ⟨rid, []⟩ o
    pure (v.map fun v j => ⟨name, 0, rid, x.y.r, some ((live z v).result x.table (J.holder j))⟩)
variable (book : G.H → J.Book)
/-- The reply on the view `u`, from the answers of honest parties and the honest code for corrupt ones. -/
def Session.gatherBeside (u : G.Sight) (o : G.H → J.Answer) : G.Msg × (G.H → G.Ver) :=
  gather pk u fun j => if j ∈ C then
    Answer.sent (J := J) (message pk.1.2 pk.2 (points [book j] (x.key j)) (labelled [book j] x.streams) u j) else o j
/-- The rounds of the run, from the view `u` and the reply `y` to its messages. The number bounds the rounds, as in `steps`, and a run that reaches it gives no signature. -/
def Session.stepsBeside : ℕ → G.Sight → G.Msg × (G.H → G.Ver) → J.Caller (Option Sig)
  | 0, _, _ => pure none
  | left + 1, u, y =>
    match u.step pk.2 with
    | .stop => pure none
    | .release a => pure (some (assemble pk.1.2 pk.2 (u.seen a).tops (u.seen a).ct (u.seen a).c
        fun i => y.1.on a (.plain .long (.release i))))
    | _ => do
      let o ← toAll (u.req.O \ C) fun v => .reply v 0 y.1 (if u.check pk.2 = none then none else some (y.2 v))
      let ch ← Protocol.challenges Γ (fun z => pure (H z)) pk u.req (u.view ++ [u.said pk.2 y.1])
      let v := u.next pk.2 y.1 ch (← call (R := J.Answers) (.inl (.inr (.chain (u.round + 1) u.g y.1))))
      stepsBeside left v (x.gatherBeside C pk book v o)
/-- The run on all attempts and gates, after a batch with the last digest `g`. The coordinator allows at most `8 + k (levels + 7)` rounds of replies for `k` attempts. -/
def Session.runBeside (g : G.Dg) : J.Caller (Option Sig) := do
  let r := x.request
  let m : G.Mem noRule := { Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some g }
  let o ← toAll (x.O \ C) (.run · (m.naming r x.plan))
  if ∃ j ∈ x.O \ C, o j = .refused then pure none else do
    let u := m.first r x.plan (← call (R := J.Answers) (.inl (.inr (.name (m.naming r x.plan)))))
    let o ← if Γ.approval then toAll (x.O \ C) fun v => .approved v 0 (∑ j ∈ x.S.erase v,
        if j ∈ C then x.streams.mac u.g j v else match o j with | .macs y => y v | _ => 0) else pure o
    x.stepsBeside H C pk book (8 + r.attempts.length * (G.levels u.one + 7)) u (x.gatherBeside C pk book u o)
/-- One batch, and one run on its outputs. -/
def Session.signBeside (lead : G.H) (salt : J.E.H → J.E.Dg) : J.Caller (Option Sig) := do
  match ← x.prepareBeside C lead salt with
  | some book => x.runBeside H C pk book ((book lead).out.elim (Classical.arbitrary _) (J.digest ·.digest))
  | none => pure none
/-- The chance that a signature comes out which the stock verifier accepts and the game counts as given. -/
def Session.deliversBeside (a : Rho × Mat) (s : Pair) (lead : G.H) (salt : J.E.H → J.E.Dg) : ℝ :=
  ((outcome H C a s (x.signBeside H C (a, image a.2 s) lead salt)).toOuterMeasure {o | Delivered H a s x.msg o}).toReal
end Setup

/-- **Honest parties sign beside corrupt ones that follow the code.** The claim is that of `Signs` for each corrupt set that the
set-up admits. The session must fit as if no holder were corrupt. -/
def SignsBeside : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat)
    (s : Pair) (x : J.Session) (lead : G.H) (salt : J.E.H → J.E.Dg) (k k' : ℕ) (n : Counts), J.Fits a.2 C k' → G.Fits C k' →
    x.Fits ∅ k → size s.1 ≤ 4 → size s.2 ≤ 4 → Setup.Keeps (x.signBeside H C (a, image a.2 s) lead salt) n →
  statDist (Setup.outcome H C a s (x.signBeside H C (a, image a.2 s) lead salt)) (do
      let o ← Batch.openings J.D.batch x.y.r
      if ∀ i < k, o.Gives J.D.batch 0 x.y.r .low i then
        Completes.expected H a s x.msg fun mu => firstSome (Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu) k
      else pure (none, ∅, ∅)) ≤ x.loss n k k'
/-- **A signature comes out beside corrupt parties.** Among 25 holders on nine slots, with and without lever (b) and short verdicts, there is a
matrix such that each set of at most eight corrupt holders has a set-up of `Setup.Met`. In it one batch of 36 attempts and one run give a
signature with chance at least 0.176, for every hash and message and each short key with `s₁ = 0`. All holders are online, and the
coordinator keeps to counts within the caps of the figures, at which the loss of `SignsBeside` is under twice the figure for the machinery. The
verifier takes the matrix as given. The rate is that of one pass. -/
def CanSignBeside : Prop := ∀ lever brief : Bool, ∃ (Γ : Profile) (A : Mat), Wide Γ ∧ ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f →
  ∃ (G : Engine Γ) (J : Setup Γ G), RunsMet G C lever brief ∧ J.Met A C lever brief ∧ ∀ msg, ∃ x : J.Session,
    x.msg = msg ∧ x.Fits ∅ 36 ∧ x.O = univ ∧
      (∀ H pk lead salt, ∃ n : Counts, Setup.Keeps (x.signBeside H C pk lead salt) n ∧ n.Capped J brief ∧
        x.loss n 36 (Engine.least brief) < 2 * machinery brief) ∧
      ∀ (H : Bytes → Out) (rho : Rho) (s : Pair) lead salt, s.1 = 0 → size s.2 ≤ 4 → 0.176 ≤ x.deliversBeside H C (rho, A) s lead salt
end ExactSeeds.SlotBatch.Joined
