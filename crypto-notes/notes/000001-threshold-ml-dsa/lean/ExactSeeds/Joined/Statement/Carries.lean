import ExactSeeds.Joined.Statement.Completes
/-! # The signer on the engine: a second batch that carries a kept part

An honest coordinator drives honest preparers through a batch with one attempt and a run on it. If the attempt closes at its low part,
the preparers that are not online close it too. A second batch on the engine then makes a fresh part and carries the kept part, which
its input names by the name and the last digest of the first batch. The second run takes the gates of the first batch, and names
the round of approval of the first run.

No claim here says that the output is accepted, gives a rate, or covers corrupt parties that follow the code, and no control shows that
the second batch runs and signs. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
open Shares.Engine (Mem)
open Prep.Design (program)
open scoped BigOperators ENNReal

namespace Setup
variable {Γ : Profile} {G : Engine Γ} (J : Setup Γ G)
/-- The second batch: its request, its order for each name of the first batch, its input for each list of salts, name and last digest
of the first batch, and the strings for replies. -/
structure Second where
  (r : BatchReq Γ.N) (y : J.E.Dg → J.D.Order) (name : J.E.Dg → J.E.Dg → (J.E.H → J.E.Dg) → J.E.Name)
  (write : J.E.Dg → ℕ → J.E.Msg → J.E.Str)
variable {J} (H : Bytes → Out) (pk : Online.Key) (x : J.Session) (z : J.Second)
/-- The session with the order, input and strings of the second batch. -/
def Session.later (rid g : J.E.Dg) : J.Session := { x with y := z.y rid, name := z.name rid g, write := z.write rid }
/-- `Session.rounds` for batch `b` of each party. -/
def Session.roundsAt (b : ℕ) : ℕ → ℕ → J.E.Dg → (G.H → J.Answer) → J.Caller J.E.Dg
  | 0, _, g, o => (fun _ => g) <$> toAll (J.preparers x.y) fun v => .verdict v b (∑ j, (o j).engine.toward (J.holder v))
  | left + 1, r, g, o => do
    let e := x.write (r + 1) ((program x.y).keep (r + 1) (∑ j, (o j).engine.msg))
    let y : J.E.Dg × J.E.Coins × J.E.Tail ← call (R := J.Answers) (.inl (.inl (.chain (r + 1) g e)))
    roundsAt b left (r + 1) y.1 (← toAll (J.preparers x.y) (.round · b e))
/-- `Session.batch` for batch `b` of each party. It gives the name and the last digest. -/
def Session.batchAt (b : ℕ) : J.Caller (J.E.Dg × J.E.Dg) := do
  let P := J.preparers x.y
  let salts ← toAll P .draw
  let name := x.name fun j => match salts (J.holder.symm j) with | .salt g => g | _ => Classical.arbitrary _
  let rid : J.E.Dg ← call (R := J.Answers) (.inl (.inl (.name name)))
  let m ← toAll P (.start · name)
  let o ← toAll P fun v => .join v b (∑ j ∈ P.erase v, match m j with | .named _ m => m (J.holder v) | _ => 0)
  (rid, ·) <$> x.roundsAt b (program x.y).last 0 rid o
/-- `steps` for run `n` of each party. It also gives the last view. -/
def stepsAt (n : ℕ) : ℕ → G.Sight → G.Sent → J.Caller (Option Sig × List Reply)
  | 0, u, _ => pure (none, u.view)
  | left + 1, u, y =>
    match u.step pk.2 with
    | .stop => pure (none, u.view)
    | .release a => pure (some (assemble pk.1.2 pk.2 (u.seen a).tops (u.seen a).ct (u.seen a).c
        fun i => y.1.on a (.plain .long (.release i))), u.view)
    | _ => do
      let o ← toAll u.req.O fun v => .reply v n y.1 (if u.check pk.2 = none then none else some (y.2 v))
      let ch ← Protocol.challenges Γ (fun z => pure (H z)) pk u.req (u.view ++ [u.said pk.2 y.1])
      stepsAt n left (u.next pk.2 y.1 ch (← call (R := J.Answers) (.inl (.inr (.chain (u.round + 1) u.g y.1))))) (gather o)
/-- Run `n` of each online party on the request `r`, where `m` holds the requests and last digests of the batches. The coordinator allows at most `8 + k (levels
+ 7)` rounds of replies for `k` attempts. A run that reaches this bound gives no signature. -/
def runAt (n : ℕ) (m : G.Mem noRule) (r : RunReq Γ.N) : J.Caller (Option Sig × List Reply) := do
  let o ← toAll r.O (.run · (m.naming r))
  if ∃ j ∈ r.O, o j = .refused then pure (none, []) else do
    let u := m.first r (← call (R := J.Answers) (.inl (.inr (.name (m.naming r)))))
    let o ← if Γ.approval ∧ !r.again then toAll r.O fun v => .approved v n (∑ j ∈ r.S.erase v,
      match o j with | .macs y => y v | _ => 0) else pure o
    stepsAt H pk n (8 + r.attempts.length * (G.levels u.one + 7)) u (gather o)
/-- The known streams, the approval and the first batch. -/
def Session.opening : J.Caller (J.E.Dg × J.E.Dg) := do
  let _ ← call (R := J.Answers) (.inr (.fix (fun _ => x.table) x.streams x.key))
  let _ ← toAll x.S (.approve · x.msg)
  x.batchAt 0
/-- The first run, after a batch with the last digest `g`. -/
def Session.firstRun (g : J.E.Dg) : J.Caller (Option Sig × List Reply) :=
  runAt H pk 0 { Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some (J.digest g) } x.request
/-- The other preparers close the attempt, and the second batch runs. It gives its last digest. -/
def Session.again (rid g : J.E.Dg) : J.Caller J.E.Dg := do
  let _ ← toAll (J.preparers x.y \ x.O) (.closeAttempt · (J.digest g, 0))
  Prod.snd <$> (x.later z rid g).batchAt 1
/-- The request for the second run. -/
def Session.repeated : RunReq Γ.N := { x.request with attempts := [(1, 0)], again := Γ.approval }
/-- The second run, after batches with the last digests `g` and `g'`. -/
def Session.secondRun (g g' : J.E.Dg) : J.Caller (Option Sig) :=
  Prod.fst <$> runAt H pk 1 { Mem.start G noRule with
    reqs := [x.y.r, { z.r with attempts := [((0, 0), (1, 0))] }], digest := fun b => some (J.digest (if b = 0 then g else g')) }
    x.repeated
/-- One attempt, and if it closes at its low part, after three replies, a second batch and run on its kept part. -/
def Session.signCarried : J.Caller (Option Sig) := do
  let (rid, g) ← x.opening
  let (o, v) ← x.firstRun H pk g
  if v.length = 3 then x.again z rid g >>= x.secondRun H pk z g else pure o
/-- The inputs name the second order with any salts and with the kept part at its address, replies read as they were written, no place
is packed, the preparers are those of the first batch, and the attempt takes the kept part and a new fresh part. The batch has at most
`l` rounds, and the written bound on the chance that a coin meets a node is at most `e`. -/
structure Second.Fits (l : ℕ) (e : ℝ≥0∞) : Prop where
  parse : ∀ rid g ν, ∃ w, J.X.parse (z.name rid g ν) = some w ∧ (∀ j ∈ w.prog.targets, w.salt j = ν j) ∧
    J.π.get w.prog = some (z.y rid) ∧ J.online (z.name rid g ν) = (if Γ.fixed then some x.O else none) ∧
    ∀ c : Fin J.D.n × Fin 1280, c.1.val = 0 → ∀ t : Fin 768, t.val = c.2.val → w.source .large c = (g, .part false c.1 t)
  read : ∀ rid r m, 1 ≤ r → r ≤ (program (z.y rid)).last → (program (z.y rid)).keep r m = m →
    J.X.read (program (z.y rid)) r (z.write rid r m) = some m
  order : ∀ rid, (z.y rid).r = z.r ∧ (∀ p, (z.y rid).frame.bundle p = none) ∧ J.preparers (z.y rid) = J.preparers x.y ∧
    (program (z.y rid)).last ≤ l ∧ (program (z.y rid)).nodeChance ≤ e
  attempts : ∃ u ≠ 0, z.r.attempts = [((u, 0), (0, 0))] ∧ 1 ≤ z.r.fresh ∧ ∀ rid, (z.y rid).source u = rid
end Setup

/-- **Honest parties sign on a carried part.** Uniform openings decide whether the attempt of each batch gives output. If both do,
the result is that of an attempt and, if its low part has a mark, of a second attempt on the same kept part and gate. If only the first
does, it is that of one pass of the standard's loop, and else there is none. The distance is at most the three terms at the counts of
the coordinator, bounds on the chances that a coin meets a node in each batch and in one run, and the chance that a digest of the second batch
meets that of the first. -/
def SignsCarried : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat)
    (s : Pair) (x : J.Session) (z : J.Second) (k' l : ℕ) (e : ℝ) (n : Counts), J.Fits a.2 C k' → G.Fits C k' → x.Fits C 1 →
    0 ≤ e → z.Fits x l (.ofReal e) → Γ.carry = true → size s.1 ≤ 4 → size s.2 ≤ 4 →
    Setup.Keeps (x.signCarried H (a, image a.2 s) z) n →
  statDist (Setup.outcome H C a s (x.signCarried H (a, image a.2 s) z)) (do
      let o ← Batch.openings J.D.batch x.y.r
      let o' ← Batch.openings J.D.batch z.r
      if o.Gives J.D.batch 0 x.y.r .low 0 then
        Completes.expected H a s x.msg fun mu =>
          if o'.Gives J.D.batch 0 z.r .low 0 then Completes.carried (LowerBounds.Exact.fixedHash H) Γ.σ Γ.setting.B a.2 s mu 0
          else Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu
      else pure (none, ∅, ∅)) ≤
    x.loss n 1 k' + e + (l + 1 : ℕ) / Fintype.card J.E.Dg
end ExactSeeds.Joined
