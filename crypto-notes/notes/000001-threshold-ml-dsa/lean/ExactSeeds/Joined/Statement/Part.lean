import ExactSeeds.Joined.Statement.Beside
import ExactSeeds.Joined.Statement.Keys
import ExactSeeds.Statement.Gated
/-! # The signer on the engine: a run on a part of its batch

The runs of `Statement.Completes` and `Statement.Beside` name all attempts and gates of their batch. A party refuses a run with more than
`most` attempts or gates, and the specification sets this cap to 16. Here the run names the first `m` attempts and the first `g` gates, so
the batch may be larger than the cap. A run of one attempt takes the schedule for one attempt. The instances have batches of 32
attempts, the cap 16 and each pair of counts with `1 ≤ g ≤ m ≤ 16`, which are the counts that the specification admits.

**Limits.** There is one batch and one run (`Statement.Turns` has runs in turn), and no run skips an attempt with no output. Of the tests on
counts at the start of a run only the cap and the refusal of a run with no attempt or no gate are modelled: the parties here also take more gates than attempts,
and keep their state at a refusal, where
the specification refuses and closes the run in work. In the instances the verifier takes a matrix that is shown to exist, not one that
comes from a seed, and `s₁ = 0`, so `t` shows the key. They have a round of approval, and larger stocks in a batch than the
specification's. The limits of `Statement.Completes`, `Statement.Beside` and `Statement.Claims` stand. -/
noncomputable section
namespace ExactSeeds.Joined
open Classical Finset Function Common
open Shares (Engine)
open Shares.Engine (Mem)
open Completes (gated onePass fails rate)
open scoped BigOperators

namespace Setup
variable {Γ : Profile} {G : Engine Γ} {J : Setup Γ G} (H : Bytes → Out) (C : Finset G.H) (pk : Online.Key) (x : J.Session) (m g : ℕ)
/-- The request for a run on the first `m` attempts and the first `g` gates of the batch. -/
def Session.part : RunReq Γ.N := ⟨x.msg, x.O, x.S, (List.range m).map (0, ·), (List.range g).map (0, ·), false⟩
/-- The run on this request, after a batch with the last digest `d`. As in `Session.run`, the coordinator allows at most `8 + m (levels + 7)` rounds of replies. -/
def Session.runPart (d : J.E.Dg) : J.Caller (Option Sig) := do
  let r := x.part m g
  let mem : G.Mem noRule := { Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some (J.digest d) }
  let o ← toAll x.O (.run · (mem.naming r))
  if ∃ j ∈ x.O, o j = .refused then pure none else do
    let u := mem.first r (← call (R := J.Answers) (.inl (.inr (.name (mem.naming r)))))
    let o ← if Γ.approval then toAll x.O fun v => .approved v 0 (∑ j ∈ x.S.erase v, match o j with | .macs y => y v | _ => 0)
      else pure o
    steps H pk (8 + r.attempts.length * (G.levels u.one + 7)) u (gather o)
/-- One batch, and one run on a part of its outputs. -/
def Session.signPart : J.Caller (Option Sig) := x.prepare >>= x.runPart H pk m g
/-- The same run beside corrupt parties, which have the books `book`, with the same bound on its rounds. -/
def Session.runPartBeside (book : G.H → J.Book) (d : G.Dg) : J.Caller (Option Sig) := do
  let r := x.part m g
  let mem : G.Mem noRule := { Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some d }
  let o ← toAll (x.O \ C) (.run · (mem.naming r))
  if ∃ j ∈ x.O \ C, o j = .refused then pure none else do
    let u := mem.first r (← call (R := J.Answers) (.inl (.inr (.name (mem.naming r)))))
    let o ← if Γ.approval then toAll (x.O \ C) fun v => .approved v 0 (∑ j ∈ x.S.erase v,
        if j ∈ C then x.streams.mac u.g j v else match o j with | .macs y => y v | _ => 0) else pure o
    x.stepsBeside H C pk book (8 + r.attempts.length * (G.levels u.one + 7)) u (x.gatherBeside C pk book u o)
/-- One batch and one such run, beside corrupt parties that follow the code. -/
def Session.signPartBeside (lead : G.H) (salt : J.E.H → J.E.Dg) : J.Caller (Option Sig) := do
  match ← x.prepareBeside C lead salt with
  | some book => x.runPartBeside H C pk m g book ((book lead).out.elim (Classical.arbitrary _) (J.digest ·.digest))
  | none => pure none
/-- The premises of `Session.Fits` on the batch, which makes `k` attempts on new parts. -/
structure Session.Lays (k : ℕ) : Prop where
  parse : ∀ ν, ∃ z, J.X.parse (x.name ν) = some z ∧ (∀ j ∈ z.prog.targets, z.salt j = ν j) ∧
    J.π.get z.prog = some x.y ∧ J.online (x.name ν) = if Γ.fixed then some x.O else none
  read : ∀ r e, 1 ≤ r → r ≤ (Prep.Design.program x.y).last → (Prep.Design.program x.y).keep r e = e →
    J.X.read (Prep.Design.program x.y) r (x.write r e) = some e
  unpacked : ∀ p, x.y.frame.bundle p = none
  honest : Disjoint (J.preparers x.y) C
  sets : #(J.preparers x.y) = Γ.M ∧ x.O ⊆ J.preparers x.y ∧ #x.O = Γ.T ∧ x.S ⊆ x.O ∧ #x.S = Γ.approvers
  attempts : x.y.r.attempts = (List.range k).map (fun i => ((0, i), (0, i))) ∧ k ≤ x.y.r.kept ∧ k ≤ x.y.r.fresh
/-- The batch also holds the attempts and gates that the run names, and the run keeps to the cap. The batch need not keep to it. -/
structure Session.Takes (k m g : ℕ) : Prop extends x.Lays C k where
  sizes : (0 < m ∧ m ≤ k ∧ m ≤ G.most) ∧ (0 < g ∧ g ≤ x.y.r.gates ∧ g ≤ G.most) ∧ G.most ≤ 2 ^ 16
variable (a : Rho × Mat) (s : Pair)
/-- If the first `m` attempts give output, which uniform openings decide, the result of the loop on `m` attempts and `g` gates, and else none. -/
def Session.looped : PMF Completes.Outcome := do
  let o ← Batch.openings J.D.batch x.y.r
  if ∀ i < m, o.Gives J.D.batch 0 x.y.r .low i then
    Completes.expected H a s x.msg fun mu => gated (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu m g
  else pure (none, ∅, ∅)
/-- The chance that a coordinator gives a signature on the message which the stock verifier accepts and the game counts as given. -/
def Session.gets (P : J.Caller (Option Sig)) : ℝ := ((outcome H C a s P).toOuterMeasure {o | Delivered H a s x.msg o}).toReal
end Setup

/-- **Honest parties sign on a part of the batch.** The result is that of the loop if the first `m` attempts give output, and else none, within the three terms
at the counts of the coordinator
and written bounds on the chances that the coin of a level meets a node in the batch and in `m` attempts. -/
def SignsPart : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (k m g k' : ℕ) (n : Counts), J.Fits a.2 C k' → G.Fits C k' → x.Takes C k m g → size s.1 ≤ 4 → size s.2 ≤ 4 →
    Setup.Keeps (x.signPart H (a, image a.2 s) m g) n →
  statDist (Setup.outcome H C a s (x.signPart H (a, image a.2 s) m g)) (x.looped H m g a s) ≤ x.loss n m k'
/-- **The stock verifier accepts** the output, and the game counts it as given, but for the same loss. -/
def AcceptedPart : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (k m g k' : ℕ) (n : Counts), J.Fits a.2 C k' → G.Fits C k' → x.Takes C k m g → size s.1 ≤ 4 → size s.2 ≤ 4 →
    Setup.Keeps (x.signPart H (a, image a.2 s) m g) n →
  ((Setup.outcome H C a s (x.signPart H (a, image a.2 s) m g)).toOuterMeasure {o | o.1 ≠ none ∧ ¬ Delivered H a s x.msg o}).toReal ≤
    x.loss n m k'
/-- **The rate.** A signature comes out at the rate of the loop, less the chance that one of the first `m` attempts gives no output and the
loss. -/
def ReleasesPart : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat) (s : Pair)
    (x : J.Session) (k m g k' : ℕ) (n : Counts) (mu : Bytes) (p b : ℝ), J.Fits a.2 C k' → G.Fits C k' → x.Takes C k m g →
    size s.1 ≤ 4 → size s.2 ≤ 4 → Setup.Keeps (x.signPart H (a, image a.2 s) m g) n →
    digest (LowerBounds.Exact.fixedHash H) (.of a (image a.2 s)) x.msg = pure mu → 0 ≤ p → p ≤ onePass H Γ.σ Γ.setting.B a.2 s mu →
    0.195356 + wide Γ.setting.B a.2 ≤ b → b ≤ 1 →
  1 - fails p b m g - Setup.short x.y m - x.loss n m k' ≤ x.gets H C a s (x.signPart H (a, image a.2 s) m g)
/-- **Beside corrupt parties that follow the code** the claim `SignsPart` holds for each corrupt set that the set-up admits. The session must
fit as if no holder were corrupt. -/
def SignsPartBeside : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (a : Rho × Mat)
    (s : Pair) (x : J.Session) (lead : G.H) (salt : J.E.H → J.E.Dg) (k m g k' : ℕ) (n : Counts), J.Fits a.2 C k' → G.Fits C k' →
    x.Takes ∅ k m g → size s.1 ≤ 4 → size s.2 ≤ 4 → Setup.Keeps (x.signPartBeside H C (a, image a.2 s) m g lead salt) n →
  statDist (Setup.outcome H C a s (x.signPartBeside H C (a, image a.2 s) m g lead salt)) (x.looped H m g a s) ≤ x.loss n m k'
/-- **The cap binds.** A party refuses a request with more attempts or gates than the cap, and its state stays. This holds in the game for one
key and under a stored key. -/
def OverCap : Prop := ∀ (H : Bytes → Out) (Γ : Profile) (G : Engine Γ) (J : Setup Γ G) (C : Finset G.H) (st : J.State) (i : G.H)
    (r : G.Named), G.most < r.attempts.length ∨ G.most < r.gates.length →
  (∀ a s streams, Setup.host H C a s streams (.inr (.run i r)) st = pure (.refused, st)) ∧
  ∀ (Q : Type) (R : Q → Type) lift pk key read,
    Setup.hostOn (Q := Q) (R := R) lift H C pk key read (.inr (.run i r)) st = pure (.refused, st)

/-! ## The instance at the cap -/

variable {Γ : Profile} {G : Engine Γ}
/-- Nine holders with `f = 4`, a fixed online set and five approvers in a round of their own, at the design's slots and ring sizes, meet all
premises. Runs have the cap 16, and three rounds of levels for one attempt and four for several. Batches have at most `2²⁸` places, and at
most 64 attempts, 64 new parts of each kind and 64 gates. -/
structure Setup.AtCap (J : Setup Γ G) (A : Mat) (C : Finset G.H) : Prop where
  profile : Γ.σ = design ∧ Γ.N = 9 ∧ Γ.f = 4 ∧ Γ.fixed = true ∧ Γ.approvers = 5 ∧ Γ.approval = true
  runs : G.most = 16 ∧ G.levels true = 3 ∧ G.levels false = 4 ∧ G.Fits C (q ^ 11) ∧ G.Sized
  batches : J.Fits A C (q ^ 11) ∧ J.E.Paired 256 ∧ J.E.Rings 256 J.X.used ∧ Fintype.card J.E.Place ≤ 2 ^ 28
  small : ∀ z, ∀ y ∈ J.order z, y.r.attempts.length ≤ 64 ∧ y.r.kept ≤ 64 ∧ y.r.fresh ≤ 64 ∧ y.r.gates ≤ 64
/-- The caps on counts of `Size`. -/
def Counts.Capped (n : Counts) (J : Setup Γ G) : Prop :=
  n.batch.Capped J.X ∧ n.runs.calls ≤ 2 ^ 128 ∧ n.tests ≤ 2 ^ 80 ∧ n.approvals ≤ 2 ^ 80
/-- **A signature comes out at the cap.** There are a matrix that meets the premise on its terms and such a set-up among nine honest holders. One
batch of 32 attempts and one run on `m` attempts and `g` gates keep to counts within the caps, at which the loss is under `2⁻¹¹⁹`, and give a
signature at the rate for `p = 0.176`, for every hash and message and each short key with `s₁ = 0`. `Completes.Rates` has numbers. -/
def CanSignPart : Prop := ∃ (Γ : Profile) (G : Engine Γ) (A : Mat) (J : Setup Γ G), Further.Regular Γ.setting.B A ∧ J.AtCap A ∅ ∧
  ∀ msg, ∃ x : J.Session, x.msg = msg ∧ ∀ m g, 1 ≤ g → g ≤ m → m ≤ 16 → x.Takes ∅ 32 m g ∧
    (∀ H pk, ∃ n : Counts, Setup.Keeps (x.signPart H pk m g) n ∧ n.Capped J ∧ x.loss n m (q ^ 11) < 1 / 2 ^ 119) ∧
    ∀ (H : Bytes → Out) (rho : Rho) (s : Pair), s.1 = 0 → size s.2 ≤ 4 →
      rate 0.176 m g 1 ≤ x.gets H ∅ (rho, A) s (x.signPart H ((rho, A), image A s) m g)
/-- **The same beside corrupt parties.** Each set of at most four corrupt holders, all online, has such a set-up. -/
def CanSignPartBeside : Prop := ∃ (Γ : Profile) (A : Mat), Further.Regular Γ.setting.B A ∧ ∀ C : Finset (Fin Γ.N), #C ≤ 4 →
  ∃ (G : Engine Γ) (J : Setup Γ G), J.AtCap A C ∧ ∀ msg, ∃ x : J.Session, x.msg = msg ∧ C ⊆ x.O ∧
    ∀ m g, 1 ≤ g → g ≤ m → m ≤ 16 → x.Takes ∅ 32 m g ∧
      (∀ H pk lead salt, ∃ n : Counts, Setup.Keeps (x.signPartBeside H C pk m g lead salt) n ∧ n.Capped J ∧
        x.loss n m (q ^ 11) < 1 / 2 ^ 119) ∧
      ∀ (H : Bytes → Out) (rho : Rho) (s : Pair) lead salt, s.1 = 0 → size s.2 ≤ 4 →
        rate 0.176 m g 1 ≤ x.gets H C (rho, A) s (x.signPartBeside H C ((rho, A), image A s) m g lead salt)
end ExactSeeds.Joined
