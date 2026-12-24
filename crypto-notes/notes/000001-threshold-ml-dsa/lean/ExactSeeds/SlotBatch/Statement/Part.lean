import ExactSeeds.SlotBatch.Statement.Beside
import ExactSeeds.SlotBatch.Statement.Keys
import ExactSeeds.Statement.Gated
/-! # The signer on slots: a run on a part of its batch

This is `Joined.Statement.Part` on slots. The run names the first `m` attempts and the first `g` gates of its batch, so the batch may be larger
than the cap `most` on a run, which the specification sets to 16. A run of one attempt takes the schedule for one attempt, which is the short
one where checks do not fold. The instances are those of `Statement.Met` with the cap lowered to 16, for each pair of counts with
`1 ≤ g ≤ m ≤ 16`, which are the counts that the specification admits.

**Limits.** There is one batch and one run (`Statement.Turns` has runs in turn), and no run skips an attempt with no output. The batch makes
36 gates and is larger than the priced one. Of the tests on counts at the start of a run only the cap and the refusal of a run with no attempt or no gate are
modelled: the parties here also take
more gates than attempts, and keep their state at a refusal, where the specification refuses and closes the run in work. In the instances
the verifier takes a matrix that is shown to exist, not one that comes from a seed, and `s₁ = 0`, so `t` shows the key. The other limits of
`Statement.Completes`, `Statement.Beside` and `Statement.Met` stand. -/
noncomputable section
namespace ExactSeeds.SlotBatch.Joined
open Classical Finset Function Common
open SlotRuns (Engine Wire)
open SlotRuns.Engine (Mem)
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
  let o ← toAll x.O (.run · (mem.naming r x.plan))
  if ∃ j ∈ x.O, o j = .refused then pure none else do
    let u := mem.first r x.plan (← call (R := J.Answers) (.inl (.inr (.name (mem.naming r x.plan)))))
    let o ← if Γ.approval then toAll x.O fun v => .approved v 0 (∑ j ∈ x.S.erase v, match o j with | .macs y => y v | _ => 0)
      else pure o
    steps H pk (8 + r.attempts.length * (G.levels u.one + 7)) u (gather pk u o)
/-- One batch, and one run on a part of its outputs. -/
def Session.signPart : J.Caller (Option Sig) := x.prepare >>= x.runPart H pk m g
/-- The same run beside corrupt parties, which have the books `book`, with the same bound on its rounds. -/
def Session.runPartBeside (book : G.H → J.Book) (d : G.Dg) : J.Caller (Option Sig) := do
  let r := x.part m g
  let mem : G.Mem noRule := { Mem.start G noRule with reqs := [x.y.r], digest := fun _ => some d }
  let o ← toAll (x.O \ C) (.run · (mem.naming r x.plan))
  if ∃ j ∈ x.O \ C, o j = .refused then pure none else do
    let u := mem.first r x.plan (← call (R := J.Answers) (.inl (.inr (.name (mem.naming r x.plan)))))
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
  back : let P := Prep.Design.program x.y
    ∀ p b, P.bundle p = some b → ∀ τ : J.E.Replies, x.back p b (P.joined b (fun p' => (J.E.kind _).up (τ p')) (P.maskSlot p)) = τ p
  honest : Disjoint (J.preparers x.y) C
  sets : #(J.preparers x.y) = Γ.M ∧ x.O ⊆ J.preparers x.y ∧ #x.O = Γ.T ∧ x.S ⊆ x.O ∧ #x.S = Γ.approvers
  attempts : x.y.r.attempts = (List.range k).map (fun i => ((0, i), (0, i))) ∧ k ≤ x.y.r.kept ∧ k ≤ x.y.r.fresh
/-- The batch also holds the attempts and gates that the run names, and the run keeps to the cap. The batch need not keep to it. Each sharing
that the run may read is one of the key that the holders keep, or one that the batch gives out. -/
structure Session.Takes (k m g : ℕ) : Prop extends x.Lays C k where
  held : let mem : G.Mem noRule := { Mem.start G noRule with reqs := [x.y.r] }
    ∀ c w t, (mem.first (x.part m g) x.plan (Classical.arbitrary _)).Needs c w t → if Wire.batch c w = none then J.keyed c w t
      else ∃ o ∈ J.address c w, (Prep.Design.program x.y).out (ring c) (o, J.slot t) ≠ none
  sizes : (0 < m ∧ m ≤ k ∧ m ≤ G.most) ∧ (0 < g ∧ g ≤ x.y.r.gates ∧ g ≤ G.most) ∧ G.most ≤ 2 ^ 16
variable (a : Rho × Mat) (s : Pair)
/-- If the first `m` attempts give output, which the openings of uniform residues decide, the result of the loop on `m` attempts and `g` gates,
and else none. -/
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

variable {Γ : Profile}
/-- The engine with its cap on runs lowered to `n`. Bundles keep their order. -/
@[reducible] def lowered (G : Engine Γ) (n : ℕ) : Engine Γ :=
  { G with
    most := min n G.most
    pos c D home y :=
      let up : Fin (min n G.most) × SlotRuns.Place Γ.σ c ↪ Fin G.most × SlotRuns.Place Γ.σ c :=
        (Fin.castLEEmb (min_le_right ..)).prodMap (.refl _)
      G.pos c (D.map up) (extend up home fun _ => G.base) (up y) }
/-- The same set-up over this engine. -/
def Setup.lowered {G : Engine Γ} (J : Setup Γ G) (n : ℕ) : Setup Γ (lowered G n) :=
  ⟨J.D, J.X, J.π, J.online, J.holder, J.slot, J.bits, J.digest, J.keyed⟩
/-- The set-up meets `Setup.Met`, its batches have at most 64 attempts, 64 new parts of each kind and 64 gates, and at the cap 16 the engine and the set-up meet the
premises. -/
def Setup.AtCap {G : Engine Γ} (J : Setup Γ G) (A : Mat) (C : Finset G.H) (lever brief : Bool) : Prop :=
  J.Met A C lever brief ∧ (∀ z, ∀ y ∈ J.order z, y.r.attempts.length ≤ 64 ∧ y.r.kept ≤ 64 ∧ y.r.fresh ≤ 64 ∧ y.r.gates ≤ 64) ∧
    (Joined.lowered G 16).most = 16 ∧ RunsMet (Joined.lowered G 16) C lever brief ∧ (J.lowered 16).Fits A C (Engine.least brief)
/-- **A signature comes out at the cap.** Among 25 honest holders on nine slots, with and without lever (b) and short verdicts, there are a matrix
that meets the premise on its terms and such a set-up. One batch of 36 attempts and one run on `m` attempts and `g` gates keep to counts within
the caps of the figures, at which the loss is under twice the figure for the machinery, and give a signature at the rate for `p = 0.176`, for
every hash and message and each short key with `s₁ = 0`. `Completes.Rates` has numbers. -/
def CanSignPart : Prop := ∀ lever brief : Bool, ∃ (Γ : Profile) (G : Engine Γ) (A : Mat) (J : Setup Γ G), Wide Γ ∧
  Further.Regular Γ.setting.B A ∧ J.AtCap A ∅ lever brief ∧ ∀ msg, ∃ x : (J.lowered 16).Session, x.msg = msg ∧
    ∀ m g, 1 ≤ g → g ≤ m → m ≤ 16 → x.Takes ∅ 36 m g ∧
      (∀ H pk, ∃ n : Counts, Setup.Keeps (x.signPart H pk m g) n ∧ n.Capped (J.lowered 16) brief ∧
        x.loss n m (Engine.least brief) < 2 * machinery brief) ∧
      ∀ (H : Bytes → Out) (rho : Rho) (s : Pair), s.1 = 0 → size s.2 ≤ 4 →
        rate 0.176 m g 1 ≤ x.gets H ∅ (rho, A) s (x.signPart H ((rho, A), image A s) m g)
/-- **The same beside corrupt parties.** Each set of at most eight corrupt holders has such a set-up. All holders are online. -/
def CanSignPartBeside : Prop := ∀ lever brief : Bool, ∃ (Γ : Profile) (A : Mat), Wide Γ ∧ Further.Regular Γ.setting.B A ∧
  ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f → ∃ (G : Engine Γ) (J : Setup Γ G), J.AtCap A C lever brief ∧ ∀ msg,
    ∃ x : (J.lowered 16).Session, x.msg = msg ∧ x.O = univ ∧ ∀ m g, 1 ≤ g → g ≤ m → m ≤ 16 → x.Takes ∅ 36 m g ∧
      (∀ H pk lead salt, ∃ n : Counts, Setup.Keeps (x.signPartBeside H C pk m g lead salt) n ∧ n.Capped (J.lowered 16) brief ∧
        x.loss n m (Engine.least brief) < 2 * machinery brief) ∧
      ∀ (H : Bytes → Out) (rho : Rho) (s : Pair) lead salt, s.1 = 0 → size s.2 ≤ 4 →
        rate 0.176 m g 1 ≤ x.gets H C (rho, A) s (x.signPartBeside H C ((rho, A), image A s) m g lead salt)
end ExactSeeds.SlotBatch.Joined
