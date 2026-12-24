import ExactSeeds.SlotRuns.Statement.Simulator
import ExactSeeds.Statement.Completes
/-! # Runs on slots: honest parties sign, signed messages are approved, and figures

An honest coordinator drives the parties on slots through the sessions of `Statement.Completes`. It names any known pads, covers and MACs,
any known masks and blinds for each batch, any points of `C⁺` and any slots for each run. It runs the honest code for the corrupt online
parties, adds the messages of each round under pads, and interpolates each bundle. It gives what the honest coordinator over the ideal
engine gives, unless the coin of a level meets a node. It does not run Verify on its output. A second batch gets the same named values `x.z`
as the first, as in `Statement.Completes`, so rules whose named values hold the number of the batch are no instance of `SignsCarried`. -/
noncomputable section
namespace ExactSeeds.SlotRuns
open Classical Finset Function Common
open Completes (Session Outcome)

namespace Engine
section Driver
variable {Γ : Profile} {G : Engine Γ} {ρ : Rule} (H : Bytes → Out) (E : Rho → Mat) (C : Finset G.H) (pk : Online.Key)
  (known : G.Streams) (points : G.H → G.Wires)
/-- A program of the coordinator, under fixed functions in place of the hash and of ExpandA. -/
abbrev Driver (G : Engine Γ) (ρ : Rule) := G.Caller ρ (.plain H E)
def ask (x : G.Ask ρ) : Driver H E G ρ (G.Answer ρ) := call (R := Two (Two _ Hash.Ans) fun _ => G.Answer ρ) (Sum.inr x)
def hashes (z : G.Hash) : Driver H E G ρ z.Ans := call (R := Two (Two _ Hash.Ans) fun _ => G.Answer ρ) (Sum.inl (Sum.inr z))
/-- One ask for each honest member of `S`, in turn. -/
def toAll (S : Finset G.H) (x : G.H → G.Ask ρ) : Driver H E G ρ (G.H → G.Answer ρ) :=
  each Γ.N fun j => if j ∈ S \ C then ask H E (x j) else pure .refused
/-- The streams with the masks and blinds of one fixed digest at all digests. -/
def sameMasks (t : G.Streams) : G.Streams :=
  { t with mask := fun x => t.mask (Classical.arbitrary _, x.2), blind := fun x => t.blind (Classical.arbitrary _, x.2) }
/-- The message of `j` on the view `u`: the answer of an honest party, and the honest code for a corrupt one. -/
def heard (u : G.Sight) (o : G.H → G.Answer ρ) (j : G.H) : G.Sent :=
  if j ∈ C then message pk.1.2 pk.2 (points j) (sameMasks known) u j else match o j with | .sent y => y | _ => 0
/-- The reply and the sums of Verdict. At a packed place the reply is a coordinate of the value that the points of its bundle give at
its slot. At other places it is the sum of the messages. -/
def gather (u : G.Sight) (o : G.H → G.Answer ρ) : G.Msg × (G.H → G.Ver) :=
  let sum := ∑ j ∈ u.req.O, heard C pk known points u o j
  (fun a => fun
    | .plain c x => if (a, x) ∈ u.packed pk.2 c then G.coord c (u.pos pk.2 c (a, x)).2 ((G.slots c).decode u.req.O
        (fun j => (heard C pk known points u o j).2.2 c (u.pos pk.2 c (a, x)).1) (u.home c (a, x))) else sum.1 a (.plain c x)
    | x => sum.1 a x, sum.2.1)
/-- The next batch is named and joined, goes on and passes. Its known masks and blinds are those of `known` at one fixed digest. -/
def batch (m : G.Mem ρ) (q : BatchReq Γ.N) (z : ρ.Z) (named : ℕ → Vec 6 ℤ) : Driver H E G ρ (G.Mem ρ) := do
  let b := m.reqs.length
  let d : G.Dg := Classical.arbitrary _
  let _ ← ask H E (.plain (.name q))
  let _ ← toAll H E C q.prep fun j => .plain (.join j b)
  match ← ask H E (.offer ⟨b, z, named, fun i => known.mask (d, i), fun i => known.blind (d, i)⟩) with
  | .digest g => do
    let _ ← ask H E (.go g)
    let _ ← toAll H E C q.prep (.verdict · b true points)
    pure { m with reqs := m.reqs ++ [q], digest := update m.digest b (some g) }
  | _ => pure m
/-- The rounds of a run that is number `n` at each honest online party, from the view `u` and the reply `y` to its messages. It ends with a
signature or none, and with the last view. -/
def rounds (n : ℕ) : ℕ → G.Sight → G.Msg × (G.H → G.Ver) → Driver H E G ρ (Option Sig × List Reply)
  | 0, u, _ => pure (none, u.view)
  | left + 1, u, y =>
    match u.step pk.2 with
    | .stop => pure (none, u.view)
    | .release a => pure (some (assemble pk.1.2 pk.2 (u.seen a).tops (u.seen a).ct (u.seen a).c
        fun i => y.1.on a (.plain .long (.release i))), u.view)
    | _ => do
      let o ← toAll H E C u.req.O fun v => .reply v n y.1 (if u.check pk.2 = none then none else some (y.2 v))
      let ch ← Protocol.challenges Γ (fun x => pure (H x)) pk u.req (u.view ++ [u.said pk.2 y.1])
      let v := u.next pk.2 y.1 ch (← hashes H E (.chain (u.round + 1) u.g y.1))
      rounds n left v (gather C pk known points v o)
/-- A run in the slots `l`: the start, the round of approval if there is one, and at most `8 + k (levels + 7)` rounds for `k` attempts. A run that reaches this
bound gives no signature, and true replies end it sooner unless a coin meets a node (`Proof.Setup.course`). -/
def run (m : G.Mem ρ) (r : RunReq Γ.N) (l : G.Plan) (n : ℕ) : Driver H E G ρ (Option Sig × List Reply) := do
  let o ← toAll H E C r.O (.start · r l)
  let u := m.first r l (← hashes H E (.name (m.naming r l)))
  let o ← if Γ.approval ∧ !r.again then toAll H E C r.O fun v => .approved v n (∑ j ∈ r.S.erase v,
      if j ∈ C then known.mac u.g j v else match o j with | .macs y => y v | _ => 0) else pure o
  rounds H E C pk known points n (8 + r.attempts.length * (G.levels u.one + 7)) u (gather C pk known points u o)
variable (x : Session Γ ρ) (l : G.Plan)
/-- The known streams, the approval, the first batch and the first run. -/
def opening (k g : ℕ) : Driver H E G ρ (G.Mem ρ × Option Sig × List Reply) := do
  let _ ← ask H E (.fix known points)
  let _ ← toAll H E C x.S fun j => .plain (.approve j x.msg)
  let m ← batch H E C known points (Mem.start G ρ) (x.first k g) x.z x.named
  (m, ·) <$> run H E C pk known points m (x.request k g) l 0
/-- One batch and one run on `k` attempts and `g` gates. -/
def sign (k g : ℕ) : Driver H E G ρ (Option Sig) := (·.2.1) <$> opening H E C pk known points x l k g
/-- One attempt, and if it closes at its low part, a second batch and run on its kept part, with the masks and blinds of `later` and the
slots `l'`. -/
def signCarried (later : G.Streams) (l' : G.Plan) : Driver H E G ρ (Option Sig) := do
  let (m, o, v) ← opening H E C pk known points x l 1 1
  if v.length = 3 then
    let _ ← toAll H E C (x.prep \ x.O) fun j => .plain (.closeAttempt j (0, 0))
    let known := { known with mask := later.mask, blind := later.blind }
    let m ← batch H E C known points m ⟨x.prep, x.online, 0, 1, 0, [((0, 0), (1, 0))]⟩ x.z 0
    Prod.fst <$> run H E C pk known points m ⟨x.msg, x.O, x.S, [(1, 0)], [(0, 0)], Γ.approval⟩ l' 1
  else pure o
/-- The outcome of a coordinator against the parties on slots. -/
def outcome (cap : ℕ) (a : Rho × Mat) (s : Pair) (P : Driver H E G ρ (Option Sig)) : PMF Outcome :=
  (World.plain H E).env.law ((fun r => (r.1, {y | y ∈ r.2.2}, {m | m ∈ r.2.1})) <$> G.onShares ρ _ C cap a s P)
/-- A bound on the chance that a coin of one check meets a node. -/
def nodeChance (G : Engine Γ) : ℝ := G.deep * (15 / Fintype.card (G.K .two) + 15 / Fintype.card (G.K .short))
end Driver

/-- The sizes of the design: check fields of at least `2²⁵⁶`, of `p²⁶` and of `q¹¹` elements, digests of 64 bytes, MACs of 32, and a cap of at most `2¹⁶` on the
attempts and on the gates of a run. -/
structure Sized {Γ : Profile} (G : Engine Γ) : Prop where
  two : 2 ^ 256 ≤ Fintype.card (G.K .two)
  short : Fintype.card (G.K .short) = 1021 ^ 26
  long : Fintype.card (G.K .long) = q ^ 11
  digest : Fintype.card G.Dg = 2 ^ 512
  mac : Fintype.card G.Mac = 2 ^ 256
  most : G.most ≤ 2 ^ 16
/-- For short verdicts (`brief`) and for whole ones: the least number of values that Verdict keeps in a ring, the number of tests that the figures count,
and the exponent of their bound. Short verdicts keep 160 bits, 16 residues modulo `p` and seven modulo `q`. -/
def least (brief : Bool) : ℕ := if brief then 1021 ^ 16 else q ^ 11
def tried (brief : Bool) : ℕ := if brief then 7 * 2 ^ 70 else 2 ^ 100
def margin (brief : Bool) : ℕ := if brief then 87 else 123
end Engine
open Engine

/-- **Honest runs sign.** A run on `k` attempts and `g` gates gives on slots what it gives over the ideal engine, but for the chance
that a coin meets a node. The claims of `Statement.Completes` say what that is. -/
def Signs : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ ρ) (known : G.Streams) (points : G.H → G.Wires) (l : G.Plan) (k g : ℕ),
  Completes.Fits C s x → G.Valid → C ⊆ G.plus.1 → 0 < k → 0 < g → k ≤ cap → k ≤ G.most → g ≤ G.most → G.most ≤ 2 ^ 16 →
  statDist (outcome H E C cap a s (sign H E C (a, image a.2 s) known points x l k g))
    (Completes.outcome H C cap a s (Completes.sign H C · x k g)) ≤ k * G.nodeChance
/-- **The stock loop.** With a gate for each attempt, the run gives the first signature among `k` stock passes, where a pass also fails
if a part overflows its slots, but for the same chance. -/
def StockLoop : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ ρ) (known : G.Streams) (points : G.H → G.Wires) (l : G.Plan) (k g : ℕ),
  Completes.Fits C s x → G.Valid → C ⊆ G.plus.1 → 0 < k → k ≤ g → k ≤ cap → g ≤ G.most → G.most ≤ 2 ^ 16 →
  statDist (outcome H E C cap a s (sign H E C (a, image a.2 s) known points x l k g)) (Completes.expected H a s x.msg fun mu =>
    firstSome (Completes.cappedPass (LowerBounds.Exact.fixedHash H) Γ.σ a.2 s mu) k) ≤ k * G.nodeChance
/-- **A carried part.** One attempt, and a second batch and run on its kept part after a mark on the low part, give on slots what the
honest coordinator over the ideal engine gives, but for the chance that a coin meets a node. -/
def SignsCarried : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (x : Session Γ ρ) (known later : G.Streams) (points : G.H → G.Wires) (l l' : G.Plan),
  Completes.Fits C s x → G.Valid → C ⊆ G.plus.1 → Γ.carry = true → 2 ≤ cap → 1 ≤ G.most →
  statDist (outcome H E C cap a s (signCarried H E C (a, image a.2 s) known points x l later l'))
    (Completes.outcome H C cap a s (Completes.signCarried H C · x)) ≤ G.nodeChance
/-- **A signed message was approved** by all honest members of a set of approvers, so by at least one honest party, whatever the
streams and the oracle give. This is a fact on the mark of the game, and it would hold for parties that keep the rules on items and runs and test no sum. It says how to
read "signed". A test of approval that passes by chance leaves the message unsigned, so it counts for the forger, and `bound` pays for
it. -/
def Approved : Prop := ∀ (H : Bytes → Out) (E : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (cap : ℕ)
    (a : Rho × Mat) (s : Pair) (hid : G.Streams) (α : Type) (B : G.Caller ρ (.plain H E) α), Γ.Valid → #C ≤ Γ.f →
  Leaves (fun r : α × G.Mem ρ × Protocol.State Γ.N (Held ρ) => ∀ m ∈ r.2.2.signed, ∃ S : Finset G.H, #S = Γ.approvers ∧
      (∀ j ∈ S, j ∉ C → m ∈ (r.2.2.party j).approves) ∧ ∃ j ∈ S, j ∉ C)
    (B.serve (front (·.elim) call (fun y => pure (H y)) (a, image a.2 s) (parties ρ C cap (fun y => pure (H y)) a s hid))
      (Mem.start G ρ, Protocol.State.start (Held.empty ρ)))
/-- **The premises can be met,** on any number `κ` of slots, at the design's test slots and sizes, with four levels modulo `p` and three on bits,
all layouts, and short or whole verdicts. With `pack`, Fetch is packed, and so is Top after a round of approval. With `lever` too, Low and
Release are packed. With `direct`, Low reads `x` as a wire. Each slot fills its bundles from the first, so a round has as many bundles as its
fullest slot needs. One engine serves all corrupt sets, and only `C⁺` depends on the set. -/
def PremisesMet : Prop := ∀ (Γ : Profile) (κ : ℕ) (pack lever direct brief : Bool), Γ.Valid → Γ.σ = design → 1 ≤ κ → Γ.N + κ ≤ 256 →
  (pack → Γ.T = Γ.M ∧ 2 * Γ.f + κ ≤ Γ.M ∧ κ ≤ Γ.f + 1) →
  (pack → lever → Γ.late → ∀ O k, ∀ S ⊆ O, Γ.M < #S + κ → Γ.Opens O k S) →
  ∃ G : Engine Γ, G.Sized ∧ G.most = 2 ^ 16 ∧ Nat.card G.E = 256 ∧ G.wide = 8 ∧ G.kappa = κ ∧ G.deep = 4 ∧ G.levels true = 3 ∧
    (∀ one, (G.blocks one .short).length = 4 ∧ (G.blocks one .two).length = 3) ∧ (∀ L, G.admits L) ∧ G.direct = direct ∧
    (∀ c x, G.packs c x ↔ pack ∧ Packable Γ c x ∧ (c = .long → lever)) ∧
    (∀ c D h, ∀ y ∈ D, (G.pos c D h y).1.val * G.width c + (G.pos c D h y).2 < #{y' ∈ D | h y' = h y}) ∧
    (brief → Fintype.card (G.Vd .two) = 2 ^ 160 ∧ Fintype.card (G.Vd .short) = 1021 ^ 16 ∧ Fintype.card (G.Vd .long) = q ^ 7) ∧
    ∀ C : Finset (Fin Γ.N), #C ≤ Γ.f → ∃ U, ({ G with plus := U } : Engine Γ).Fits C (least brief)
/-- **Profiles for these premises.** For `f` corrupt among `M` holders on `κ` slots, as 1 of 4 on 2, 2 of 7 on 3, 3 of 10 on 4, 4 of 13 on 5 and 8 of 25
on 9, a valid profile has all holders online, `f + 1` approvers, the short schedule, a round of approval and the late mark, and lets a
place of Low open once `M - κ + 1` parties have sent. -/
def ProfilesMet : Prop := ∀ y ∈ [(1, 4, 2), (2, 7, 3), (3, 10, 4), (4, 13, 5), (8, 25, 9)], ∃ Γ : Profile,
  Γ.Valid ∧ Γ.σ = design ∧ Γ.f = y.1 ∧ Γ.N = y.2.1 ∧ Γ.M = y.2.1 ∧ Γ.T = y.2.1 ∧ Γ.approvers = y.1 + 1 ∧ Γ.fast ∧ Γ.approval ∧ Γ.late ∧
    Γ.carry ∧ 2 * Γ.f + y.2.2 ≤ Γ.M ∧ y.2.2 ≤ Γ.f + 1 ∧ ∀ O k S, Γ.Opens O k S ↔ O ⊆ S ∨ Γ.M < #S + y.2.2
/-- With four levels, a coin of one check meets a node with chance under `2⁻²⁴⁹`. -/
def NodeFigure : Prop := ∀ (Γ : Profile) (G : Engine Γ), G.Sized → G.deep ≤ 4 → G.nodeChance < 1 / 2 ^ 249
/-- **For each call,** `ε_call < 2⁻²⁵¹` at the sizes of the design. -/
def PerCall : Prop := ∀ (Γ : Profile) (G : Engine Γ), G.Sized → G.perCall < 1 / 2 ^ 251
/-- **The terms of runs.** At `2¹²⁸` calls of `H'` and offers and `2¹⁰⁰` approvals, they sum to less than `2⁻¹²³` for whole verdicts and `2¹⁰⁰` tests,
and to less than `2⁻⁸⁷` for short verdicts and `7 · 2⁷⁰` tests, which covers three tests by each of up to 29 parties on `5.14 · 2⁶⁴` attempts. The terms
for batches and for streams from keys are not among them (`Statement.Simulator`). -/
def RunsBound : Prop := ∀ (Γ : Profile) (G : Engine Γ) (n : Counts) (brief : Bool), G.Sized → n.calls ≤ 2 ^ 128 → n.offers ≤ 2 ^ 128 →
  n.tests ≤ tried brief → n.approvals ≤ 2 ^ 100 → G.bound n (least brief) < 1 / 2 ^ margin brief
/-- **The reduction at these sizes.** The game on slots is won at most `2⁻¹²³` more often than the game over the ideal engine, or `2⁻⁸⁷` with
short verdicts. -/
def AtSize : Prop := ∀ (H : Bytes → Out) (expandA : Rho → Mat) (Γ : Profile) (G : Engine Γ) (ρ : Rule) (C : Finset G.H) (cap : ℕ)
    (strong brief : Bool) (B : G.Forger ρ (.plain H expandA)) (n : Counts), G.Fits C (least brief) → G.Sized →
  (∀ pk, n.Bound (B pk)) → n.calls ≤ 2 ^ 128 → n.offers ≤ 2 ^ 128 → n.tests ≤ tried brief → n.approvals ≤ 2 ^ 100 →
  let W : World := .plain H expandA
  W.Pr (G.game ρ W C cap strong B) ≤ W.Pr (Protocol.game W Γ ρ C cap strong (G.toValues ρ W C B)) + 1 / 2 ^ margin brief
end ExactSeeds.SlotRuns
