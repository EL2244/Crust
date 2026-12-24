-- Counterpart under static corruption: `MoulinHelped.Model.Party`.
import Moulin.Proof.Signer.Whole.Prep
import MoulinHelped.Adaptive.Static.Model.PackedDeal
/-! # An honest party up to the commit point: openings, the check, rounding and the audit

This file is the static model at a given set of corrupt parties (the class Bad). It claims nothing on falls.

A party sends one message in each round and waits for the coordinator's reply. Its steps read the replies alone, and
each message is a function of what the party holds. In a batch the parties open masked values untested, test them all
at once by the batched check and a degree test, and then commit: they echo that they have passed, and later steps read
the outputs alone. No message before the commit point reads a share of the key.

What is ideal here. Pairwise streams are uniform, so pseudorandom functions, run keys and rejection of out-of-range
words do not occur. A seed stands as the dither that it gives. Commitments to seeds and run keys reveal nothing and
are absent, and so are the ciphertexts that set up pairwise keys. So nothing binds a party's streams or dithers when it
falls, and the step to bytes under falls needs programmed oracles and a term for ML-KEM. The coordinator names the audited candidates and the
rows of the audit.

What gives the adversary more than the protocol does. Messages are not parsed. Points may be any rising numbers in [1, 128]. Approvals by the application are left to a later layer. Erasure is not modelled, and the steps
after the commit point read the outputs alone.

This file starts at round 3. Rounds 1 and 2, the last rounds of a run and resharing stand in Task, Game, PackedParty
and Online, and the deposit and the four rounds in Fast. This folder has no bytes.

Messages are values of any length, and Fit, Own and Auth compare them whole, so over ideal channels these tests have
no finite cost. A party complains in key generation and resharing too, and the audit takes any half of the candidates
and any rows, which adds power for the adversary. Nothing is erased, so a fall shows erased values too, which only
helps the adversary. Copies of a process are not modelled. The branches of the sealed layer are left out. -/
open Moulin MoulinMajority MoulinMajority.Check
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {α β O Q : Type} {R : Q → Type}
variable {G : Setup} (t : Task G) (P : Plan) (i : Party G) (o : PartyState G)

/-- A message, less its authentication tags: a vector that the coordinator sums over senders, one for the coordinator
alone, an entry for each party, the entries of the deals, the audited dithers, and the covered openings of a packed
batch. -/
structure Message (G : Setup) where
  (sum toCoordinator : Vals := 0) (entry : Party G → Vals := 0) (deal : Bool → Party G → Vals := 0) (seeds : ℕ → Option Common.Pair := fun _ => none)
  (covered : Vals := 0)
/-- The part of a reply that all parties get: a sum, a word of the coordinator's own, a list of entries, the parties'
nonces, the session identifier, the audited candidates and rows, the request that opens a signing session with its kind, and further
data that no step of a party reads. -/
structure Broadcast (G : Setup) where
  (sum word : Vals := 0) (list : Party G → Vals := 0) (nonces : Party G → ℕ ⊕ ℕ := fun _ => .inr 0) (sid : Common.Dig := 0)
  (audited : Finset ℕ := ∅) (rows : ℕ → ℕ → Bool := fun _ _ => false) (request : List ℕ × Common.Bytes := ([], []))
  (fast : Bool := false) (aux : List ℕ := [])
/-- The steps that the game or the simulator must tell apart: the commit point, the openings of w, v and b (in the fast phase b does not open, and accept marks
the third round), the last round
of the fast phase, and round k of the tag test. -/
inductive Step
  | other | commit | w (A : Common.Mat) (image : ℕ → Common.Vec 6 Common.Fq) | testValue (c : ℕ → Option Shared.Gauss.Chal) | accept (testVal : ℕ → Option Fp)
  | release (testVal : ℕ → Option Fp) | tag (k of : ℕ) (x : (Output → Vals) → Vals) (s : Vals)
/-- One outgoing message. In the fast phase, holds tests the party's last message with its pad, and shown gives the part
of the padded sum that leaves. -/
structure Outgoing (G : Setup) (O : Type) where
  (body : O → Message G := fun _ => {}) (echo : Finset (Party G) := ∅) (lists spread : Bool := false) (step : Step := .other)
  (holds : Vals → Prop := fun _ => True) (shown : Vals → Vals := id)
/-- A party's steps: send a message and wait for the reply and the entry of each party, ask the game for a service,
finish, or abort. -/
inductive PartySteps (G : Setup) (O Q : Type) (R : Q → Type) (β : Type)
  | done (b : β) | fail | send (m : Outgoing G O) (k : Broadcast G → (Party G → Vals) → PartySteps G O Q R β) | ask (x : Q) (k : R x → PartySteps G O Q R β)
/-- Runs one sequence of steps after another. -/
def PartySteps.bind : PartySteps G O Q R α → (α → PartySteps G O Q R β) → PartySteps G O Q R β
  | done a, f => f a
  | fail, _ => fail
  | send m k, f => send m fun r l => (k r l).bind f
  | ask x k, f => ask x fun r => (k r).bind f
instance : Monad (PartySteps G O Q R) := { pure := .done, bind := PartySteps.bind }
/-- One round. -/
def exchange (m : Outgoing G O) : PartySteps G O Q R (Broadcast G × (Party G → Vals)) := .send m fun r l => .done (r, l)
/-- Abort unless p holds. -/
def require (p : Prop) : PartySteps G O Q R Unit := if p then .done () else .fail
/-- The coefficients of the polynomial of degree f through the entries l of the parties s, or an abort if they do not fit. -/
def fitted (s : Finset (Party G)) (f : ℕ) (l : Party G → Vals) : PartySteps G O Q R (ℕ → Vals) := (fit G.point s f l).elim .fail .done
/-- A round in which each party of s publishes its point x, authenticated among the parties echo. It gives all entries. -/
def listing (s echo : Finset (Party G)) (x : O → Vals) (step : Step := .other) : PartySteps G O Q R (Party G → Vals) :=
  (·.2) <$> exchange { body := fun o => { entry := fun _ => if i ∈ s then x o else 0 }, echo := echo, lists := i ∈ s, step := step }
/-- Steps before the commit point. -/
abbrev PreCommit (G : Setup) := PartySteps G (PartyState G) Empty fun _ => Unit

/-- A relation less its mask, with the opened value. -/
abbrev OpenedRelation := (List (Affine × Affine) × Affine) × Fp
/-- The mask of each relation, taken in order from the cursors n. -/
def assign : List (Relation Affine) → (Bool → ℕ) → List Affine × (Bool → ℕ)
  | [], n => ([], n)
  | c :: l, n => let y := assign l fun b => if c.mask = some b then n b + 1 else n b
    (c.mask.elim 0 (fun b => cell b (n b)) :: y.1, y.2)
/-- A relation evaluated on a party's points. -/
def onPoints (a : Affine → Fp) (c : List (Affine × Affine) × Affine) : Fp := (c.1.map fun p => a p.1 * a p.2).sum + a c.2
/-- Runs a program from round n on. In each round the dealers send their padded, weighted values of the relations, and the
coordinator returns the sums. It gives the result, all opened relations and the number of the next round. -/
def Plan.openings : Program Affine β → (Bool → ℕ) → List OpenedRelation → ℕ → (PartyState G → Message G) → PreCommit G (β × List OpenedRelation × ℕ)
  | .done b, _, seen, n, _ => .done (b, seen, n)
  | .fail, _, _, _, _ => .fail
  | .step c k, at', seen, n, x => let m := assign c at'; let l := List.zipWith (fun c r => (c.pairs, c.v - r)) c m.1
    .send { body := fun o => { x o with sum := o.padded t i n l.length fun j => l[j]?.elim 0 (onPoints (P.eval t i o)) } } fun r _ =>
      let y := (List.range l.length).map fun j => (r.sum j).1
      openings (k (List.zipWith (fun r y => (y, r + y • (1 : Affine))) m.1 y)) m.2 (seen ++ l.zip y) (n + 1) fun _ => {}
/-- All opened relations as one inner product, where relation number k weighs r^k. -/
def combined (a : Affine → Fp) (r : Kp) (l : List OpenedRelation) : InnerProduct :=
  let p := l.zipIdx.flatMap fun y => y.1.1.1.map (y.2, ·)
  ⟨fun n => p[n]?.elim 0 fun z => a z.2.1 • r ^ (z.1 + 1), fun n => p[n]?.elim 0 fun z => algebraMap Fp Kp (a z.2.2),
    (l.zipIdx.map fun y => (y.1.2 - a y.1.1.2) • r ^ (y.2 + 1)).sum⟩
/-- The element of Kp at place n among the random values of the check. -/
def Plan.quad (a : Affine → Fp) (n : ℕ) : Kp := ofCoords fun c => a (cell false (P.signs + P.masks + n + c))
/-- The first fold: k1 pieces at the even powers of a root of unity, and further points at the odd powers. -/
def Plan.second : Fold := let w : Fp := 7 ^ ((Moulin.P - 1) / (2 * P.k1))
  ⟨P.k1, P.k2, 0, fun n => if n < P.k1 then w ^ (2 * n) else w ^ (2 * (n - P.k1) + 1)⟩
/-- The second fold, down to one product, with a random pair at the point 0. -/
def Plan.fourth : Fold := ⟨P.k2 + 1, 1, 1, Nat.cast⟩
/-- Elements of Kp as values mod P, eight in a row. -/
def flatten (x : ℕ → Kp) (n : ℕ) : Fp := Check.coords (x (n / 8)) (.ofNat 8 n)
/-- Opens a shared random challenge, whose points must fit degree f. -/
def openCoin (x : PartyState G → Vals) : PreCommit G (Kp × Kq) := do
  pure (wide ((← fitted t.dealers.toFinset t.f (← listing i t.dealers.toFinset ∅ x)) 0))
/-- The opening of one fold, in round n. -/
def foldRound (n : ℕ) (R : Fold) (x : PartyState G → ℕ → Kp) : PreCommit G Sums := do
  let (r, _) ← exchange { body := fun o => { sum := o.padded t i n (16 * R.len - 16) (flatten (x o)) } }
  pure fun m => (wide (skip (8 * m, 0) r.sum)).1
/-- The batched check on the opened relations l, from round n on: a challenge, a fold, a challenge, a fold, a challenge,
and the opening of one masked product. The last round also carries the degree test on all dealt values of both deals
and both fields, but for the 16 plain values mod q, which the first round opens and tests. -/
def Plan.check (l : List OpenedRelation) (n : ℕ) : PreCommit G Unit := do
  let a := P.eval t i; let ch (o : PartyState G) := P.quad (a o); let D := t.dealers.toFinset
  let r₀ ← openCoin t i fun o => narrow (ch o 0, (wide (P.points t i o false)).2)
  let c₁ (o) := combined (a o) r₀.1 l; let ρ₂ (o m) := ch o (24 + 8 * m)
  let τ₂ ← foldRound t i (n + 1) P.second fun o => P.second.masked (c₁ o) (ρ₂ o)
  let (r₁, _) ← openCoin t i fun o => narrow (ch o 8, 0)
  let c₃ (o) := (P.second.folded (c₁ o) (ρ₂ o) τ₂ r₁).cons (ch o (16 * P.k1 + 8)) (ch o (16 * P.k1 + 16))
  let ρ₄ (o m) := ch o (16 * P.k1 + 24 + 8 * m)
  let τ₄ ← foldRound t i (n + 3) P.fourth fun o => P.fourth.masked (c₃ o) (ρ₄ o)
  let (r₂, _) ← openCoin t i fun o => narrow (ch o 16, 0)
  require (∀ e ∈ Icc 1 P.k2, r₂ ≠ (e : Kp))
  let l ← listing i t.parties t.parties fun o => let c := P.fourth.folded (c₃ o) (ρ₄ o) τ₄ r₂
    let plain := (wide (fitSum ((P.count t false).1 - 8, 0) r₀ (P.points t i o false))).1
    cat (8, 16) (fitSum (P.kept, P.keptModQ) r₀ (P.points t i o true))
      (if i ∈ D then cut (32, 0) (ofP (flatten (nth ![c.x 0, c.y 0, c.z, plain]))) else 0)
  let v ← fitted D t.f fun j => skip (8, 16) (l j)
  require ((wide (v 0)).1 * (wide (skip (8, 0) (v 0))).1 = (wide (skip (16, 0) (v 0))).1)
  let _ ← fitted t.parties t.f fun j => cut (8, 16) (l j)

/-- A vector of 2,816 values as its two parts, which face s1 and s2. -/
def both (x : ℕ → α) : Both α := (fun k => x k, fun k => x (1280 + k))
/-- The two parts as one vector. -/
def flat [Zero α] (v : Both α) (k : ℕ) : α := if k < 1280 then nth v.1 k else nth v.2 (k - 1280)
/-- Rounds a vector mod P, with the dither d, to integers that stand for x / (2 g) modulo q, where g is the scale of the row. -/
def rounded (x : ℕ → Fp) (d : Common.Pair) : Common.Pair := d + residue t.row (both x) d
/-- The points of the rounding masks mod P and of their partners mod q. -/
def Plan.nonceMask : Vals := if t.slots = 0 then P.points t i o true else Packed.nonceMask t i o
/-- A rounding party's Lagrange weight times these points. -/
def Plan.weightedMask : Vals := weightIn t.rounders i • P.nonceMask t i o
/-- Its additive share mod P, with a pad that cancels in the sum. -/
def Plan.additiveShare (n : ℕ) : Fp := (P.weightedMask t i o n + padOver i t.rounders o.streams .rounding n).1
/-- Its rounded share for candidate c. -/
def Plan.roundedShare (c : ℕ) : Common.Pair := rounded t (after (2816 * c) (P.additiveShare t i o)) (o.dither c)
/-- What a rounding party tells the coordinator: its rounded shares less its share of the mask mod q, under a pad. -/
def Plan.roundingMessage : Vals := if i ∈ t.rounders then cut (0, 2816 * t.candidates) (ofQ (fun n => (flat (P.roundedShare t i o (n / 2816)) (n % 2816) : ℤ)) -
  P.weightedMask t i o + padOver i t.rounders o.streams .rounding) else 0
/-- The audit: the dithers of the audited candidates, and the points of 40 random subset sums of their masks. -/
def Plan.audit (r : Broadcast G) : Message G where
  seeds c := if i ∈ t.rounders ∧ c ∈ r.audited then o.dither c else none
  toCoordinator := cut (40, 40) fun g => ∑ n ∈ range (2816 * t.audits) with r.rows g n,
    (if n % 2816 < 1280 then (t.row.lift1 : Fp) else t.row.lift2, 1) *
      P.nonceMask t i o (2816 * (r.audited.sort (· ≤ ·)).getD (n / 2816) 0 + n % 2816)
/-- The candidate that serves attempt number k: the k-th candidate that is not audited. -/
def candidateOf (r : Broadcast G) (k : ℕ) : ℕ := ((List.range t.candidates).filter (· ∉ r.audited)).getD k 0

/-- What a party takes past the commit point: the public outputs, and each party's points of the outputs as a function of
what it holds. -/
structure PrepResult (G : Setup) where (revealed : ℕ → Option (ℕ → Fp)) (out : Party G → PartyState G → Output → Vals)
/-- The plain engine, from the opening of the squares to the commit point. Each square must be a nonzero square. A sign is
a / √(a²). -/
def Plan.engine : PreCommit G (PrepResult G) := do
  let a (n) := cell false n
  let (r, _) ← exchange { echo := t.parties, body := fun o =>
    { sum := o.padded t i 3 P.signs fun n => P.eval t i o (a n) ^ 2, toCoordinator := P.roundingMessage t i o } }
  require ((∀ n < P.signs, (r.sum n).1 ≠ 0 ∧ IsSquare (r.sum n).1) ∧ #r.audited = t.attempts ∧ r.audited ⊆ range (2 * t.attempts))
  let (out, seen, n) ← P.openings t i (P.program (fun n => (sqrtLow (r.sum n).1)⁻¹ • a n) (candidateOf t r)) (if · then P.firstKeptMask else P.signs)
    ((List.range P.signs).map fun n => (([(a n, a n)], 0), (r.sum n).1)) 4 fun o => if t.attempts = 0 then {} else P.audit t i o r
  P.check t i seen n
  let _ ← exchange { echo := t.parties, step := .commit }
  pure ⟨out.revealed, fun i o x k => (P.eval t i o (out.shared x k), match x with
    | .tieMask => if t.attempts = 0 ∧ k < 1301 then (P.points t i o true k).2 else 0
    | .macKeys => let n := if t.attempts = 0 then (1301, 1328) else (5632 * t.attempts, t.macCount.2)
      if k < n.2 then (P.points t i o true (n.1 + k)).2 else 0
    | .tagTest => if t.attempts = 0 ∧ k < 112 then (P.points t i o true (2629 + k)).2 else 0
    | .nonce τ => if (out.revealed τ).isSome ∧ k < 2816 then (P.points t i o true (2816 * candidateOf t r τ + k)).2 else 0
    | _ => 0)⟩
end MoulinHelped.Adaptive
