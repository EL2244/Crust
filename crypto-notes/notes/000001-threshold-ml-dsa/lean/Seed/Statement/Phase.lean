import Seed.Statement.PhaseMember
/-! # The keys phase beside an adversarial log

Honest parties run the machine of Seed.Statement.PhaseMember for one table. The adversary hands each its deliveries
round by round, shows different posts to different parties, and corrupts parties at any time. A party is exposed if it
is corrupted before its erasure, and the game exposes limit parties at most.

What is ideal. Signatures: a post counts if its key signed it or was read. Digests are the objects themselves. Secrets:
the KEM is any one; batch seeds, and the key seeds and coins of ciphertexts that a seed gives, are any fixed values,
which the adversary may know; H refuses an outside call that holds the batch seed or shared key of its address while
that secret is hidden (in the protocol such a call is the event Guess or Hit); and the game refuses a round at the event
Fail, in which an honest ciphertext to an honest key does not decapsulate. A replay that meets two shown seeds whose
ciphertext fails under listed keys is Jammed: it may find nobody, and the log then counts as late. The tails are any
fixed sharing of degree f, which the adversary may know too. The chain: the call fix stands for a final root. Dealt
values, blinding values, streams and weights come from random oracles. H takes an exposed party's seeds and the keys of
ciphertexts from and to it. All else in its memory follows from these and from its deliveries. A party erases once,
after its last post under the phase's key or at any earlier time; a party corrupted after that shows nothing more here,
and its long-term key signs for it. Adversaries are classical.

The bounds hold the term Split alone. Seed.Statement.PhaseKem brings back Guess, Hit and Fail and bounds a jam, and
PhaseDigests brings back Collide. EpochReal brings back Forge for secrecy and final roots, and the tie's BatchTop does
for one use, blame and squares. The two worlds of the claim Simulated run on their own draws, and the call secret gives
the challenger its values.

What is not claimed or modelled. Progress: a decoder that never answers meets Ok, which asks decoding of true points
alone, and the chance that a view gets no key is no clause here. Parts and slices sent peer to peer, restarts and
squares read from any party are outside, and one withheld part makes the log late, which silences blame. Each dealer
deals |I| places in each batch, as many as f + 1 extracted rows need (193 a key at N = 128, where a full batch of the
code deals 97), and both lists have the same columns. No theorem here removes this padding. Theorem 1 of proofs/varve-padding.md carries the bounds of the
layers with real digests to the specified widths, at added terms and under one more rule on malformed slices, and the claims here reach these widths only
through those layers. X starts with the parties off the join list
also with no deadline, where the specification starts the phase only if there are none. -/
noncomputable section
namespace Seed.Phase
open Classical Finset Common
/-- Batch seeds and the types of the KEM. -/
structure Kinds where
  (Bs Sd Cn EK DK Ct : Type)
  [finBs : Fintype Bs] [finEK : Fintype EK] [finCt : Fintype Ct]
attribute [instance] Kinds.finBs Kinds.finEK Kinds.finCt
variable (F : Type) [Field F] (A : Kinds) (K G Col I V Dg Tl Root : Type) (k f : ℕ)

/-- Digests are the objects. -/
abbrev Name (F : Type) (f : ℕ) := Fin (f + 2) × Finset F
abbrev Run (F : Type) (A : Kinds) (f : ℕ) := Name F f × (F → Option A.EK)
instance : DecidableEq (Run F A f) := Classical.decEq _
abbrev PartD := Option (A.Ct × (Bool → Option ((I → F) × (Fin k → F))))
abbrev Id := Run F A f × F × (F → PartD F A I k) × (Bool → F → Fin k → F)
abbrev Counted := Run F A f × (F → Option (Id F A I k f))
abbrev symbols : Types where
  G := G; Col := Col; I := I; V := V; Dg := Dg; Tl := Tl; Bs := A.Bs; Sd := A.Sd; Cn := A.Cn; EK := A.EK; DK := A.DK
  Ct := A.Ct; Key := K; Name := Name F f; Run := Run F A f; PartD := PartD F A I k; Id := Id F A I k f
  Counted := Counted F A I k f; SliceD := Option (Col → F)
  Read := Counted F A I k f × (F → Option (F → Option (Col → F))); Go := Counted F A I k f × (Fin (f + 1) × Col → F)
  Root := Root; Junk := K; k := k; f := f

/-- base gives the committee, the KEM, matrices, orders, decoders, layout and forms. seed gives the batch seeds, and
kemSeed and coins what a batch seed gives for the KEM. solve gives values and tails with given digits and a given opened
list, and cover a change of values that hides a change of tails. -/
structure Core where
  base : Plan F (symbols F A K G Col I V Dg Tl Root k f)
  seed : Name F f → F → A.Bs
  kemSeed : Name F f → F → A.Bs → A.Sd
  coins : Run F A f → F → A.Bs → F → A.Cn
  limit : ℕ
  solve : (Fin (f + 1) × Col → F) → (Dg → F) → (Fin (f + 1) × Col → F) → (V → F) × (Tl → F)
  cover : (Fin (f + 1) × Col → F) → (Dg → F) → (Tl → F) →ₗ[F] (V → F)
/-- What the session leaves: the parties off its join list, the points of the tails, and the parties that hold
theirs. -/
structure Game extends Core F A K G Col I V Dg Tl Root k f where
  first : Finset F
  tail : F → Tl → F
  holds : Finset F

variable {F A K G Col I V Dg Tl Root k f} {α : Type}
namespace Core
variable (w : Core F A K G Col I V Dg Tl Root k f)
abbrev τ (_ : Core F A K G Col I V Dg Tl Root k f) : Types := symbols F A K G Col I V Dg Tl Root k f
def plan : Plan F w.τ := { w.base with
  name := Prod.mk, run := Prod.mk, part := id, id := fun r i d => (r, i, d), counted := Prod.mk, slice := id
  read := Prod.mk, go := Prod.mk, junky := (· = none) }
/-- The key pair that party j's seed s gives in a batch, and the key with which an honest j joins. -/
def pair (n : w.τ.Name) (j : F) (s : A.Bs) : A.EK × A.DK := w.base.kem.keygen (w.kemSeed n j s)
def keyOf (n : w.τ.Name) (j : F) : A.EK := (w.pair n j (w.seed n j)).1
/-- The shared key of the honest ciphertext from i to j in the run r. -/
def shared (r : w.τ.Run) (i j : F) : Option K :=
  (r.2 j).map fun ek => (w.base.kem.encaps ek (w.coins r i (w.seed r.1 i) j)).2
/-- The ciphertext that the seed s of i gives for the key from the seed s' of j decapsulates. No party makes one for
itself. -/
def Opens (r : w.τ.Run) (i j : F) (s s' : A.Bs) : Prop := i = j ∨
  let c := w.base.kem.encaps (w.pair r.1 j s').1 (w.coins r i s j); w.base.kem.decaps (w.pair r.1 j s').2 c.1 = c.2

/-- The random oracles, and the values that the second world gives its challenger: a sign for each squared value, and
fresh values for the others. -/
structure Draws where
  values : w.τ.Run → F → A.Bs → I → F
  blind : w.τ.Run → F → A.Bs → Fin k → F
  stream : w.τ.Run → Bool → F → F → w.τ.Key → Point F w.τ
  weigh : w.τ.Run → Bool → F → (F → w.τ.PartD) → G
  flip : V → Bool
  fresh : V → F

/-- A change of the polynomials that the dealers of a run share, by sharing, dealer and point. m is the state of a
member of the run. The simulator keeps the digits, the run's own polynomials, their change so far and tails of its
    own. -/
structure Shift where
  m : Member F w.τ
  poly : Bool → F → F → I → F
  digits : Dg → F := 0
  (own moved : F → V → F)
  tail : Option (F → Tl → F)

variable {w} (z : w.Draws) (δ : w.Shift)
/-- The tables, with the change taken up by the true seeds' coins and streams. Parts and responses stay. -/
def tables : Tables F w.τ :=
  let blindOf κ i x := w.base.check (active w.plan δ.m) κ
    (z.weigh (runOf w.plan δ.m) κ i (((δ.m.held i).map (·.1)).getD fun _ => none)) (δ.poly κ i x)
  { kemSeed := w.kemSeed, coins := w.coins, weigh := z.weigh
    values := fun r i s => z.values r i s + if r = runOf w.plan δ.m ∧ s = w.seed r.1 i then δ.poly false i 0 else 0
    blind := fun r i s => z.blind r i s - if r = runOf w.plan δ.m ∧ s = w.seed r.1 i then blindOf false i 0 else 0
    stream := fun r κ i j c => z.stream r κ i j c +
      if r = runOf w.plan δ.m ∧ j ∈ active w.plan δ.m ∧ w.shared r i j = some c then (δ.poly κ i j, - blindOf κ i j)
      else 0 }

variable (w) in
inductive Call
  | hashStream (r : w.τ.Run) (κ : Bool) (i j : F) (c : w.τ.Key)
  | hashWeigh (r : w.τ.Run) (κ : Bool) (i : F) (d : F → w.τ.PartD)
  | coins (r : w.τ.Run) (i : F) (s : A.Bs) | corrupt (j : F) | erase (j : F)
  | round (j : F) (x : Inbox F w.τ) | fix (t : Root) | secret
abbrev Call.Reply : w.Call → Type
  | .hashStream .. => Option (Point F w.τ) | .hashWeigh .. => G | .coins .. => Option ((I → F) × (Fin k → F))
  | .corrupt _ => Unit | .erase _ => Unit | .round .. => Option (Option (Post F w.τ))
  | .fix _ => Unit | .secret => Option (V → F)

variable (w) in
/-- log holds each signed post. board holds the first delivery for each batch and step, and late says that a delivery
broke the rules of a timely log or jammed a replay. fixed holds the final roots, each with a flag for the premise on X
at that time. secret holds the values of the batch that went on, and shift the changes that the simulator has made. -/
structure State where
  corrupt : Finset F := ∅
  wiped : Finset F := ∅
  exposed : Finset F := ∅
  mem : F → Member F w.τ := fun _ => { out := ∅ }
  log : List (F × Ctx w.τ × Body F w.τ) := []
  board : w.τ.Name → Step → Option (F → Option (Body F w.τ)) := fun _ _ => none
  final : w.τ.Name → Option (Inbox F w.τ) := fun _ => none
  late : Bool := false
  fixed : List (Root × Bool) := []
  secret : Option (Option (V → F)) := none
  shift : w.Shift := ⟨{ out := ∅ }, 0, 0, 0, 0, none⟩
end Core

namespace Game
open Core
variable {w : Game F A K G Col I V Dg Tl Root k f} (z : w.Draws) (δ : w.Shift) (σ : w.State)
variable (w) in
abbrev init : w.State := { mem := fun _ => { out := w.first } }
def env (j : F) : Env F w.τ := ⟨j, (w.seed · j), if j ∈ w.holds then some (δ.tail.getD w.tail j) else none⟩
/-- A post of i counts as one of the step s under the context c. -/
def Counts (c : Ctx w.τ) (s : Step) (i : F) (b : Body F w.τ) : Prop := b.step = s ∧ (i ∈ σ.exposed ∨ (i, c, b) ∈ σ.log)
def filtered (x : Inbox F w.τ) : Inbox F w.τ :=
  (fun s i => (x.1 s i).filter fun y => Counts σ y.1 s i y.2.1, fun s i => (x.2 s i).filter fun y => Counts σ y.1 s i
      y.2)
/-- The first posts that party j reads. -/
def heard (j : F) (x : Inbox F w.τ) : Step → F → Option (Got F w.τ) := (view w.plan (σ.mem j) (filtered σ x)).1
/-- The event Fail at a round of j: the joins list all active parties and j's own key, and the coins of j's seed fail
under the key of an unexposed party. The game refuses such a round, as H refuses a hidden secret. -/
def Fail (j : F) (x : Inbox F w.τ) : Prop :=
  let m := σ.mem j; let J := joinsIn w.plan m (heard σ j x); let n := nameOf w.plan m
  m.last = some .join ∧ (∀ i ∈ active w.plan m, J i ≠ none) ∧ J j = some (w.keyOf n j) ∧
    ∃ i ∉ σ.exposed, J i = some (w.keyOf n i) ∧ ¬ w.Opens (n, J) j i (w.seed n j) (w.seed n i)
/-- A replay meets two shown seeds whose ciphertext fails under a key that the run lists. It may then find nobody. -/
def Jammed (j : F) (x : Inbox F w.τ) : Prop :=
  let m := σ.mem j; let sd := seedsIn w.plan m (heard σ j x); let r := runOf w.plan (catchUp w.plan m (filtered σ x))
  m.last = some .reveal ∧ ∃ i i', ∃ s ∈ sd i, ∃ s' ∈ sd i', r.2 i = some (w.pair r.1 i s).1 ∧
    r.2 i' = some (w.pair r.1 i' s').1 ∧ ¬ w.Opens r i i' s s'
/-- One round of an uncorrupted party on the join list. After its erasure it can only sign the root. -/
def out (j : F) (x : Inbox F w.τ) : Out F w.τ :=
  if j ∈ w.base.committee \ w.first ∧ j ∉ σ.corrupt ∧ (j ∉ σ.wiped ∨ (σ.mem j).last = some .gatherKeys) ∧
    ¬ Fail σ j x then
    round w.plan (tables z σ.shift) (env σ.shift j) (σ.mem j) (filtered σ x) else none
/-- The signed posts of a delivery, with no parts or slices. -/
def bare (x : Inbox F w.τ) : Inbox F w.τ := (fun s i => (x.1 s i).map fun a => (a.1, a.2.1, none, none), x.2)
/-- An uncorrupted party on the join list. -/
def Honest (j : F) : Prop := j ∈ w.base.committee \ w.first ∧ j ∉ σ.corrupt
/-- The delivery beside the seeds extends what the honest members of the batch n have read of the decisions: it holds
each such decision first or two of its sender, and a sender that one has marked is marked by all or has two there. -/
def Extends (n : w.τ.Name) (x : Inbox F w.τ) : Prop :=
  let v := under x (.name n); let two i := ∃ a ∈ v.1 .decide i, ∃ b ∈ v.2 .decide i, a.1 ≠ b
  ∀ j, Honest σ j → nameOf w.plan (σ.mem j) = n →
    (∀ i, ∀ y ∈ (σ.mem j).seen .decide i, (v.1 .decide i).map (·.1) = some y.2 ∨ two i) ∧
    ∀ l, Honest σ l → nameOf w.plan (σ.mem l) = n → ∀ i ∈ (σ.mem j).twice, i ∈ (σ.mem l).twice ∨ two i
/-- A delivery is timely if all get the same first posts for a step, with each part or slice that they name and with a
post of each uncorrupted active party. Decisions come at any time. Beside the seeds all get the same posts, and these meet Extends. -/
def Timely (j : F) (x : Inbox F w.τ) : Prop := ∀ s ∈ (σ.mem j).last, s ≠ .decide →
  let m := σ.mem j; let y := heard σ j x s
  (∀ b ∈ σ.board (nameOf w.plan m) s, b = fun i => (y i).map (·.1)) ∧
  (∀ i ∈ active w.plan m \ σ.corrupt, (y i).isSome) ∧
  (∀ i a, y i = some a → (∀ d, a.1 = .deal d → a.2.1 = d.1 j) ∧ ∀ c, a.1 = .spread c → a.2.2 = c j) ∧
  (s = .reveal → (∀ u ∈ σ.final (nameOf w.plan m), u = bare (filtered σ x)) ∧
    Extends σ (nameOf w.plan m) (filtered σ x))

/-! ## True values, and the simulator -/
variable [Fintype V] [Fintype Col]
/-- The polynomials of degree at most f through the points of all parties that extracted values from m's dealings. -/
def Through (m : Member F w.τ) (W : F → V → F) : Prop := Low f W ∧
  ∀ j, ∀ y ∈ (σ.mem j).values, countedOf w.plan (σ.mem j) = countedOf w.plan m → y = W j
/-- The polynomials of least degree through these points. When the phase goes on under the premise on X, more than 2f
parties hold points, and outside Split the degree is at most f. -/
def family (m : Member F w.τ) : F → V → F := through {j ∈ w.base.committee | (σ.mem j).values.isSome ∧
  countedOf w.plan (σ.mem j) = countedOf w.plan m} fun j => (σ.mem j).values.getD 0
/-- The polynomial that is 1 at 0 and 0 on C. -/
def vanish (C : Finset F) (x : F) : F := ∏ h ∈ C, (1 - x / h)
/-- Weights for the dealers in U whose sums with the powers l' < #U of the points are 1 at l' = l and else 0. -/
def weight (U : Finset F) (j : F) (l : ℕ) : F := if j ∈ U then (Lagrange.basis U id j).coeff l else 0
/-- Changes at the dealers of U whose extracted sums are D at the places pl. -/
def spreadTo {ι : Type} [Fintype ι] (pl : ι → I × ℕ) (U : Finset F) (D : ι → F) (j : F) (i : I) : F :=
  ∑ v, if (pl v).1 = i then weight U j (pl v).2 * D v else 0
/-- The second world's values: a sign times each squared value, and fresh ones else. -/
def target (a : V → F) (v : V) : F :=
  if ∃ s, w.base.square s = some v then (if z.flip v then - a v else a v) else z.fresh v
/-- Moves the values of δ's run by d through the dealers of U. The masks take up the change of the squares. -/
def push (δ : w.Shift) (U : Finset F) (d : F → V → F) : w.State :=
  let A := active w.plan δ.m; let W := δ.own + δ.moved
  { σ with
    mem := fun j => if countedOf w.plan (σ.mem j) = countedOf w.plan δ.m then
      { σ.mem j with values := (σ.mem j).values.map (· + d j) } else σ.mem j
    shift := { δ with
      moved := δ.moved + d
      poly := fun κ j x => δ.poly κ j x + if κ then spreadTo (w.base.mask A) U
        (fun s => ((w.base.square s).map fun v => W x v ^ 2 - (W x v + d x v) ^ 2).getD 0) j
        else spreadTo (w.base.place A) U (d x) j } }
/-- The simulator moves the values of m's batch to some that give the digits ω and the list o beside tails of its
own. -/
def moveTo (m : Member F w.τ) (ω : Dg → F) (o : Fin (f + 1) × Col → F) : w.State :=
  let W := family σ m; let u := w.solve (m.squares.getD 0) ω o
  let τ := through (insert 0 σ.exposed) fun x => if x = 0 then u.2 else w.tail x
  push σ ⟨m, 0, ω, W, 0, some τ⟩ (active w.plan m \ σ.exposed) fun x => vanish σ.exposed x • (u.1 - W 0)
/-- When m is the first to follow T goes, the simulator reads the digits and the list that the target gives. -/
def move (m : Member F w.τ) : w.State :=
  let t := target z (family σ m 0); let ω l := t (w.base.digit l)
  { moveTo σ m ω (w.base.lin (m.squares.getD 0) ω (t, w.tail 0)) with secret := some (some t) }
/-- Before h is exposed, the simulator gives its tails h's true point, and hands the constants of h's masks on to the
dealers that still stand. -/
def clean (h : F) : w.State := match σ.shift.tail with
  | none => σ
  | some τ =>
    let δ := σ.shift; let A := active w.plan δ.m; let U := A \ insert h σ.exposed; let ℓ := vanish σ.exposed
    let t := (ℓ h)⁻¹ • (w.tail h - τ h); let c := δ.poly true h 0
    push σ { δ with
      tail := some fun x => τ x + ℓ x • t
      poly := fun κ j x => δ.poly κ j x + if κ then
        ℓ x • ((∑ l ∈ range (#A - f), weight U j l * h ^ l) • c - if j = h then c else 0) else 0 }
      U fun x => ℓ x • w.cover (δ.m.squares.getD 0) δ.digits t
/-- What happens when m is the first to follow T goes. Without the premise on X the challenger gets nothing. -/
def goOn (real : Bool) (m : Member F w.τ) : w.State :=
  if f < #(m.out ∪ σ.exposed) then { σ with secret := some none }
  else if real then { σ with secret := some (some (family σ m 0)) } else move z σ m

/-- The state on which a round runs: the first post of digits is made after goOn. -/
def before (real : Bool) (j : F) (x : Inbox F w.τ) : w.State := match out z σ j x with
  | some (m, _) => if m.went ∧ σ.secret = none then goOn z σ real m else σ
  | none => σ
/-- Records the next state and the post of party j. -/
def record (j : F) (x : Inbox F w.τ) : w.State := match out z σ j x with
  | none => σ
  | some (m, y) => { σ with
      mem := Function.update σ.mem j m
      log := (y.map fun y => (j, y.1, y.2.1)).toList ++ σ.log
      late := σ.late || ¬ Timely σ j x || Jammed σ j x
      board := fun n s => if n = nameOf w.plan (σ.mem j) ∧ (σ.mem j).last = some s then σ.board n s <|>
        some fun i => (heard σ j x s i).map (·.1) else σ.board n s
      final := fun n => if n = nameOf w.plan (σ.mem j) ∧ (σ.mem j).last = some .reveal then σ.final n <|>
        some (bare (filtered σ x)) else σ.final n }
/-- Party j's long-term key signed the root, or was read. -/
def Signed (j : F) (t : Root) : Prop := j ∈ σ.corrupt ∨ (j, .sid, .show t) ∈ σ.log
def step (real : Bool) : w.Call → w.State
  | .corrupt j => if j ∈ σ.wiped ∪ σ.exposed ∪ w.first then { σ with corrupt := insert j σ.corrupt }
    else if j ∈ w.base.committee ∧ #σ.exposed < w.limit then
      { σ with corrupt := insert j σ.corrupt, exposed := insert j σ.exposed,
               mem := (clean σ j).mem, shift := (clean σ j).shift } else σ
  | .erase j => { σ with wiped := insert j σ.wiped }
  | .round j x => record z (before z σ real j x) j x
  | .fix t => if w.base.T ≤ #{j ∈ w.base.committee | Signed σ j t} then { σ with fixed :=
      (t, ∀ j, #((σ.mem j).out ∪ {i ∈ w.base.committee | i ∈ σ.corrupt}) ≤ f) :: σ.fixed } else σ
  | _ => σ

/-- Party i's seed for this batch is no longer hidden. -/
def Read (n : w.τ.Name) (i : F) : Prop := i ∈ σ.exposed ∨ (i, .name n, .reveal (w.seed n i)) ∈ σ.log
/-- H takes the key c at the address (r, i, j), unless it is the key of an honest ciphertext between hidden seeds. -/
def Open (r : w.τ.Run) (i j : F) (c : K) : Prop :=
  w.shared r i j ≠ some c ∨ Read σ r.1 i ∨ r.2 j ≠ some (w.keyOf r.1 j) ∨ Read σ r.1 j
def reply (real : Bool) : (x : w.Call) → x.Reply
  | .hashStream r κ i j c => if Open σ r i j c then some ((tables z σ.shift).stream r κ i j c) else none
  | .hashWeigh r κ i d => z.weigh r κ i d
  | .coins r i s => if s ≠ w.seed r.1 i ∨ Read σ r.1 i then
      some ((tables z σ.shift).values r i s, (tables z σ.shift).blind r i s) else none
  | .corrupt _ => ()
  | .erase _ => ()
  | .round j x => (out z (before z σ real j x) j x).map (·.2)
  | .fix _ => ()
  | .secret => σ.secret.join

/-! ## The claims -/
variable (w) in
def squaresOf (a : V → F) (s : Fin (f + 1) × Col) : F := ((w.base.square s).map fun v => a v ^ 2).getD 0
/-- A party followed T goes, and another followed other goes, passed that batch or showed a seed in it. -/
def TwoUses : Prop := ∃ j, (σ.mem j).went ∧ ∃ i,
  ((σ.mem i).went ∧ context w.plan (σ.mem i) .digits ≠ context w.plan (σ.mem j) .digits) ∨
  (σ.mem j).batch < (σ.mem i).batch ∨ ∃ X s, (i, .name ((σ.mem j).batch, X), .reveal s) ∈ σ.log
/-- A replay named an unexposed party or, with no deadline, left one out. -/
def Framed : Prop := ∃ j, (∃ y ∈ (σ.mem j).found, ¬ y.1 ⊆ σ.exposed) ∨
  (¬ w.base.timely ∧ ¬ (σ.mem j).out ⊆ w.first ∪ σ.exposed)
/-- On a timely log, a replay found an uncorrupted party silent, or found nobody while at most f parties are corrupt or
off the join list. -/
def Misblamed : Prop := w.base.timely ∧ ¬ σ.late ∧ ∃ j, ∃ y ∈ (σ.mem j).found,
  ¬ y.2 ⊆ σ.corrupt ∨ (y = (∅, ∅) ∧ #(w.first ∪ σ.corrupt) ≤ f)
/-- On a timely log, with at most f parties corrupt or off the join list, a party passed the last batch. -/
def RanOut : Prop := w.base.timely ∧ ¬ σ.late ∧ #(w.first ∪ σ.corrupt) ≤ f ∧
  ∃ j, f < (σ.mem j).batch.val
/-- On a timely log, two honest parties are in one batch with different sets left out. -/
def Apart : Prop := w.base.timely ∧ ¬ σ.late ∧ ∃ i j, Honest σ i ∧ Honest σ j ∧ (σ.mem i).batch = (σ.mem j).batch ∧
  (σ.mem i).out ≠ (σ.mem j).out
/-- Under the premise on X, a party followed T goes on squares that are not those of values that all unexposed active
parties share at degree f. -/
def FalseSquares : Prop := ∃ j, (σ.mem j).went ∧ #((σ.mem j).out ∪ σ.exposed) ≤ f ∧
  ¬ ∃ W, Through σ (σ.mem j) W ∧ (σ.mem j).squares = some (w.squaresOf (W 0)) ∧
    (∀ i ∈ active w.plan (σ.mem j) \ σ.exposed, (σ.mem i).values = some (W i)) ∧ σ.secret = some (some (W 0))
/-- A root that became final under the premise is not that of the list that the true values give. -/
def FalseRoot : Prop := ∃ t, (t, true) ∈ σ.fixed ∧ ¬ ∃ a, σ.secret = some (some a) ∧
  let y := w.squaresOf a; let ω l := a (w.base.digit l)
  t = w.base.root y ω (w.base.lin y ω (a, w.tail 0) + w.base.const y ω)

variable [Fintype F] [Fintype K] [Fintype G] [Nonempty G] [Fintype I] [Fintype Tl]
instance (w : Core F A K G Col I V Dg Tl Root k f) : Finite w.Draws := by
  have : Finite (Point F w.τ) := inferInstance
  have : Finite w.τ.PartD := inferInstance
  have : Finite w.τ.Run := inferInstance
  have : Finite (F → w.τ.PartD) := Pi.finite
  have : Finite ((F → w.τ.PartD) → G) := Pi.finite
  have : Finite (w.τ.Key → Point F w.τ) := Pi.finite
  have : Finite (w.τ.Run → Bool → F → F → w.τ.Key → Point F w.τ) := inferInstance
  have : Finite (w.τ.Run → Bool → F → (F → w.τ.PartD) → G) := inferInstance
  have : Finite (w.τ.Run → F → A.Bs → I → F) := inferInstance
  have : Finite (w.τ.Run → F → A.Bs → Fin k → F) := inferInstance
  exact .of_injective (fun z => (z.values, z.blind, z.stream, z.weigh, z.flip, z.fresh))
    fun a b h => by cases a; cases b; simp_all
instance (w : Core F A K G Col I V Dg Tl Root k f) : Fintype w.Draws := .ofFinite _
instance (w : Core F A K G Col I V Dg Tl Root k f) : Nonempty w.Draws :=
  ⟨⟨0, 0, 0, fun _ _ _ _ => choice ‹_›, fun _ => false, 0⟩⟩
abbrev Adversary (w : Game F A K G Col I V Dg Tl Root k f) (α : Type) := Prog w.Call Call.Reply α
def play (real : Bool) (𝒜 : w.Adversary α) (E : α → w.Draws → w.State → Prop) : ℝ :=
  chance (fun z x σ => (reply z σ real x, step z σ real x)) w.init 𝒜 E

/-- A decoder accepts only polynomials of degree at most f on which 2f + 1 senders lie. -/
def Sound {M : Type} [AddCommGroup M] [Module F M] (f : ℕ) (dec : (F → Option M) → Option (F → M)) : Prop :=
  ∀ y W, dec y = some W → Low f W ∧ ∃ J : Finset F, #J = 2 * f + 1 ∧ ∀ h ∈ J, y h = some (W h)
variable (w)
/-- Two sets of T parties share f + 1, B bounds the sets of parties that Split counts, the check's matrices are
η-universal on the places in use, and orders, layout, decoders and solver do what their names say. -/
structure Ok (N B : ℕ) (η : ℝ) : Prop where
  sizes : 3 * f + 1 ≤ #w.base.committee ∧ #w.base.committee ≤ N ∧ #w.base.committee + f < 2 * w.base.T ∧
    0 ∉ w.base.committee ∧ w.limit ≤ f ∧ N.choose (f + 2) ≤ B ∧ (N + 1).choose (2 * f + 2) ≤ B
  check : 0 ≤ η ∧ ∀ M κ (d : I → F) y, (if κ then ∃ s, d (w.base.mask M s).1 ≠ 0 else ∃ v, d (w.base.place M v).1 ≠ 0) →
    share (fun g => w.base.check M κ g d = y) ≤ η
  streamed : ∀ M d, ∀ i ∈ M, d < #M → w.base.streamed M d i ⊆ M.erase i ∧ #(w.base.streamed M d i) = d
  layout : ∀ M, 2 * f < #M → (w.base.place M).Injective ∧ (∀ v, (w.base.place M v).2 < #M - f) ∧
    Set.InjOn (w.base.mask M) {s | (w.base.square s).isSome} ∧ ∀ s, (w.base.mask M s).2 < #M - f
  slots : ∀ l l' : Fin (f + 1), (l.val : F) = l'.val → l = l'
  sound : Sound f w.base.decDigits ∧ ∀ y, Sound f (w.base.decCol y)
  finds : ∀ W (J : Finset F), Low f W → 2 * f < #J →
    (w.base.decCol none fun j => if j ∈ J then some (W j) else none).isSome
  solve : ∀ y t, let ω l := t.1 (w.base.digit l); let u := w.solve y ω (w.base.lin y ω t)
    (∀ l, u.1 (w.base.digit l) = ω l) ∧ w.base.lin y ω u = w.base.lin y ω t
  cover : ∀ y ω t, (∀ l, w.cover y ω t (w.base.digit l) = 0) ∧ w.base.lin y ω (w.cover y ω t, t) = 0
  tail : Low f w.tail
/-- The term Split: l calls of H(weigh; ·), and 2N reads in each of n rounds. -/
def split (N B : ℕ) (η : ℝ) (l n : ℕ) : ℝ := (l + 2 * N * n) * B * η
/-- One use and blame hold on all runs. -/
def Orderly : Prop := ∀ 𝒜 : w.Adversary Unit,
  play true 𝒜 (fun _ _ σ => TwoUses σ ∨ Framed σ ∨ Misblamed σ ∨ RanOut σ ∨ Apart σ) = 0
/-- Squares and final roots are true up to Split. -/
def TrueValues (N B : ℕ) (η : ℝ) : Prop := ∀ (𝒜 : w.Adversary Unit) (l n : ℕ),
  𝒜.Calls (· matches .hashWeigh ..) l → 𝒜.Calls (· matches .round ..) n →
    play true 𝒜 (fun _ _ σ => FalseSquares σ ∨ FalseRoot σ) ≤ split N B η l n
/-- Up to Split, the view beside the true values has the law of the simulator's view beside values with fresh signs. Of
these and of the tails the simulator reads the digits, the opened list and the points of exposed parties alone, if
the premise on X holds when the phase goes on. Else both worlds run the phase itself and give the challenger nothing. -/
def Simulated (N B : ℕ) (η : ℝ) : Prop := ∀ (𝒜 : w.Adversary Bool) (l n : ℕ),
  𝒜.Calls (· matches .hashWeigh ..) l → 𝒜.Calls (· matches .round ..) n →
    |play true 𝒜 (fun b _ _ => b = true) - play false 𝒜 (fun b _ _ => b = true)| ≤ split N B η l n
def Claim : Prop := ∀ N B η, w.Ok N B η → w.Orderly ∧ w.TrueValues N B η ∧ w.Simulated N B η
end Game
end Seed.Phase
