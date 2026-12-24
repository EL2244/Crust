import Graupel.Adaptive.Keys.Witness.Spec
import Graupel.Moves.Statement.Claim
import Graupel.Witness.IdealKeygen.Resharing.Spec
/-! # Graupel under adaptive corruption across resharing: the game can be played and won, and its limits are needed

The first claims tie the key store to the static one, the record of handles to the stored shares, and the rules on holders to
the notions of Common. They hold for every adversary. The other claims run written adversaries. The key moves along rows of
up to 512 committees, machines fall before the change and before each round of a move, and the adversary goes on with them
by the honest code. The claims show that such moves end on the opening key, that the goal can be reached after them, that
the count at the opening decides in both directions, and what a fall shows. The controls show what the test Fit, the rules
Holds and Covered, the abort on the picked handle and the list of keys each decide.

The choice and the change are fixed ones, which read neither the view nor the halves c0. In the claims on moves the change
keeps the shares on a polynomial, the KEM never fails, a move has at most 121 old signers, and no machine that fell before
the change takes part. A branch, an abandoned run and an entered key are shown for moves from committee 0 alone. No fallen
machine leaves the honest code inside a move of the key. No control tests that Holds asks for one list of nonces at the
dealer and at the new party. The controls on signed messages ask for an evaluator that passes every block, and they do not
ask the premise on the evaluator. The forger with unbounded time is that of Witness/RunSpec. -/
noncomputable section
namespace Graupel.Reshare.Moves.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Adaptive.After.Control (passes)
open Graupel.Adaptive.Control (readKey)
open Graupel.Reshare.AfterKeygen (dealing title)
open Graupel.Reshare.AfterKeygen.Control (offsets)
open Graupel.Reshare.Control (Said Opened breaker requestedAt nonceIn capsulesIn tagsIn pointsIn bytesIn listIn)
open Graupel.Tamper.Release (Test)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (S : Source) {α : Type}

/-! ## The key store -/
/-- The hash of F with the table prf as its PRF. -/
abbrev keyed (prf : Key → (x : PrfIn kem.CT) → x.Ans) : Prims E L kem.CT := ⟨F.hash, prf⟩
/-- Answers each call of the PRF from this table, and passes the other oracle calls on. -/
def fixing (prf : Key → (x : PrfIn kem.CT) → x.Ans) : (z : Query kem.CT) → Prog Oracles Oracles.Ans z.Ans
  | .inl z => call z
  | .inr z => pure (prf z.1 z.2)
/-- On a fixed table of the PRF, each call of a party's code is answered as in the static game, so the store answers as
Ring.answer. -/
def Stores : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) prf ek i x g,
  (answers F ek i x g).via (fixing prf) = Reshare.answer (keyed F prf) ek i x g

/-! ## Runs of the game -/
/-- The table and the encapsulation keys, as the adversary sees them. -/
abbrev Given (L : Line) (kem : Kem) := Table × (Seat L → kem.EK)
/-- The output of A and the last state of the game. -/
def played (test : Test E) (A : Given L kem → Prog (Call F S) (Replies F S) α) : Prog (Query kem.CT) Query.Ans (α × Play F) := do
  let k ← closed (rings L kem); let (κ, x) ← (dealing L).via fun z => call (R := Query.Ans) (.inl (.inl z))
  (A (fill 0 κ.table, k.1)).serve (answer F S test x)
    ⟨false, false, κ, none, ⟨⟨(κ.table, k.1), []⟩, first F k κ.table 0 x, k.1, ∅⟩, [], []⟩
/-- The chance that A makes a change that leaves the errors short, and that P holds of its output and the last state. -/
def ends (A : Given L kem → Prog (Call F S) (Replies F S) α) (P : α → Play F → Prop) : ℝ :=
  (Env.random Query.law).Pr ((fun r => r.2.changed ∧ Short r.2.κ ∧ P r.1 r.2) <$> played F S (fun _ _ _ _ _ => True) A)
/-- The chance of a forgery in the game with fit in place of Fit, on a message that meets new. -/
def varied (fit : Log (scheme F) → Prop) (new : Log (scheme F) → Bytes → Prop) (A : Adversary F S) : ℝ :=
  (Env.random Query.law).Pr (played F S (fun _ _ _ _ _ => True) A >>= fun r =>
    (fun valid => r.2.changed ∧ Short r.2.κ ∧ (∀ h ∈ r.2.handle, h ∉ r.2.formed) ∧ fit r.2.g.log ∧ valid ∧ new r.2.g.log r.1.1) <$>
      (scheme F).verify r.2.g.log.pub r.2.κ.table.pk r.1.1 r.1.2)
/-- The chance of A is p at each count. -/
def Always (A : Adversary F S) (p : ℝ) : Prop := (∀ moment, forge F S moment A = p) ∧ ∀ test, forgeBy F S test A = p

/-! ## The tie to the notions of Common -/
section
variable {F} (w : Log (scheme F))
/-- The key as committee r holds it. -/
abbrev holding (r : L.Place) : Threshold.Holding (types L kem.EK) := ⟨w.pub.1.pk, committee r⟩
/-- The rule of Common at level 4, read on all holdings that the key took by moves to which one party agreed. Common reads it on
the moves to which a threshold agreed, so this asks more of a new message. -/
def Standard (did : Seat L → Threshold.Request (types L kem.EK) → Prop) (msg : Bytes) : Prop :=
  ∀ h, (model F).Line w false (holding w 0) h → ¬ (model F).Trivial w did true h msg 4
/-- No party was given a request for the message. This implies the count of TS-UF-0 at approval. -/
def Unasked (msg : Bytes) : Prop := ∀ s run q, w.Started s run (.sign q) → q.msg ≠ msg
end
/-- In each run of the game, the committee of a machine that holds a share of the key lies on the key's line, and each
committee of the key is one toward which a move was agreed. Both are read with one consent for each move. The last move had
the threshold of consents in a committee on the line. For each earlier move this follows only up to a forged tag. -/
def Lines : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S test (A : Adversary F S),
  (Env.random Query.law).Pr ((fun r => let w := r.2.g.log
    (∀ s, Holds w s → (model F).Line w false (holding w 0) (holding w s.1)) ∧
      ∀ c, Covered w c → (model F).Reach w false (holding w 0) (holding w c) ∧
        (c = 0 ∨ ∃ o, (model F).Line w false (holding w 0) (holding w o) ∧ (model F).Agreed w true (holding w o) (committee c))) <$> played F S test A) = 1
/-- In each run of the game, the record of handles lists the handles that name the shares of later committees, and up to a
collision of the hash no others. -/
def Forms : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S test (A : Adversary F S),
  (Env.random Query.law).Pr ((fun r =>
    let Names (i : Seat L) (h : Digest) := i.1 ≠ 0 ∧ ∃ s ∈ (r.2.g.state i).1.1.held,
      s.secrets.handle = F.hash (.inr (.group s.secrets.table.toPublished s.secrets.T s.secrets.N h))
    (∀ h ∈ r.2.formed, ∃ i, Names i h) ∧ ∀ i : Seat L, i.1 ≠ 0 → (r.2.g.state i).1.1.held.isSome → ∃ h ∈ r.2.formed, Names i h) <$>
      played F S test A) = 1
/-- A message that meets Standard is new in this game, for each reading did of a party's part in a request. Both sides keep
the test Fit. -/
def Later : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S test (A : Adversary F S) (ι : Type)
  (did : List (Release.Entry L) → Log (scheme F) → ι → Seat L → Threshold.Request (types L kem.EK) → Prop),
  chance F S test (fun l w m => ∀ y, Standard w (did l w y) m) A ≤ chance F S test (fun l w m => ∀ y, New w (did l w y) m) A
/-- A forgery on a message for which no party was given a request counts at the opening. -/
def Weaker : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S (A : Adversary F S),
  varied F S Fit Unasked A ≤ forge F S .opened A

/-! ## Programs -/
abbrev Player (α : Type) := Prog (Move (scheme F)) Move.Reply α
/-- A machine's present state with its earlier states, newest first. -/
abbrev History (E : Evaluator) (L : Line) (kem : Kem) := Machine E L kem × List (Machine E L kem)
/-- The machines that the adversary runs itself. -/
abbrev Taken (E : Evaluator) (L : Line) (kem : Kem) := Seat L → Option (Machine E L kem)
def asks (p : Prog (Query kem.CT) Query.Ans α) : Player F α := p.via fun z => call (Move.oracle (S := scheme F) z)
def fall (s : Seat L) : Player F (Option (History E L kem)) := call (Move.corrupt (S := scheme F) s)
def say (s : Seat L) (run : ℕ) (x : Input' L kem) : Player F (Said kem.CT) := Option.map (·.1) <$> call (Move.step (S := scheme F) s run x)
/-- A program of the static game, run in this game. -/
def lifted {F' : Prims E L kem.CT} (p : Reshare.Control.Player F' α) : Player F α := p.via fun
  | .oracle z => call (Move.oracle (S := scheme F) (.inl z))
  | .step i run x => call (Move.step (S := scheme F) i run x)
  | .corrupt _ => pure none
  | .ideal _ x => x.elim
/-- Corrupts the machines of the list, and takes their present states. -/
def takes : List (Seat L) → Taken E L kem → Player F (Taken E L kem)
  | [], z => pure z
  | s :: l, z => fall F s >>= fun y => takes l (update z s ((z s).or (y.map (·.1))))
/-- Moves in the game of three stages. -/
def moves (p : Player F α) : Prog (Call F S) (Replies F S) α := p.via fun x => call (Sum.inl (Sum.inl x))
/-- Corrupts the machines of C, makes the choice c and the change d, and runs p on the changed table. -/
def around (C : Finset (Seat L)) (c : S.Choice) (d : Change) (p : Given L kem → Player F α) (y : Given L kem) :
    Prog (Call F S) (Replies F S) α := do
  let _ ← moves F S (takes F C.toList fun _ => none)
  let b : Option IdealKeygen.Bodies ← call (Sum.inr c); let _ ← call (Sum.inl (Sum.inr d))
  moves F S (p (d.table (fill (b.getD 0) y.1), y.2))
/-- The forger with unbounded time. -/
def forger (y : Given L kem) (msg : Bytes) : Player F (Bytes × Sig) := (fun f => (f.msg, f.sig)) <$> lifted F (breaker F y.1.pk msg)
/-- Signs with the nonce 0 under the key s1 that x decrypts from the table. It makes no search. -/
def signWith (y : Given L kem) (msg : Bytes) (x : RQ) : Player F (Bytes × Sig) :=
  (msg, ·) <$> asks F ((Reuse.signZero y.1.pk msg (readKey y.1 x)).via fun z => call (R := Query.Ans) (.inl (.inl z)))

/-! ## Moves of the key -/
/-- The step of a machine that the adversary runs itself, by the honest code. -/
def alone (ek : Seat L → kem.EK) (s : Seat L) (run : ℕ) (x : Input' L kem) (m : Machine E L kem) :
    Player F ((Output ⊕ Reply kem.CT) × Machine E L kem) :=
  asks F ((fun y => (y.1.1, y.1.2, y.2)) <$> ((knowing F ek m.1).step run x).serve (answers F ek s.2) m.2)
/-- Gives each participant of the list its input, and collects the replies. -/
def round (ek : Seat L → kem.EK) (q : Request L) (run : ℕ) (x : Number → Input' L kem) :
    List Number → Taken E L kem → Player F ((Number → Said kem.CT) × Taken E L kem)
  | [], z => pure (fun _ => none, z)
  | k :: l, z => do
    let y ← (z (q.seat k)).elim ((·, z) <$> say F (q.seat k) run (x k)) fun m =>
      (fun y => (some y.1, update z (q.seat k) (some y.2))) <$> alone F ek (q.seat k) run (x k) m
    (fun r => (update r.1 k y.1, r.2)) <$> round ek q run x l y.2
/-- One move: the old signers, the new committee, and the machines that fall before each of the seven rounds. -/
structure Leg (L : Line) where (signers : Finset Party) (new : L.Place) (falls : Fin 7 → Finset (Seat L))
/-- The command for the request q. -/
def order (pk : PK) (q : Request L) : Input' L kem := .inl (.reshare ⟨pk, committee q.old⟩ (committee q.new) (.inr (q.signers, q.handle)))
/-- The run in which the key moves to committee r. Runs 1 and 2 are left to signing. -/
abbrev runTo (r : L.Place) : ℕ := r.val + 3
/-- A whole move from the sharing of committee old with this name. The adversary goes on with each machine that falls, and
it returns the name of the new sharing. -/
def moving (y : Given L kem) (old : L.Place) (name : Digest) (g : Leg L) (z : Taken E L kem) : Player F (Digest × Taken E L kem) := do
  let q : Request L := ⟨old, name, g.signers, g.new⟩
  let go (n : Fin 7) (P : Number → Prop) (x : Number → Input' L kem) (z : Taken E L kem) :=
    takes F (g.falls n).toList z >>= round F y.2 q (runTo g.new) x (univ.filter P).toList
  let r ← go 0 (fun k => q.Old k ∨ q.New k) (fun _ => order y.1.pk q) z
  let u k := nonceIn (r.1 k)
  let r ← go 1 (fun k => q.Old k ∨ q.New k) (fun me => .inr (.inr (.greetings u fun k => capsulesIn (r.1 k) me))) r.2
  let r ← go 2 q.Old (fun me => .inr (.inr (.tags fun k => tagsIn (r.1 k) me))) r.2
  let r ← go 3 q.New (fun me => .inr (.inr (.points (fun j => pointsIn (r.1 (oldNo j)) me.party) fun k => tagsIn (r.1 k) me))) r.2
  let b i := bytesIn (r.1 (newNo i))
  let r ← go 4 q.New (fun _ => .inr (.inr (.bytes b))) r.2
  let r ← go 5 q.New (fun me => .inr (.inr (.tags fun k => tagsIn (r.1 k) me))) r.2
  let l i := listIn (r.1 (newNo i))
  let r ← go 6 q.New (fun _ => .inr (.inr (.lists l))) r.2
  let H (x : RunInput L) := F.hash (.inr x)
  pure (H (.group y.1.toPublished (L.t g.new) (L.n g.new) (H (.handle (H (.view (H (.run (H (q.task fun c => H (roster y.2 c))) u)) b)) l))), r.2)
/-- Rounds 1 and 2 of a move in a run of its own, and round 3 if deal holds. The coordinator then abandons the run. -/
def begun (deal : Bool) (y : Given L kem) (old : L.Place) (name : Digest) (g : Leg L) (z : Taken E L kem) : Player F (Taken E L kem) := do
  let q : Request L := ⟨old, name, g.signers, g.new⟩
  let go (n : Fin 7) (P : Number → Prop) (x : Number → Input' L kem) (z : Taken E L kem) :=
    takes F (g.falls n).toList z >>= round F y.2 q (L.last + 4) x (univ.filter P).toList
  let r ← go 0 (fun k => q.Old k ∨ q.New k) (fun _ => order y.1.pk q) z
  let r ← go 1 (fun k => q.Old k ∨ q.New k) (fun me => .inr (.inr (.greetings (fun k => nonceIn (r.1 k)) fun k => capsulesIn (r.1 k) me))) r.2
  if deal then (·.2) <$> go 2 q.Old (fun me => .inr (.inr (.tags fun k => tagsIn (r.1 k) me))) r.2 else pure r.2
/-- Moves in a row. -/
def tour (y : Given L kem) : L.Place → Digest → List (Leg L) → Taken E L kem → Player F (Taken E L kem)
  | _, _, [], z => pure z
  | old, name, g :: l, z => moving F y old name g z >>= fun r => tour y g.new r.1 l r.2
/-- The moves from the first sharing, after the change d. -/
def toured (d : Change) (l : List (Leg L)) (y : Given L kem) := tour F y 0 (F.hash (title d.handle y.1)) l fun _ => none
/-- The last committee, and all machines that fall in C or in a move. -/
def stop (l : List (Leg L)) : L.Place := (l.getLast?.map (·.new)).getD 0
def fallen (C : Finset (Seat L)) (l : List (Leg L)) : Finset (Seat L) := C ∪ l.toFinset.sup fun g => univ.sup g.falls
/-- Each move has enough old signers, at most 121 as in the static claim Ends, and a later committee. No machine of C takes part. -/
def Path (C : Finset (Seat L)) : L.Place → List (Leg L) → Prop
  | _, [] => True
  | c, g :: l => (Request.mk c 0 g.signers g.new).Admits ∧ #g.signers ≤ 121 ∧ (∀ j ∈ g.signers, (c, j) ∉ C) ∧ (∀ i, (g.new, i) ∉ C) ∧ Path C g.new l
/-- The key visits committee c. -/
def Visits (l : List (Leg L)) (c : L.Place) : Prop := c = 0 ∨ ∃ g ∈ l, g.new = c
/-- One statement for each row of at most 512 moves, after falls C, a choice and a change that keeps the shares on a
polynomial. Fewer machines than the threshold fall in each committee that the key visits, and other committees may fall whole. -/
def Toured (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (_ : Prims E L kem.CT) (S : Source),
    Finset (Seat L) → S.Choice → Change → List (Leg L) → Prop) : Prop :=
  ∀ E L kem F S C c (d : Change) b l, Sized L → Opened kem → d.shares = offsets L b → Path C 0 l → l.length ≤ 512 →
    (∀ r, Visits l r → #{j | (r, j) ∈ fallen C l} < L.t r) → p E L kem F S C c d l
variable {F} in
/-- The state of a machine: the adversary's, if it runs the machine, and else the game's. -/
def now (z : Taken E L kem) (g : Config (scheme F)) (s : Seat L) : Machine E L kem := (z s).getD (g.state s).1
/-- No handle of a new sharing can be the picked one. -/
def Misses (d : Change) : Prop := ∀ h ∈ d.handle, ∀ v l, F.hash (.inr (.handle v l)) ≠ h

/-! ## Claims on moves -/
/-- Whenever the keys pass the test, all falls are served, the committees of the key are the visited ones, and each member of
the last committee that has not fallen meets Holds. Each set of t or more members outside C holds the opening key under one
name, on the states of the game and of the adversary. -/
def Moved : Prop := Toured fun _ L _ F S C c d l => passes S c d = ends F S (around F S C c d (toured F d l)) fun z s =>
  (∀ i, s.g.log.Corrupt i ↔ i ∈ fallen C l) ∧ (∀ r, Covered s.g.log r ↔ Visits l r) ∧ Fit s.g.log ∧
  (∀ i : Party, i.val < L.n (stop l) → (stop l, i) ∉ fallen C l → Holds s.g.log (stop l, i)) ∧
  (∃ name, ∀ i : Party, i.val < L.n (stop l) → (stop l, i) ∉ C → (now z s.g (stop l, i)).1.held.map (·.secrets.handle) = some name) ∧
  ∀ P : Finset Party, L.t (stop l) ≤ #P → (∀ i ∈ P, i.val < L.n (stop l) ∧ (stop l, i) ∉ C) →
    ∑ i ∈ P, lagrange P i • shareOf (now z s.g (stop l, i)).1 = ringElement s.κ.ok
/-- After the moves, the forger with unbounded time wins at each count exactly if the keys pass the test. -/
def Won : Prop := Toured fun _ _ _ F S C c d l => Misses F d → ∀ msg,
  Always F S (around F S C c d fun y => do let _ ← toured F d l y; forger F y msg) (passes S c d)
/-- A request goes to signers of the last committee that never fall, and all blocks pass. The forger's signature does not
count at the opening once all signers have opened. It counts if one signer has not, and it counts at each later moment. -/
def Counts : Prop := Toured fun E L _ F S C c d l => Misses F d → (∀ table streams, E.passes (E.eval table streams)) →
  ∀ (t : Task) I msg, L.t (stop l) ≤ #t.signers → (∀ i ∈ t.signers, i.val < L.n (stop l) ∧ (stop l, i) ∉ fallen C l) →
  I.Nonempty → (∀ a ∈ I, t.Has a) →
  let A (P : Finset Party) := around F S C c d fun y => do
    let _ ← toured F d l y; let _ ← lifted F (requestedAt (F := F) y.1.pk (stop l) t I msg P.toList); forger F y msg
  forge F S .opened (A t.signers) = 0 ∧ (∀ j ∈ t.signers, forge F S .opened (A (t.signers.erase j)) = passes S c d) ∧
    forge F S .answered (A t.signers) = passes S c d ∧ ∀ test, forgeBy F S test (A t.signers) = passes S c d
variable {F} in
/-- Committee r is one of the key, its members outside D meet Holds, and each set of t r or more members holds the opening key. -/
def Keeps (D : Finset (Seat L)) (r : L.Place) (z : Taken E L kem) (s : Play F) : Prop := Covered s.g.log r ∧
  (∀ i : Party, i.val < L.n r → (r, i) ∉ D → Holds s.g.log (r, i)) ∧ ∀ P : Finset Party, L.t r ≤ #P → (∀ i ∈ P, i.val < L.n r) →
    ∑ i ∈ P, lagrange P i • shareOf (now z s.g (r, i)).1 = ringElement s.κ.ok
/-- Committee 0 moves the key to two committees, one after the other. Both then hold it, and the forger still wins. -/
def Branches : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c (d : Change) b (g g' : Leg L) msg,
  Sized L → Opened kem → d.shares = offsets L b → Misses F d → Path ∅ 0 [g] → Path ∅ 0 [g'] → g.new ≠ g'.new →
  (∀ r, Visits [g, g'] r → #{j | (r, j) ∈ fallen ∅ [g, g']} < L.t r) →
  let p (y : Given L kem) := let name := F.hash (title d.handle y.1)
    moving F y 0 name g (fun _ => none) >>= fun r => (·.2) <$> moving F y 0 name g' r.2
  passes S c d = ends F S (around F S ∅ c d p) (fun z s => Keeps (fallen ∅ [g, g']) g.new z s ∧ Keeps (fallen ∅ [g, g']) g'.new z s) ∧
    Always F S (around F S ∅ c d fun y => do let _ ← p y; forger F y msg) (passes S c d)
/-- A move is abandoned after the old signers have dealt, and committee 0 then moves the key in a new run, to the same committee
or to another one. The second move ends on the opening key, and the forger still wins. -/
def Retried : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c (d : Change) b (g g' : Leg L) msg,
  Sized L → Opened kem → d.shares = offsets L b → Misses F d → Path ∅ 0 [g] → Path ∅ 0 [g'] →
  (∀ r, Visits [g, g'] r → #{j | (r, j) ∈ fallen ∅ [g, g']} < L.t r) →
  let p (y : Given L kem) := let name := F.hash (title d.handle y.1)
    begun F true y 0 name g (fun _ => none) >>= fun z => (·.2) <$> moving F y 0 name g' z
  passes S c d = ends F S (around F S ∅ c d p) (Keeps (fallen ∅ [g, g']) g'.new) ∧
    Always F S (around F S ∅ c d fun y => do let _ ← p y; forger F y msg) (passes S c d)
/-- A new party falls first. The adversary draws an ML-KEM key pair, enters its key and runs the machine with this pair. The
move then ends on the opening key, under the new list. -/
def Entered : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c (d : Change) b (g : Leg L) (i : Party),
  Sized L → Opened kem → d.shares = offsets L b → Path ∅ 0 [g] → #{j | (0, j) ∈ fallen ∅ [g]} < L.t 0 →
  passes S c d = ends F S (around F S ∅ c d fun y => do
      let z ← takes F [(g.new, i)] fun _ => none; let k ← sample kem.keygen
      let _ ← call (Move.ideal (S := scheme F) none (.inl ((g.new, i), k.1)))
      (fun r => (k.1, r.2)) <$> moving F (y.1, update y.2 (g.new, i) k.1) 0 (F.hash (title d.handle y.1)) g
        fun s => (z s).map fun m => (m.1, { m.2 with dk := k.2 })) fun r s =>
    s.g.shared.1 (g.new, i) = r.1 ∧ Keeps (insert (g.new, i) (fallen ∅ [g])) g.new r.2 s

/-! ## Controls -/
/-- After the moves, corrupts the members P of the last committee, joins their shares and signs. -/
def thief (C : Finset (Seat L)) (c : S.Choice) (d : Change) (l : List (Leg L)) (P : Finset Party) (msg : Bytes) : Adversary F S :=
  around F S C c d fun y => do
    let z ← toured F d l y >>= takes F (P.toList.map (stop l, ·))
    signWith F y msg (∑ i ∈ P, lagrange P i • (z (stop l, i)).elim 0 (shareOf ·.1))
/-- With t falls in the last committee the thief forges with no search, on a message for which no party was given a request.
The test Fit takes this win away. In the real game it wins at no count, where t fallen members also make each message count
as signed. -/
def Steals : Prop := Toured fun _ L _ F S C c d l => Misses F d → ∀ P msg, L.t (stop l) ≤ #P →
  (∀ i ∈ P, i.val < L.n (stop l) ∧ (stop l, i) ∉ C) →
  varied F S (fun _ => True) Unasked (thief F S C c d l P msg) = passes S c d ∧ varied F S Fit Unasked (thief F S C c d l P msg) = 0 ∧
    Always F S (thief F S C c d l P msg) 0
/-- All 128 machines of committee 0 hold dealt shares. If the thief takes t of them, of which fewer than t are members, its
message stays new, and the test Fit alone takes its win away. So all places must count. -/
def Places : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c (d : Change) b P msg,
  Sized L → d.shares = offsets L b → Misses F d → L.t 0 ≤ #P → #{i ∈ P | i.val < L.n 0} < L.t 0 →
  varied F S (fun _ => True) (fun w m => ∀ y, New w (w.Released y) m) (thief F S ∅ c d [] P msg) = passes S c d ∧
    Always F S (thief F S ∅ c d [] P msg) 0
/-- If each handle of a new sharing is the picked one, the forger never wins after a move. So the abort can take wins away. -/
def Aborts : Prop := Toured fun _ _ _ F S C c d l => l ≠ [] → (∃ h ∈ d.handle, ∀ v l, F.hash (.inr (.handle v l)) = h) → ∀ msg,
  Always F S (around F S C c d fun y => do let _ ← toured F d l y; forger F y msg) 0
/-- If t or more machines of the target fall, at any rounds of a move in which a holder deals, the forger never wins. -/
def Needs : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c (d : Change) b (g : Leg L) msg,
  Sized L → Opened kem → d.shares = offsets L b → Misses F d → Path ∅ 0 [g] → #{j | (0, j) ∈ fallen ∅ [g]} < L.t 0 →
  L.t g.new ≤ #{j | (g.new, j) ∈ fallen ∅ [g]} → Always F S (around F S ∅ c d fun y => do let _ ← toured F d [g] y; forger F y msg) 0
/-- The signers P of committee 0 and the members of committee r run rounds 1 and 2 of a move, and then r falls whole. The move
is agreed and each signer has joined it, but no holder has dealt, so the forger wins whenever the keys pass. -/
def Undealt : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c (d : Change) b (r : L.Place) P msg,
  Sized L → Opened kem → d.shares = offsets L b → Misses F d → Path ∅ 0 [⟨P, r, fun _ => ∅⟩] →
  let p (y : Given L kem) := begun F false y 0 (F.hash (title d.handle y.1)) ⟨P, r, fun _ => ∅⟩ (fun _ => none) >>= takes F (univ.toList.map (r, ·))
  passes S c d = ends F S (around F S ∅ c d p) (fun _ s => (model F).Agreed s.g.log true (holding s.g.log 0) (committee r) ∧
    (∀ j ∈ P, ∃ run u caps t, .step (0, j) run (.inr (.inr (.greetings u caps))) (.inr (.tags t)) [] ∈ s.g.log.events) ∧ ∀ i, s.g.log.Corrupt (r, i)) ∧
  Always F S (around F S ∅ c d fun y => do let _ ← p y; forger F y msg) (passes S c d)
/-- The phases of the table's encryptions of zero under x are short. -/
def Opening (t : Table) (x : RQ) : Prop := ∀ z k, ∃ m : ℤ, (m : ZQ) = coefficients ((zeroRow t z).1 + (zeroRow t z).2 * x) k ∧ |m| ≤ 42200
/-- A state for a fallen machine, with a share that was found by search, the name 0 and stored keys 0. -/
def dressed (t : Table) (s : Seat L) (m : Machine E L kem) : Machine E L kem :=
  ({ m.1 with held := some ⟨⟨s.2, L.t s.1, L.n s.1, t, 0, epsilon (Opening t), 0⟩, fun _ => .idle, fun _ => none⟩ }, { m.2 with held := 0 })
/-- The signers P of a committee o fall, and the adversary deals for them toward committee r. Then a request goes to members
of r, and the forger signs its message. -/
def outside (y : Given L kem) (o r : L.Place) (P : Finset Party) (t : Task) (I : Finset Attempt) (msg : Bytes) : Player F (Bytes × Sig) := do
  let z ← takes F (P.toList.map (o, ·)) fun _ => none
  let _ ← moving F y o 0 ⟨P, r, fun _ => ∅⟩ fun s => (z s).map (dressed y.1 s)
  let _ ← lifted F (requestedAt (F := F) y.1.pk r t I msg t.signers.toList); forger F y msg
/-- One statement for each such run, where o never had the key, r is honest and all blocks pass. -/
def Outside (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) (S : Source), S.Choice → Change → L.Place →
    (Given L kem → Player F (Bytes × Sig)) → Prop) : Prop :=
  ∀ E L kem F S c d (o r : L.Place) P (t : Task) I msg, Sized L → Opened kem → Misses F d → 0 < o → (Request.mk o 0 P r).Admits → #P ≤ 121 →
    (∀ table streams, E.passes (E.eval table streams)) → L.t r ≤ #t.signers → (∀ i ∈ t.signers, i.val < L.n r) → I.Nonempty →
    (∀ a ∈ I, t.Has a) → p E L kem F S c d r fun y => outside F y o r P t I msg
/-- All signers open, so the signature would not count if it were read in r as in a committee of the key. It counts, since no
holder joined the move. -/
def Outer : Prop := Outside fun _ _ _ F S c d r p => let A := around F S ∅ c d p
  varied F S Fit (fun w m => ∀ y, ¬ (model F).Trivial w (w.Released y) true (holding w r) m 4) A = 0 ∧ Always F S A (passes S c d)
/-- The same after holders have dealt toward r in an abandoned run, so that r is a committee of the key. The signature would
not count if New did not ask for Holds. It counts, since the signers got their shares in the other run. -/
def Unheld : Prop := Outside fun _ L _ F S c d r p => ∀ b P, d.shares = offsets L b → Path ∅ 0 [⟨P, r, fun _ => ∅⟩] →
  let A := around F S ∅ c d fun y => begun F true y 0 (F.hash (title d.handle y.1)) ⟨P, r, fun _ => ∅⟩ (fun _ => none) >>= fun _ => p y
  varied F S Fit (fun w m => ∀ y r, Covered w r → ¬ (model F).Trivial w (w.Released y) true (holding w r) m 4) A = 0 ∧
    Always F S A (passes S c d)
/-- Machine s falls if a holds, and old signer j is given the request q' if b holds, and then a message that it refuses. The
adversary enters the key k for s and reads the list, and j then begins a run on q. The result holds the list and the capsules
of j. -/
def entering (a b : Bool) (s : Seat L) (k : kem.EK) (j : Party) (pk : PK) (q' q : Request L) :
    Player F (Option (Seat L → kem.EK) × (Number → Option kem.CT)) := do
  let _ ← (if a then fall F s else pure none)
  let _ ← (if b then say F (0, j) 0 (order pk q') else pure none)
  let _ ← say F (0, j) 2 (.inr (.inr (.tags fun _ => none)))
  let _ ← call (Move.ideal (S := scheme F) none (.inl (s, k)))
  let ek ← call (Move.ideal (S := scheme F) none (.inr ∅))
  (fun y => (ek, capsulesIn y)) <$> say F (0, j) 1 (order pk q)
/-- The key is entered exactly if its machine has fallen and no request named its committee, as the old or the new one. The
signer then sends its capsules under the listed keys. -/
def Enters : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S c d P r' r a b s k, ∀ j ∈ P,
  (Request.mk 0 0 P r').Admits → (Request.mk 0 0 P r).Admits → s ≠ (0, j) →
  passes S c d = ends F S (around F S ∅ c d fun y => let name := F.hash (title d.handle y.1)
      entering F a b s k j y.1.pk ⟨0, name, P, r'⟩ ⟨0, name, P, r⟩) fun y w =>
    let ek := if a ∧ ¬ (b ∧ (s.1 = 0 ∨ s.1 = r')) then update w.g.log.pub.2 s k else w.g.log.pub.2
    y.1 = some ek ∧ ∀ i : Party, i.val < L.n r → ∃ u, y.2 (newNo i) = some (kem.encaps (ek (r, i)) u).1
/-- Tests by calls of the PRF under the machine's own key that an earlier state holds the string which gave its nonce. -/
def recomputes (s : Seat L) (run : ℕ) (h : History E L kem) : Player F Prop := (True ∈ ·) <$> h.2.mapM fun m =>
  match m.1.runs run with
  | .greeted o tid u => (· = u) <$> asks F (call (R := Query.Ans)
      (.inr (if o.me.val < 128 then h.1.2.held s.2 else h.1.2.hk, .draw o.me o.fresh .nonce tid)))
  | _ => pure False
/-- After a move, an old signer j and a new party i fall. Their present states have dropped the run. An earlier state of each
holds the run's string, from which the adversary recomputes the nonce, and an earlier state of i holds its dealt point, the
share with its blinds. -/
def Shows : Prop := Toured fun _ L _ F S C c d l => ∀ g, l = [g] → ∀ j ∈ g.signers, ∀ i : Party, i.val < L.n g.new →
  (0, j) ∉ fallen C l → (g.new, i) ∉ fallen C l →
  passes S c d = ends F S (around F S C c d fun y => do
      let _ ← toured F d l y
      let look (s : Seat L) := fall F s >>= fun h => (h, ·) <$> h.elim (pure False) (recomputes F s (runTo g.new))
      pure (← look (0, j), ← look (g.new, i))) fun y _ =>
    y.1.2 ∧ y.2.2 ∧ ∃ h h', y.1.1 = some h ∧ y.2.1 = some h' ∧ h.1.1.runs (runTo g.new) = .idle ∧ h'.1.1.runs (runTo g.new) = .idle ∧
      ∃ m ∈ h'.2, ∃ o rid p b, m.1.runs (runTo g.new) = .added o rid p b ∧ p.1 = shareOf h'.1.1
/-- Before the change a step is refused, and a fall shows the dealt share, the decapsulation key and the secret hk, with no
half c0 and no stored key. After it, an honest party holds the picked key toward the fallen one. -/
def Early : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) S test c (d : Change) (i j : Party) x, i ≠ j →
  (Env.random Query.law).Pr ((fun (y, s) => y.1 = none ∧ ∃ m m', y.2.1 = some (m, []) ∧ y.2.2 = some (m', []) ∧
    m.1.table = fill 0 s.κ.table ∧ m.1.held.map (·.secrets.table) = some (fill 0 s.κ.table) ∧ m.2.held = 0 ∧
    m.2.dk = (s.g.state (0, i)).1.2.dk ∧ m.2.hk = (s.g.state (0, i)).1.2.hk ∧ shareOf m.1 + d.shares i = shareOf (s.g.state (0, i)).1.1 ∧ m'.2.held i = d.keys (min j i, max j i)) <$> played F S test fun _ => do
      let y ← moves F S (say F (0, j) 0 x); let h ← moves F S (fall F (0, i))
      let _ ← call (Sum.inr c); let _ ← call (Sum.inl (Sum.inr d))
      pure (y, h, ← moves F S (fall F (0, j)))) = 1
/-- The premises can be met. Two of three parties move the key to three of five, and three or more of these move it to two of three.
One party of the first committee falls before the change, an old signer falls before it deals, a new party falls before it
tags the view, and a committee that the key does not visit falls whole. For both sources, a change with any handle, keys and
offsets passes outside a chance of 2 ^ (-993). Some hash misses the handle, and some hash hits it. The first committee can
also move the key to the last one, two members of the last one can sign, and some evaluator passes every block. The proof
takes a toy KEM with two keys. -/
def Met : Prop := ∀ E : Evaluator, ∃ (L : Line) (kem : Kem) (C : Finset (Seat L)) (g g' : Leg L) (o : L.Place),
  Sized L ∧ (L.t 0, L.n 0, L.t g.new, L.n g.new, L.t g'.new, L.n g'.new) = (2, 3, 3, 5, 2, 3) ∧ Opened kem ∧
  (∃ k ∈ kem.keygen.support, ∃ k' ∈ kem.keygen.support, k.1 ≠ k'.1) ∧ Path C 0 [g, g'] ∧
  (∀ r, Visits [g, g'] r → #{j | (r, j) ∈ fallen C [g, g']} < L.t r) ∧ (∃ j : Party, j.val < L.n 0 ∧ (0, j) ∈ C) ∧
  (∃ (t : Task) (a : Attempt), L.t g'.new ≤ #t.signers ∧ (∀ i ∈ t.signers, i.val < L.n g'.new ∧ (g'.new, i) ∉ fallen C [g, g']) ∧ t.Has a) ∧
  (∃ j ∈ g'.signers, (g.new, j) ∈ g'.falls 2) ∧ (∃ i : Party, i.val < L.n g'.new ∧ (g'.new, i) ∈ g'.falls 4) ∧ (∀ i, (o, i) ∈ g.falls 0) ∧
  Path ∅ 0 [⟨g.signers, g'.new, fun _ => ∅⟩] ∧ (∃ E : Evaluator, ∀ table streams, E.passes (E.eval table streams)) ∧
  ∀ h keys b, let Names (d : Change) := d.handle = h ∧ d.keys = keys ∧ d.shares = offsets L b
    (∃ d, Names d ∧ 1 - 2 ^ (-993 : ℝ) ≤ passes dealer () d) ∧ (∃ c d, Names d ∧ 1 - 2 ^ (-993 : ℝ) ≤ passes ideal c d) ∧
    (∃ F : Prims E L kem.CT, ∀ y ∈ h, ∀ v l, F.hash (.inr (.handle v l)) ≠ y) ∧ ∃ F : Prims E L kem.CT, ∀ y ∈ h, ∀ v l, F.hash (.inr (.handle v l)) = y
def Ties : Prop := Stores ∧ Lines ∧ Forms ∧ Later ∧ Weaker
def Witnesses : Prop := Moved ∧ Won ∧ Counts ∧ Branches ∧ Retried ∧ Entered ∧ Early ∧ Shows ∧ Met
def Controls : Prop := Steals ∧ Places ∧ Needs ∧ Undealt ∧ Outer ∧ Unheld ∧ Aborts ∧ Enters
end Graupel.Reshare.Moves.Control
