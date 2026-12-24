import Graupel.Statement.IdealKeygen.Resharing.Claim
import Graupel.Witness.IdealKeygen.Spec
import Graupel.Witness.Resharing.MoveSpec
/-! # Graupel across resharing after the ideal key generation: the game can be played and won

After a choice and a change, the forger with unbounded time wins, an honest move ends on the opening key, the abort on the
picked handle can fire, and the picked handle and keys reach the parties. The forger also wins as a quantum program and in
the game with ideal links. The premise Correct has its witnesses in IdealKeygen.Spec, and passes is defined there.

The choice and the change are fixed ones, which read neither the view nor the halves c0. One move from committee 0 is
covered, by honest signers to a committee of honest parties. No claim covers a move on shares that left the polynomial, a
second move, a signature, a release at a later committee, or the chance of the abort for a hash between the two extreme
cases below. The picked keys are tested on one tag alone. The control on a release uses evaluators with fixed ciphertexts,
which exist for either bit (Control.MetRelease). They are wrong on each key, so no claim shows a release under the premise.
The quantum forger makes no call in superposition. With ideal links, only a forger that sends no message to a machine is
covered, so no claim shows a move, a release or a use of a shown decapsulation key in that game. -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen.Control
open Classical Finset Function Common Common.Threshold
open Graupel.Control (stopped Constant)
open Graupel.Reshare.Control (Player Said Honestly Opened moving breaker carried share nonceIn capsulesIn tagsIn)
open Graupel.Tamper (Change Short)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Choice fill)
open Graupel.IdealKeygen.Control (passes)
variable {E : Evaluator} {L : Line} {kem : Kem} (F : Prims E L kem.CT) (C : Finset (Seat L)) {α : Type}

/-! ## Programs -/
/-- Makes the choice c and the change d, and then runs p on the changed table. -/
def after (c : Choice) (d : Change) (p : Table → Prog (Call F) (Reply F) α) (y : Given F) : Prog (Call F) (Reply F) α :=
  .ask (.inr c) fun b => .ask (.inl (.inr d)) fun _ => p (d.table (fill (b.getD 0) y.1.1))
/-- A move of Resharing.Game, and a program of that game, for any hash and PRF, in this game. -/
def say (x : Move (scheme F)) : Prog (Call F) (Reply F) x.Reply := call (Sum.inl (Sum.inl x))
def acting {F' : Prims E L kem.CT} (p : Player F' α) : Prog (Call F) (Reply F) α := p.via fun
  | .oracle z => say F (.oracle z) | .step i r x => say F (.step i r x) | .corrupt i => say F (.corrupt i) | .ideal _ x => x.elim
/-- The honest coordinator of Resharing.Spec, whose request names the first sharing as the machines do. -/
def move (d : Change) (S : Finset Party) (r : L.Place) (t : Table) := acting F (moving (F.naming (title d.handle t)) t S r 0)
/-- The forger with unbounded time. -/
def forger (msg : Bytes) (t : Table) := acting F (breaker F t.pk msg)
/-- Gives party j of committee 0 the input x in run 0. -/
def tell (j : Party) (x : Command (types L kem.EK) ⊕ Input ⊕ Msg kem.CT) : Prog (Call F) (Reply F) (Said kem.CT) :=
  Option.map (·.1) <$> say F (.step (0, j) 0 x)
/-- The command for a request q to committee 0, under the key of the table t. -/
def order (t : Table) (q : Request L) : Command (types L kem.EK) :=
  .reshare ⟨t.pk, committee 0⟩ (committee q.new) (.inr (q.signers, q.handle))
/-- The chance that A makes a change that leaves the errors short, and that P holds of its output, the keys and the last state. -/
def ends (A : Given F → Prog (Call F) (Reply F) α) (P : α → Keys → Config (scheme F) → Prop) : ℝ := (Env.random Oracles.dist).Pr do
  let k ← closed (rings L kem); let y ← (dealing L).via fun z => call (Sum.inl z)
  let r ← (A (view F (issued C k) y.1.table y.2)).serve (answer F C Opens k y.2) (.dealt y.1)
  pure (match r.2 with | .running κ _ g .. => Short κ ∧ P r.1 κ g | _ => False)

/-! ## Claims -/
/-- At each count, the forger wins exactly if the keys pass the test, with four calls of the hash and two messages. -/
def Won : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C test c d msg, Fits C →
  Bounded F (after F c d (forger F msg)) 4 2 ∧ forge F C test (after F c d (forger F msg)) = passes c d
variable (L) in
/-- The values at the parties of a polynomial of degree below t 0 that is 0 at 0. -/
def offsets (b : Fin (L.t 0 - 1) → RQ) (j : Party) : RQ := ∑ k, point j ^ (k.val + 1) • b k
/-- One statement for each honest move by at most 121 signers, after a change that names such values for their shares. In
both forms of the change, their shares then lie on a polynomial of degree below t 0 with the opening key at 0. -/
def Truly (p : ∀ (E : Evaluator) (L : Line) (kem : Kem) (_ : Prims E L kem.CT),
    Finset (Seat L) → Finset Party → L.Place → Choice → Change → Prop) : Prop :=
  Honestly fun E L kem F C _ S r => #S ≤ 121 → ∀ c (d : Change) b, (∀ j ∈ S, d.shares j = offsets L b j) → p E L kem F C S r c d
/-- Whenever the keys pass the test, each new party notes the key and holds a share under one name, the new committee is on
the key's line, and each set of t r or more new parties holds the opening key. -/
def Moves : Prop := Truly fun _ L _ F C S r c d => passes c d = ends F C (after F c d (move F d S r)) fun _ κ g =>
  (∃ name, ∀ i : Party, i.val < L.n r →
    g.log.Noted (r, i) 0 (.key κ.table.pk) ∧ (Core.held (g.state (r, i)).1).map (·.secrets.handle) = some name) ∧
  (model F).Line g.log true ⟨κ.table.pk, committee 0⟩ ⟨κ.table.pk, committee r⟩ ∧
  ∀ P : Finset Party, L.t r ≤ #P → (∀ i ∈ P, i.val < L.n r) →
    ∑ i ∈ P, lagrange P i • (share F g (r, i)).getD 0 = ringElement κ.ok
/-- The forger still wins after the move, if no handle is picked or no handle of a new sharing can be the picked one. -/
def WonAfter : Prop := Truly fun _ _ _ F C S r c d => (∀ h ∈ d.handle, ∀ v l, F.hash (.inr (.handle v l)) ≠ h) → ∀ test msg,
  forge F C test (after F c d fun t => do move F d S r t; forger F msg t) = passes c d
/-- If each handle of a new sharing is the picked one, the same adversary never wins. So the abort can take wins away. -/
def Aborts : Prop := Truly fun _ _ _ F C S r c d => (∃ h ∈ d.handle, ∀ v l, F.hash (.inr (.handle v l)) = h) → ∀ test msg,
  forge F C test (after F c d fun t => do move F d S r t; forger F msg t) = 0
/-- An honest old signer refuses a request exactly if it names another digest than the hash of title, which holds the picked
handle. -/
def Names : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C S r c d (name : Table → Digest), ∀ j ∈ S,
  (0, j) ∉ C → (Request.mk 0 0 S r).Admits →
  passes c d = ends F C (after F c d fun t => tell F j (.inl (order t ⟨0, name t, S, r⟩))) fun y κ _ =>
    y = some (.inr .refused) ↔ name κ.table ≠ F.hash (title d.handle κ.table)
/-- In round 2 an honest old signer i tags the run to a corrupt old signer j under the picked key. The coordinator gives i
its own nonce and capsules back. -/
def Picks : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C S r c d, ∀ i ∈ S, ∀ j ∈ S,
  Picked C (0, i) j → (Request.mk 0 0 S r).Admits →
  passes c d = ends F C (after F c d fun t => do
      let q : Request L := ⟨0, F.hash (title d.handle t), S, r⟩; let y ← tell F i (.inl (order t q))
      tell F i (.inr (.inr (.greetings (fun k => if q.Old k ∨ q.New k then nonceIn y else none) (capsulesIn y)))))
    fun y _ g => ∃ o rid, Core.runs (g.state (0, i)).1 0 = .joined o rid ∧
      tagsIn y (oldNo j) = some (F.prf (d.keys (min i j, max i j)) (.tag (o.tagIn rid .joined rid (oldNo j) (oldNo i))))
/-- All builds form (x, 0) for v and (y, 0) for 1 - b, and the coordinator reports v' on each attempt to honest signers of
committee 0. If x does not hold v' or y holds a bit that rejects, the forger's signature counts whenever the keys pass.
Otherwise an attempt with a good challenge is released, and the forger's chance is smaller. -/
def Excused : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C (a : Task) I msg, Fits C →
  L.t 0 ≤ #a.signers → (∀ j ∈ a.signers, j.val < L.n 0 ∧ (0, j) ∉ C) → I.Nonempty → (∀ b ∈ I, a.Has b) →
  (∀ table streams, E.passes (E.eval table streams)) → ∀ x y, Constant E x y → ∀ (v' : Fin P4) c d,
  let chance := forge F C Opens (after F c d fun t => do
    let _ ← acting F (carried F 0 (stopped F.base _ _ (fun _ => v') t.pk a I msg a.signers)); forger F msg t)
  if Graupel.Release.nearest P4 (coefficients x 0) = v' ∧ Graupel.Release.nearest P (coefficients y 0) = 0 then
    0 < passes c d → chance < passes c d else chance = passes c d
/-- The premises can be met: two of three parties move the key to three of five, and the third party j is corrupt. The set
of all three meets the premises of Picks. Each form of the change, with each handle, keys and offsets, passes outside a
chance of 2 ^ (-993), and some hash meets the premise of WonAfter and some that of Aborts. The proof takes a toy KEM. -/
def Met : Prop := ∀ E : Evaluator, ∃ (L : Line) (kem : Kem) (C : Finset (Seat L)) (S : Finset Party) (r : L.Place) (j : Party) (c : Choice),
  L.last = 1 ∧ Fits C ∧ Opened kem ∧ (Request.mk 0 0 S r).Admits ∧ #S ≤ 121 ∧ (∀ i ∈ S, Picked C (0, i) j) ∧
  (Request.mk 0 0 (insert j S) r).Admits ∧ (∀ i, (r, i) ∉ C) ∧ ∀ whole h keys b,
  (∃ d : Change, d.whole = whole ∧ d.handle = some h ∧ d.keys = keys ∧ d.shares = offsets L b ∧ 1 - 2 ^ (-993 : ℝ) ≤ passes c d) ∧
  (∃ F : Prims E L kem.CT, ∀ v l, F.hash (.inr (.handle v l)) ≠ h) ∧ ∃ F : Prims E L kem.CT, ∀ v l, F.hash (.inr (.handle v l)) = h

/-! ## Oracles and ideal links -/
/-- In each phase the game answers a call of an oracle by that call alone, with no draw and no change of state. -/
def Still : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C test k x z s,
  answer F C test k x (.inl (.inl (.oracle z))) s = (·, s) <$> call z
/-- A quantum program with no call in superposition, four classical calls and two messages meets the premises of the quantum
claims on the adversary, and it wins exactly if the keys pass the test. -/
def QuantumWon : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C c d, Fits C → ∃ B : Attacker F,
  B.Caps (isOracle F) 1 0 0 4 ∧ (∀ x, Law.Calls (!isOracle F ·) (B.shadow x) 2) ∧ forge F C Opens B.shadow = passes c d
/-- Under the scheme kem.shown, the first view holds the decapsulation key of each machine, on all keys of the set-up. -/
def Shows : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.shown.CT) C t x,
  ∀ k ∈ ((Env.random Oracles.dist).law (closed (rings L kem.shown))).support, ∀ s,
    ((view F (issued C k) t x).1.2 s).2 = (k.2 s).dk
/-- The inputs that name the first sharing and the committees have different hashes, for all keys and tables. -/
def Distinct (handle : Option Digest) : Prop :=
  ∀ (ek : Seat L → kem.EK) t, Apart (F.naming (title handle t)) (Trace.first ek t)
/-- With ideal links too, and at each scheme kem, the forger wins exactly if the keys pass the test, for such a hash. -/
def IdealWon : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C c d msg, Fits C →
  Distinct F d.handle → ideal F C (after F c d (forger F msg)) = passes c d
/-- On each line of at most 255 committees, so on that of Met, and at each scheme kem, one hash is such for all handles. -/
def MetIdeal : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem), L.last < 255 → ∃ F : Prims E L kem.CT, ∀ h, Distinct F h
/-- After a change that names whole offsets, each machine of committee 0 holds its named offset and its multiple of ok. -/
def Holds : Prop := ∀ (E : Evaluator) (L : Line) (kem : Kem) (F : Prims E L kem.CT) C c (d : Tamper.Change), d.whole →
  passes c d = ends F C (after F c d fun _ => pure ()) fun _ κ g => ∀ i : Party, ∃ p ∈ Core.held (g.state (0, i)).1,
    p.secrets.share = Tamper.away (bad C 0) i • ringElement κ.ok + d.shares i
def Witnesses : Prop := Won ∧ Moves ∧ WonAfter ∧ Aborts ∧ Names ∧ Picks ∧ Excused ∧ Met ∧
  Still ∧ QuantumWon ∧ Shows ∧ IdealWon ∧ MetIdeal
end Graupel.Reshare.AfterKeygen.Control
