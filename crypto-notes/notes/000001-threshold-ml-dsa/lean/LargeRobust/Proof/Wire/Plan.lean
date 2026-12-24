import LargeRobust.Statement.Wire.Translator
import LargeFew.Proof.Wire.Boards

/-! # One board for messages, keys and votes, and the book with the vault as its caller -/
noncomputable section
namespace LargeRobust.Wire
open Common Common.KeyOnly Finset Function Classical
open scoped ENNReal Polynomial
open LargeTables (Profile Listing)
open LargeFew.Wire (Fair)
variable {p : Profile} {W : Wires p} [Fintype W.E] (R : Rings W)

abbrev Bare := With R Empty fun _ => Unit
abbrev OnCells := Prog (Table R) Table.Val
variable {R}
def onCells {α : Type} (q : Bare R α) : OnCells R α := q.via fun | .inr z => call (R := Table.Val) z
def win {X σ : Type} {Y : X → Type} (h : (x : X) → σ → OnCells R (Y x × σ)) (s : σ) (D : Prog X Y Prop) : ℝ≥0∞ :=
  mean (lawWith (ro Table.law) (D.serve h s) fun _ => none) fun r => ind r.1.1

variable (W) in
/-- The values x are the true ones, beside the blinds. The field ok and the set voted hold the outcome that the game of Steps allows. -/
inductive Post
  | hash (z : Hash W) | send (N : Names W) (v : View W) (x : Values W) (j : p.Party) (last : Prop) | key (v : View W) (j : p.Party) (k : W.E) (ok : Prop)
  | vote (w : Vote W) (j : p.Party) | count (w : Vote W) (j : p.Party) (G : Finset p.Party) (t : p.Party → W.E) (voted : Finset p.Party)
  | bare (o : Opening) (N : Names W) (v : View W) (x : Values W) (j : p.Party) (signer : Prop)
abbrev Post.Reply : Post W → Type | hash z => z.Val | key .. => Prop | count .. => Finset p.Party | _ => Sent W
variable (C C' : Finset p.Party)
def mineOf (N : Names W) (v : View W) (x : Values W) (j : p.Party) : Bare R (Mine W) :=
  (fun b => points R C' N v { x with blind := b.1, refusal := b.2 } j) <$> look (.blinds v.attempt)
variable (R) in
/-- The code of honest holders. -/
def real : (x : Post W) → Unit → OnCells R (x.Reply × Unit)
  | .hash z, u => onCells ((·, u) <$> look (.hash z))
  | .send N v x j _, u => onCells ((·, u) <$> do send C v (← mineOf C' N v x j) j)
  | .key v j k _, u => onCells ((fun y => (k = y, u)) <$> look (.key v j))
  | .vote w j, u => onCells ((·, u) <$> voting C w j)
  | .count w j G t _, u => onCells ((·, u) <$> counted C w j G t)
  | .bare o N v x j s, u => onCells ((·, u) <$> do bare C o v (← mineOf C' N v x j) j s)
/-- The notes with these names and values. Their book is not read. -/
def knowing (M : Notes W) (N : Names W) (x : Values W) : Notes W := { M with names := N, values := fun _ => x }
/-- The message of the translator for the step of a view. -/
def saying (M : Notes W) (v : View W) (j : p.Party) (last : Prop) : Bare R (Sent W × Notes W) :=
  if v.toss = none then (fun y => ({ terms := y.1 }, y.2)) <$> M.say C C' .list v j last
  else if v.chal = none then pure ({}, M) else if v.poly = none then do
    let (t, M) ← M.say C C' .number v j last
    let M ← if last then M.reveal C C' v else pure M
    pure ({ terms := t, tag := ← look (.tagged v j), wrap := ← look (.wrapped v j) }, M)
  else do
    let (t, M) ← M.say C C' .release v j last; let (t', M) ← M.say C C' .refusal v j last
    let M ← if last ∧ (M.values v.list).bit then M.reveal C C' v else pure M
    pure ({ terms := t, refusal := t', tag := ← look (.tagged v j), lock := ← look (.locked v j) }, M)
/-- Notes.baring, where the caller says who is a signer. -/
def showing (M : Notes W) (o : Opening) (v : View W) (j : p.Party) (signer : Prop) : Bare R (Sent W × Notes W) :=
  (fun r => (r.1.getD {}, r.2)) <$> { M with book := { lists := fun _ _ => if signer then some (M.names.down C' v) else none } }.baring C C' o v j
variable (R) in
/-- The code of the translator. -/
def lean : (x : Post W) → Notes W → OnCells R (x.Reply × Notes W)
  | .hash z, M => onCells ((·, M) <$> (M.set z).elim (look (.hash z)) pure)
  | .send N v x j last, M => onCells (saying C C' (knowing M N x) v j last)
  | .key v j k ok, M => onCells ((fun y => (k = y ∧ ok, M)) <$> look (.key v j))
  | .vote w j, M => onCells ((·, M) <$> voting C w j)
  | .count w j G t voted, M => onCells ((fun G' : Finset p.Party => ({i ∈ G' | i ∈ C ∨ i = j ∨ i ∈ voted}, M)) <$> counted C w j G t)
  | .bare o N v x j s, M => onCells (showing C C' (knowing M N x) o v j s)

variable (W) in
/-- Who has sent on a view, the names and values that were read for a view, who has voted, and the steps with bare points. -/
structure Rec where
  (who : View W → Finset p.Party := fun _ => ∅) (read : Set (View W × Names W × Values W) := ∅)
  (voted : Vote W → Finset p.Party := fun _ => ∅) (opened : Set (Opening × View W) := ∅)
namespace Rec
variable (B : Rec W)
/-- All honest signers have sent on v, and there is one. -/
def Done (v : View W) : Prop := (B.who v).Nonempty ∧ v.list.signers \ C ⊆ B.who v
variable (R) in
def TrueCoin (v : View W) (x : Values W) : Prop := v.toss.map R.enc = some x.coin
variable (R) in
/-- The keys on v have shown. -/
def Shown (v : View W) : Prop := if v.poly = none then (.second, v) ∈ B.opened ∨ B.Done C v ∧ ∃ y ∈ B.read, y.1 = v ∧ TrueCoin R v y.2.2
  else (.fourth, v) ∈ B.opened ∨ B.Done C v ∧ ∃ y ∈ B.read, y.1 = v ∧ y.2.2.bit
/-- Names and values agree with those that were read on views of this list: the points of each holder on each wire that both read. -/
def Agrees (v : View W) (N : Names W) (x : Values W) : Prop := ∀ y ∈ B.read, y.1.list = v.list →
  (∀ z ∈ [.coin v.list.coin, .attempt v.attempt, .kit v.kit], y.2.1.of z = N.of z) ∧ y.2.2.coin = x.coin ∧
  (y.1.toss ≠ none → v.toss ≠ none → y.1.chal = v.chal → y.2.1.at v = N.at v ∧ y.2.2.number = x.number ∧ y.2.2.response = x.response) ∧ (y.1 = v → (y.2.2.bit ↔ x.bit))
/-- No other view of step 2 on this attempt is complete or opened. -/
def Alone (v : View W) : Prop := ∀ u : View W, u.attempt = v.attempt → u.toss ≠ none → B.Done C u ∨ (∃ o, (o, u) ∈ B.opened) → u.second = v.second
variable (R) in
/-- Step 2 under v is complete on the true coin and is not opened, and no other view of step 3 on this list is complete or opened. -/
def Live (v : View W) (x : Values W) : Prop := v.poly ≠ none ∧ v.chal ≠ none ∧ B.Done C v.second ∧ TrueCoin R v x ∧ (.second, v.second) ∉ B.opened ∧
  ∀ u : View W, u.list = v.list → u.poly ≠ none → B.Done C u ∨ (∃ o ≠ .long, (o, u) ∈ B.opened) → u = v
variable (R) in
def Allows : Post W → Prop
  | .send N v x j last => j ∈ v.list.signers \ C ∧ #v.list.signers = p.T ∧ j ∉ B.who v ∧ (last ↔ (v.list.signers \ C).erase j ⊆ B.who v) ∧ B.Agrees v N x ∧
      (v.toss = none → v = { list := v.list }) ∧ (v.toss ≠ none → j ∈ B.who { list := v.list }) ∧ (v.poly ≠ none → v.chal ≠ none ∧ j ∈ B.who v.second) ∧
      (∀ u : View W, u.list = v.list → j ∈ B.who u → u = { list := v.list } ∨ u = v.second) ∧
      (last → v.toss ≠ none → B.Alone C v) ∧ (last → v.poly ≠ none → ({ B with who := update B.who v (insert j (B.who v)) } : Rec W).Live R C v x)
  | .key v j _ ok => j ∈ B.who v ∧ v.chal ≠ none ∧ (B.Shown R C v → ok)
  | .vote _ j => j ∉ C
  | .count w _ _ _ voted => ∀ i ∈ B.voted w, i ∈ voted
  | .bare o N v x j signer => j ∉ C ∧ #v.list.signers = p.T ∧ v.toss ≠ none ∧ B.Agrees v N x ∧ (signer → j ∈ B.who v) ∧ B.Alone C v ∧ (match o with
      | .second => v.poly = none ∧ (∀ u : View W, u.list = v.list → u.poly ≠ none → ¬ B.Done C u ∧ ∀ o, (o, u) ∉ B.opened) ∧
          ∃ i ∈ v.list.signers \ C, ∀ u : View W, u.list = v.list → u.poly ≠ none → i ∉ B.who u
      | .third => B.Live R C v x | .fourth => B.Live R C v x ∧ x.bit | .long => ¬ signer)
  | .hash _ => True
def after (B : Rec W) : (x : Post W) → x.Reply → Rec W
  | .send N v x j _, _ => { B with who := update B.who v (insert j (B.who v)), read := insert (v, N, x) B.read }
  | .vote w j, _ => { B with voted := update B.voted w (insert j (B.voted w)) }
  | .bare o N v x .., _ => { B with opened := insert (o, v) B.opened, read := insert (v, N, x) B.read }
  | _, _ => B
end Rec
def Strict : (x : Post W) → x.Reply → Prop | .key _ _ _ ok, r => r → ok | .count _ j _ _ voted, r => ∀ i ∈ r, i ∈ C ∨ i = j ∨ i ∈ voted | _, _ => True
def Calls {α : Type} (D : Prog (Post W) Post.Reply α) (g u : ℕ) : Prop :=
  Law.Calls (fun | .hash _ => true | _ => false) D g ∧ Law.Calls (fun | .key .. | .count .. => true | _ => false) D u
/-- The step on the board, where the rules hold along all replies. -/
def StepBoard : Prop := ∀ (p : Profile) (W : Wires p) [Fintype W.E] (R : Rings W) (C C' : Finset p.Party) (D : Prog (Post W) Post.Reply Prop) (g u : ℕ),
  Bounded W C C' → Fair (Rec.Allows R C) (fun _ _ => True) Rec.after D {} → Calls D g u →
  win (real R C C') () D ≤ win (lean R C C') {} D + (2 * g + (p.N + 2) * u) / Fintype.card W.E
/-- Under each fixed function in place of the hash there is a caller of the board that keeps the rules along strict replies. Beside the first board it wins at least as
often as the forger on messages, and beside the last one at most as often as the translator. -/
def StepEnds : Prop := ∀ (p : Profile) (W : Wires p) [Fintype W.E] (R : Rings W) (C C' : Finset p.Party) (Q : ℕ) (A : Player W (Bytes × Sig)) (h g m u c : ℕ)
  (H : Bytes → Out), Bounded W C C' → A.Calls h g m u c → ∃ D : Prog (Post W) Post.Reply Prop, Fair (Rec.Allows R C) (Strict C) Rec.after D {} ∧ Calls D g u ∧
    fixed (V := fun _ => Out) H (game R C C' Q A) True ≤ win (real R C C') () D ∧
    win (lean R C C') {} D ≤ fixed (V := fun _ => Out) H (LargeRobust.game C C' Q (translate R C C' A)) True

end LargeRobust.Wire
