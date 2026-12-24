import LargeTables.Proof.Wire.Rare.Send
import LargeTables.Proof.Wire.ThinTools
import LargeTables.Proof.Wire.SwapTools

/-! # Boards on the second host as hosts on cells, and the senders between pads and locks -/
noncomputable section
namespace LargeTables.Wire.Moves
open Common Common.KeyOnly SeedEngine Finset Function Classical
open MoulinCores (Chal)
open MoulinCores.Wire.Locks (Reads)
open LargeTables.Wire.Rare (toCells coversC)
open scoped ENNReal
variable {p : Profile} {R : Rings p} (C C' : Finset p.Party)

variable (R) in
abbrev St := Rec R × Mem R × Side R
/-- The test of a keeper. -/
def testC (j : p.Party) (v : View p) (π : Proof R) (B : Rec R) (S : Side R) : OnCells R (Prop × Side R) :=
  (B.jobs (.number (numbered v))).elim (pure (False, S)) fun y => do
    let ok : Prop ← if numbered v ∈ B.opened then (fun z => Agrees C π v j (y.1.numbersOf C' y.2 v (y.1.masked y.2 z))) <$> coversC v else pure False
    second C C' (.probe ok (.keeper j v π y.1 y.2)) S
/-- A showing. -/
def showC (j : p.Party) (v : View p) (i : Fin 16) (k : R.K) (B : Rec R) (S : Side R) : OnCells R (Prop × Side R) :=
  second C C' (.probe ((v.list, i.val) ∈ B.passed) (.key ⟨.lock, v, i, j⟩ k)) S
/-- A call of Hash. -/
def hashC (z : Hash R) (M : Mem R) (S : Side R) : OnCells R (z.Val × Side R) := (M.set z).elim (second C C' (.hash z) S) fun y => pure (y, S)
/-- A message. -/
abbrev sendC (f : Sender R) (j : p.Party) (l : Label p) (J : Job R) (chals : List Chal) (B : Rec R) (M : Mem R) := (f j l J chals B M).via toCells
/-- The open keys after a message. -/
def opening (S : Side R) (B : Rec R) (j : p.Party) (J : Job R) (chals : List Chal) (l : Label p) : Side R :=
  { S with opened := S.opened ∪ shownKeys C B j J chals l }
/-- The board of a sender, on cells. -/
def host (f : Sender R) (x : Post R) (s : St R) : OnCells R (x.Reply × St R) :=
  if s.1.Allows C x then match x with
    | .hash z => (fun r => (r.1, s.1, s.2.1, r.2)) <$> hashC C C' z s.2.1 s.2.2
    | .send j l J chals => (fun r => (r.1, s.1.sent C j l J chals, r.2, opening C s.2.2 s.1 j J chals l)) <$> sendC f j l J chals s.1 s.2.1
    | .test j v π => (fun r => (r.1, s.1.after C (.test j v π) r.1, s.2.1, r.2)) <$> testC C C' j v π s.1 s.2.2
    | .show j v i k => (fun r => (r.1, s.1, s.2.1, r.2)) <$> showC C C' j v i k s.1 s.2.2
  else pure (x.refuse, s)
/-- The cells that tests read. -/
def Probed : Cell R → Prop | .table (.key ..) | .table (.mac ..) | .cover _ => True | _ => False
/-- The chance of a test on the result, the log and the cells at the end. -/
def score (f : Sender R) (D : Env R Prop) (test : Prop → Side R → OnCells R Prop) : ℝ≥0∞ :=
  mean (lawWith (under (ro Cell.law) (host C C' f)) D (({}, {}, {}), fun _ => none)) fun r => lazy Cell.law (test r.1 r.2.1.2.2) r.2.2 True
def Le (f f' : Sender R) : Prop := ∀ D : Env R Prop, Fair C D {} → ∀ test : Prop → Side R → OnCells R Prop, (∀ a S, Reads Probed (test a S)) →
  score C C' f D test ≤ score C C' f' D test

/-- The total, where positions whose sums do not show are uniform. -/
def veiled (B : Rec R) (j : p.Party) (J : Job R) (chals : List Chal) : (l : Label p) → l.Msg R → Ops R (l.Msg R)
  | .release v, t => (fun u i => if B.Shows C J chals j v i.val then t i else u i) <$> sample ((Label.release v).any R)
  | _, t => pure t
/-- The rest of a message, from its total. -/
def rest (j : p.Party) (l : Label p) (J : Job R) (chals : List Chal) (B : Rec R) (M : Mem R) (total : l.Msg R) : Ops R ((l.Msg R × l.Shut R) × Mem R) := do
  let m := completed C B M j l J total (← sample (l.any R))
  let z ← shutO C C' j J chals l
  pure ((m, z) + (← bodiesO j l), M.keep j l m z)
/-- Dead positions have uniform totals. -/
def deadSend : Sender R := fun j l J chals B M => do
  let (b, k) ← if B.Last C l l.signers j then do pure (← blindsO l, ← allKeys C l) else pure (0, 0)
  rest C C' j l J chals B M (← veiled C B j J chals l (J.total C b l k))
/-- The totals are those of the translator. -/
def midSend : Sender R := fun j l J chals B M => do rest C C' j l J chals B M (← namedTotal C B j J chals l)

def StepFlat : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party) (D : Env R Prop),
  (win₂ C C' (beside' (padO C C') D) = score C C' (padSend C C') D (fun a _ => pure a) ∧
    lose₂ C C' (beside' (padO C C') D) = score C C' (padSend C C') D fun _ S => anyTrue C C' S.log) ∧
  win₂ C C' (beside' (lockO C C') D) = score C C' (lockSend C C' byCovers) D (fun a _ => pure a) ∧
    lose₂ C C' (beside' (lockO C C') D) = score C C' (lockSend C C' byCovers) D fun _ S => anyTrue C C' S.log
def StepDead : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party), Fine (R := R) C C' → Le (R := R) C C' (padSend C C') (deadSend C C')
def StepBlinds : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party), Fine (R := R) C C' → Le (R := R) C C' (deadSend C C') (midSend C C')
def StepStreams : Prop := ∀ (p : Profile) (R : Rings p) (C C' : Finset p.Party), Fine (R := R) C C' →
  Le (R := R) C C' (midSend C C') (lockSend C C' byCovers)

/-! ## What the record keeps under strict replies -/
/-- What an open key tells. -/
def Shown (B : Rec R) (c : KeyAt p) : Prop := c.owner ∈ c.view.list.signers \ C ∧ match c.use with
  | .wrap => c.pos = 0 ∧ c.view ∈ B.opened
  | u => c.view.list.signers \ C ⊆ B.who (.release c.view) ∧ Released c.view c.pos ∧ ∃ J, B.bases c.view.list = some J ∧ (u = .lock ↔ J.Passes c.view c.pos)
structure Good (B : Rec R) (U : Set (KeyAt p)) : Prop where
  list : ∀ l J, B.bases l = some J → #l.signers = p.T ∧ l.positions.length ≤ p.most ∧ l.items.Nodup
  last : ∀ j n u, B.last j n = some u → j ∈ u.list.signers \ C ∧ (u.toss ≠ none → j ∈ B.who (.number (numbered u))) ∧
    (u.counts ≠ [] → j ∈ B.who (.release u))
  number : ∀ j v, j ∈ B.who (.number v) → j ∈ v.list.signers \ C ∧ v = numbered v ∧
    ∃ J chals, B.jobs (.number v) = some (J, chals) ∧ B.bases v.list = some J ∧ chals.length = v.list.positions.length
  jobs : ∀ v y, B.jobs (.number v) = some y → B.bases v.list = some y.1
  release : ∀ j v, j ∈ B.who (.release v) → j ∈ B.who (.number (numbered v)) ∧ B.jobs (.release v) = B.jobs (.number (numbered v)) ∧
    (j ∈ keepers v.list.signers → numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2)
  cleared : ∀ j v, (j, v) ∈ B.cleared → numbered v ∈ B.opened ∧ ∃ y ∈ B.jobs (.number (numbered v)), v.numbers = y.1.numbers y.2
  opened : ∀ v ∈ B.opened, v.list.signers \ C ⊆ B.who (.number v) ∧ ∀ l ∈ v.list.signers \ C, (⟨.wrap, v, 0, l⟩ : KeyAt p) ∈ U
  keys : ∀ c ∈ U, Shown C B c

end LargeTables.Wire.Moves
