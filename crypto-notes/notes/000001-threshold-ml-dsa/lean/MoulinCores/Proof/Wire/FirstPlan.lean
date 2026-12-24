import MoulinCores.Statement.Wire.FirstTranslator
import MoulinCores.Proof.Wire.Plan

/-! # The board for the first kind, its four forms and the steps between them -/
noncomputable section
namespace MoulinCores.Wire.First
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} (R : Rings p) (panel : p.Crew → Finset p.Party)

/-- All that a message or a deposit reads. `kit` names the kit and its pool. -/
structure Job where
  (crew : p.Crew) (named : Named R) (fixed : Fixed) (nonce kit : Name) (product : Fin 256 → Fp) (mask : Fp) (cell : Fin 64)
  noise : p.Party → Vec 5 Fq
variable {R} in
/-- The same values as a job of the second kind. -/
def Job.base (J : Job R) : Wire.Job R := ⟨⟨J.crew, J.named.holds, fun _ _ => (0, default, 0), J.fixed.lead⟩, J.fixed, J.product, J.mask, J.cell, J.noise⟩
variable {R} in
/-- Two jobs agree on what a deposit reads. -/
def Job.Agree (J J' : Job R) : Lot → Prop
  | .pool _ => J.crew = J'.crew ∧ J.named.blind = J'.named.blind ∧ J.named.holds.gamma = J'.named.holds.gamma ∧ J.fixed.key = J'.fixed.key
  | .kit _ => J.crew = J'.crew ∧ J.named.holds.mask = J'.named.holds.mask ∧ J.named.holds.cells = J'.named.holds.cells ∧
      J.named.screen = J'.named.screen ∧ J.named.factor = J'.named.factor ∧ J.mask = J'.mask ∧ J.cell = J'.cell
  | .nonce _ => J.crew = J'.crew ∧ J.kit.1 = J'.kit.1 ∧ J.named.holds.product = J'.named.holds.product ∧ J.product = J'.product
inductive Post
  | fix (a : Name) (x : Fixed) | hash (z : Hash R) | send (j : p.Party) (l : Label R) (J : Job R) | give (j : p.Party) (y : Lot) (J : Job R)
  | test (a : Name) (j : p.Party) (v : View) (reply : Tag R)
variable {R} in
abbrev Post.Reply : Post R → Type | fix .. => Unit | hash z => z.Val | send _ l _ => l.Msg | give _ y _ => y.Msg R | test .. => Prop
/-- The public record of the board. -/
structure Record where
  fixed : Name → Option Fixed := fun _ => none
  jobs : Label R → Option (Job R) := fun _ => none
  lots : Lot → Option (Job R) := fun _ => none
  given : Set (p.Party × Lot) := ∅
  /-- The view of the last stage, the view on which Check gave *true*, and for each kit the Open of a signer. -/
  (last checked : Name → p.Party → Option View := fun _ _ => none)
  opened : Name → p.Party → Option (Name × View) := fun _ _ => none
  (tested answered : Set (Name × p.Party) := ∅)
/-- The record, the notes, and the entries of tags that signers keep. -/
abbrev Board := Record R × Notes R × (Name → p.Party → Tag R)
abbrev Caller := Prog (Bytes ⊕ Post R) (Two (fun _ => Out) Post.Reply)
abbrev Host := (x : Post R) → Board R → Code R (x.Reply × Board R)

variable {R} (C C' : Finset p.Party)
namespace Record
variable (B : Record R)
/-- The job agrees with the first job that read this lot. -/
def Fits (J : Job R) (y : Lot) : Prop := ∀ J', B.lots y = some J' → J.Agree J' y
/-- The named tag keys in the job of the last stage of `j`. -/
def named (a : Name) (j : p.Party) : p.Party → R.Weights :=
  (((B.last a j).bind fun v => B.jobs (.stage a p.last v)).map (·.named.tagKey)).getD fun _ => Classical.arbitrary _
def read (J : Job R) (ys : List Lot) : Record R := { B with lots := fun y => if y ∈ ys then some ((B.lots y).getD J) else B.lots y }
/-- The lots that a message or a deposit reads. -/
def lotsOf (J : Job R) : Label R → List Lot | .open .. | .answer .. => [.pool J.kit.1, .kit J.kit, .nonce J.nonce] | _ => []
def Allows (who : Label R → Finset p.Party) : Post R → Prop
  | .fix a _ => B.fixed a = none
  | .hash _ => True
  | .send j l J => j ∈ p.signers J.crew \ C ∧ j ∉ who l ∧ B.fixed l.attempt = some J.fixed ∧ (B.jobs l = none ∨ B.jobs l = some J) ∧
      (∀ y ∈ lotsOf J l, B.Fits J y) ∧ match l with
      | .top .. => True
      | .stage a _ _ => B.last a j = none
      | .open a v => J.kit = v.kit ∧ B.checked a j = some v ∧ B.opened v.kit j = none
      | .answer a v _ => B.opened v.kit j = some (a, v) ∧ B.jobs (.open a v) = some J ∧ (v.kit, j) ∉ B.answered
  | .give j y J => j ∈ (panel J.crew \ p.signers J.crew) \ C ∧ (j, y) ∉ B.given ∧ B.Fits J (.pool J.kit.1) ∧ B.Fits J y ∧
      match y with | .pool n => J.kit.1 = n | .kit κ => J.kit = κ | .nonce ν => J.nonce = ν
  | .test a j v _ => (a, j) ∉ B.tested ∧ ∃ v₀, B.last a j = some v₀ ∧ v.chal = v₀.chal ∧ v.kit = v₀.kit
def note : (x : Post R) → x.Reply → Record R
  | .fix a x, _ => { B with fixed := update B.fixed a (some x) }
  | .hash _, _ => B
  | .send j l J, _ =>
    let B' := { B.read J (lotsOf J l) with jobs := update B.jobs l (some J) }
    match l with
    | .top .. => B'
    | .stage a s v => if s = p.last then { B' with last := update B.last a (update (B.last a) j (some v)) } else B'
    | .open a v => { B' with opened := update B.opened v.kit (update (B.opened v.kit) j (some (a, v))) }
    | .answer _ v _ => { B' with answered := insert (v.kit, j) B.answered }
  | .give j y J, _ => { B.read J [.pool J.kit.1, y] with given := insert (j, y) B.given }
  | .test a j v _, ok => { B with
      tested := insert (a, j) B.tested, checked := if ok then update B.checked a (update (B.checked a) j (some v)) else B.checked }
end Record
def Post.refuse : (x : Post R) → x.Reply
  | fix .. => () | hash (.wrap ..) | hash (.lock ..) => 0 | send .. => 0 | give .. => 0 | test .. => False
/-- A board from its rule, which reads the record and keeps the notes and the kept entries. -/
def board (f : (x : Post R) → Board R → Code R (x.Reply × Notes R × (Name → p.Party → Tag R))) : Host R := fun x B =>
  if B.1.Allows panel C B.2.1.who x then (fun r => (r.1, B.1.note x r.1, r.2)) <$> f x B else pure (x.refuse, B)
/-- Keeps the entry of the tags toward the sender. -/
def keep (kept : Name → p.Party → Tag R) (j : p.Party) : (l : Label R) → l.Msg → Name → p.Party → Tag R
  | .stage a .., m => update kept a (update (kept a) j (m.2.2 j))
  | _, _ => kept
/-- The messages of the protocol. -/
def realBoard : Host R := board panel C fun
  | .fix .., B => pure ((), B.2)
  | .hash z, B => (·, B.2) <$> look (.hash z)
  | .send j l J, (_, M, kept) => (fun m => (l.shown j m, { M with who := update M.who l (insert j (M.who l)) }, keep kept j l m)) <$>
      send panel C C' J.crew J.named J.base.values (J.noise j) J.nonce j l
  | .give j y J, B => (·, B.2) <$> give panel C C' J.crew J.named J.base.values J.kit j y
  | .test a j v reply, B => (fun K : p.Party → R.Weights => (reply + B.2.2 a j =
      tagOf (tagKey C' (B.1.named a j) K j) (fun e => R.upTop (R.digitsOf (((B.1.fixed a).map (·.lead)).getD 0) v.top e)) fun i => R.upLow (v.low i), B.2)) <$> look .tagKeys
/-- The notes with the true values of the attempt under the challenge of the label. -/
def Job.notes (J : Job R) (M : Notes R) : Label R → Notes R
  | .top a _ => { M with arc := update M.arc a J.fixed.arc }
  | .stage a _ v | .open a v | .answer a v _ =>
    { M with arc := update M.arc a J.fixed.arc, low := update M.low a (J.base.low v.chal), mask := update M.mask a (J.base.masked v.chal) }
/-- The messages of the translator, on the true values. -/
def lockBoard : Host R := board panel C fun
  | .fix .., B => pure ((), B.2)
  | .hash z, B => (·, B.2) <$> (B.2.1.set z).elim (look (.hash z)) pure
  | .give j y _, B => (fun d => (d j, B.2)) <$> deposit y
  | .test a j v reply, (B, M, kept) => pure (∃ v₀ J, B.last a j = some v₀ ∧ B.jobs (.stage a p.last v₀) = some J ∧
      (J.notes M (.stage a p.last v₀)).Checks panel C C' J.crew J.fixed.lead J.named a j v₀ v reply, M, kept)
  | .send j l J, (_, M, kept) => do
    let (out, M, x, ξ, opens) ← fake panel C C' J.crew J.fixed.lead J.named J.nonce (J.notes M l) j l
    let ends (a : Name) (v : View) (e : Twin R) : Code R (Notes R) :=
      M.ends panel C C' J.crew J.named x ξ a v e (apart C J.crew j) (J.base.verdict C v) <$> sample (unif _)
    let M ← match l with
      | .answer a v e => if p.signers J.crew \ C ⊆ M.who (.answer a v e) ∧ opens then ends a v e else pure M
      | _ => pure M
    pure (out, M, kept)
def run (h : Host R) (D : Caller R Prop) : P Prop := Prod.fst <$> aside Table.law (D.serve (σ := Board R)
  (fun | .inl z, B => (·, B) <$> call (R := Two (fun _ => Out) Table.Val) (.inl z) | .inr x, B => h x B) ({}, {}, 0))
/-- At most `h'` calls of `Hash`, and at most `m` tests and answers. -/
def Caller.Calls (D : Caller R Prop) (h' m : ℕ) : Prop := Law.Calls (fun | .inr (.hash _) => true | _ => false) D h' ∧
  Law.Calls (fun | .inr (.test ..) | .inr (.send _ (.answer ..) _) => true | _ => false) D m

/-- All steps on the board. Its proof cuts it into pads and hand pads (exact), tags, and screens, factors, blinds and keys. -/
def StepBoard : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (ε : ℝ) (D : Caller R Prop)
  (h' m : ℕ), p.Ok → Ok R panel ε → C ⊆ C' → #C' = p.f → D.Calls h' m →
  Pr (run (realBoard panel C C') D) ≤ Pr (run (lockBoard panel C C') D) + (h' + 4 * m) * ε
/-- The game and the translated game are one caller beside the two boards. -/
def StepEnds : Prop := ∀ (p : Profile) (R : Rings p) (panel : p.Crew → Finset p.Party) (C C' : Finset p.Party) (N : Counts)
  (A : Player R (Bytes × Sig)), p.Ok → C ⊆ C' → #C' = p.f → ∃ D : Caller R Prop, (∀ h h' m, A.Calls h h' m → D.Calls h' m) ∧
  Pr (game panel C C' N A) ≤ Pr (run (realBoard panel C C') D) ∧
  Pr (run (lockBoard panel C C') D) ≤ Pr (MoulinCores.game C N (translate panel C C' N A))

end MoulinCores.Wire.First
