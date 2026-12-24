import RobustTables.Statement.Joined.Whole
import RobustTables.Proof.Joined.Plan
import RobustTables.Proof.Both.Below
import RobustTables.Proof.Batches.Leaves.Plan

/-! # All tools on messages: both games as code over all oracles, and under fixed functions -/
noncomputable section
namespace RobustTables.Whole.Knit.Hop
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinTables.Run.Frame (withRounds)
open RobustTools (Checks Accounting Wording Tallying Lies Fit holding only veil)
open RobustTables.After (byFun Gives)
open RobustTables.Pairs (All wiresOf latesOf)
open RobustTables.Sworn (PairKeys IsPad Keys logged)
open RobustTables.Both (Links Records recordOf Seats)
open Adaptive.Records (Scheme)
open Firm Batch
open scoped ENNReal
variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : RobustTools.Extra (F.setting C C')} {J : Y.firm.Knit}
  [Fintype F.R.Slot] [Fintype F.R.R₁]

/-! ## Oracles -/
variable (E J) in
/-- The laws of all oracles. -/
def laws (ν : Shares → PMF Pair) : (z : Oracle E J) → PMF (Oracle.Val z)
  | .inl (.inl (.inl (.inl z))) => Setting.Hash.law _ z | .inl (.inl (.inl (.inr _))) => unif F.Dg | .inl (.inl (.inr z)) => z.law ν
  | .inl (.inr z) => z.law | .inr z => z.law
/-- The law of a result under random oracles. -/
def drawn {α : Type} (ν : Shares → PMF Pair) (c : Code E J α) : PMF α := lazy (laws E J ν) c fun _ => none
variable (E) in
/-- The hashes of batches. -/
abbrev Hashes := (F.setting C C').Hash ⊕ E.Hash
abbrev Hashes.Val : Hashes E → Type := Two (Setting.Hash.Ans (F.setting C C')) fun _ => F.Dg
variable (E J) in
/-- The oracles of the game below. -/
abbrev Low := (Hashes E ⊕ Inner Y) ⊕ J.R.Extra C
abbrev Low.Val : Low E J → Type := Two (Two Hashes.Val Inner.Val) Course.Extra.Val
variable (E J) in
/-- Fixed functions in place of all oracles. -/
abbrev Fns := (z : Oracle E J) → Oracle.Val z
variable (E J) in
/-- Fixed functions in place of the oracles of the game below. -/
abbrev Under := (z : Low E J) → Low.Val z
/-- The functions of the game below and their parts, the further functions, and the pair keys. -/
def mid (g : Fns E J) : Under E J := fun z => g (.inl z)
def Under.hashes (a : Under E J) : (z : Hashes E) → z.Val := fun z => a (.inl (.inl z))
def Under.inner (a : Under E J) : (z : Inner Y) → z.Val := fun z => a (.inl (.inr z))
def Under.low (a : Under E J) : All Y.firm := fun z => a (.inl (.inr (.inl z)))
def Under.hidden (a : Under E J) : Name → Fin 256 → Short := fun n => a (.inl (.inr (.inr n)))
def Under.links (a : Under E J) : Links J.toJoint C := fun z => a (.inr z)
def more (g : Fns E J) (z : More J C) : z.Val := g (.inr (.inl z))
def keysIn (g : Fns E J) : PairKeys Y.firm := g (.inr (.inr ()))
/-- The pair keys t in place of the oracle. -/
def plant (t : PairKeys Y.firm) : (z : Oracle E J) → Code E J (Oracle.Val z)
  | .inr (.inr _) => pure t
  | .inr (.inl z) => extra (.inl z)
  | .inl z => call (R := Oracle.Val) (.inl z)
/-- The functions of the real game and of the simulation agree, and the pads under the true pair keys are those of the game below. -/
structure Linked (g g' : Fns E J) : Prop where
  hashes : (mid g).hashes = (mid g').hashes
  base : ∀ z, ¬ IsPad z → (mid g).low z = (mid g').low z
  hidden : (mid g).hidden = (mid g').hidden
  links : (mid g).links = (mid g').links
  keys : keysIn g = keysIn g'
  rest : ∀ z, (∀ l e k, z ≠ .pad l e k) → more g z = more g' z
  pad : ∀ l e k, more g (.pad l e k) = if k = keysIn g' e then After.pad C (wiresOf (mid g').low) (latesOf (mid g').low) l e else more g' (.pad l e k)

/-! ## The record of calls, and the bad events -/
variable (J C) in
abbrev Note := List ((z : More J C) × z.Val)
/-- Steps of chains are not recorded. -/
def noted : (z : More J C) → z.Val → Note C J → Note C J
  | .step .., _, N => N
  | .name j c, v, N => ⟨.name j c, v⟩ :: N
  | .summary s, v, N => ⟨.summary s, v⟩ :: N
  | .sketch e d, v, N => ⟨.sketch e d, v⟩ :: N
  | .pad l e k, v, N => ⟨.pad l e k, v⟩ :: N
def noting : (z : Lower E J) → Note C J → Prog (Lower E J) Lower.Val (Lower.Val z × Note C J)
  | .inl z, N => (·, N) <$> call (R := Lower.Val) (.inl z)
  | .inr (.inl z), N => (fun v => (v, noted z v N)) <$> call (R := Lower.Val) (.inr (.inl z))
  | .inr (.inr u), N => (·, N) <$> call (R := Lower.Val) (.inr (.inr u))
def digestOf : (z : More J C) × z.Val → Option J.Y.Dg | ⟨.name .., v⟩ => some v | ⟨.sketch .., v⟩ => some v | _ => none
def summaryOf : (z : More J C) × z.Val → Option J.Y.Sm | ⟨.summary _, v⟩ => some v | _ => none
/-- Two inputs have one digest. -/
def Clash {D : Type} (f : (z : More J C) × z.Val → Option D) (N : Note C J) : Prop := ∃ x ∈ N, ∃ y ∈ N, x.1 ≠ y.1 ∧ f x ≠ none ∧ f x = f y
/-- A call holds the key of an honest pair. -/
def Guess (t : PairKeys Y.firm) (N : Note C J) : Prop := ∃ l e v, ⟨.pad l e (t e), v⟩ ∈ N ∧ ¬ Meets C e
def Bad (t : PairKeys Y.firm) (N : Note C J) : Prop := Clash digestOf N ∨ Clash summaryOf N ∨ Guess t N
def Asked (g : Fns E J) (N : Note C J) (z : More J C) : Prop := ⟨z, more g z⟩ ∈ N

/-! ## The games as code -/
variable (J C) in
/-- The record of the simulation of accounts. -/
abbrev Acts := Groups.Log (accounting J.toJoint C)
variable (J C C') in
/-- The public record. -/
abbrev Book' := Log (C := C) (C' := C') J.toJoint
/-- The public rules and caps, the key, the pieces under all names, and the hidden streams of words and tallies. -/
structure Setup (E : RobustTools.Extra (F.setting C C')) (J : Y.firm.Knit) [Fintype F.R.Slot] [Fintype F.R.R₁] where
  (X : Rules F C C') (N many : ℕ) (code : F.Dg → Bytes) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds) (w : (J.R.words C).Table) (t : (J.R.tallying C).Table)
variable (E) in
/-- The hidden streams of batches. -/
abbrev Hid := (F.setting C C').Table × E.Marks
variable (E) in
/-- The state of the parties of batches. -/
abbrev Eng := E.Mem × E.Held
section Tower
variable {Q τ α : Type} {A : Q → Type} (ex : (z : Added J C) → Prog Q A z.Val)
/-- The simulation of accounts, whose chains call ex. -/
abbrev feignedActs := Groups.ideal (G := accounting J.toJoint C) (Q := Q ⊕ J.Y.Γ.Call p.N) (R := Two A (Scheme.Call.Reply J.Y.Γ p.N))
  fun r g e => lift (ex (.inl (.step r g e)))
/-- Code with signatures and accounts, as code without them. -/
def lowered (c : Over J C Q A α) (L : Acts C J) (b : Keys J.Y) : Prog Q A ((α × Acts C J) × Keys J.Y) := (c.serve (feignedActs ex) L).serve logged b
/-- The same as a host over the host H. -/
def tower (H : (z : Q) → τ → PMF (A z × τ)) := under (under H (logged (Y := J.Y))) (feignedActs ex)
end Tower
/-- The place of the hash among all oracles. -/
abbrev atH (z : Bytes) : Oracle E J := .inl (.inl (.inr (.inl (.inl (.inl (.inl z))))))
/-- Code that calls the hash alone. -/
def hashing {α : Type} (c : P α) : Code E J α := c.via fun z => call (R := Oracle.Val) (atH z)
variable (J) in
/-- The first state of the game below. -/
def first (e : Hid E) : Inside E J.toJoint := (({}, .start _, ()), .start, ⟨e, none, 0, fun _ => none, fun _ _ => none, fun _ _ => none, fun _ _ _ _ => none⟩)
variable (E) in
/-- The calls of batches, and the look at the points of a run. -/
abbrev Peeks := E.Call ⊕ p.Party × ℕ
abbrev Peeks.Val : Peeks E → Type := Two (RobustTools.Extra.Call.Ans E) fun _ => Option (F.setting C C').Result
variable (E) in
def ports : Batch.Ports E (Peeks E) Peeks.Val := ⟨fun c => lift (call c), fun j n => own (V := fun _ => Option (F.setting C C').Result) (j, n)⟩
/-- The points of a run. -/
def peek (e : Eng E) (j : p.Party) (n : ℕ) : Option (F.setting C C').Result := (e.2.runs j n).map fun L => L.result (e.2.table L.req.prog) j
variable (Z : Setup E J)
/-- The true tools of the run, with all other calls passed on. -/
def tools {Q : Type} {A : Q → Type} : (z : (Q ⊕ J.R.Extra C) ⊕ J.R.Tool C) → Seats J.toJoint C →
    J.R.Below C Q A (Two (Two A Course.Extra.Val) Course.Tool.Reply z × Seats J.toJoint C)
  | .inl z, s => (·, s) <$> call (R := Two A Course.Extra.Val) z
  | .inr z, s => Course.trueTools Z.w Z.t z s
/-- The parties of batches, with all oracles passed on. -/
def batches : (z : (Peeks E ⊕ Inner Y) ⊕ J.R.Extra C) → Eng E → Prog (Low E J) Low.Val (Two (Two Peeks.Val Inner.Val) Course.Extra.Val z × Eng E)
  | .inl (.inl (.inl c)), e => lift (lift (Leaves.parties E Z.X.profile c e))
  | .inl (.inl (.inr y)), e => pure (peek e y.1 y.2, e)
  | .inl (.inr z), e => (·, e) <$> call (R := Low.Val) (.inl (.inr z))
  | .inr z, e => (·, e) <$> call (R := Low.Val) (.inr z)
/-- One move of the game below, with its own pads. -/
def below (x : Chain.Act E J.R) (s : Inside E J.toJoint) : Prog (Low E J) Low.Val (x.Reply × Inside E J.toJoint) :=
  (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$> ((Chain.act Z.X Z.N false (ports E) Z.code Z.key Z.υ x s.1.1).serve (tools Z) s.1.2).serve (batches Z) s.2
/-- The real game with logged signatures and simulated accounts. A foul counts as a win. -/
def realRun (e : Hid E) (A : Player E J (Bytes × Sig)) : Code E J Prop := do
  let b ← sample (J.Y.Γ.start p.N)
  let r ← lowered extra (A.serve (host Z.X Z.N Z.many Z.code Z.key Z.υ Z.w Z.t) (first J e, {}, {})) .start b
  (fun y => r.1.2.foul ∨ y ∨ r.1.1.2.1.1.1.split) <$> hashing (forged Z.key r.1.1.2.1.1.1.home.held.desk.book r.1.1.1)
/-- The simulator before its own oracles are closed. -/
def core {α : Type} (X : Rules F C C') (many : ℕ) (A : Player E J α) : Prog (Lower E J) Lower.Val α := do
  let b ← sample (J.Y.Γ.start p.N)
  let r ← lowered (own (V := Added.Val)) (A.serve (feigned X many) ({}, {})) .start b
  pure r.1.1.1
/-- The game below, beside the further oracles. -/
def playing : (z : Lower E J) → Inside E J.toJoint → Code E J (Lower.Val z × Inside E J.toJoint)
  | .inl (.inl z), s => (·, s) <$> call (R := Oracle.Val) (atH z)
  | .inl (.inr x), s => lift (below Z x s)
  | .inr z, s => (·, s) <$> extra z
/-- The simulator in the game below, with the record of its calls. -/
def simRun (e : Hid E) (A : Player E J (Bytes × Sig)) : Code E J (Prop × Note C J) := do
  let r ← ((core Z.X Z.many A).serve noting []).serve (playing Z) (first J e)
  (fun y => (y ∨ r.2.1.1.split, r.1.2)) <$> hashing (forged Z.key r.2.1.1.home.held.desk.book r.1.1)
/-- The mean over the key, its masked values, the pieces and all hidden streams. -/
def overAll (X : Rules F C C') (N many : ℕ) (code : F.Dg → Bytes) (f : KeyShown → Setup E J → Hid E → ℝ≥0∞) : ℝ≥0∞ :=
  mean (ideal Stock.key) fun key => mean (maskedKey key.2) fun v => mean (unif (F.Dg → Finset p.Party → F.Rounds)) fun υ =>
    mean (wordStreams (J.R.words C)) fun w => mean (tallyStreams (J.R.tallying C)) fun t => mean (batchStreams E) fun e => f v ⟨X, N, many, code, key, υ, w, t⟩ e

/-! ## The games under fixed functions -/
variable (E J) in
abbrev Left := (Inside E J.toJoint × Book' C C' J × Oath J C) × Acts C J × Keys J.Y × Unit
variable (E J) in
abbrev Right := (Book' C C' J × Oath J C) × Acts C J × Keys J.Y × Note C J × Inside E J.toJoint × Unit
variable (g : Fns E J)
def left : (x : Bytes ⊕ Deed E J) → Left E J → PMF (Two (fun _ => Out) Deed.Reply x × Left E J) :=
  under (tower extra (byFun g)) (host Z.X Z.N Z.many Z.code Z.key Z.υ Z.w Z.t)
/-- The host of the calls of the simulator. -/
def inner : (z : Lower E J) → Note C J × Inside E J.toJoint × Unit → PMF (Lower.Val z × Note C J × Inside E J.toJoint × Unit) := under (under (byFun g) (playing Z)) noting
def right : (x : Bytes ⊕ Deed E J) → Right E J → PMF (Two (fun _ => Out) Deed.Reply x × Right E J) :=
  under (tower (own (V := Added.Val)) (inner Z g)) (feigned Z.X Z.many)
variable (a : Under E J)
/-- The parties of batches and the oracles of the holders, as a host. -/
def engine : (z : Peeks E ⊕ Inner Y) → Eng E → PMF (Two Peeks.Val Inner.Val z × Eng E)
  | .inl (.inl c), e => fixed a.hashes (Leaves.parties E Z.X.profile c e)
  | .inl (.inr y), e => .pure (peek e y.1 y.2, e)
  | .inr z, e => .pure (a.inner z, e)
/-- The same with the oracles and the true tools of the run. -/
def hall : (z : ((Peeks E ⊕ Inner Y) ⊕ J.R.Extra C) ⊕ J.R.Tool C) → Seats J.toJoint C × Eng E →
    PMF (Two (Two (Two Peeks.Val Inner.Val) Course.Extra.Val) Course.Tool.Reply z × Seats J.toJoint C × Eng E)
  | .inl (.inl z), u => (engine Z a z u.2).map fun r => (r.1, u.1, r.2)
  | .inl (.inr z), u => .pure (a.links z, u)
  | .inr (.inl c), u => .pure (Wording.real Z.w c, u)
  | .inr (.inr x), u => (fixed (fun z => a.links (.inr z))
      (Tallying.steps (fun x _ => .pure (Tallying.real Z.t x, ())) (fun _ _ _ _ _ => True) False x u.1)).map fun r => (r.1, r.2, u.2)
/-- One move of the game below. -/
def acted (x : Chain.Act E J.R) (s : Inside E J.toJoint) : PMF (x.Reply × Inside E J.toJoint) :=
  (lawWith (hall Z a) (Chain.act Z.X Z.N false (ports E) Z.code Z.key Z.υ x s.1.1) (s.1.2, s.2)).map fun r => (r.1.1, (r.1.2, r.2.1), r.2.2)

theorem oracles_eq (ν : Shares → PMF Pair) : oracles E J ν = Env.random (laws E J ν) := by
  unfold oracles
  congr 1
theorem unsworn_eq {α : Type} (X : Rules F C C') (many : ℕ) (A : Player E J α) : unsworn X many A = aside Added.law (core X many A) := by
  unfold unsworn core lowered
  congr 2
  funext b
  congr 2
  funext x b
  cases x <;> rfl
/-- The premises of accounts hold on the larger hands. -/
theorem fine_of (ok : J.Ok C) : (accounting J.toJoint C).Fine :=
  ⟨fun c => ⟨Submodule.subset_span (Set.mem_insert ..), (ok.ledger.fine.1 c).2⟩, ok.ledger.fine.2⟩

end RobustTables.Whole.Knit.Hop
