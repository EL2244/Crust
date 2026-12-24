import RobustTables.Statement.Chain.Translator
import RobustTables.Proof.Batches.Leaves.Plan

/-! # Leaves set late beside the run for `u`: the game as one caller on salted leaves, and the steps

The tools and oracles of the run are one further host with a state. A move of the run calls the batches for results alone and reads no leaf, so the caller
runs its code unchanged. All other moves are those of the caller for batches. -/
noncomputable section
namespace RobustTables.Chain.Leaves
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting MoulinTables MoulinTables.Wire
open MoulinTables.Run (Frame)
open MoulinCores.Wire.Locks (Reads)
open RobustTools (Extra)
open Firm Firm.Course Batch Batch.Leaves
open scoped ENNReal

variable {p : Profile} {F : Frame p} {Y : Yard F} {C : Finset p.Party} {C' : Sets p.Party p.f} {E : Extra (F.setting C C')} {R : Y.firm.Course}
  [Fintype F.R.Slot] [Fintype F.R.R₁] {Q α : Type} {A : Q → Type}

/-- The state of the tallies, and the table of the oracles of the run. -/
abbrev Rest (R : Y.firm.Course) (C : Finset p.Party) := ((R.tallying C).commits.State × Unit) × Tab (Course.Extra.Val (Y := R) (C := C))
/-- The calls of the code of a move. -/
abbrev Asks (R : Y.firm.Course) (C : Finset p.Party) (Q : Type) := ((Q ⊕ Inner Y) ⊕ R.Extra C) ⊕ R.Tool C
variable (A) in
abbrev Asks.Val : Asks R C Q → Type := Two (Two (Two A Inner.Val) Course.Extra.Val) Tool.Reply
/-- The true tools and the oracles of the run, as one host. -/
def base (ws : (R.words C).Table) (ts : (R.tallying C).Table) : (x : Asks R C Q) → Rest R C → Code Y Q A (x.Val A × Rest R C)
  | .inl (.inl z), t => (·, t) <$> call (R := Two A Inner.Val) z
  | .inl (.inr z), t => (fun r => (r.1, t.1, r.2)) <$> keeps (V := Two A Inner.Val) Course.Extra.law (.inr z) t.2
  | .inr x, t => (fun r => (r.1.1, r.1.2, r.2)) <$> (trueTools ws ts x t.1).serve (keeps (V := Two A Inner.Val) Course.Extra.law) t.2
variable (E) in
/-- The ports of the game with late leaves. -/
abbrev plain : Ports E E.Call (Extra.Call.Ans E) := ⟨call, fun _ _ => pure none⟩
/-- The moves that are no move of the game on batches. -/
def Outer : Act E R → Prop | .batch (.cover _) | .batch (.move (.pass ..)) | .run _ | .told .. => True | _ => False

variable (X : Rules F C C') (N : ℕ) (spell : F.Dg → Bytes) (key : Key) (υ : F.Dg → Finset p.Party → F.Rounds) (ws : (R.words C).Table) (ts : (R.tallying C).Table)
/-- The code of the game on plain ports, over the tools, with the batches as draws. -/
def outside (x : Act E R) (s : Hall R) (t : Rest R C) (w : World E) : Ops Y (x.Reply × (Hall R × Rest R C) × World E) :=
  (fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)) <$> ((act X N false (plain E) spell key υ x s).serve (base ws ts) t).serve (feed X) w
/-- A move on batches. -/
def inside (x : Batch.Turn Y E) (s : Hall R) (t : Rest R C) (w : World E) : Ops Y (x.Reply × (Hall R × Rest R C) × World E) :=
  (fun r => (r.1, ({ s with home := r.2.1, said := telling s.home.front s.said x r.1 }, t), r.2.2)) <$> turning X N key υ x (s.home, w)
/-- The host of the adversary. -/
def hosting : (x : Bytes ⊕ Act E R) → (Hall R × Rest R C) × World E → Ops Y (Two (fun _ => Out) Act.Reply x × (Hall R × Rest R C) × World E)
  | .inl z, s => (·, s) <$> hashed z
  | .inr (.batch x), s => if Outer (R := R) (.batch x) then outside X N spell key υ ws ts (.batch x) s.1.1 s.1.2 s.2 else inside X N key υ x s.1.1 s.1.2 s.2
  | .inr x, s => outside X N spell key υ ws ts x s.1.1 s.1.2 s.2
/-- The game from a first state of the batches. -/
def callerFrom (P : KeyShown → Player E R (Bytes × Sig)) (w₀ : World E) : Ops Y Prop := do
  let key ← sample (ideal Stock.key); let w ← sample (maskedKey key.2); let υ ← sample (unif (F.Dg → Finset p.Party → F.Rounds))
  let ws ← sample (wordStreams (R.words C)); let ts ← sample (tallyStreams (R.tallying C))
  let r ← (P w).serve (hosting X N spell key υ ws ts) (({}, (.start _, ()), fun _ => none), w₀)
  (· ∨ r.2.1.1.split) <$> (forged key r.2.1.1.home.held.desk.book r.1).via hashed
/-- The whole game. -/
def caller (P : KeyShown → Player E R (Bytes × Sig)) : Ops Y Prop := sample (first E) >>= callerFrom X N spell P

/-! ## The steps -/
/-- The game on messages is the caller against the early host. -/
def EarlySplit : Prop := Always fun {p F Y C C'} E R _ _ X spell N _ => ∀ ν (P : KeyShown → Player E R (Bytes × Sig)),
  withPeeks E X.profile (play X N spell ν false ⟨fun c => lift (call c), fun j n => own (V := fun _ => Option (F.setting C C').Result) (j, n)⟩ P) True ≤
    win (Inner.law ν) (code Y) (empty p) (caller X N spell P) false
/-- The game with late leaves is the caller against the late host. -/
def LateSplit : Prop := Always fun {p _ Y _ _} E R _ _ X spell N _ => ∀ ν (P : KeyShown → Player E R (Bytes × Sig)),
  win (Inner.law ν) (code Y) (empty p) (caller X N spell P) true ≤ E.real X.profile (lately X N spell ν P) True
/-- The caller acts in order. -/
def Ordered : Prop := Always fun E R _ _ X spell N _ => ∀ P : KeyShown → Player E R (Bytes × Sig), Orderly (caller X N spell P) (fun _ => .fresh) fun _ _ => True

end RobustTables.Chain.Leaves
