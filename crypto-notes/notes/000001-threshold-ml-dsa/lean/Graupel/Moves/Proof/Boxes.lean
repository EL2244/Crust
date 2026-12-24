import Graupel.Adaptive.Whole.Proof.Boxes
import Graupel.Moves.Statement.Imitate
/-! # Across resharing under adaptive corruption: pads for many committees and the gate, each with given values -/
noncomputable section
namespace Graupel.Reshare.Moves
open Classical Finset Function Common Graupel.Falls Graupel.Proof
open Common (Game)
variable {Z : Type} {V : Z → Type}

/-! ## Pads -/
namespace Pads
variable (S : Pad.Setup) (C : Type)
/-- A call on the pads of one committee, or a pad that is given. -/
inductive Call | run (c : C) (x : Pad.Call S) | give (c : C) (z : Pad.Cell S) (v : S.G)
abbrev Call.Reply : Call S C → Type | run _ x => x.Reply | give .. => Unit
variable {C} (cell : C → Pad.Cell S → Prog Z V S.G)
/-- Pads are read from the given values, and else from the table of the committee. A value is given where it may be read. -/
def realHost : (x : Call S C) → (C → Book S.X) × (C × Pad.Cell S → Option S.G) →
    Prog Z V (x.Reply × (C → Book S.X) × (C × Pad.Cell S → Option S.G))
  | .run c x, (b, W) => (fun r => (r.1, update b c r.2, W)) <$> Pad.realHost S (fun z => (W (c, z)).elim (cell c z) pure) x (b c)
  | .give c z v, (b, W) => pure ((), update b c ((b c).edge S.name S.set z.1 z.2.1 z.2.2), update W (c, z) (some v))
/-- The records, the pads that were solved or given, and the inner pads of each input. -/
abbrev Ideal (C : Type) := (C → Book S.X) × (C × Pad.Cell S → Option S.G) × (C → S.X → Party → S.G)
def idealHost : (x : Call S C) → Ideal S C → Prog Z V (x.Reply × Ideal S C)
  | .run c x, (b, e, u) => (fun r => (r.1, update b c r.2.book, (fun z => if z.1 = c then r.2.edge z.2 else e z), update u c r.2.inner)) <$>
      Pad.idealHost S (cell c) x ⟨b c, fun z => e (c, z), u c⟩
  | .give c z v, (b, e, u) => pure ((), update b c ((b c).edge S.name S.set z.1 z.2.1 z.2.2), update e (c, z) (some v), u)
variable (C)
def real : Game Unit (Call.Reply S C) Bool := Hop.box (V := fun _ : C × Pad.Cell S => S.G) (fun _ => unif S.G)
  (fun _ => .start, fun _ => none) (realHost S fun c z => call (c, z)) fun s => ∀ c, ¬ (s.1 c).bad
def ideal : Game Unit (Call.Reply S C) Bool := Hop.box (V := fun _ : C × Pad.Cell S => S.G) (fun _ => unif S.G)
  (fun _ => .start, fun _ => none, 0) (idealHost S fun c z => call (c, z)) fun s => ∀ c, ¬ (s.1 c).bad
/-- Pairwise pads show nothing but a sum of 0, in each committee. -/
def Uniform : Prop := ∀ S (C : Type) [Finite C] B, (real S C).chance B ≤ (ideal S C).chance B
end Pads

/-! ## The gate -/
namespace Gates
/-- A call on the gate, or a value that is given. -/
abbrev Call := Gate.Call ⊕ Gate.Edge × Key
abbrev Call.Reply : Call → Type := Two Gate.Call.Reply fun _ => Unit
variable (value : Gate.Edge → Prog Z V Key) (mask : Digest × Party × Key × Attempt → Prog Z V Opener)
/-- The real gate reads the given values first. A value is given at a point that was not read, and for which no message waits. -/
def realHost : (x : Call) → Gate.Record × (Gate.Edge → Option Key) → Prog Z V (x.Reply × Gate.Record × (Gate.Edge → Option Key))
  | .inl x, (s, W) => (fun r => (r.1, r.2, W)) <$> Gate.realHost (fun e => (W e).elim (value e) pure) mask x s
  | .inr (e, v), (s, W) => pure ((), { s with
      read := update s.read e true, bad := s.bad || s.read e || (s.star e.2.1 e.2.2).isSome }, update W e (some v))
def lateHost (cell : Gate.Cell → Prog Z V Opener) : (x : Call) → Gate.State → Prog Z V (x.Reply × Gate.State)
  | .inl x, s => Gate.lateHost cell x s
  | .inr (e, v), s => pure ((), Wide.entered s e v)
def real : Game Unit Call.Reply Bool :=
  Hop.box (V := Two (fun _ : Gate.Edge => Key) fun _ : Digest × Party × Key × Attempt => Opener) (laws (fun _ => unif Key) fun _ => unif Opener)
    (.start, fun _ => none) (realHost (fun e => call (Sum.inl e)) fun z => call (Sum.inr z)) (¬ ·.1.bad)
def late : Game Unit Call.Reply Bool := Hop.box (V := fun _ : Gate.Cell => Opener) (fun _ => unif Opener) .start (lateHost call) fun _ => True
/-- A key is hidden until its last value is shown. -/
def Bound : Prop := ∀ B (n m : ℕ), Law.Calls (onBelow Gate.Call.isAsk) (B ()) n → Law.Calls (onBelow Gate.Call.isSend) (B ()) m →
  real.chance B ≤ late.chance B + (n + 56 * m) / 2 ^ 256
end Gates
end Graupel.Reshare.Moves
