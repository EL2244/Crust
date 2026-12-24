import Graupel.Turns.Keys.Statement.Tokens.Game
/-! # After key generation: Graupel with tokens and by turns, the layers

Each layer is one of Graupel/Turns/Whole/Statement/Pass/Claim that also takes the choice and the change, in the manner of
Graupel/Statement/Tamper/Layers and Graupel/Statement/IdealKeygen/Layers. Down to the ideal signer one layer serves both
origins. It passes the choice below, stores the halves c0 of the reply, and applies the change to its own copies. Below the
ideal signer the solvers are those of the origin, with the last step that counts the flag of the layer toTokens as a win. -/
noncomputable section
namespace Graupel.Turns.Keys.WithTokens
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole.Wide
open Graupel.Tamper (Change Named Near any late shifted)
open Graupel.Tamper.Release (Opens)
open Graupel.IdealKeygen (Drawn Choice Drift drawn below cutGamma narrowSk)
open Graupel.Release (Freed noted)
export Graupel.Turns.Whole (setup rosters links Holding)
variable {E : Evaluator} (F : Whole.Primitives E) (Z : Whole.Sizes) (o : Origin) (C : Finset Party) {α : Type}

/-! ## The reductions to the PRFs and to the hash -/
def toPairPrf (win : Whole.Pass.Aim F Z α) := let L := Whole.toPairPrf F Z C (Whole.barred F Z (α := α))
  (dealt F Z C).playing o C L.ν (fun z => call (Sum.inr z)) () L.host (noting F Z Opens)
    (fun a l g => (fun b => decide b) <$> (win l a g.1).via fun z => call (Sum.inr z)) false
def toApprovalPrf (win : Whole.Pass.Aim F Z α) := let L := Whole.toApprovalPrf F Z C (Whole.barred F Z (α := α))
  (dealt F Z C).playing o C L.ν (fun z => call (Sum.inr (Sum.inl z))) () L.host (noting F Z Opens)
    (fun a l g => (fun b => decide b) <$> (win l a g.1).via fun z => call (Sum.inr (Sum.inl z))) false
def toCollision := let L := Whole.toCollision F Z C (α := Forgery Crew.types)
  (dealt F Z C).playing o C L.ν (fun z => call (Sum.inr (Sum.inl z))) [] L.host (noting F Z Opens) (fun a _ g => L.last a g) none

/-! ## Down to the ideal signer -/
section
variable {I Q α I' Q' α' D D' : Type} {R : Q → Type} {R' : Q' → Type}
/-- The layer L with both calls. It stores the halves c0 by store, sends the change below in the form that down gives, and
applies it by move. -/
def both [∀ x, Nonempty (R x)] (L : Layer I R α I' R' α') (oracle : Q → Bool) (lost : α') (down : D → D') (move : D → L.σ → L.σ)
    (store : Halves → L.σ → L.σ) : Layer I (Reply o R D) α I' (Reply o R' D') α' :=
  IdealKeygen.relayed (Tamper.passing L oracle any lost down fun d s => pure (move d s)) (onBelow oracle) any id id fun b s => (s.1, store b s.2)
end
/-- The layer toWide, whose first step sends no message. -/
def silent : Layer (Whole.Given E) (Whole.Moves F Z) (Forgery Crew.types) (Two.Up.Given (setup E Z C))
    (Tokens.Call.Reply (C := caps) (S := setup E Z C)) Sign.Output := { Whole.toWide F Z C with first := fun y => do
  let A ← Whole.relay Z C (.inl (.expandA y.1.rho)); let a ← Whole.relay Z C (.inl (.halvesSk y.1.seed))
  let a' ← Whole.relay Z C (.inl (.halvesOk y.1.seed))
  let table := Table.above ⟨y.1, A, a, a'⟩; let K ← sample (unif (Party × Party → Key))
  let b ← sample (unif (Fin Z.f → Vec 5 Fq))
  let state (i : Party) : Whole.State E := ⟨⟨i, Z.f + 1, Z.N, table, F.hash (.inr (.key table.toPublished Z)), y.2 i,
    fun j => K (min i j, max i j)⟩, if Z.exact then ∑ k, ((i.val + 1 : ℕ) : Fq) ^ (k.val + 1) • b k else 0,
    fun _ => .idle, fun _ => none⟩
  pure ((table, fun i => if i ∈ C then some (state i) else none),
    (⟨⟨table, C.toList.map .corrupt⟩, state, fun _ => ⟨0, 0⟩⟩ : Holding F Z)) }
/-- At the change, the layer changes the table, the handle, the keys and its sharing of 0 in place of s1. It holds no share
of the opening key for an honest party. It names the added errors 0 of the game below only then. -/
def toWide := let K := dealt F Z C
  IdealKeygen.relayed (D := o.Choice) (Tamper.passing (silent F Z C) Move.isOracle K.refusal none Shift.toChange fun d (g : Holding F Z) =>
    (fun _ => (⟨{ g.log with pub := d.table g.log.pub }, fun i => { d with whole := false, shares := 0 }.state F Z C 0 i (g.state i),
      g.numbers⟩ : Holding F Z)) <$> call (Sum.inl (Tokens.Call.pass (.add 0)))) (onBelow Move.isOracle) K.early K.hide id
    fun (b : Halves) s => let g := K.filled b ⟨s.2.log, s.2.state, ()⟩; (s.1, ⟨g.log, g.state, s.2.numbers⟩)
section
variable {C : Sign.Caps} {E : Two.Sign.Engine} {S : Two.Up.Setup E}
instance (x : Up.Tokens.Sums.Call) : Nonempty (x.Reply E) := by cases x <;> infer_instance
instance (x : Up.Tokens.Held.Call S) : Nonempty x.Reply := by cases x <;> infer_instance
instance (x : Up.Tokens.Held.Ask S) : Nonempty x.Reply := by cases x <;> infer_instance
instance (x : Tokens.Op C S) : Nonempty x.Reply := by cases x <;> infer_instance
instance (x : Tokens.Call C S) : Nonempty x.Reply := by cases x <;> infer_instance
instance (x : Sign.Tokens.Call) : Nonempty (x.Reply E) := by cases x <;> infer_instance
end
/-- The layers control and toHanded change their copies of the table. -/
def control := both o (Tokens.control (rosters E Z C) (links F Z C) caps Sign.Output) Tokens.Call.isOra (none, []) id
  (fun (d : Change) s => (d.below s.1, s.2)) fun b s => (below b s.1, s.2)
def toHanded := both o (Tokens.toHanded (rosters E Z C) (links F Z C) caps Sign.Output) Tokens.Op.isOra none id
  (fun (d : Change) s => (d.below s.1, s.2)) fun b s => (below b s.1, s.2)
variable (E) in
/-- The layer toHeld holds a sharing of 0. It adds the named values to its offsets, or it takes them as its offsets. -/
def toHeld := both o (Up.Tokens.Held.toHeld (rosters E Z C) Sign.Output) Up.Tokens.Held.Ask.isOra none id
  (fun (d : Change) s => ⟨d.below s.T, d.disks E (Z.f + 1) Z.N C 0 s.d, s.y⟩) fun b s => ⟨below b s.T, s.d, s.y⟩
variable (E) in
/-- The layer toSign sends the moves of the generator's seed and of Γ below. -/
def toSign := both o (Up.Tokens.Held.toSign (rosters E Z C) caps 0 Sign.Output) Up.Tokens.Held.Call.isOra none Change.shift
  (fun d s => (d.below s.1, s.2)) fun b s => (below b s.1, s.2)
/-- The layers ownMasks and toTokens pass both calls on. -/
def ownMasks := both o (Sign.Tokens.ownMasks engine) Sign.Tokens.Call.isOra none (id : GeneratorSeed × Near → _)
  (fun _ s => s) fun _ s => s
def toTokens (raised : Sign.Output) := both o (Sign.Tokens.toTokens engine raised) Sign.Tokens.Call.isOra none
  (id : GeneratorSeed × Near → _) (fun _ s => s) fun _ s => s

/-! ## The solvers on the table -/
/-- The replies of the ideal signer, with the choice and the two moves. -/
abbrev Signing := Reply o (Sign.Reply engine.toEngine) (GeneratorSeed × Near)
/-- With the dealer, this layer holds the halves c0 of the public values back until the empty choice. -/
def showing : Layer (Sign.Public engine.toEngine) (Signing .dealer) Sign.Output (Sign.Public engine.toEngine)
    (Named (Sign.Reply engine.toEngine) (GeneratorSeed × Near)) Sign.Output :=
  drawn (⟨Unit, Empty, Nothing, fun e => e.elim, fun i => pure (i, ()), fun x s => (·, s) <$> call (Sum.inl x), fun a _ => pure a⟩ :
      Layer _ _ _ (Sign.Public engine.toEngine) _ _) (onBelow Sign.Call.isOra) any
    (fun i => pure ({ i with main := 0, sub := 0 }, (i.main, i.sub), ())) fun _ b s => pure (b, s)
/-- The layer IdealKeygen.tabled, with the last step that counts the flag. -/
def tabled {Q τ : Type} {R : Q → Type} (start : Sign.Holder → Prog Q R (Halves × τ))
    (finish : Choice → Sign.Holder → τ → PMF (GeneratorSeed × Halves)) :=
  let L := late (noted (Sign.Tokens.Listed.tabled caps engine (R := R) fun _ => pure (0, 0, 0)) id id) Sign.Call.isOra any false
    fun d s => pure (true, ((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2)
  drawn (I'' := Unit) L (onBelow Sign.Call.isOra) any (fun _ => do
      let (rho, seed, A) ← sample (unif (Key × Key × Mat)); let k ← sample (Two.Sign.holder engine rho A)
      let r ← (start k).via fun x => call (Sum.inl x)
      pure (⟨rho, k.T, seed, 0, 0⟩, r.2, none, ((⟨rho, seed, A, r.1.1, r.1.2⟩, k, 0), .start, ()), Freed.start))
    fun (c : Choice) t s => do
      let k := { s.2.1.1.2.1 with γ := ← sample (cutGamma s.2.1.1.2.1.s c.centre) }; let r ← sample (finish c k t)
      pure (r.2, s.1, ((s.2.1.1.1, k, r.1), s.2.1.2), s.2.2)
/-- The two problems on the table, at width 4.53 for the dealer (3.2 on the three rows of the circular problem that stand for the seed rows) and 3.2 for the ideal key generation. -/
def openingLwe : Origin → Bool → Game Unit (fun _ : Unit => openingRows.R × openingRows.R) Bool
  | .dealer => Graupel.openingLwe | .ideal => IdealKeygen.openingLwe
def circular : Origin → Bool → Game Unit (fun _ : Unit => circularRows.R × circularRows.R) Bool
  | .dealer => Graupel.circular | .ideal => IdealKeygen.circular
/-- The reduction to ring-LWE under the opening key. -/
def toOpening : (o : Origin) → Layer (Sign.Public engine.toEngine) (Signing o) Sign.Output Unit
    (fun _ : Unit => openingRows.R × openingRows.R) Bool
  | .dealer => showing.comp (late Whole.Pass.toOpening Sign.Call.isOra any false
      fun d s => pure (true, ((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2))
  | .ideal => tabled
      (fun k => do let S ← sample (partsOf sparseTernary); let a ← sample (unif rowsSk.R); let y ← call ()
                   pure ((a, arrangeOk y.1 + payloadOkMoved k.D), S, a, y.2))
      fun c k t => do
        let x := (t.1, ← c.values); let b ← narrowSk.body t.2.1 x (payloadSk x k.s k.γ)
        pure (seedOf x, b, arrangeOk t.2.2 + (payloadOkKey x k.s.1 + payloadOkLock k.D))
/-- The reduction to circular security. -/
def toCircular : (o : Origin) → Layer (Sign.Public engine.toEngine) (Signing o) Sign.Output Unit
    (fun _ : Unit => circularRows.R × circularRows.R) Bool
  | .dealer => showing.comp (late Whole.Pass.toCircular Sign.Call.isOra any false
      fun d s => pure (true, ((s.1.1.1, shifted d s.1.1.2), s.1.2), s.2))
  | .ideal => tabled (fun _ => do let y ← call (); let r ← sample (unif (rowsOk.R × rowsOk.R)); pure ((y.1, r.1), y.2, r.2))
      fun c k t => c.seeds.map fun v => (seedOf (0, v), t.1 + payloadSk (0, v) k.s k.γ, t.2)

/-! ## Below the table -/
/-- What the games below the table read of the two calls: the move of Γ, and its coset after the ideal key generation. -/
abbrev Moved : Origin → Type | .dealer => Near | .ideal => Drift
/-- The holder with its Γ after the two calls. -/
def move : (o : Origin) → Moved o → Sign.Holder → PMF Sign.Holder | .dealer, d, k => pure (d.move k) | .ideal, d, k => d.move k
def toCore : (o : Origin) → Layer (Sign.Public engine.toEngine) (Signing o) Sign.Output Sign.Given (Named Sign.MidReply (Moved o)) Sign.Output
  | .dealer => showing.comp Tamper.toCore
  | .ideal => IdealKeygen.toCore
def toInner := Tamper.passing Reductions.toInner Sign.Call.isOra any none (id : Moved o → Moved o) fun _ s => pure s
/-- The solvers of the generator and of the lock, and the key-only forger of the origin. -/
def toBlocks := late (Whole.Pass.toBlocks caps engine) Sign.Call.isOra any false
  fun (d : Moved o) s => (fun k => (true, ((k, s.1.1.2), s.1.2), s.2)) <$> sample (move o d s.1.1.1)
def toLock := late (Whole.Pass.toLock caps engine) Sign.Call.isOra any false
  fun (d : Moved o) s => (fun k => (true, (k, s.1.2), s.2)) <$> sample (move o d s.1.1)
def toForger : (o : Origin) → Layer Sign.Given (Named Sign.InReply (Moved o)) Sign.Output Standard.Instance Standard.Hash (Bytes × Sig)
  | .dealer => Tamper.Release.toForger
  | .ideal => IdealKeygen.toForger
end Graupel.Turns.Keys.WithTokens
