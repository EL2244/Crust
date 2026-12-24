import Graupel.Statement.Reductions.Forger
import Graupel.Statement.Reductions.Rows
import Graupel.Statement.Tamper.Game
open Graupel.Reductions
/-! # Graupel after a tampered key generation: the layers

Each layer is a layer of the claim on signing that also takes the change. It applies the change to its own copies of the
table, the shares, the keys, the seed or Γ, and it passes the change below if the game there reads it. -/
noncomputable section
namespace Graupel.Tamper
open Classical Finset Function Common Common.Threshold
open Common (Layer)
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole

/-! ## Layers that take a change -/
section
variable {I Q α I' Q' α' D D' Z : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} (L : Layer I R α I' R' α')
/-- The layer L for a caller that first names a change. Before the change, L answers the calls that o marks, and each
other call gets the reply no. At the first change, move gives the new state and says whether the change passes. The
output is lost if no change was named or if it did not pass. -/
def late (o : Q → Bool) (no : (x : Q) → R x) (lost : α') (move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) (Bool × L.σ)) :
    Layer I (Named R D) α I' R' α' where
  σ := Option Bool × L.σ
  Z := L.Z
  V := L.V
  ν := L.ν
  first i := (fun y => (y.1, none, y.2)) <$> L.first i
  host
    | .inl x, s => if s.1.isSome ∨ o x then (fun r => (r.1, s.1, r.2)) <$> L.host x s.2 else pure (no x, s)
    | .inr d, s => if s.1.isSome then pure ((), s) else (fun t => ((), some t.1, t.2)) <$> move d s.2
  last a s := s.1.elim (pure lost) fun passed => (if passed then · else lost) <$> L.last a s.2
/-- The same call, to a game that also takes a change. -/
def widen : (y : Q' ⊕ Z) → Prog ((Q' ⊕ D') ⊕ Z) (Two (Named R' D') V) (Two R' V y)
  | .inl x => call (Sum.inl (Sum.inl x))
  | .inr z => call (Sum.inr z)
/-- The layer L above a game that also takes a change. -/
def wider (D' : Type) : Layer I R α I' (Named R' D') α' :=
  ⟨L.σ, L.Z, L.V, L.ν, fun i => (L.first i).via widen, fun x s => (L.host x s).via widen, fun a s => (L.last a s).via widen⟩
/-- The layer L, which sends the change below in the form that down gives, and then runs move. -/
def passing (o : Q → Bool) (no : (x : Q) → R x) (lost : α') (down : D → D')
    (move : D → L.σ → Prog (Q' ⊕ L.Z) (Two R' L.V) L.σ) : Layer I (Named R D) α I' (Named R' D') α' :=
  late (wider L D') o no lost fun d s => call (Sum.inl (Sum.inr (down d))) >>= fun _ => (true, ·) <$> (move d s).via widen
/-- Some reply. No layer below toWide gets a message before the change. -/
abbrev any [∀ x, Nonempty (R x)] (x : Q) : R x := Classical.arbitrary _
end

/-! ## The reductions to the PRF and to the hash -/
variable {E : Evaluator} (F : Primitives E) (T N : ℕ) (C : Finset Party)
section
variable {Q' α' σ Z : Type} {R' : Q' → Type} {V : Z → Type} (ν : (z : Z) → PMF (V z))
  (ora : (z : Oracle) → Prog (Q' ⊕ Z) (Two R' V) z.Ans) (u : σ) (lost : α')
  (host : (x : Move (scheme F T N)) → Config (scheme F T N) × σ → Prog (Q' ⊕ Z) (Two R' V) (x.Reply × Config (scheme F T N) × σ))
  (last : Forgery types → Config (scheme F T N) × σ → Prog (Q' ⊕ Z) (Two R' V) α')
/-- A layer that plays the whole game by host and last, with the dealer's keys beside its state. -/
def keeping : Layer (Given E) (Moves F T N) (Forgery types) Unit R' α' :=
  ⟨Keys × Config (scheme F T N) × σ, Z, V, ν, fun _ => (fun y => (y.1, y.2.1, y.2.2, u)) <$> (opening F T N C).via ora,
    fun x s => (fun r => (r.1, s.1, r.2)) <$> host x s.2, fun f s => last f s.2⟩
/-- This layer with the change, at which it tests the errors. -/
def playing := late (keeping F T N C ν ora u host last) Move.isOracle (refusal F T N) lost
  fun (d : Change) s => pure (decide (Short (d.moved s.1)), s.1, d.config F T N C s.1 s.2.1, s.2.2)
end
/-- The reduction to the PRF. -/
def toPrf (moment : Moment) := let L := Graupel.toPrf F T N moment C
  playing F T N C L.ν (fun z => call (Sum.inr z)) () false L.host L.last
/-- The reduction to the hash. -/
def toCollision := let L := Graupel.toCollision F T N C
  playing F T N C L.ν (fun z => call (Sum.inr (Sum.inl z))) [] none L.host L.last

/-! ## From the real game to one ideal signer -/
/-- The change of the table, in the type of the games below. -/
def Change.below (d : Change) (t : Up.Table engine) : Up.Table engine := (d.table (.above t)).below
/-- The layer toWide, whose first step sends no message. -/
def silent : Layer (Given E) (Moves F T N) (Forgery types) (Two.Up.Given (setup E T N C))
    (Wide.Call.Reply (C := caps) (S := setup E T N C)) Sign.Output := { Graupel.toWide F T N C with first := fun y => do
  let A ← relay T N C (.expandA y.1.rho); let a ← relay T N C (.halvesSk y.1.seed); let a' ← relay T N C (.halvesOk y.1.seed)
  let table := Table.above ⟨y.1, A, a, a'⟩; let K ← sample (unif (Party × Party → Key))
  let state (i : Party) : State E := ⟨⟨i, T, N, table, F.hash (.sharing table.toPublished T N), y.2 i,
    fun j => K (min i j, max i j)⟩, fun _ => .idle, fun _ => none⟩
  pure ((table, fun i => if i ∈ C then some (state i) else none),
    (⟨⟨table, C.toList.map .corrupt⟩, state, fun _ => ⟨0, 0⟩⟩ : Holding F T N)) }
/-- At the change, the layer changes the table, the handle and the keys. It holds no share of an honest party. It names
the added errors 0 of the game below only then. -/
def toWide := passing (silent F T N C) Move.isOracle (refusal F T N) none id fun (d : Change) (g : Holding F T N) =>
  (fun _ => (⟨{ g.log with pub := d.table g.log.pub }, fun i => { d with whole := false, shares := 0 }.state F T N C 0 i
    (g.state i), g.numbers⟩ : Holding F T N)) <$> call (Sum.inl (Wide.Call.pass (.add 0)))
section
variable {C : Sign.Caps} {E : Two.Sign.Engine} {S : Two.Up.Setup E}
instance (z : Sign.Top) : Nonempty (z.Ans E) := ⟨(Sign.Top.dist E.toEngine z).support_nonempty.some⟩
instance (x : Up.Sums.Call) : Nonempty (x.Reply E) := by cases x <;> infer_instance
instance (x : Up.Held.Call S) : Nonempty x.Reply := by cases x <;> infer_instance
instance (x : Up.Held.Ask S) : Nonempty x.Reply := by cases x <;> infer_instance
instance (z : Commit.Ora (Up.seals C E)) : Nonempty z.Ans := by cases z <;> infer_instance
instance (x : Wide.Op C S) : Nonempty x.Reply := by cases x <;> infer_instance
instance (x : Wide.Call C S) : Nonempty x.Reply := by cases x <;> infer_instance
end
instance {Z β ρ : Type} {V : Z → Type} [∀ z, Nonempty (V z)] (x : Sign.Call Z β) : Nonempty (x.Reply V ρ) := by
  cases x <;> infer_instance
instance (z : Sign.Inner) : Nonempty z.Ans := ⟨(Sign.Inner.dist z).support_nonempty.some⟩
instance (z : Sign.Mid) : Nonempty z.Ans := ⟨(Sign.Mid.dist z).support_nonempty.some⟩
/-- The layers control and toHanded change their copies of the table. -/
def control := passing (Reductions.control (rosters E T N C) (links F T N C) caps Sign.Output) Wide.Call.isOra any (none, [])
  id fun (d : Change) s => pure (d.below s.1, s.2)
def toHanded := passing (Reductions.toHanded (rosters E T N C) (links F T N C) caps Sign.Output) Wide.Op.isOra any none
  id fun (d : Change) s => pure (d.below s.1, s.2)
variable (E) in
/-- Each stored value after the change, in a sharing of X. -/
def Change.disks (d : Change) (X : RQ) (x : Up.Held.Disks (setup E T N C)) : Up.Held.Disks (setup E T N C) :=
  { x with disk := fun r name i => (x.disk r name i).map (d.share C X i) }
variable (E) in
/-- The layer toHeld holds a sharing of 0. It adds the named values to its offsets, or it takes them as its offsets. -/
def toHeld := passing (Reductions.toHeld (rosters E T N C) Sign.Output) Up.Held.Ask.isOra any none
  id fun (d : Change) s => pure ⟨d.below s.T, d.disks E T N C 0 s.d, s.y⟩
/-- What the ideal signer reads of the change: the moves of the generator's seed and of Γ. -/
def Change.shift (d : Change) : GeneratorSeed × Near := (seedOf (0, d.seed), d.gamma)
variable (E) in
/-- The layer toSign sends these two moves below. -/
def toSign := passing (Reductions.toSign (rosters E T N C) caps 0 Sign.Output) Up.Held.Call.isOra any none
  Change.shift fun d s => pure (d.below s.1, s.2)

/-! ## Below the ideal signer -/
/-- The holder with the moved Γ. -/
def Near.move (d : Near) (k : Sign.Holder) : Sign.Holder := { k with γ := k.γ + d }
/-- The holder and the generator's seed, both moved. -/
def shifted (d : GeneratorSeed × Near) (k : Sign.Holder × GeneratorSeed) : Sign.Holder × GeneratorSeed := (d.2.move k.1, k.2 + d.1)
/-- The solvers of ring-LWE under the opening key and of circular security move the seed and Γ. -/
def toOpening := late Graupel.toOpening Sign.Call.isOra any false fun d s => pure (true, (s.1.1, shifted d s.1.2), s.2)
def toCircular := late Graupel.toCircular Sign.Call.isOra any false fun d s => pure (true, (s.1.1, shifted d s.1.2), s.2)
/-- Once the table is uniform, the moved seed is uniform too, and toCore sends the move of Γ alone below. -/
def toCore := passing (Reductions.toCore engine.toEngine) Sign.Call.isOra any none (Prod.snd : GeneratorSeed × Near → Near)
  fun _ s => pure s
def toInner := passing Reductions.toInner Sign.Call.isOra any none (id : Near → Near) fun _ s => pure s
/-- The solvers of the generator and of the lock move Γ, and the key-only forger moves the vector that stands for the
rounding error of Γ. -/
def toBlocks := late (Reductions.toBlocks caps engine) Sign.Call.isOra any false fun (d : Near) s =>
  pure (true, (d.move s.1.1, s.1.2), s.2)
def toLock := late (Reductions.toLock caps engine) Sign.Call.isOra any false fun (d : Near) s => pure (true, d.move s.1, s.2)
def toForger := late (Graupel.toForger caps engine.toEngine) Sign.Call.isOra any ([], ⟨[], 0, fun _ => false⟩)
  fun (d : Near) s => pure (true, { s.1 with r := fun k => s.1.r k + d.1 k }, s.2)
end Graupel.Tamper
