import Graupel.Statement.IdealKeygen.Layers
import Graupel.Statement.IdealKeygen.Resharing.Game
open Graupel.Reductions
/-! # Graupel across resharing after the ideal key generation: the layers

Each layer is one of Resharing.Release that also takes the choice and the change, as in IdealKeygen.Layers. The layers of
Resharing read the name of the first sharing as the hash of the input for a dealt key, and no step hashes that input. So
from the change on, the two top layers run those of Resharing for a hash function that reads the input of title in its
place. The key stores stay those of Resharing.Reductions, under a layer that answers for the picked keys. The layers below
the ideal signer are those of IdealKeygen.Layers. -/
noncomputable section
namespace Graupel.Reshare.AfterKeygen
open Classical Finset Function Common Common.Threshold
open Common (Layer Nothing)
open Graupel.Proof Graupel.Proof.Two Graupel.Proof.Two.Whole
open Graupel.Tamper (Change Short late passing wider any)
open Graupel.Tamper.Release (Opens Test)
open Graupel.IdealKeygen (Choice fill drawn relayed)
variable {E : Evaluator} {L : Line} {kem : Kem} {β : Type} (F : Prims E L kem.CT) (C : Finset (Seat L))

/-! ## Layers for each name of the first sharing -/
/-- The input g in place of each input that names a dealt key. -/
def standing (g : Hashed E L) : Hashed E L → Hashed E L | .inl (.sharing ..) => g | x => x
/-- The same PRF, and the hash that reads g in place of such an input. -/
def _root_.Graupel.Reshare.Prims.naming (g : Hashed E L) : Prims E L kem.CT := ⟨fun x => F.hash (standing g x), F.prf⟩
/-- The moves do not depend on the hash, so answers in the game for F' are answers in the game for F. -/
def recast {F' : Prims E L kem.CT} {σ Q : Type} {R : Q → Type} (h : (x : Move (scheme F')) → σ → Prog Q R (x.Reply × σ)) :
    (x : Move (scheme F)) → σ → Prog Q R (x.Reply × σ)
  | .oracle z => h (.oracle z) | .step i r x => h (.step i r x) | .corrupt i => h (.corrupt i) | .ideal _ x => x.elim
/-- A layer whose state holds an input g, and which answers as a layer for the hash that reads g. -/
def family {I Q α Z : Type} {R : Q → Type} {V : Z → Type} {σ : Hashed E L → Type} (ν : (z : Z) → PMF (V z))
    (first : I → Prog (Q ⊕ Z) (Two R V) (Given F × Σ g, σ g))
    (host : ∀ g, (x : Move (scheme (F.naming g))) → σ g → Prog (Q ⊕ Z) (Two R V) (x.Reply × σ g))
    (last : ∀ g, Forgery (types L kem.EK) → σ g → Prog (Q ⊕ Z) (Two R V) α) :
    Layer (Given F) (Moves F) (Forgery (types L kem.EK)) I R α :=
  ⟨Σ g, σ g, Z, V, ν, first, fun x s => (fun r => (r.1, ⟨s.1, r.2⟩)) <$> recast F (host s.1) x s.2, fun f s => last s.1 f s.2⟩
/-- The replies to messages that come before the change, and before the draw. -/
def refused : (x : Move (scheme F)) → x.Reply
  | .oracle z => z.dist.support_nonempty.some | .step .. | .corrupt _ => none | .ideal _ x => x.elim
def refusal : (x : Move (scheme F) ⊕ Change) → Tamper.Named (Moves F) Change x | .inl x => refused F x | .inr _ => ()

/-! ## The players and the key stores -/
/-- A key for each pair of parties. -/
abbrev Pairs := Party × Party → Key
/-- The layer between the players and the stores. A new call names the picked keys. From then on the layer answers each call
under such a key itself. A machine that stores a new share drops these keys, and no machine of committee 0 does. -/
def picking (α : Type) : Layer (Issued L kem) (Tamper.Named (StoreCall.Ans (L := L) (CT := kem.CT)) Pairs) α
    (Issued L kem) (StoreCall.Ans (L := L) (CT := kem.CT)) α where
  σ := Seat L → Option Pairs
  Z := Empty
  V := Nothing
  ν e := e.elim
  first k := pure (k, fun _ => none)
  host
    | .inr K, _ => pure ((), fun _ => some K)
    | .inl (s, x), p =>
      let under (j : Party) (x : KeyCall L kem.CT) (f : Key → x.Ans) :=
        ((p s).filter fun _ => Picked C s j).elim ((·, p) <$> call (Sum.inl (s, x))) fun K => pure (f (K (min s.2 j, max s.2 j)), p)
      match x with
      | .sign j y => under j (.sign j y) (F.prf · (.base y))
      | .tag (.held j) y => under j (.tag (.held j) y) (F.prf · (.tag y))
      | .test (.held j) y t => under j (.test (.held j) y t) fun k => decide (F.prf k (.tag y) = t)
      | .keep r a b x n => (·, update p s none) <$> call (Sum.inl (s, KeyCall.keep r a b x n))
      | x => (·, p) <$> call (Sum.inl (s, x))
  last a _ := pure a
/-- What the stores issued, the keys and the shares, with the players and the record. -/
abbrev Seated (g : Hashed E L) := (Issued L kem × Keys × (Party → RQ)) × Players (F.naming g) × List (Release.Entry L)
/-- The players at the start of all runs, on these keys and shares, where the input g names the first sharing. -/
def seated (k : Issued L kem) (κ : Keys) (x : Party → RQ) (g : Hashed E L) : Σ g, Seated F g :=
  ⟨g, (k, κ, x), ⟨⟨(κ.table, k.1), C.toList.map .corrupt⟩, cores (F.naming g) k.1 κ.table x, .first k.1 κ.table⟩, []⟩
/-- The layer players of Resharing.Reductions, with the last step fin and the record of Game, for a true release unless another
test is named. -/
def recording (fin : ∀ g, Forgery (types L kem.EK) → Players (F.naming g) → List (Release.Entry L) → Prog Oracles Oracles.Ans β)
    (test : Test E := Opens) :=
  family F (R := StoreCall.Ans (L := L) (CT := kem.CT)) (σ := Seated F) Oracles.dist
    (fun k => (fun y => (view F k y.1.table y.2, seated F C k y.1 y.2 (title none y.1.table))) <$>
      (dealing L).via fun z => call (Sum.inr (Sum.inl z)))
    (fun g x s => (fun r => (r.1, s.1, r.2, entries (F.naming g) test s.1.2.1 s.2.1.core x r.1 ++ s.2.2)) <$>
      (players (F.naming g) C fun _ _ => pure ()).host x s.2.1)
    fun g f s => (fin g f s.2.1 s.2.2).via fun z => call (Sum.inr z)
/-- This layer with the choice, at which it draws the values itself, and the change, at which it tests the errors, names the
picked keys below and seats the players anew. At the change, y is what the stores issued, the keys and the shares. At the
choice, y is the state Seated, whose keys are replaced. -/
def playing (fin : ∀ g, Forgery (types L kem.EK) → Players (F.naming g) → List (Release.Entry L) → Prog Oracles Oracles.Ans β)
    (lost : β) (test : Test E := Opens) :=
  let P := late (wider (recording F C fin test) Pairs) Move.isOracle (refused F) lost fun (d : Change) s => let y := s.2.1
    (fun _ => (decide (Short (d.moved y.2.1)), seated F C y.1 (d.moved y.2.1) (shares C d y.2.1 y.2.2)
      (title d.handle (d.table y.2.1.table)))) <$> call (Sum.inl (Sum.inr d.keys))
  drawn P (onBelow Move.isOracle) (refusal F) (fun i => (fun y => (y.1, (), y.2)) <$> P.first i) fun (c : Choice) _ s =>
    let y := s.2.2; (fun κ => (IdealKeygen.bodies κ, s.1, ⟨s.2.1, (y.1.1, κ, y.1.2.2), y.2⟩)) <$> sample (c.draw y.1.2.1)
/-- The caller of the stores. It loses at a collision of the hash that reads g, so also if a later group key equals the first. -/
def toStores (test : Test E := Opens) :=
  (playing F C (fun g => Release.verdict (F.naming g) (Apart (F.naming g))) false test).comp (picking F C Bool)
/-- The reduction to the hash searches all pairs of inputs in the trace, with g in place of the input for a dealt key. -/
def toCollision := ((playing F C (fun g _ p _ => let l := p.trace.hashed.map (standing g)
  pure ((l ×ˢ l).find? fun x => x.1 ≠ x.2 ∧ F.hash x.1 = F.hash x.2)) none).comp (picking F C _)).comp (real F C fun o _ => o)

/-! ## Down to the ideal signer -/
/-- The table and the corrupt parties' shares, with the state of the layer toWide of Resharing.Thin. -/
abbrev Held (g : Hashed E L) := (Table × (Party → RQ)) × Rings L kem × Holding (F.naming g)
/-- That state at the start of all runs. -/
def held (k : Rings L kem) (t : Table) (x : Party → RQ) (g : Hashed E L) : Σ g, Held F g :=
  ⟨g, (t, x), k, ⟨(t, k.1), C.toList.map .corrupt⟩, cores (F.naming g) k.1 t x, ⟨fun _ => ⟨0, 0⟩, 0, [], 0⟩, .start C 6 k.2, ⟨[], [], []⟩⟩
/-- The layer toWide, whose first step sends no message. -/
def silent := family F (R := Wide.Call.Reply (C := caps) (S := setup E C)) (σ := Held F) (Reshare.toWide F C).ν
  (fun y : Two.Up.Given (setup E C) => do
    let k ← closed (rings L kem); let A ← relay C (.inl (.expandA y.1.rho)); let a ← relay C (.inl (.halvesSk y.1.seed))
    let a' ← relay C (.inl (.halvesOk y.1.seed)); let t := Table.above ⟨y.1, A, a, a'⟩
    pure (view F (issued C k) t y.2, held F C k t y.2 (title none t)))
  (fun g x s => (fun r => (r.1, s.1, r.2)) <$> (Reshare.toWide (F.naming g) C).host x s.2)
  fun g f s => (Reshare.toWide (F.naming g) C).last f s.2
/-- The layer stores the halves c0 at the choice. At the change it starts anew on the changed table, the picked keys and the
new name, and it names the added errors 0 of the game below. It holds no live share of an honest party. Both steps read the state
Held: at the change its table, shares and stores, and at the choice its table. -/
def toWide := relayed (D := Choice) (passing (silent F C) Move.isOracle (refused F) none id fun (d : Change) s =>
    let t := d.table s.2.1.1
    (fun _ => held F C (picked C d s.2.2.1) t s.2.1.2 (title d.handle t)) <$> call (Sum.inl (Wide.Call.pass (.add 0))))
  (onBelow Move.isOracle) (refusal F) id id fun (b : IdealKeygen.Bodies) s => (s.1, ⟨s.2.1, (fill b s.2.2.1.1, s.2.2.1.2), s.2.2.2⟩)
/-- The layers control and toHanded keep a copy of the table, which they fill at the choice and move at the change. -/
def control := relayed (D := Choice) (passing (Reductions.control (rosters E C) (links F C) caps Sign.Output) Wide.Call.isOra any
  (none, []) id fun (d : Change) s => pure (d.below s.1, s.2)) (onBelow Wide.Call.isOra) any id id
  fun (b : IdealKeygen.Bodies) s => (s.1, IdealKeygen.below b s.2.1, s.2.2)
def toHanded := relayed (D := Choice) (passing (Reductions.toHanded (rosters E C) (links F C) caps Sign.Output) Wide.Op.isOra any
  none id fun (d : Change) s => pure (d.below s.1, s.2)) (onBelow Wide.Op.isOra) any id id
  fun (b : IdealKeygen.Bodies) s => (s.1, IdealKeygen.below b s.2.1, s.2.2)
variable (E)
/-- The layer toHeld holds a sharing of 0, to which it applies the change of the shares, and it runs each resharing on it. -/
def toHeld := relayed (D := Choice) (passing (Reductions.toHeld (rosters E C) Sign.Output) Up.Held.Ask.isOra any none id
  fun (d : Change) s => pure ⟨d.below s.T, d.disks E (L.t 0) (L.n 0) (bad C 0) 0 s.d, s.y⟩) (onBelow Up.Held.Ask.isOra) any id id
  fun (b : IdealKeygen.Bodies) s => (s.1, ⟨IdealKeygen.below b s.2.T, s.2.d, s.2.y⟩)
/-- The layer toSign fills and moves its copy of the table as control does, and it sends the moves of the generator's seed and of Γ to the ideal signer. -/
def toSign := relayed (D := Choice) (passing (Graupel.Release.toSign (rosters E C) caps (2 ^ 32) Sign.Output) Up.Held.Call.isOra any
  none Change.shift fun d s => pure (d.below s.1, s.2)) (onBelow Up.Held.Call.isOra) any id id
  fun (b : IdealKeygen.Bodies) s => (s.1, IdealKeygen.below b s.2.1, s.2.2)
end Graupel.Reshare.AfterKeygen
