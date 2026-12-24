import KeyMoves.Bytes.Proof.Rel
import KeyMoves.Proof.KeyedReal
import Common.Tools.Coupled

/-! # Both worlds over one table of terms -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
open scoped ENNReal
variable {T : Sorts} {F : Frame T} (G : Scene F) (C : Picks (On T))

abbrev Held (T : Sorts) := (State (On T) × Named (On T)) × (ℕ → T.V)
/-- The real step (`false`) and the ideal step (`true`) on one type of states, on bytes and on symbols. -/
def midB (i : Bool) (P : Public) (k : ℕ → T.V) (x : Act (On T)) (ev : Proofs) (z : State (On T) × Named (On T)) :
    Code F (List (Val (On T)) × List ℕ × State (On T) × Named (On T)) :=
  if i then idealStep P C k x ev z else (fun r => (r.1, r.2.1, r.2.2, z.2)) <$> step P C k x ev z.1
def midT (i : Bool) (D : Design (On T)) (k : ℕ → T.V) (x : Act (On T)) (z : State (On T) × Named (On T)) :
    KeyMoves.Code (On T) (List (Val (On T)) × State (On T) × Named (On T)) :=
  if i then KeyMoves.idealStep D C k x z else (fun r => (r.1, r.2, z.2)) <$> KeyMoves.step D C k x z.1
def hostT (i : Bool) : Act (On T) → Held T → KeyMoves.Tab (On T) (Shown (On T) × Held T) :=
  showing (·.1.1) (keyed fun k => host (·.1.logs) (midT (G.picks C) i G.D k))

section
variable {σ τ η α : Type}
/-- A host of the table game and the terms, over one table. -/
def outer (h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)) : (c : Act (On T) ⊕ Term T) → η → Deck F (Outer F c × η)
  | .inl x, z => (h x z).via readPos
  | .inr y, z => (·, z) <$> readTerm y
def inner (h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)) (c : Beg T) (y : Desk F × η) : Deck F (c.Ans F × Desk F × η) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (desk G c y.1).serve (outer h) y.2
/-- A move on bytes under the namer, and a move of a translator over its desk and a host. -/
def onBytes (g : @Move T → σ → Prog (Told F) Told.Ans (@Answer T × σ)) (m : @Move T) (z : σ × Store F) : Deck F (@Answer T × σ × Store F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> (g m z.1).serve (namer G) z.2
def onTable (h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)) (g : @Move T → τ → Tr F (@Answer T × τ)) (m : @Move T) (z : τ × Desk F × η) :
    Deck F (@Answer T × τ × Desk F × η) := (fun r => (r.1.1, r.1.2, r.2)) <$> (g m z.1).serve (inner G h) z.2
/-- The number of terms that can be found, and of ciphertexts among them. -/
def Store.found (u : Store F) : ℕ := u.named.countP fun y => (G.shown y (Raw.zero F)).isSome
def Store.caps (u : Store F) : ℕ := u.named.countP fun | .cap _ => true | _ => false
def Beg.cost : Beg T → ℕ | .note l l' g => l.length + l'.length + g.length | _ => 0
def Scene.case (ω : (z : Spot T) → Spot.Val F z) (e : Desk F) : Case F := { G with ω, miss := e.miss, lost := e.lost, guess := e.guess }
/-- Both worlds hear the replies of the translator. At some move an accident happens, while at most `N` terms and `M` ciphertexts are named. Before each
move the translator has read named terms only. -/
def Dies (h : Act (On T) → η → KeyMoves.Tab (On T) (Shown (On T) × η)) (g : @Move T → σ → Prog (Told F) Told.Ans (@Answer T × σ))
    (g' : @Move T → τ → Tr F (@Answer T × τ)) (N M : ℕ) (ω : (z : Spot T) → Spot.Val F z) :
    Prog (@Move T) (fun _ => @Answer T) α → σ × Store F → τ × Desk F × η → Prop
  | .ret _, _, _ => False
  | .draw p k, z, y => Dies h g g' N M ω (k p.support_nonempty.choose) z y
  | .ask m k, z, y => let r := solve ω (onBytes G g m z); let r' := solve ω (onTable G h g' m y)
    (∀ x, y.2.1.book.Has x → z.2.book.Has x) ∧
      if (G.case ω r'.2.2.1).Good r.2.2.book then Dies h g g' N M ω (k r'.1) r.2 r'.2 else r.2.2.found G ≤ N ∧ r.2.2.caps ≤ M
end

/-- An event on tables whose chance is at most `ε`, as a program tests it. -/
def Rare {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) (E : ((z : Z) → V z) → Prop) (ε : ℝ≥0∞) : Prop :=
  ∃ (β : Type) (q : Prog Z V β) (φ : β → ℝ≥0∞), NoDraw q ∧ (∀ ω, E ω → 1 ≤ φ (solve ω q)) ∧ mean (lazy ν q fun _ => none) φ ≤ ε

variable {α : Type} (i : Bool) (A : Prog (@Move T) (fun _ => @Answer T) α)
def toldB : @Move T → Held T → Prog (Told F) Told.Ans (@Answer T × Held T) := told G (·.1) (midB C i G.P)
def byteRun : Deck F (α × Held T × Store F) := A.serve (onBytes G (toldB G C i)) ((({}, {}), 0), {})
def tableRun : Deck F (α × View T × Desk F × Held T) := A.serve (onTable G (hostT G C i) (Tr.move G)) ({}, {}, (({}, {}), 0))

namespace Case
variable (X : Case F)
/-- What the translator has read, against the book `b` of the namer and the state on symbols. -/
structure Pub (b : Book F) (e : Desk F) (s : State (On T)) : Prop where
  le : ∀ σ r, e.book.got σ = some r → b.got σ = some r
  bare : e.book.sealed = []
  «open» : ∀ σ, e.book.Has σ → X.Open s σ
  sec : ∀ k, ¬ e.book.Has (.sec k)
/-- The relation between moves. -/
structure Inv (z : Held T × Store F) (y : View T × Desk F × Held T) : Prop where
  base : ∃ tr, ∀ k, Agree y.2.2.1.1.births (if i then 0 else y.2.2.2) k → X.Base C k z.2 z.1.1.1 y.2.2.1.1 tr
  mode : z.2.mode = {}
  named : X.Named z.2.book z.1.1.2 y.2.2.1.2
  keys : y.2.2.2 = z.1.2
  pub : X.Pub z.2.book y.2.1 y.2.2.1.1
  prompt : ∀ σ, z.2.book.Has σ → Prompt σ → y.2.1.book.Has σ
  notes : X.Notes y.2.1
  view : y.1.state = y.2.2.1.1.veil
  signed : y.1.signed = z.2.signed
/-- The move keeps the relation and gets one reply in both worlds, if no accident happens. -/
def MoveOk (m : @Move T) : Prop := ∀ z y, X.Inv C i z y →
  let r := solve X.ω (onBytes X.G (toldB X.G C i) m z); let r' := solve X.ω (onTable X.G (hostT X.G C i) (Tr.move X.G) m y)
  X.Notes r'.2.2.1 → X.Good r.2.2.book → r.1 = r'.1 ∧ X.Inv C i r.2 r'.2
end Case

end KeyMoves.Bytes
