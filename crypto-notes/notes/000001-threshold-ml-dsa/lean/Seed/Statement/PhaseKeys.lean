import Seed.Statement.Phase
import Seed.Statement.LockBatch
/-! # The keys phase with Varve keys' maps

Seed.Statement.Phase leaves the layout, the linear forms and the simulator's solver and cover as parameters. Here the
values are those of Varve keys, for a set U of keyed views: each view has 8,224 values a whose squares open, 44 digits ω
and a tail of 205 values. The entry of a view that gets a key is the vector t = A s + e with the offset pack(s) - tail.
The premise Keyish gives each square a slot and names the digits. Of the list that opens after them it asks only that
squares, digits and entries determine it. So the form of t, the order of the views and the slots of their entries are
free, and may depend on the squares.

The claims on secrecy ask no more, so they have content only where the frame's maps are cheap to compute. The list is a
linear part lin plus a constant const. The premise leaves const free, so the list may show any function of squares and
digits, a trapdoor for a view's matrix for example, and lin may depend on both in any way. Honest parties run lin and
const, and the simulator and the reductions over it run these with solver and cover, all at no counted cost. A list that
holds nothing meets the premise too, so a root that a claim calls true is the root of the list that the true values
give. Seed.Statement.KeyLayout writes the four maps out, and it shows that the specification's list meets the premise
and holds the keys and offsets. Seed.Statement.EpochPrinted states the epoch's bounds on that list. -/
noncomputable section
namespace Seed.Phase
open Classical Seed.Keys Seed.Setup
variable {A : Kinds} {K G Col I Root U C : Type} {k f : ℕ}

abbrev KeyV (U : Type) := U × (Fin 8224 ⊕ Fin 44)
abbrev KeyCore (A : Kinds) (K G Col I Root U : Type) (k f : ℕ) :=
  Core Zp A K G Col I (KeyV U) (U × Fin 44) (U × Fin 205) Root k f
abbrev KeyGame (A : Kinds) (K G Col I Root U : Type) (k f : ℕ) :=
  Game Zp A K G Col I (KeyV U) (U × Fin 44) (U × Fin 205) Root k f
/-- The slots of the squares in the first list. -/
abbrev SquareSlots (U Col : Type) (f : ℕ) := U × Fin 8224 ↪ Fin (f + 1) × Col
/-- Values and tails, or a party's points of them. -/
abbrev KeyPoints (U : Type) := (KeyV U → Zp) × (U × Fin 205 → Zp)
/-- The vector t and the offset. -/
abbrev KeyEntry := Keys.Vec × (Fin 205 → Zp)

variable (L : SquareSlots U Col f) (m : Timelock.Kem C) (y : Fin (f + 1) × Col → Zp) (ω : U × Fin 44 → Zp)
def valsOf (a : KeyV U → Zp) (u : U) : Vals := (fun x => a (u, .inl x), fun l => a (u, .inr l))
/-- A view gets a key if at most 32 of its squares are 0 and each has a root. -/
def Keyed (u : U) : Prop := HasKey (fun x => y (L (u, x))) ∧ ∃ a, (fun x => y (L (u, x))) = a * a
/-- The entry of each view that gets a key, under the squares y and the digits ω. -/
def keyEntries (t : KeyPoints U) (u : U) : KeyEntry :=
  let o := forms m (fun x => y (L (u, x))) (rho fun l => ω (u, l)) (valsOf t.1 u)
  if Keyed L y u then (o.2.1, fun g => o.2.2 g - t.2 (u, g)) else 0
/-- Values and tails that agree with t off the view u and give the entry z there: s = 0, e = z.1 and a tail to fit. -/
def aimAt (t : KeyPoints U) (u : U) (z : KeyEntry) : KeyPoints U :=
  (fun v => if v.1 = u then v.2.elim (unsign (fun x => y (L (u, x))) ![0, z.1]) fun _ => t.1 v else t.1 v,
    fun q => if q.1 = u then pack 0 q.2 - z.2 q.2 else t.2 q)

/-- The game w has Varve keys' squares at their slots and their digits. Given squares and digits, the linear part of its
list depends on the entries alone. The constant part is free. -/
structure Keyish (w : KeyCore A K G Col I Root U k f) : Prop where
  square : w.base.square = Function.extend L (fun q => some (q.1, .inl q.2)) fun _ => none
  digit : w.base.digit = fun l => (l.1, .inr l.2)
  only : ∀ y ω t t', keyEntries L m y ω t = keyEntries L m y ω t' → w.base.lin y ω t = w.base.lin y ω t'

/-- aimAt sets the entry of a view that gets a key, and keeps all others. -/
def Aims : Prop := ∀ y ω t u z,
  keyEntries L m y ω (aimAt L y t u z) = Function.update (keyEntries L m y ω t) u (if Keyed L y u then z else 0)
variable [Fintype U] [Fintype Col] (w : KeyGame A K G Col I Root U k f)
/-- On true values, a view gets a key exactly if its values give a secret, and its entry is this key's t with pack(s)
less the tail. -/
def Gives : Prop := ∀ a τ u, let y := w.squaresOf a; let ω l := a (w.base.digit l)
  (Keyed L y u ↔ (secret (valsOf a u).1).isSome) ∧ ∀ x ∈ secret (valsOf a u).1,
    keyEntries L m y ω (a, τ) u = ((m.keyOf (rho (valsOf a u).2) x).1.2, fun g => pack (x 0) g - τ (u, g))
variable [Fintype K] [Fintype G] [Nonempty G] [Fintype I]
/-- Whatever the run's own values a, the secrets of the second world have FIPS 203's distribution, view by view and
independently, and which views have keys follows from the squares. -/
def FreshKeys : Prop := ∀ (a : KeyV U → Zp) (D : (U → Option (Fin 2 → Keys.Vec)) → Prop),
  share (fun z : w.Draws => D fun u => secret (valsOf (Game.target (w := w) z a) u).1) =
    share fun b : U → Fin 8192 → Bool => D fun u => (secret (valsOf a u).1).map fun _ => cbd (b u)
variable (A K G I Root k) in
def KeysClaim : Prop := Aims L m ∧
  ∀ w : KeyGame A K G Col I Root U k f, Keyish L m w.toCore → Gives L m w ∧ FreshKeys w
end Seed.Phase
