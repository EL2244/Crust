import Seed.Statement.PhaseKeys
/-! # Layouts of the list of keys, and the list of the specification

A layout says, given the squares, how the entries of the views are written into the list that opens and how they are
read back. Each layout that writes linearly and reads back the entries of the views with a key gives a game that meets
the premise Keyish, with a solver and a cover for the simulator that are written out. Two layouts are named. The first
has one fixed slot for each coefficient of t and each value of the offset. The second is step 9 of specs/varve-keys.md in
the order of the code: the views that get a key follow each other in increasing order, each with FIPS 203's transform
of t and then its offset, and this list is cut into f + 1 rows of its own width.

Both lists of the game have the columns of the squares, so the second layout leaves the columns past its width at zero.
The specification has no such columns. No theorem here removes this padding, and Theorem 1 of proofs/varve-padding.md carries the bounds of the layers with real
digests to the list at its own width, at added terms. A decoder may refuse slices that
are not zero there, since the game takes any sound decoder for each list of squares. The matrix is any function of its
seed. -/
noncomputable section
namespace Seed.Phase
open Classical Seed.Keys Seed.Setup
variable {A : Kinds} {K G Col I Root U C : Type} {k f : ℕ}

/-- sq gives the slots of the squares. Under the squares y, put y writes the entries and get y reads them. -/
structure KeyLayout (U Col : Type) (f : ℕ) where
  sq : SquareSlots U Col f
  put : (Fin (f + 1) × Col → Zp) → (U → KeyEntry) → Fin (f + 1) × Col → Zp
  get : (Fin (f + 1) × Col → Zp) → (Fin (f + 1) × Col → Zp) → U → KeyEntry

section Any
variable (L : KeyLayout U Col f) (m : Timelock.Kem C) (y : Fin (f + 1) × Col → Zp) (ω : U × Fin 44 → Zp)
/-- Writing is linear, and the entry of a view that gets a key is read back. -/
def KeyLayout.Reads : Prop :=
  ∀ y, IsLinearMap Zp (L.put y) ∧ ∀ z u, Keyed L.sq y u → L.get y (L.put y z) u = z u
/-- The list that opens, on values and tails or on a party's points of them. -/
def keyForms (t : KeyPoints U) : Fin (f + 1) × Col → Zp := L.put y (keyEntries L.sq m y ω t)
/-- For each view with a key, the solver takes s = 0, e = t and the tail that gives the offset. -/
def keySolve (o : Fin (f + 1) × Col → Zp) : KeyPoints U :=
  (fun v => v.2.elim (if Keyed L.sq y v.1 then unsign (fun x => y (L.sq (v.1, x))) ![0, (L.get y o v.1).1] else 0)
    fun l => ω (v.1, l), fun q => if Keyed L.sq y q.1 then - (L.get y o q.1).2 q.2 else 0)
/-- A change of s whose packing is the change t of the tails, with a change of e that keeps A s + e. -/
def keyCover (t : U × Fin 205 → Zp) (v : KeyV U) : Zp := v.2.elim (if Keyed L.sq y v.1 then
  (back m (fun x => y (L.sq (v.1, x))) (rho fun l => ω (v.1, l)) (0, 0, fun g => t (v.1, g))).1 else 0) 0

variable (w : KeyCore A K G Col I Root U k f)
/-- The game w opens its keys in the layout L, with the written solver and cover. -/
structure Laid : Prop where
  square : w.base.square = Function.extend L.sq (fun q => some (q.1, .inl q.2)) fun _ => none
  digit : w.base.digit = fun l => (l.1, .inr l.2)
  const : ∀ y ω, w.base.const y ω = keyForms L m y ω 0
  lin : ∀ y ω t, w.base.lin y ω t + keyForms L m y ω 0 = keyForms L m y ω t
  solve : w.solve = keySolve L
  cover : ∀ y ω t, w.cover y ω t = keyCover L m y ω t
/-- Each game takes these maps: the list is affine in values and tails, a linear part lin plus a constant const. -/
def Takes : Prop := ∃ square digit lin const solve cover, Laid L m
  { w with base := { w.base with square := square, digit := digit, lin := lin, const := const }
           solve := solve, cover := cover }
/-- Solver and cover meet the premises of Seed.Phase.Game.Ok. -/
def Solves : Prop := (∀ y t,
    let ω l := t.1 (w.base.digit l); let u := w.solve y ω (w.base.lin y ω t)
    (∀ l, u.1 (w.base.digit l) = ω l) ∧ w.base.lin y ω u = w.base.lin y ω t) ∧
  ∀ y ω t, (∀ l, w.cover y ω t (w.base.digit l) = 0) ∧ w.base.lin y ω (w.cover y ω t, t) = 0
/-- The opened list holds the entry of each view that gets a key. -/
def Holds : Prop := ∀ y ω t u, Keyed L.sq y u →
  L.get y (w.base.lin y ω t + w.base.const y ω) u = keyEntries L.sq m y ω t u
variable (A K G I Root k) in
def LayoutClaim : Prop := L.Reads → ∀ w : KeyCore A K G Col I Root U k f,
  Takes L m w ∧ (Laid L m w → Keyish L.sq m w ∧ Solves w ∧ Holds L m w)
end Any

/-! ## Fixed slots -/
/-- The slots of the squares in the first list, and of t and the offsets in the second. -/
structure KeySlots (U Col : Type) (f : ℕ) where
  sq : SquareSlots U Col f
  out : U × ((Fin 4 × Fin 256) ⊕ Fin 205) ↪ Fin (f + 1) × Col
def KeySlots.layout (S : KeySlots U Col f) : KeyLayout U Col f where
  sq := S.sq
  put _ z := Function.extend S.out (fun q => q.2.elim (fun c => (z q.1).1 c.1 c.2) (z q.1).2) 0
  get _ o u := (fun i c => o (S.out (u, .inl (i, c))), fun g => o (S.out (u, .inr g)))

/-! ## The list of the specification -/
/-- FIPS 203's NTT, its inverse and MultiplyNTTs (Algorithms 9 to 11), on functions in place of arrays. -/
@[irreducible] def ntt (g : Fin 256 → Zp) : Fin 256 → Zp := Seal.wrap <| fun c => (Standards.Fips203.NTT (.ofFn g))[c]
@[irreducible] def intt (g : Fin 256 → Zp) : Fin 256 → Zp := Seal.wrap <| fun c => (Standards.Fips203.NTTinv (.ofFn g))[c]
@[irreducible] def mulNtt (a b : Fin 256 → Zp) : Fin 256 → Zp := Seal.wrap <| fun c =>
  (Standards.Fips203.MultiplyNTTs (.ofFn a) (.ofFn b))[c]

/-- The width of a list of n values that is cut into f + 1 rows. -/
def widthOf (f n : ℕ) : ℕ := (n + f) / (f + 1)
/-- The list l, cut into f + 1 rows of equal width and padded with zeros. -/
def cut {c : ℕ} (l : List Zp) (s : Fin (f + 1) × Fin c) : Zp :=
  if s.2.val < widthOf f l.length then l.getD (s.1.val * widthOf f l.length + s.2.val) 0 else 0
/-- Place i of a list of n values, read from its rows o. -/
def uncut {c : ℕ} (n : ℕ) (o : Fin (f + 1) × Fin c → Zp) (i : ℕ) : Zp :=
  if h : i / widthOf f n < f + 1 ∧ i % widthOf f n < c then o (⟨_, h.1⟩, ⟨_, h.2⟩) else 0

variable (n f : ℕ)
/-- The columns of the squares of n keyed views. -/
abbrev KeyCols := Fin (widthOf f (n * 8224))
/-- Square x of view u has the place 8,224 u + x in the first list. -/
def printedSquares : SquareSlots (Fin n) (KeyCols n f) f := finProdFinEquiv.toEmbedding.trans <|
  (Fin.castLEEmb (by have := Nat.lt_mul_div_succ (n * 8224 + f) f.succ_pos; unfold widthOf; nlinarith)).trans
    finProdFinEquiv.symm.toEmbedding
variable {n f} (y : Fin (f + 1) × KeyCols n f → Zp)
/-- The views that get a key, in increasing order. -/
def keyedViews : List (Fin n) := (List.finRange n).filter fun u => Keyed (printedSquares n f) y u
variable (n f) in
/-- Each view with a key takes 1,229 places: the transform of t, then the offset. -/
def printed : KeyLayout (Fin n) (KeyCols n f) f where
  sq := printedSquares n f
  put y z := cut ((keyedViews y).flatMap fun u =>
    (List.finRange 4).flatMap (fun i => List.ofFn (ntt ((z u).1 i))) ++ List.ofFn (z u).2)
  get y o u := let read i := uncut ((keyedViews y).length * 1229) o (1229 * (keyedViews y).idxOf u + i)
    (fun i => intt fun c => read (256 * i.val + c.val), fun g => read (1024 + g.val))
/-- Step 9 as the specification writes it, for the transforms M u of the views' matrices: M ∘ NTT(s) + NTT(e) and
pack(s) less the tail, where step 8 forms (s, e) from the values, or from a party's points, and the squares. -/
def stepNine (M : Fin n → Mat) (t : KeyPoints (Fin n)) : List Zp := (keyedViews y).flatMap fun u =>
  let x := signs (fun i => y (printedSquares n f (u, i))) (valsOf t.1 u).1
  (List.finRange 4).flatMap (fun i => List.ofFn (∑ j, mulNtt (M u i j) (ntt (x 0 j)) + ntt (x 1 i))) ++
    List.ofFn fun g => pack (x 0) g - t.2 (u, g)

/-- Fixed slots are a layout. -/
def Slotted : Prop := ∀ (U Col : Type) (f : ℕ) (S : KeySlots U Col f), S.layout.Reads
/-- The transforms are inverse, so each sampler of transforms comes from a matrix. The squares lie in the rows of their
list, the second layout reads back, and its list is that of step 9. -/
def Printed : Prop := (∀ g, ntt (intt g) = g ∧ intt (ntt g) = g) ∧ ∀ n f,
  (∀ l : List Zp, l.length = n * 8224 → ∀ u x, cut l (printedSquares n f (u, x)) = l.getD (8224 * u.val + x.val) 0) ∧
  (printed n f).Reads ∧ ∀ (C : Type) (m : Timelock.Kem C) y ω t, keyForms (printed n f) m y ω t =
    cut (stepNine y (fun u i j => ntt (m.Ex (rho fun l => ω (u, l)) i j)) t)
end Seed.Phase
