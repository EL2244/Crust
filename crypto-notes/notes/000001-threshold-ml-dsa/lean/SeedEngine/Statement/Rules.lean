import SeedEngine.Statement.Real

/-! # The engine on seeds: rules for programs

The premises of the theorem on a setting, a profile and its programs. `Shape` holds the sizes and layouts that a party tests or
that the profile fixes, and `Shape.joins`, an identity on all streams, points and views, which no party tests. Rules (W1) to (W3) of `proofs/seed-engine.md` are stated on values. Part of (W1) is the type of a
program: code of senders, factors and public tests get public values only. Wires may read all earlier replies, as a lifted wire
does. The rest of (W1) is stated by what the proof reads
of it: honest code meets its claims (`Meets`), masks cancel on true replies (`Cancels`), and nothing that is checked reads the
mask of a loose place (`Apart`). The rules range over all carried values in their rings, so a claim or tie cannot lean on a
relation that an earlier batch proved. The proof in `proofs/seed-engine.md` asks that gaps and the matching follow by public rules that take no more work than
the honest parties do. This clause is dropped here: a `Matching` holds any functions. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable {G : Setting} [G.Chosen]

variable (G) in
/-- Sizes and rings: `1 ≤ f`, `C ⊆ C⁺`, a field `K` of characteristic 2 with an element `w` of order `n_*`, embeddings of the
points of bits and residues, for each modulus elements `θ_t` of its ring that are independent over its residues, and the facts
on its sizes. -/
structure Ok : Prop where
  one : 1 ≤ G.f
  within : G.corrupt ⊆ G.plus.1
  field : IsField G.K.Λ
  char : CharP G.K.Λ 2
  order : orderOf G.w = G.star
  pointE : ∀ j, G.embE (G.ptsE.x j) = G.K.pts.x j
  slotE : ∀ s, G.embE (G.slotE s) = G.K.slot s
  pointQ : ∀ m j, G.embQ m ((G.ptsQ m).x j) = (G.F m).pts.x j
  slotQ : ∀ m s, G.embQ m (G.slotQ m s) = (G.F m).slot s
  free : ∀ m (d : Fin (G.modulus m).sums → G.Res m), ∑ t, G.θ m t * G.embQ m (d t) = 0 → d = 0
  sizes : ∀ m, (G.modulus m).Ok

namespace Program
variable (P : G.Program)

/-- The wire reads carried wires that the program names, in their slots. It reads lasting wires only if `lasting` holds, and
then those that the program needs, in their slots. -/
def Placed {k : Kind G.H G.σ} (lasting : Prop) (w : G.Wire k) : Prop :=
  (∀ s c e, (w.carried s c e).isSome → ∃ a, P.reads s c = some a ∧ a.slot = w.slot) ∧
  ∀ s l e, (w.lasting s l e).isSome → lasting ∧ P.needs s l ∧ G.lasSlot s l = w.slot

/-- Party `j` knows the value of the wire. -/
def Known {k : Kind G.H G.σ} (j : G.H) (w : G.Wire k) : Prop :=
  (∀ U t x e, j ∈ U.1 → w.piece U t x e = 0) ∧ ∀ s c e, (w.carried s c e).isSome → j ∈ P.knows s c

/-- All wires of a form meet `T`, and the factors of a product lie in one slot. -/
def _root_.SeedEngine.Setting.Form.All {k : Kind G.H G.σ} (φ : G.Form k) (T : G.Wire k → Prop) : Prop :=
  (∀ t ∈ φ.prods, T t.1 ∧ T t.2 ∧ t.1.slot = t.2.slot) ∧ ∀ w ∈ φ.lin, T w

/-- A panel of preparers, with `2f + 1` or more for a form with products and `f + 1` or more for one with none. -/
def Panel {k : Kind G.H G.σ} (S : Finset G.H) (φ : G.Form k) : Prop :=
  S ⊆ P.preparers ∧ G.f + 1 ≤ #S ∧ (φ.prods ≠ [] → 2 * G.f + 1 ≤ #S)

/-- Values of the kind are checked in some ring. -/
def Checks (s : G.S) : Prop := ∃ c, (P.into s c).isSome

/-- The place is open and of this class. -/
def Opens (p : G.Place) (how : Openness) : Prop := ∃ S φ, P.role p = .opened S φ how

/-- The senders, wires and round of a place. Loose places may read lasting wires, and in a sealed program kept and covered places
may too (Lemma 1 (b) of `proofs/serac.md`). -/
def Fitted (p : G.Place) : Prop :=
  match P.role p with
  | .idle => P.round p = 0
  | .input j _ | .note j _ => 1 ≤ P.round p ∧ j ∈ P.preparers
  | .kept S φ | .opened S φ _ =>
    1 ≤ P.round p ∧ P.Panel S φ ∧ φ.All (P.Placed (P.Sealed ∧ ¬ P.Opens p .fixed)) ∧ P.Checks (G.sort p)
  | .loose S φ w => 1 ≤ P.round p ∧ P.Panel S φ ∧ φ.All (P.Placed True) ∧ ∀ j, w = some j → j ∈ P.targets
  | .sum S _ ws _ _ => 1 ≤ P.round p ∧ S ⊆ P.preparers ∧ (∀ w ∈ ws, P.Placed False w) ∧ (ws ≠ [] → G.f + 1 ≤ #S)

/-- Spare parties for `κ` slots among `M` preparers: `2f + κ ≤ M` and `κ ≤ f + 1`, the keys for covers belong to sets of `κ + 1`,
and each set of `M - f` or more preparers holds an *anchor* of `κ` members, which has a key with each other preparer. -/
def Spare : Prop :=
  let κ := Fintype.card G.σ
  2 * G.f + κ ≤ #P.preparers ∧ κ ≤ G.f + 1 ∧ (∀ B ∈ G.family, #B = κ + 1) ∧
  ∀ A ⊆ P.preparers, #P.preparers ≤ #A + G.f → ∃ O ⊆ A, #O = κ ∧ ∀ j ∈ P.preparers, j ∉ O → insert j O ∈ G.family

/-- A place of a bundle is kept or open, has the round of the bundle, and has all its wires in the slot of its mask. -/
def Packs (p : G.Place) (b : G.Bundle) : Prop :=
  match P.role p with
  | .kept _ φ | .opened _ φ _ => P.round p = P.when (.bundle b) ∧ φ.All (·.slot = P.maskSlot p)
  | _ => False

/-- The leaf belongs to the tree of the dealer. A bit with weight zero has none, and neither has a sum that the dealer does not run. -/
def Uses (j : G.H) : G.Leaf → Prop
  | .num l i => l ∈ P.numbers j ∧ P.weight j l i ≠ 0
  | .nu t _ | .quot t _ => P.under j t.1

/-- A number with a factor other than zero in a tie of the modulus has weights that total under `2 ^ bits`. -/
def Short (m : G.Mod) : Prop :=
  ∀ j ∈ P.dealers, ∀ l ∈ P.numbers j, ∀ ι e, P.factor j l ⟨m, ι⟩ e ≠ 0 → ∑ i, P.weight j l i < 2 ^ (G.modulus m).bits

/-- The place is loose. -/
def Loose (p : G.Place) : Prop := ∃ S φ w, P.role p = .loose S φ w

/-- The program has rows or a fold in the ring, or it has a link and the ring is `K` or that of a modulus whose sums a dealer runs. -/
def Tests (c : G.Rg) : Prop :=
  (∃ s, (P.into s c).isSome) ∨ P.Folds c ∨ P.Linked ∧ (c = .two ∨ ∃ m, c = .odd m ∧ (P.dealing m).Nonempty)

/-- Uniform answers of the hash give exactly uniform coins and expansions. At the sizes in use a stream of bits alone does not give
this, so a program that reads strings takes the tuple when they run out. No claim counts this chance. -/
def Fair : Prop := (∀ r, (unif (G.Coins × G.Tail)).map (P.coins r) = unif G.Coins) ∧
  ∀ b, (unif (G.Expansion × G.Tail)).map (P.expand b) = unif G.Expansion

omit [G.Chosen] in
variable {P} in
/-- A program that takes the tuples as they are reads in this way. -/
theorem fair_first (h : P.coins = fun _ => Prod.fst) (h' : P.expand = fun _ => Prod.fst) : P.Fair := by
  constructor <;> intro _ <;> simp only [h, h'] <;> exact ext_mean fun _ => by simp [mean_unif_prod]

omit [G.Chosen] in
variable {P} in
/-- If each dealer runs all sums, each modulus has a dealer. -/
theorem dealing_all (h : P.under = fun _ _ => True) (l : P.Linked) (m : G.Mod) : P.dealing m ≠ ∅ :=
  let ⟨j, a⟩ := l
  ne_empty_of_mem (a := j) (mem_filter.2 ⟨a, by rw [h]; trivial⟩)

/-- The listed products have the sum of the weighted products of the rows, in each ring and slot, at each position and on all
streams, points and views. -/
def Joins : Prop := ∀ c o W v s,
  ((P.products c o W v s).map fun a => a.1 * a.2).sum = ((P.entries c o W v s).map fun a => a.1 * a.2).sum

omit [G.Chosen] in
variable {P} in
/-- A program that joins no products lists each product alone. -/
theorem products_alone (h : P.joins = fun _ _ => none) (c o W v s) : P.products c o W v s = P.entries c o W v s := by
  rw [products, h]; rfl

omit [G.Chosen] in
variable {P} in
/-- Such a program meets `Joins`. -/
theorem joins_alone (h : P.joins = fun _ _ => none) : P.Joins := fun c o W v s => by rw [products_alone h]

/-- Sizes and layouts. -/
structure Shape (X : G.Profile) : Prop where
  preparers : P.preparers ⊆ P.targets ∧ 2 * G.f + 1 ≤ #P.preparers
  places : ∀ p, P.Fitted p ∧ P.round p ≤ P.span
  depth : 1 ≤ P.depth
  claims : ∀ c j φ, P.claim c = some (j, φ) →
    j ∈ P.preparers ∧ φ.All (fun w => P.Placed False w ∧ P.Known j w) ∧ P.Checks (G.claimSort c)
  outputs : ∀ s o u, P.out s o = some u → P.Placed False u.wire ∧ ∀ j ∈ u.knows, P.Known j u.wire
  link : P.Linked → 1 ≤ P.tied ∧ P.tied + 4 ≤ P.depth ∧ .two ∈ X.rowed ∧ ∀ m : {m // (P.dealing m).Nonempty}, .odd m.1 ∈ X.used
  dealers : ∀ j ∈ P.dealers, j ∈ P.preparers ∧ #(P.numbers j) ≤ 2 ^ 20 ∧ P.layers j ≤ G.deep ∧
    (∀ l ∈ P.numbers j, ∑ i, P.weight j l i < 2 ^ 23 ∧ ∀ i, P.Placed False (P.bit j l i) ∧ P.Known j (P.bit j l i)) ∧
    (∀ x l, P.leafAt j x = some l → P.Uses j l) ∧ ∀ l, P.Uses j l → ∃! x, x.length = P.layers j ∧ P.leafAt j x = some l
  sides : ∀ ι, P.Placed False (P.side ι)
  wide : P.wide ⊆ P.preparers ∧ 2 * G.f + 1 ≤ #P.wide
  narrow : P.narrow ⊆ P.preparers ∧ G.f + 1 ≤ #P.narrow
  rowed : ∀ s c, (P.into s c).isSome → c ∈ X.rowed
  lines : P.lines.Nodup ∧ ∀ l, l ∈ P.lines
  blocks : ∀ c, (P.blocks c).length ≤ G.top ∧ (∀ b ∈ P.blocks c, 1 ≤ b ∧ b ≤ 8) ∧ (P.Folds c → c ∈ X.rowed)
  folds : ∀ c o W v s,
    if P.Folds c then ∀ i ≤ (P.products c o W v s).length, ∃! n, n < (P.blocks c).prod ∧ P.layout c s n = some i
    else P.entries c o W v s = [] ∨ 3 * G.f + 1 ≤ #P.preparers
  packs : ∀ p b, P.bundle p = some b → P.Spare ∧ P.Packs p b := by exact nofun
  /-- Only loose places follow round `r₀`. -/
  late : ∀ p, P.depth < P.round p → P.round p ≤ P.span → P.Loose p := by exact fun _ a b => absurd b a.not_ge
  /-- Verdict may leave out a ring in which the program has nothing to test, and it tests some ring. -/
  rings : ∀ R, P.rings = some R → R.Nonempty ∧ R ⊆ X.used ∧ ∀ c, P.Tests c → c ∈ R := by exact nofun
  fair : P.Fair := by exact SeedEngine.Setting.Program.fair_first rfl rfl
  /-- If a modulus is for numbers of fewer than 23 bits, the numbers in its ties are that short. -/
  short : ∀ m, (G.modulus m).bits < 23 → P.Short m := by
    first
    | exact fun _ h => absurd h (Nat.lt_irrefl 23)
    | (intro m h; cases m <;> exact absurd h (Nat.lt_irrefl 23))
  /-- A dealer has no factor under a modulus that it does not run. -/
  factors : ∀ j ∈ P.dealers, ∀ l ∈ P.numbers j, ∀ ι e, ¬ P.under j ι.1 → P.factor j l ι e = 0 := by
    exact fun _ _ _ _ _ _ h => absurd trivial h
  /-- The ties of a modulus that no dealer runs are not used: their sides are zero. -/
  unused : P.Linked → ∀ ι, P.dealing ι.1 = ∅ → ∀ o h e, P.wire (P.side ι) o h e = 0 := by
    exact fun l _ b => absurd b (SeedEngine.Setting.Program.dealing_all rfl l _)
  /-- Joined products keep the sum. The proof of the theorem reads this rule on values in rings that fold only. At points it makes a
  ring with no fold test what the specification tests. -/
  joins : P.Joins := by exact SeedEngine.Setting.Program.joins_alone rfl

/-- A hand of values: carried values lie in their rings and are listed as known, and lasting values lie in their rings. -/
def Values (h : G.Hand) : Prop :=
  (∀ s c, h.car s c ∈ (G.kind s).W ∧ h.vals s c = (P.reads s c).map fun _ => h.car s c) ∧ ∀ s l, h.las s l ∈ (G.kind s).W

/-- A false row makes its group false. This holds if each row has a pair of its own and a unit as factor, or if the factors of
a group are independent over the values of its rows. -/
def Separates : Prop := ∀ c (W : G.World) v, P.Values W.toHand → ∀ a,
  ∑ l with P.pair l = a, P.scale c l * (P.row c none W v l).value = 0 → ∀ l, P.pair l = a → (P.row c none W v l).value = 0

/-- The place has a matched piece: kept, loose and covered places, and inputs of parties outside `C⁺`. -/
def Matched (p : G.Place) : Prop :=
  match P.role p with
  | .input j _ => j ∉ G.plus.1
  | .kept .. | .loose .. | .opened _ _ .covered => True
  | _ => False

/-- The place is kept or open. -/
def Checked (p : G.Place) : Prop := (∃ S φ, P.role p = .kept S φ) ∨ ∃ how, P.Opens p how

/-- The carried values that a member of `C⁺` knows. -/
def open' (x : G.Vals) : G.Vals := fun s c => if ∃ l ∈ G.plus.1, l ∈ P.knows s c then x s c else none

/-- What the honest messages of a view show: true replies at kept and open places, and at a sum place with whole terms the sum of
the honest private terms and the wire. -/
def showsOn (h : G.Hand) (x : G.H → G.Priv) (y : G.H → ℕ → G.Entry) (e : G.Replies) : G.Replies := fun p =>
  match P.role p with
  | .kept .. | .opened .. => P.truth h x e p
  | .sum S _ _ cut _ =>
    if cut = id then ∑ j ∈ S \ G.corrupt, P.privately j (P.own j h (x j)) e (y j (P.round p)) p + P.summed h e p else 0
  | _ => 0

/-- The inputs of `j` stand. -/
def Stands (h : G.Hand) (x : G.H → G.Priv) (e : G.Replies) (j : G.H) : Prop :=
  ∀ p value, P.role p = .input j value → e p = P.truth h x e p
end Program

variable (G) in
/-- The data that rules (W2) and (W3) ask for, for the set `C⁺`: the matched pieces, the *rest* of the hidden stream beside
them, the order, and the gaps as a function of known streams, known carried values, replies and the values of
`Program.showsOn`. -/
structure Matching where
  piece : (G.Sets → G.Stream) → G.Replies
  rest : (G.Sets → G.Stream) → G.Rest
  rank : G.Place → ℕ
  gap : (G.Sets → Option G.Stream) → G.Vals → G.Replies → G.Replies → G.PerTie

/-- The known streams. -/
def known (t : G.Sets → G.Stream) : G.Sets → Option G.Stream := fun U => if U = G.plus then none else some (t U)

/-- Two hands differ in matched pieces only, and in lasting values. -/
def Matching.Alike (M : G.Matching) (h h' : G.Hand) : Prop :=
  known h.t = known h'.t ∧ M.rest h.t = M.rest h'.t ∧ h.car = h'.car ∧ h.vals = h'.vals

namespace Program
variable (P : G.Program) (M : G.Matching)

/-- (W1) Honest code meets its own claims on any replies in which its inputs stand. -/
def Meets : Prop := ∀ h x e c j φ, P.Values h → P.claim c = some (j, φ) → P.allowed j (x j) → P.Stands h x e j → P.Holds h e c

/-- (W2) The hidden stream is one to one with its matched pieces and its rest. -/
def Splits : Prop := ∀ t : G.Sets → G.Stream,
  (∀ a, M.rest (pick a t) = M.rest t → (∀ p, P.Matched p → M.piece (pick a t) p = M.piece t p) → a = t G.plus) ∧
  ∀ m : G.Replies, ∃ a, M.rest (pick a t) = M.rest t ∧ ∀ p, P.Matched p → M.piece (pick a t) p = m p

/-- (W2) On any replies, the true reply of a matched place is one to one in its piece, given the pieces of lower rank. -/
def Ordered : Prop := ∀ h h' x e p, P.Values h → M.Alike h h' → h.las = h'.las → P.Matched p →
  (∀ p', P.Matched p' → M.rank p' < M.rank p → M.piece h.t p' = M.piece h'.t p') →
    (P.truth h x e p = P.truth h' x e p ↔ M.piece h.t p = M.piece h'.t p)

/-- (W2) Fixed open places and the wires of fixed sums have one value on all views. They, private terms, notes and early reads read no matched piece. Only a
sealed program has covered places. -/
def Unread : Prop :=
  (∀ h h', P.Values h → M.Alike h h' →
    (∀ x x' e e' p, P.Opens p .fixed → P.truth h x e p = P.truth h' x' e' p) ∧
    (∀ e e' p S term ws cut, P.role p = .sum S term ws cut true → P.summed h e p = P.summed h' e' p) ∧
    (∀ j x e y p, P.privately j (P.own j h x) e y p = P.privately j (P.own j h' x) e y p) ∧
    (∀ p j value x e d, P.role p = .note j value → value (P.own j h x) e d = value (P.own j h' x) e d) ∧
    ∀ j, P.early j (held j h.t) = P.early j (held j h'.t)) ∧
  ∀ p, P.Opens p .covered → P.Sealed

/-- (W1) Masks cancel. Take two runs on values with the same named values. If covered places, if any, agree through round `r`, so do bare
places and the wires of sums through round `r + 1`, and at the end claims, gaps and late reads. If loose places agree too, so
do outputs. -/
def Cancels : Prop := ∀ h h' x named r, P.Values h → M.Alike h h' → h.las = h'.las →
  let e := P.run h x named r
  let e' := P.run h' x named r
  (∀ p, P.Opens p .covered → P.round p ≤ r → e p = e' p) →
    (∀ p, P.round p ≤ r + 1 → (P.Opens p .bare → P.truth h x e p = P.truth h' x e' p) ∧ P.summed h e p = P.summed h' e' p) ∧
    (P.depth ≤ r → (∀ c, P.Holds h e c ↔ P.Holds h' e' c) ∧ P.gap h e = P.gap h' e' ∧
      (∀ j, P.late j (held j h.t) = P.late j (held j h'.t)) ∧
      ((∀ p, P.Loose p → P.truth h x e p = P.truth h' x e' p) →
        ∀ s o u, P.out s o = some u → P.wire u.wire none h e = P.wire u.wire none h' e'))

/-- (W1) In a program that is not sealed, the pieces of loose places move no wire of a kept, open or sum place, of a claim or of
a tie, no mask of another place and no input. -/
def Apart : Prop := ¬ P.Sealed → ∀ h h' e, P.Values h → M.Alike h h' →
  (∀ p, P.Matched p → ¬ P.Loose p → M.piece h.t p = M.piece h'.t p) →
  let Same {k : Kind G.H G.σ} (w : G.Wire k) : Prop := P.wire w none h e = P.wire w none h' e
  (∀ p, match P.role p with
    | .kept _ φ | .opened _ φ _ => φ.All Same ∧ P.masked p none h = P.masked p none h'
    | .sum _ _ ws _ _ => ∀ w ∈ ws, Same w
    | .input .. => ∀ x, P.truth h x e p = P.truth h' x e p
    | _ => True) ∧
  (∀ c j φ, P.claim c = some (j, φ) → φ.All Same) ∧ (∀ j ∈ P.dealers, ∀ l ∈ P.numbers j, ∀ i, Same (P.bit j l i)) ∧
  ∀ ι, Same (P.side ι)

/-- (W3) On replies in which honest inputs stand, the gaps follow from known values, replies and shown values. In a program that
is not sealed, replies that are true at kept and open places are enough. -/
def Gaps : Prop := P.Linked → ∀ h x y e, P.Values h → (∀ j ∈ P.targets, j ∉ G.corrupt → P.allowed j (x j) ∧ P.Stands h x e j) →
  (¬ P.Sealed → ∀ p, P.Checked p → e p = P.truth h x e p) →
    P.gap h e = M.gap (known h.t) (P.open' h.vals) e (P.showsOn h x y e)

/-- All rules. -/
structure Good (X : G.Profile) : Prop where
  shape : P.Shape X
  separates : P.Separates
  meets : P.Meets
  splits : P.Splits M
  ordered : P.Ordered M
  unread : P.Unread M
  cancels : P.Cancels M
  apart : P.Apart M
  gaps : P.Gaps M
end Program

/-- The digests in a request: the salts of its targets and the last digests of its carried wires. -/
def Request.fields (y : G.Request) : Finset G.Dg :=
  y.prog.targets.image y.salt ∪ univ.filter fun g => ∃ s c, (y.prog.reads s c).isSome ∧ (y.source s c).1 = g

/-- Each request of the profile has a program that meets the rules and at most `width` fields. Verdict tests a ring. -/
structure Profile.Ok (X : G.Profile) (M : G.Program → G.Matching) : Prop where
  good : ∀ x y, X.parse x = some y → y.prog.Good (M y.prog) X ∧ #y.fields ≤ X.width
  two : 2 ≤ X.width
  used : X.used.Nonempty
  rowed : X.rowed ⊆ X.used

end Setting
end SeedEngine
