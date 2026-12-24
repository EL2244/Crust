import SeedEngine.Statement.Wires

/-! # The engine on seeds: programs that meet the rules on masks

A program is *wired* if its streams are sources times one position for each mask, and all its wires are built from the
constructors of `Statement.Wires` with coefficients that read public values only. It is *plain* if it also has no covered
place. The claims say that plain programs meet the five rules on masks of `Statement.Rules` (`Splits`, `Ordered`, `Unread`,
`Cancels`, `Apart`), how a sealed program with covered places meets `Cancels`, and which layouts of rows meet `Separates`.
`Meets`, `Gaps` and `Separates` do not follow from being plain, and each program shows them apart. Rule (W1) also allows lifted
bits. The constructors do not build them, so no claim on wired programs covers them, and `Witness.ProgramLiftedRules` treats one
such program by hand. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting
variable {G : Setting} [G.Chosen]

variable (G) in
/-- The sources in a stream, and a way to show sources and unused pieces of masks at a spoil. -/
structure Layout where
  Src : Type
  src : G.Stream → Src
  pack : Src × G.Replies ↪ G.Rest

/-- The function reads the streams through their sources only. -/
def Layout.Streams (L : G.Layout) {β : Type} (g : (G.Sets → Option G.Stream) → β) : Prop :=
  ∀ t t', (∀ U, (t U).map L.src = (t' U).map L.src) → g t = g t'

/-- The code of a party reads no mask. -/
def Layout.Code (L : G.Layout) {β : Type} (g : G.Own → β) : Prop := ∀ x y, L.Streams fun t => g ⟨t, x, y⟩

namespace Program
variable (P : G.Program) (L : G.Layout)

/-- The place has a mask: inputs, kept places and loose places. -/
def Masked (p : G.Place) : Prop :=
  match P.role p with
  | .input .. | .kept .. | .loose .. => True
  | _ => False

/-- A stream is its sources and one position for each mask. -/
def Laid : Prop :=
  (∀ a b, L.src a = L.src b → (∀ p, P.Masked p → P.mask p a = P.mask p b) → a = b) ∧
  ∀ a (m : G.Replies), ∃ b, L.src b = L.src a ∧ ∀ p, P.Masked p → P.mask p b = m p

/-- The wire is built from sources, carried and lasting wires, the wires `μ + e` of the inputs and kept places in `A` and the
masks of the loose places in `B`. These wires and masks may stand in any slot, as a second form from the same pieces. Values of
sets, constants and maps read the replies through `view`. -/
inductive Built (view : G.Replies → G.Replies) (A B : G.Place → Prop) : {k : Kind G.H G.σ} → G.Wire k → Prop
  | family {k : Kind G.H G.σ} s F (g : L.Src → k.W) : Built view A B (.family s F fun t => g (L.src t))
  | ofSet {k : Kind G.H G.σ} s U (g : L.Src → G.Vals → G.Replies → k.W) :
      Built view A B (.ofSet s U fun t x e => g (L.src t) x (view e))
  | input {p j value s} : A p → P.role p = .input j value → Built view A B (.held p s (some j) (P.mask p))
  | kept {p S φ s} : A p → P.role p = .kept S φ → Built view A B (.held p s none (P.mask p))
  | loose {p S φ j s} : B p → P.role p = .loose S φ j → Built view A B (.mask s none (P.mask p))
  | carry slot s c : Built view A B (.carry slot s c)
  | last s l : Built view A B (.last s l)
  | public' {k : Kind G.H G.σ} s (c : G.Replies → k.W) : Built view A B (.public' s fun e => c (view e))
  | add {k : Kind G.H G.σ} {w w' : G.Wire k} : Built view A B w → Built view A B w' → w.slot = w'.slot →
      Built view A B (w.add w')
  | map {k k' : Kind G.H G.σ} {w : G.Wire k} (m : G.Replies → k.Map k') : (∀ e, (m e).Respects) → Built view A B w →
      Built view A B (w.map fun e => m (view e))

/-- A wire that a place of round `r` may read: public values, inputs and kept places of earlier rounds, and no loose mask. -/
def Until (r : ℕ) {k : Kind G.H G.σ} (w : G.Wire k) : Prop := P.Built L P.pub (P.round · < r) (fun _ => False) w

/-- A wire that a fixed place may read: no reply and no mask. -/
def Still {k : Kind G.H G.σ} (w : G.Wire k) : Prop := P.Built L 0 (fun _ => False) (fun _ => False) w

/-- The wires and the code of a place. -/
def WiredAt (p : G.Place) : Prop :=
  match P.role p with
  | .idle => True
  | .input _ value => L.Code value
  | .note _ value => L.Code value
  | .opened _ φ .fixed => φ.All (P.Still L)
  | .kept _ φ | .opened _ φ _ => φ.All (P.Until L (P.round p))
  | .loose _ φ _ => φ.All (P.Until L (P.round p)) ∧ (φ.prods ≠ [] → (G.kind (G.sort p)).Respects)
  | .sum _ term ws _ fixed => (∀ j, L.Code (term j)) ∧ ∀ w ∈ ws, if fixed then P.Still L w else P.Until L (P.round p) w

/-- A wired program. Only outputs read the masks of loose places, and `pr` is one to one on the values of outputs. -/
structure Wired : Prop where
  laid : P.Laid L
  places : ∀ p, P.WiredAt L p
  claims : ∀ c j φ, P.claim c = some (j, φ) → φ.All (P.Until L (P.depth + 1))
  bits : ∀ j ∈ P.dealers, ∀ l ∈ P.numbers j, ∀ i, P.Until L (P.tied + 1) (P.bit j l i)
  sides : ∀ ι, P.Until L (P.tied + 1) (P.side ι)
  outputs : ∀ s o u, P.out s o = some u → P.Built L P.pub (fun _ => True) (fun _ => True) u.wire ∧ (G.kind s).Exact
  early : ∀ j, L.Streams (P.early j)
  late : ∀ j, L.Streams (P.late j)

/-- A plain program. -/
def Plain : Prop := P.Wired L ∧ ∀ p, ¬ P.Opens p .covered

/-- The natural matching: each place has its own mask, in the order of rounds. The rest holds the sources, and the pieces of
the masks of inputs in `C⁺`, which nothing reads. -/
def natural (gap : (G.Sets → Option G.Stream) → G.Vals → G.Replies → G.Replies → G.PerTie) : G.Matching where
  piece t p := P.mask p (t G.plus)
  rest t := L.pack (L.src (t G.plus), fun p => if P.Masked p ∧ ¬ P.Matched p then P.mask p (t G.plus) else 0)
  rank := P.round
  gap := gap

/-- The hand with the same sources in which all pieces of masks are zero. -/
def unmasked (h : G.Hand) : G.Hand :=
  { h with t := fun U => epsilon fun a => L.src a = L.src (h.t U) ∧ ∀ p, P.Masked p → P.mask p a = 0 }

/-- The masks of inputs and kept places, and zero at all other places. -/
def shift (h : G.Hand) : G.Replies := fun p => if P.Loose p then 0 else (G.kind _).pr (P.masked p none h)

/-- Two runs end alike: in claims, gaps and late reads, and in outputs if loose places agree. -/
def EndAlike (h h' : G.Hand) (x : G.H → G.Priv) (e e' : G.Replies) : Prop :=
  (∀ c, P.Holds h e c ↔ P.Holds h' e' c) ∧ P.gap h e = P.gap h' e' ∧ (∀ j, P.late j (held j h.t) = P.late j (held j h'.t)) ∧
  ((∀ p, P.Loose p → P.truth h x e p = P.truth h' x e' p) →
    ∀ s o u, P.out s o = some u → P.wire u.wire none h e = P.wire u.wire none h' e')

variable (N : G.Matching)

/-- The rest of `N` leaves one piece free for each matched place that is not covered. -/
def Free : Prop := ∀ (t : G.Sets → G.Stream) (m : G.Replies),
  ∃ a, N.rest (pick a t) = N.rest t ∧ ∀ p, P.Matched p → ¬ P.Opens p .covered → N.piece (pick a t) p = m p

/-- Masks cancel for fixed sources: whole runs with one rest of `N` agree at covered places, and end alike. -/
def Drops : Prop := ∀ h h' x named r, P.Values h → N.Alike h h' → h.las = h'.las → P.depth ≤ r →
  (∀ p, P.Opens p .covered → P.run h x named r p = P.run h' x named r p) ∧
  P.EndAlike h h' x (P.run h x named r) (P.run h' x named r)

/-- The ring checks the line. Of the steps of a tree, only those that end a layer have a row. -/
def Lies (c : G.Rg) : G.Line → Prop
  | .place p => P.Checked p ∧ (P.into (G.sort p) c).isSome
  | .claim n => (P.claim n).isSome ∧ (P.into (G.claimSort n) c).isSome
  | .coin _ => c = .two ∧ P.Linked
  | .layer j i => c = .two ∧ j ∈ P.dealers ∧ ∃ k < P.layers j, i.val + 1 = parts (k + 1)
  | .leaves j => c = .two ∧ j ∈ P.dealers

/-- Rows of this kind take values in the subring `A`. -/
def Inside (c : G.Rg) (A : Subring (G.ring c).Λ) (s : G.S) : Prop :=
  ∀ ι, P.into s c = some ι → ι.factor ∈ A ∧ ∀ w ∈ (G.kind s).W, ι.emb w ∈ A

/-- The row of the line takes values in the subring `A`. -/
def Within (c : G.Rg) (A : Subring (G.ring c).Λ) : G.Line → Prop
  | .place p => P.Inside c A (G.sort p)
  | .claim n => P.Inside c A (G.claimSort n)
  | _ => A = ⊤
end Program
end Setting
open Setting

/-- **Plain programs meet the five rules on masks,** for each `C⁺` and the natural matching. -/
def PlainRules : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (P : G.Program) (L : G.Layout) gap, P.Shape X → P.Plain L →
  let M := P.natural L gap
  P.Splits M ∧ P.Ordered M ∧ P.Unread M ∧ P.Cancels M ∧ P.Apart M

/-- **The run follows the evaluation with no masks.** Take the hand with the same sources and no masks, and name the inputs of
`C⁺` by their values. At inputs and kept places the reply is then that of this run less its mask, and at all other places the
replies are equal. At a loose place both runs hold the named value, and the true reply is that of this run less the mask. Wires
that read no loose mask have the same values under `pr`. -/
def NoMasks : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (P : G.Program) (L : G.Layout), P.Shape X → P.Wired L →
  ∀ h x named r, P.Values h →
    let e := P.run h x named r
    let e₀ := P.run (P.unmasked L h) x (named + P.shift h) r
    (∀ p, (G.kind _).pr (P.masked p none (P.unmasked L h)) = 0) ∧ (∀ p, P.round p ≤ r → e p = e₀ p - P.shift h p) ∧
    (∀ p, P.Loose p → P.round p ≤ r → e p = named p ∧ e₀ p = named p ∧
      P.truth h x e p = P.truth (P.unmasked L h) x e₀ p - (G.kind _).pr (P.masked p none h)) ∧
    ∀ (k : Kind G.H G.σ) (w : G.Wire k), ∀ r' ≤ r + 1, P.Until L r' w →
      k.pr (P.wire w none h (P.before r' e)) = k.pr (P.wire w none (P.unmasked L h) (P.before r' e₀))

/-- **In a wired program masks cancel for fixed sources,** also with covered places. -/
def WiredDrops : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (P : G.Program) (L : G.Layout) gap, P.Shape X → P.Wired L →
  P.Free (P.natural L gap) ∧ P.Drops (P.natural L gap)

/-- **Covered places** (the count in Lemma 2 (c)). Let a sealed program meet (W2) under `M`, whose rest is a function of the
known streams and the rest of `N`. If masks cancel for a fixed rest of `N`, they cancel under `M`. -/
def CoveredCancels : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (P : G.Program) (M N : G.Matching), P.Shape X → P.Sealed →
  P.Splits M → P.Ordered M → P.Unread M → P.Free N → P.Drops N →
  (∀ t a, N.rest (pick a t) = N.rest t → M.rest (pick a t) = M.rest t) → P.Cancels M

/-- **Distinct pairs separate.** In each ring, let the rows have distinct pairs and units as factors. -/
def PairsSeparate : Prop := ∀ (G : Setting) (P : G.Program),
  (∀ c l l', P.Lies c l → P.Lies c l' → P.pair l = P.pair l' → l = l') → (∀ c l, P.Lies c l → IsUnit (P.scale c l)) → P.Separates

/-- **Groups along a basis separate.** In each ring, let the rows of each group take values in a subring over which their
factors are independent. -/
def BasesSeparate : Prop := ∀ (G : Setting) (P : G.Program),
  (∀ c a, ∃ A : Subring (G.ring c).Λ, (∀ l, P.Lies c l → P.pair l = a → P.Within c A l) ∧
    LinearIndependent A fun l : {l // P.Lies c l ∧ P.pair l = a} => P.scale c l) → P.Separates

end SeedEngine
