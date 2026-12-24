import Refine.Yedoma.Statement.Basics
import ExactSeeds.Statement.Lines
/-! # What the binary circuits ask of a program

The circuits of sections 3 and 4 of specs/yedoma.md are steps over any program on vectors of bits. `Tracks` joins such a program to an instance of the
code's trait, and `Clear` says what its vectors hold on true replies. -/
noncomputable section
namespace Refine.Yedoma
open Aeneas Aeneas.Std Aeneas.Std.WP Rust yedoma Classical
open _root_.ExactSeeds.Lines (Bit)

/-- One side of a dot: entry (i, b) is entry start + i row + b step of the vector. -/
structure Side (W : Type) where (wire : W) (start row step : ℤ)
/-- The lanes of an entry, the rows, the columns and the terms of a dot. -/
structure Sizes where (outer rows cols inner : ℕ)
/-- What a dot adds to the size of a program. -/
def Sizes.price (z : Sizes) : ℕ := 3 * (z.rows * z.cols * z.outer) + (max z.rows z.cols + 1) * (z.inner * z.outer)
/-- A run of lanes: a vector, its first lane and a count. -/
abbrev Run (W : Type) := W × ℕ × ℕ

/-- The calls on a program with vectors W and public vectors S. -/
structure Gates (σ W S : Type) where
  (count ready : W → σ → Option ℕ)
  xor : W → W → Does σ W
  not : W → Does σ W
  and : W → S → Does σ W
  zeros : ℕ → Does σ W
  concat : List (Run W) → Does σ W
  (keep keepTop : List (W × W) → Option W → Does σ W)
  dot : Side W → Side W → Sizes → Does σ W
  «open» : W → ℕ → Does σ S

variable {C σ W S : Type}
def Side.of (x : gates.Side W) : Side W := ⟨x.wire, x.start.val, x.row.val, x.step.val⟩
def Sizes.of (x : gates.Sizes) : Sizes := ⟨x.outer.val, x.rows.val, x.cols.val, x.inner.val⟩
def runs (l : List (W × Usize × Usize)) : List (Run W) := l.map fun x => (x.1, x.2.1.val, x.2.2.val)
/-- The numbers of a dot lie within the engine's bounds. -/
def Bounded (a b : Side W) (z : Sizes) : Prop :=
  (∀ x ∈ [z.outer, z.rows, z.cols, z.inner], 0 < x ∧ x ≤ 2 ^ 20) ∧ z.rows * z.cols * z.outer < lanes ∧ z.inner * z.outer < lanes ∧
    ∀ x ∈ [a.start, a.row, a.step, b.start, b.row, b.step], |x| ≤ 2 ^ 20

/-- The instance I of the trait does what G does, on states that stand in R. A call of G returns on numbers under the caps only. -/
structure Tracks (I : gates.Gates C W S) (G : Gates σ W S) (R : C → σ → Prop) : Prop where
  copy : ∀ w, I.coremarkerCopyInst.cloneInst.clone w = .ok w
  count : ∀ c s w, R c s → Tells (I.count c w) (G.count w s) fun k n => k.val = n ∧ n < lanes
  ready : ∀ c s w, R c s → Tells (I.ready c w) (G.ready w s) fun k n => k.val = n
  xor : ∀ c s a b, R c s → Follows (I.xor c a b) (G.xor a b s) Eq R
  not : ∀ c s a, R c s → Follows (I.not c a) (G.not a s) Eq R
  and : ∀ c s a p, R c s → Follows (I.and c a p) (G.and a p s) Eq R
  zeros : ∀ c s (n : Usize), R c s → Follows (I.zeros c n) (G.zeros n.val s) Eq R
  concat : ∀ c s (l : Slice _), R c s → Follows (I.concat c l) (G.concat (runs l.val) s) Eq R
  keep : ∀ c s (l : alloc.vec.Vec _) a, R c s → Follows (I.keep c l a) (G.keep l.val a s) Eq R
  keepTop : ∀ c s (l : alloc.vec.Vec _) a, R c s → Follows (I.keep_top c l a) (G.keepTop l.val a s) Eq R
  dot : ∀ c s a b z, R c s → Follows (I.dot c a b z) (G.dot (.of a) (.of b) (.of z) s) Eq R
  «open» : ∀ c s a (r : Usize), R c s → Follows (I.open c a r) (G.open a r.val s) Eq R
  small : ∀ s, (∀ n, G.zeros n s ≠ none → n < lanes) ∧
    (∀ l, G.concat l s ≠ none → l.length < lanes ∧ ∀ x ∈ l, x.2.1 < lanes ∧ x.2.2 < lanes) ∧
    (∀ a b z, G.dot a b z s ≠ none → Bounded a b z)

/-! ## Values -/
section Values
variable {R : Type} [CommRing R] (v : W → ℕ → R)
/-- Lane l of some runs, one after another, and zero past their end. -/
def joined : List (Run W) → ℕ → R
  | [], _ => 0
  | x :: rest, l => if l < x.2.2 then v x.1 (x.2.1 + l) else joined rest (l - x.2.2)
/-- Lane l of a sum of products and a linear part. -/
def formAt (products : List (W × W)) (linear : Option W) (l : ℕ) : R :=
  (products.map fun p => v p.1 l * v p.2 l).sum + linear.elim 0 (v · l)
/-- Lane o of entry (i, b) of a side whose vector has n lanes, or zero if it has no such entry. -/
def Side.at (x : Side W) (n outer i b o : ℕ) : R :=
  let k := x.start + i * x.row + b * x.step
  if 0 ≤ k ∧ k < n / outer then v x.wire (k.toNat * outer + o) else 0
/-- Lane (r cols + c) outer + o of a dot on vectors with m and n lanes. -/
def dotAt (a b : Side W) (z : Sizes) (m n l : ℕ) : R :=
  ∑ i ∈ Finset.range z.inner,
    a.at v m z.outer (l / z.outer / z.cols) i (l % z.outer) * b.at v n z.outer (l / z.outer % z.cols) i (l % z.outer)
end Values

/-- A reading of G in the clear. A world u lists the vectors made so far with their lanes, and has room for calls up to a total price. It *agrees*
if the values val and shown meet the rule of each call so far, as they do on true replies. -/
structure Reading (σ W S : Type) where
  World : Type
  Holds : σ → World → Prop
  Has : World → W → ℕ → Prop
  Shows : World → S → ℕ → Prop
  room : World → ℕ
  Agrees : World → Prop
  val : W → ℕ → Bit
  shown : S → ℕ → Bit
  /-- What else grows with a world, as the program needs it. It is reflexive and transitive. -/
  Keeps : World → World → Prop
  /-- The lanes on which keepTop may run, and its results so far. -/
  Tops : World → ℕ → Prop
  tops : World → List W
namespace Reading
variable (V : Reading σ W S)
/-- u' follows u after calls with a total price of at most k, among which keepTop gave t. -/
def Later (k : ℕ) (t : List W) (u u' : V.World) : Prop :=
  V.room u ≤ V.room u' + k ∧ V.tops u' = V.tops u ++ t ∧ V.Keeps u u' ∧ (V.Agrees u' → V.Agrees u) ∧
  (∀ w n, V.Has u w n → V.Has u' w n) ∧ (∀ p n, V.Shows u p n → V.Shows u' p n) ∧ ∀ n, V.Tops u n → V.Tops u' n
/-- With room for the price k, the step x returns from the world u, in a later world in which post holds. -/
def Gives {α : Type} (k : ℕ) (u : V.World) (x : Does σ α) (post : α → V.World → Prop) (t : α → List W := fun _ => []) : Prop :=
  ∀ s, V.Holds s u → k ≤ V.room u → ∃ a s' u', x s = some (a, s') ∧ V.Holds s' u' ∧ V.Later k (t a) u u' ∧ post a u'
/-- w has n lanes, and holds f on them if the world agrees. -/
def Is (u : V.World) (w : W) (n : ℕ) (f : ℕ → Bit) : Prop := V.Has u w n ∧ (V.Agrees u → ∀ l < n, V.val w l = f l)
def Opens (u : V.World) (p : S) (n : ℕ) (f : ℕ → Bit) : Prop := V.Shows u p n ∧ (V.Agrees u → ∀ l < n, V.shown p l = f l)
/-- All vectors of a form have n lanes, and it has one to 255 products. -/
def Formed (u : V.World) (products : List (W × W)) (linear : Option W) (n : ℕ) : Prop :=
  products ≠ [] ∧ products.length < 256 ∧ (∀ p ∈ products, V.Has u p.1 n ∧ V.Has u p.2 n) ∧ ∀ a ∈ linear, V.Has u a n
end Reading

/-- Worlds follow each other, and G reads the lanes of a vector. -/
structure Chain (G : Gates σ W S) (V : Reading σ W S) : Prop where
  refl : ∀ u, V.Keeps u u
  trans : ∀ u u' u'', V.Keeps u u' → V.Keeps u' u'' → V.Keeps u u''
  count : ∀ s u w n, V.Holds s u → V.Has u w n → G.count w s = some n ∧ n < lanes ∧ G.ready w s ≠ none
/-- Each call of G returns on vectors that fit, and its result holds what the call says. A call has the price 64, and one that sends has a
price for its lanes too. Rounds are left open. -/
structure Clear (G : Gates σ W S) (V : Reading σ W S) : Prop extends Chain G V where
  xor : ∀ u a b n, V.Has u a n → V.Has u b n → V.Gives 64 u (G.xor a b) fun w u' => V.Is u' w n (V.val a + V.val b)
  not : ∀ u a n, V.Has u a n → V.Gives 64 u (G.not a) fun w u' => V.Is u' w n (1 + V.val a)
  and : ∀ u a p n, V.Has u a n → V.Shows u p n → V.Gives 64 u (G.and a p) fun w u' => V.Is u' w n (V.val a * V.shown p)
  zeros : ∀ u n, n < lanes → V.Gives 64 u (G.zeros n) fun w u' => V.Is u' w n 0
  concat : ∀ u l, l.length < lanes → (l.map (·.2.2)).sum < lanes → (∀ x ∈ l, ∃ n, V.Has u x.1 n ∧ x.2.1 + x.2.2 ≤ n) →
    V.Gives 64 u (G.concat l) fun w u' => V.Is u' w (l.map (·.2.2)).sum (joined V.val l)
  keep : ∀ u l a n, V.Formed u l a n → V.Gives (64 + ((l.length + 1) * (n + 1) + n / 64)) u (G.keep l a) fun w u' => V.Is u' w n (formAt V.val l a)
  keepTop : ∀ u l a n, V.Formed u l a n → l.length = 1 → V.Tops u n →
    V.Gives (4 * n + 2 ^ 13) u (G.keepTop l a) (fun w u' => V.Is u' w n (formAt V.val l a)) ([·])
  dot : ∀ u a b z m n, V.Has u a.wire m → V.Has u b.wire n → z.outer ∣ m → z.outer ∣ n → Bounded a b z → z.cols ≤ 256 →
    V.Gives (64 + z.price) u (G.dot a b z) fun w u' => V.Is u' w (z.rows * z.cols * z.outer) (dotAt V.val a b z m n)
  «open» : ∀ u a n, V.Has u a n → V.Gives (64 + (2 * (n + 1) + n / 64)) u (G.open a 0) fun p u' => V.Opens u' p n (V.val a)

end Refine.Yedoma
