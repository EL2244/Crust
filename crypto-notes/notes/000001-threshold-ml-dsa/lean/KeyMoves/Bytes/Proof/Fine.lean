import KeyMoves.Bytes.Proof.TrForm
import KeyMoves.Proof.Base

/-! # One fixed table of terms: books with no accident, and readings that stay -/
noncomputable section
namespace KeyMoves.Bytes
open Finset Function Common Classical
variable {T : Sorts} {F : Frame T}

/-- The result of a program on fixed answers. It is meant for programs that draw nothing. -/
def solve {Z α : Type} {V : Z → Type} (ω : (z : Z) → V z) : Prog Z V α → α
  | .ret a => a
  | .draw p k => solve ω (k p.support_nonempty.choose)
  | .ask z k => solve ω (k (ω z))

instance : Preorder (Book F) where
  le b b' := (∀ σ r, b.got σ = some r → b'.got σ = some r) ∧ b.sealed ⊆ b'.sealed
  le_refl _ := ⟨fun _ _ h => h, List.Subset.refl _⟩
  le_trans _ _ _ h h' := ⟨fun σ r e => h'.1 σ r (h.1 σ r e), List.Subset.trans h.2 h'.2⟩

/-- The keys, the table, and the strings that were not found or were guessed. -/
structure Case (F : Frame T) extends Scene F where
  ω : (z : Spot T) → Spot.Val F z
  (miss lost : List ℕ)
  guess : List (Key (On T) × ℕ)
namespace Case
variable (X : Case F)
abbrev G : Scene F := X.toScene
def raw (σ : Term T) : Raw F := X.ω (.inr σ)
def t (z : Pos (On T)) : Val (On T) := X.ω (.inl z)
/-- The string of a term, and of a key. -/
def str (σ : Term T) : ℕ := (X.G.shown σ (X.raw σ)).getD (X.raw σ).str
def bits : Key (On T) → ℕ | .own s => s | k => X.str (.key k)
def value : Spot T → Val (On T) | .inl z => X.t z | .inr σ => (X.raw σ).val
/-- The case with the logs of a desk. -/
def noting (e : Desk F) : Case F := { X with miss := e.miss, lost := e.lost, guess := e.guess }
/-- The logs of the desk are among those of the case. -/
def Notes (e : Desk F) : Prop := e.miss ⊆ X.miss ∧ e.lost ⊆ X.lost ∧ e.guess ⊆ X.guess

/-- No accident: no two terms or run keys have one string, no string that was missed belongs to a term, and no secret of a slot was guessed. -/
structure Good (b : Book F) : Prop where
  one : ∀ σ σ' s, b.Shows X.G σ s → b.Shows X.G σ' s → σ = σ'
  miss : ∀ s ∈ X.miss, ∀ σ, ¬ b.Shows X.G σ s
  sums : ∀ x y x' y' s, b.Sums X.G x y s → b.Sums X.G x' y' s → x = x' ∧ y = y'
  lost : ∀ s ∈ X.lost, ∀ x y, ¬ b.Sums X.G x y s
  guess : ∀ y ∈ X.guess, F.suite.secretBits (X.raw (.sec y.1)).secret ≠ y.2
/-- The forms of terms in a book. -/
def Shaped (b : Book F) : Term T → Prop
  | .key k => Made k
  | .nonce p _ => p < F.n
  | .half _ k .. | .mark _ _ k | .print _ _ _ k | .seal k => Simple k
  | .cell k c => Simple k ∧ (k, c) ∉ b.sealed
  | .cover k i x => Simple k ∧ ¬ b.Has (.pad k i) ∧ (∀ x', b.Has (.cover k i x') → x' = x) ∧ X.bits x < 2 ^ F.bits ∧
    Simple x ∧ (Made x → b.Has (.key x))
  | .cap k => (∃ p K j n, k = .kept p (X.G.com K) j n) ∧ (X.G.IsSlot k → b.Has (.sec k))
  | .spare _ | .sig .. => False
  | _ => True
structure Fit (b : Book F) : Prop where
  got : ∀ σ r, b.got σ = some r → r = X.raw σ
  shape : ∀ σ, b.Has σ → X.Shaped b σ
  sealed : ∀ y ∈ b.sealed, b.Has (.seal y.1) ∧ ∀ y' ∈ b.sealed, y'.1 = y.1 → y' = y
structure Fine (b : Book F) : Prop extends X.Good b, X.Fit b
/-- The reading `φ` gives `a` in each later book. -/
def Stays {α : Type} (b : Book F) (φ : Book F → α) (a : α) : Prop := ∀ b', b ≤ b' → X.Fine b' → φ b' = a

variable {X} {b b' : Book F} {α : Type} {φ : Book F → α} {a : α}
theorem Stays.up (h : X.Stays b φ a) (le : b ≤ b' := by order) : X.Stays b' φ a := fun c l f => h c (le.trans l) f
theorem _root_.KeyMoves.Bytes.Book.Shows.up {G : Scene F} {σ s} (h : b.Shows G σ s) (le : b ≤ b') : b'.Shows G σ s :=
  let ⟨r, m, e⟩ := h; ⟨r, le.1 σ r m, e⟩
theorem _root_.KeyMoves.Bytes.Book.Sums.up {G : Scene F} {x y s} (h : b.Sums G x y s) (le : b ≤ b') : b'.Sums G x y s :=
  let ⟨m, u, v, a, c, e⟩ := h; ⟨m, u, v, a.up le, c.up le, e⟩
theorem Good.down (h : X.Good b') (le : b ≤ b') : X.Good b :=
  ⟨fun σ σ' s a c => h.one σ σ' s (a.up le) (c.up le), fun s m σ a => h.miss s m σ (a.up le),
    fun x y x' y' s a c => h.sums x y x' y' s (a.up le) (c.up le), fun s m x y a => h.lost s m x y (a.up le), h.guess⟩
theorem _root_.KeyMoves.Bytes.Book.Has.up {σ} (h : b.Has σ) (le : b ≤ b' := by order) : b'.Has σ := by
  obtain ⟨r, e⟩ := Option.isSome_iff_exists.1 h
  exact Option.isSome_iff_exists.2 ⟨r, le.1 σ r e⟩
theorem Good.less {e e' : Desk F} (h : (X.noting e').Good b) (n : (X.noting e').Notes e) : (X.noting e).Good b :=
  ⟨h.one, fun s m => h.miss s (n.1 m), h.sums, fun s m => h.lost s (n.2.1 m), fun y m => h.guess y (n.2.2 m)⟩
theorem Fit.noting {e : Desk F} : (X.noting e).Fit b ↔ X.Fit b :=
  ⟨fun h => ⟨h.got, fun σ m => by have := h.shape σ m; cases σ <;> exact this, h.sealed⟩,
    fun h => ⟨h.got, fun σ m => by have := h.shape σ m; cases σ <;> exact this, h.sealed⟩⟩
/-- More logs leave fewer books with no accident. -/
theorem Stays.more {e e' : Desk F} (h : (X.noting e).Stays b φ a) (n : (X.noting e').Notes e) : (X.noting e').Stays b φ a :=
  fun c l f => h c l ⟨f.toGood.less n, Fit.noting.2 (Fit.noting.1 f.toFit)⟩

variable (X)
/-- What the namer holds agrees with its book. -/
structure Wf (u : Store F) : Prop where
  fit : X.Fit u.book
  named : ∀ σ, u.book.Has σ ↔ σ ∈ u.named
  strs : ∀ o a, u.strs o = some a → ∃ σ, X.Stays u.book (·.term X.G o) σ ∧ u.book.Has σ ∧
    a = flip (X.raw σ).str (match σ with | .cover _ _ x => X.bits x | _ => 0)
  terms : ∀ σ, u.book.Has σ → match σ with
    | .cap k => (∃ p K j n, k = .kept p (X.G.com K) j n ∧ (u.coins (p, K, j, n)).isSome) ∨ ∃ x, u.links x = some ((X.G.capsule k (X.raw σ)).1, (X.raw (.sec k)).secret)
        ∧ ∃ K j, k = .kept x.1 K j x.2.1 ∧ X.G.host K j = some x.host.val
    | .sec k => u.book.Has (.cap k)
    | .priv z => (u.vals z).isSome
    | σ => ∃ o, (u.strs o).isSome ∧ X.Stays u.book (·.term X.G o) σ
  vals : ∀ z a, u.vals z = some a → ∃ y, X.Stays u.book (·.spot X.G z) y ∧ a = X.value y ∧ ∀ σ, y = .inr σ → u.book.Has σ
  seen : ∀ y ∈ u.seen, ∃ z, (u.vals z).isSome ∧ X.Stays u.book (·.spot X.G z) (.inl y)
  coins : ∀ p K j n a, u.coins (p, K, j, n) = some a → let k := Key.kept p (X.G.com K) j n; u.book.Has (.cap k) ∧ a = (X.raw (.cap k)).coins ∧ ¬ X.G.IsSlot k
  links : ∀ x a, u.links x = some a → ∃ K j, let k := Key.kept x.1 K j x.2.1
    X.G.host K j = some x.host.val ∧ u.book.Has (.cap k) ∧ a = ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)
/-- A later store, whose new terms meet `S`. -/
structure Grows (S : Term T → Prop) (u u' : Store F) : Prop where
  le : u.book ≤ u'.book
  new : ∀ σ, u'.book.Has σ → u.book.Has σ ∨ S σ
  mode : u'.mode = u.mode
  links : ∀ x a, u.links x = some a → u'.links x = some a
  newLinks : ∀ x a, u'.links x = some a → u.links x = some a ∨ let k := u.mode.toward x
    S (.cap k) ∧ u'.book.Has (.cap k) ∧ a = ((X.G.capsule k (X.raw (.cap k))).1, (X.raw (.sec k)).secret)
  newCaps : ∀ k, u'.book.Has (.cap k) → u.book.Has (.cap k) ∨ ¬ X.G.IsSlot k ∨ ∃ x, k = u.mode.toward x ∧ (u'.links x).isSome
  sealed : ∀ y ∈ u'.book.sealed, y ∈ u.book.sealed ∨ u.mode.sealing = true ∧ S (.seal y.1)
/-- Code on bytes, run by the namer. -/
def run {α : Type} (c : Code F α) (u : Store F) : Option α × Store F := solve X.ω (c.run.serve (Store.answer X.G) u)
/-- The code and the result `o` on symbols refuse together, or their results meet `R`. A refusal signs nothing. -/
def Ends {α β : Type} (S : Term T → Prop) (u : Store F) (c : Code F α) (o : Option β) (R : Store F → α → β → Prop) : Prop :=
  X.Wf u → X.Good (X.run c u).2.book → X.Wf (X.run c u).2 ∧ X.Grows S u (X.run c u).2 ∧ match (X.run c u).1, o with
    | none, none => (X.run c u).2.signed = u.signed
    | some a, some b => R (X.run c u).2 a b
    | _, _ => False
/-- The same for code that signs nothing. -/
def Sim {α β : Type} (S : Term T → Prop) (u : Store F) (c : Code F α) (o : Option β) (R : Store F → α → β → Prop) : Prop :=
  X.Ends S u c o fun u' a b => u'.signed = u.signed ∧ R u' a b
end Case

end KeyMoves.Bytes
