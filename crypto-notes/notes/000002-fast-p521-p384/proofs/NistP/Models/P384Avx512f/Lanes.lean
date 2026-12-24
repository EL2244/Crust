import NistP.Models.Common.Regs
import NistP.Models.Common.Chars
import NistP.Formulas.OverRep

/-!
# P-384 in eight lanes of double-precision floating point: what both cores share

Pairs of points as differences and sums, multiplications across lanes, trees of eight points.
-/
namespace NistP.Models.P384Avx512f
open NistP.Sched

section Model
variable {R : Type} [Add R] [Sub R] [Neg R] [Mul R] [IntCast R]

/-- Element `i` of a list of results. -/
def nth (l : List R) (i : Nat) : R := l.getD i ((0 : Int) : R)

/-- Two points as the differences and the negated sums of their coordinates. -/
def pairArgs (a b : R × R) : List R := [b.1 - a.1, -(a.1 + b.1), b.2 - a.2, -(a.2 + b.2)]

def eightArgs (e : Nat → R × R) : List R :=
  pairArgs (e 0) (e 1) ++ pairArgs (e 2) (e 3) ++ pairArgs (e 4) (e 5) ++ pairArgs (e 6) (e 7)

def prod2 (g : Nat → R) (i : Nat) : R := g (2 * i) * g (2 * i + 1)

/-- The product over all eight lanes. -/
def prodAll (g : Nat → R) : R := prod2 (prod2 (prod2 g)) 0

/-- The product over the lanes other than `l`. -/
def others (g : Nat → R) (l : Nat) : R :=
  g (l ^^^ 1) * (prod2 g (l / 2 ^^^ 1) * prod2 (prod2 g) (l / 4 ^^^ 1))

/-- A table lookup with a conditional negation. -/
def pick (tab : Nat → R × R) (x : Nat) (top : Sel) (low : List Sel) : R × R :=
  let e := tab (index x (top.eval x) low)
  (e.1, if top.eval x then e.2 else -e.2)

end Model

theorem mul_others {F : Type} [CommRing F] (g : ℕ → F) {l : ℕ} (hl : l < 8) : g l * others g l = prodAll g := by
  interval_cases l <;> simp only [others, prodAll, prod2, Nat.reduceXor, Nat.reduceDiv, Nat.reduceMul, Nat.reduceAdd] <;>
    ring

theorem prodAll_ne_zero {F : Type} [Field F] {g : ℕ → F} (h : ∀ l < 8, g l ≠ 0) : prodAll g ≠ 0 := by
  simp only [prodAll, prod2, Nat.reduceMul, Nat.reduceAdd, ne_eq, mul_eq_zero, not_or]
  exact ⟨⟨⟨h _ (by omega), h _ (by omega)⟩, h _ (by omega), h _ (by omega)⟩,
    ⟨h _ (by omega), h _ (by omega)⟩, h _ (by omega), h _ (by omega)⟩

theorem others_ne_zero {F : Type} [Field F] {g : ℕ → F} (h : ∀ l < 8, g l ≠ 0) {l : ℕ} (hl : l < 8) :
    others g l ≠ 0 := right_ne_zero_of_mul (mul_others g hl ▸ prodAll_ne_zero h)

theorem jac_neg {F : Type} [Field F] {a b X Y Z : F} {P : Pt a b} (h : Rep.jac P X Y Z) : Rep.jac (-P) X (-Y) Z := by
  obtain ⟨x, y, h, hZ, rfl, rfl⟩ := h
  exact ⟨x, -y, h.neg, hZ, rfl, by ring⟩

theorem jac_one_aff {F : Type} [Field F] {a b X Y : F} {P : Pt a b} : Rep.jac P X Y 1 ↔ Rep.aff P X Y :=
  ⟨fun ⟨x, y, h, _, hX, hY⟩ => ⟨x, y, h, by simpa using hX, by simpa using hY⟩,
    fun ⟨x, y, h, hX, hY⟩ => ⟨x, y, h, one_ne_zero, by simpa using hX, by simpa using hY⟩⟩

theorem pick_jac {F : Type} [Field F] [DecidableEq F] {a b f : F} {T : ℕ → ℕ → Pt a b} {tab : ℕ → F × F} {t x : ℕ}
    {top : Sel} {low : List Sel} (h : ∀ i < 2 ^ low.length, Rep.jac (T t i) (tab i).1 (tab i).2 f) :
    Rep.jac (Schedule.looked T x t top low) (pick tab x top low).1 (pick tab x top low).2 f := by
  have := h _ (index_lt x (top.eval x) low)
  unfold Schedule.looked pick
  split
  · simpa [*] using this
  · simpa [*] using jac_neg this

variable {G : Type} [AddCommGroup G]

/-- No addition in the tree `((0 + 1) + (2 + 3)) + ((4 + 5) + (6 + 7))` is exceptional. -/
structure Tree8 (E : ℕ → G) : Prop where
  o01 : AddOk (E 0) (E 1)
  o23 : AddOk (E 2) (E 3)
  o45 : AddOk (E 4) (E 5)
  o67 : AddOk (E 6) (E 7)
  lo : E 0 + E 1 ≠ E 2 + E 3
  lo' : E 0 + E 1 ≠ -E 2 - E 3
  hi : E 4 + E 5 ≠ E 6 + E 7
  hi' : E 4 + E 5 ≠ -E 6 - E 7
  top : AddOk (E 0 + E 1 + E 2 + E 3) (E 4 + E 5 + E 6 + E 7)

/-- The registers `b + 8 .. b + 14` add those from `b` on in a tree. -/
def IsTree (S : Schedule) (b : ℕ) : Prop :=
  ∀ i < 7, S.steps[b + 8 + i]? = some (.add (b + 2 * i) (b + 2 * i + 1))

instance (S b) : Decidable (IsTree S b) := by unfold IsTree; infer_instance

theorem tree_spec {S : Schedule} {T : ℕ → ℕ → G} {x b : ℕ} (hs : S.Safe T x) (h : IsTree S b) :
    let E := fun i => S.reg T x (b + i)
    Tree8 E ∧ S.reg T x (b + 14) = E 0 + E 1 + E 2 + E 3 + (E 4 + E 5 + E 6 + E 7) := by
  have s := fun i hi => Schedule.reg_add hs (h i hi) (by omega) (by omega)
  obtain ⟨e0, o0⟩ := s 0 (by omega)
  obtain ⟨e1, o1⟩ := s 1 (by omega)
  obtain ⟨e2, o2⟩ := s 2 (by omega)
  obtain ⟨e3, o3⟩ := s 3 (by omega)
  obtain ⟨e4, o4⟩ := s 4 (by omega)
  obtain ⟨e5, o5⟩ := s 5 (by omega)
  obtain ⟨e6, o6⟩ := s 6 (by omega)
  simp only [Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at *
  rw [e4, e5] at e6 o6
  rw [e0, e1, e2, e3] at e6 o6
  rw [e0, e1] at o4
  rw [e2, e3] at o5
  exact ⟨⟨o0, o1, o2, o3, o4.ne, by simpa only [neg_add'] using o4.ne_neg, o5.ne,
    by simpa only [neg_add'] using o5.ne_neg, by simpa only [add_assoc] using o6⟩, by simpa only [add_assoc] using e6⟩

end NistP.Models.P384Avx512f
