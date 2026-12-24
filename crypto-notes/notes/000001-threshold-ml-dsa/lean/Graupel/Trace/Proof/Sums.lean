import Graupel.Trace.Statement.List.Calls
/-! # The digest with the test on sizes, in a form that the kernel runs

The state is the digest so far, or the modulus once a number has reached the modulus. -/
noncomputable section
namespace Graupel.Trace.Copy

def line (l : List ℕ) : ℕ → ℕ := l.rec id fun x _ rest h => force x fun x =>
  cond (Nat.blt x 170141183460469231731687303715884105727) (force (Nat.mod
    (Nat.add (Nat.add (Nat.mul h 608266787713357709119683992618861307) x) 2) 170141183460469231731687303715884105727) rest)
    170141183460469231731687303715884105727
def folded (l : List (List ℕ)) : ℕ → ℕ := l.rec id fun x _ rest h => force (line x (Nat.mod
  (Nat.add (Nat.mul h 608266787713357709119683992618861307) 1) 170141183460469231731687303715884105727)) fun y =>
    cond (Nat.blt y 170141183460469231731687303715884105727) (rest y) y
theorem force_eq {β : Type} (n : ℕ) (f : ℕ → β) : force n f = f n := by cases n <;> rfl
/-- The same two folds for each factor `a` and modulus `p`. -/
def lineOn (a p : ℕ) (l : List ℕ) : ℕ → ℕ := l.rec id fun x _ rest h => force x fun x =>
  cond (Nat.blt x p) (force (Nat.mod (Nat.add (Nat.add (Nat.mul h a) x) 2) p) rest) p
@[inherit_doc lineOn] def foldedOn (a p : ℕ) (l : List (List ℕ)) : ℕ → ℕ := l.rec id fun x _ rest h =>
  force (lineOn a p x (Nat.mod (Nat.add (Nat.mul h a) 1) p)) fun y => cond (Nat.blt y p) (rest y) y
theorem lineOn_eq {a p : ℕ} : ∀ l h, lineOn a p l h < p → lineOn a p l h = l.foldl (fun h x => (h * a + x + 2) % p) h ∧ ∀ x ∈ l, x < p
  | [], _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | x :: l, h, lt => by
    have e : lineOn a p (x :: l) h = cond (Nat.blt x p) (lineOn a p l ((h * a + x + 2) % p)) p := by
      refine (force_eq x fun x => cond (Nat.blt x p) (force (Nat.mod (Nat.add (Nat.add (Nat.mul h a) x) 2) p) (lineOn a p l)) p).trans ?_
      rw [force_eq]; rfl
    rw [e] at lt ⊢
    cases b : Nat.blt x p <;> rw [b] at lt
    · exact absurd lt (lt_irrefl _)
    · exact ⟨(lineOn_eq l _ lt).1, List.forall_mem_cons.2 ⟨Nat.blt_eq.mp b, (lineOn_eq l _ lt).2⟩⟩
theorem foldedOn_eq {a p : ℕ} : ∀ l h, foldedOn a p l h < p → foldedOn a p l h =
    l.foldl (fun h l => l.foldl (fun h x => (h * a + x + 2) % p) ((h * a + 1) % p)) h ∧ ∀ x ∈ l, ∀ y ∈ x, y < p
  | [], _, _ => ⟨rfl, fun _ h => nomatch h⟩
  | x :: l, h, lt => by
    obtain ⟨y, hy⟩ : ∃ y, y = lineOn a p x ((h * a + 1) % p) := ⟨_, rfl⟩
    have e : foldedOn a p (x :: l) h = cond (Nat.blt y p) (foldedOn a p l y) y := by
      show force _ (fun y => cond (Nat.blt y _) (foldedOn a p l y) y) = _
      rw [force_eq, hy]; rfl
    rw [e] at lt ⊢
    cases b : Nat.blt y p <;> rw [b] at lt
    · exact absurd (b.symm.trans (Nat.blt_eq.mpr (show y < _ from lt))) Bool.false_ne_true
    · have k := lineOn_eq x _ (hy ▸ Nat.blt_eq.mp b)
      exact ⟨(foldedOn_eq l _ lt).1.trans (congrArg (l.foldl _) (hy.trans k.1)), List.forall_mem_cons.2 ⟨k.2, (foldedOn_eq l _ lt).2⟩⟩
theorem factor : 608266787713357709119683992618861307 = 3 ^ 75 := by norm_num
theorem modulus : 170141183460469231731687303715884105727 = 2 ^ 127 - 1 := by norm_num
theorem line_eq : ∀ l h, line l h < 2 ^ 127 - 1 →
    line l h = l.foldl (fun h x => (h * 3 ^ 75 + x + 2) % (2 ^ 127 - 1)) h ∧ ∀ x ∈ l, x < 2 ^ 127 - 1 := by
  rw [show line = lineOn 608266787713357709119683992618861307 170141183460469231731687303715884105727 from rfl, factor, modulus]
  exact lineOn_eq
theorem folded_eq : ∀ l h, folded l h < 2 ^ 127 - 1 → folded l h =
    l.foldl (fun h l => l.foldl (fun h x => (h * 3 ^ 75 + x + 2) % (2 ^ 127 - 1)) ((h * 3 ^ 75 + 1) % (2 ^ 127 - 1))) h ∧
      ∀ x ∈ l, ∀ y ∈ x, y < 2 ^ 127 - 1 := by
  rw [show folded = foldedOn 608266787713357709119683992618861307 170141183460469231731687303715884105727 from rfl, factor, modulus]
  exact foldedOn_eq
theorem sums {l : List (List ℕ)} {D : ℕ} (h : folded l 0 = D ∧ D < 2 ^ 127 - 1) : Sums l D :=
  have k := folded_eq l 0 (h.1 ▸ h.2); ⟨k.1.symm.trans h.1, k.2⟩
end Graupel.Trace.Copy
