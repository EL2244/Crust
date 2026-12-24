import Mathlib.NumberTheory.LegendreSymbol.JacobiSymbol
import NistP.Inversion.Matrix
import NistP.Inversion.SymbolDefs

/-!
# The Jacobi symbol through divsteps

`J(g | |f|)` changes by an explicit sign in every step of a rule that subtracts on an exchange
(the half-delta rule and the original rule of Bernstein and Yang are such).  Tracking the symbol
through a binary gcd goes back to Shallit and Sorenson, *A binary algorithm for the Jacobi symbol*
(SIGSAM Bulletin, 1993); for divsteps see M. Hamburg,
*Computing the Jacobi symbol using Bernstein-Yang* (ePrint 2021/1271), and Aranha, Hvass, Spitters and
Tibouchi, *Faster constant-time evaluation of the Kronecker symbol with application to elliptic curve
hashing* (ePrint 2023/1261), who verify it formally.  No coprimality is needed:
with a common factor both sides are 0.
-/
namespace NistP.Inversion

open scoped NumberTheorySymbols

@[simp] theorem pm_false : pm false = 1 := rfl
@[simp] theorem pm_true : pm true = -1 := rfl
theorem pm_xor (a b : Bool) : pm (a ^^ b) = pm a * pm b := by cases a <;> cases b <;> simp
theorem pm_mul_self (a : Bool) : pm a * pm a = 1 := by cases a <;> simp

theorem bitOf_one (x : Int) : bitOf x 1 = decide (x % 4 = 2 ∨ x % 4 = 3) := by
  unfold bitOf; rw [Bool.eq_iff_iff]; simp; omega

theorem bitOf_two (x : Int) : bitOf x 2 = decide (4 ≤ x % 8) := by
  unfold bitOf; rw [Bool.eq_iff_iff]; simp; omega

theorem phi_eq {f : Int} (h : f % 2 = 1) :
    phi f = decide (¬(f.natAbs % 8 = 1 ∨ f.natAbs % 8 = 7)) := by
  unfold phi; rw [bitOf_one, bitOf_two]
  by_cases a : f % 4 = 2 ∨ f % 4 = 3 <;> by_cases b : 4 ≤ f % 8 <;>
    simp only [a, b, decide_true, decide_false, Bool.xor_false, Bool.xor_true, Bool.not_true,
      Bool.not_false, true_eq_decide_iff, false_eq_decide_iff] <;> omega

theorem psi_eq {f : Int} (h : f % 2 = 1) : psi f = decide (f.natAbs % 4 = 3) := by
  unfold psi isNeg; rw [bitOf_one]
  by_cases a : f % 4 = 2 ∨ f % 4 = 3 <;> by_cases b : f < 0 <;>
    simp only [a, b, decide_true, decide_false, Bool.xor_false, Bool.xor_true, Bool.not_true,
      Bool.not_false, true_eq_decide_iff, false_eq_decide_iff] <;> omega

private theorem odd_natAbs {f : Int} (h : f % 2 = 1) : Odd f.natAbs := Nat.odd_iff.2 (by omega)

/-- The second supplement, for odd `f` of either sign. -/
theorem jacobi_two {f : Int} (h : f % 2 = 1) : J(2 | f.natAbs) = pm (phi f) := by
  rw [jacobiSym.at_two (odd_natAbs h), ZMod.χ₈_nat_eq_if_mod_eight, phi_eq h,
    ite_eq_right (by omega)]
  split_ifs with c <;> simp [c]

/-- The first supplement, for odd `f` of either sign. -/
theorem jacobi_neg {f : Int} (h : f % 2 = 1) (g : Int) :
    J(-g | f.natAbs) = pm (psi f) * J(g | f.natAbs) := by
  rw [jacobiSym.neg _ (odd_natAbs h), ZMod.χ₄_nat_eq_if_mod_four, psi_eq h,
    ite_eq_right (by omega)]
  split_ifs with c
  · rw [decide_eq_false (by omega)]; simp
  · rw [decide_eq_true (by omega)]; simp

theorem jacobi_natAbs {f : Int} (h : f % 2 = 1) (g : Int) :
    J(g | f.natAbs) = pm (isNeg g && psi f) * J((g.natAbs : Int) | f.natAbs) := by
  unfold isNeg
  by_cases c : g < 0
  · rw [show g = -(g.natAbs : Int) by omega, jacobi_neg h]; simp [show g ≠ 0 by omega]
  · rw [show (g.natAbs : Int) = g by omega]; simp [c]

/-- Quadratic reciprocity for odd integers of any signs. -/
theorem jacobi_recip {f g : Int} (hf : f % 2 = 1) (hg : g % 2 = 1) :
    J(g | f.natAbs) =
      pm ((bitOf f 1 && bitOf g 1) ^^ (isNeg f && isNeg g)) * J(f | g.natAbs) := by
  have q : J((g.natAbs : Int) | f.natAbs) = pm (psi f && psi g) * J((f.natAbs : Int) | g.natAbs) := by
    rw [← jacobiSym.quadratic_reciprocity_if (a := g.natAbs) (b := f.natAbs) (by omega) (by omega),
      psi_eq hf, psi_eq hg]
    by_cases a : f.natAbs % 4 = 3 <;> by_cases b : g.natAbs % 4 = 3 <;> simp [a, b]
  rw [jacobi_natAbs hf, jacobi_natAbs hg, q]
  unfold psi
  cases bitOf f 1 <;> cases bitOf g 1 <;> cases isNeg f <;> cases isNeg g <;> simp

private theorem jacobi_add_mul (f g c : Int) : J(g + c * f | f.natAbs) = J(g | f.natAbs) := by
  apply jacobiSym.mod_left'
  exact Int.emod_eq_emod_iff_emod_sub_eq_zero.2 (Int.emod_eq_zero_of_dvd (by
    rw [add_sub_cancel_left]; exact (Int.natAbs_dvd.2 dvd_rfl).mul_left c))

/-- STATUS: One divstep (of a kind that subtracts on an exchange, `f` odd) changes the Jacobi
symbol `(g / |f|)` by `(-1)^t`, where `t` is read from bits 1, 2 and the signs of `f` and `f'`. -/
theorem jacobi_step (k : Kind) (hk : k.swapAdd = false) (s : State) (h : s.f % 2 = 1) :
    J(s.g | s.f.natAbs) =
      pm (stepTerm s.f (step k s).f) * J((step k s).g | (step k s).f.natAbs) := by
  have same : ∀ f : Int, stepTerm f f = phi f := by
    intro f; simp [stepTerm, lowTerm, rise]
  rcases step_cases k s h with ⟨-, -, b, c⟩ | ⟨a, -, -, b, c⟩ | ⟨-, -, -, b, c⟩
  · rw [b, same, ← jacobi_two h, ← jacobiSym.mul_left, c]
  · rw [hk] at c
    have e : J(2 * (step k s).g | s.g.natAbs) = J(-s.f | s.g.natAbs) := by
      rw [c, ← jacobi_add_mul s.g (-s.f) 1]; congr 1; simp [sign]; ring
    rw [jacobiSym.mul_left, jacobi_two a, jacobi_neg a] at e
    have e' : J(s.f | s.g.natAbs) = pm (psi s.g) * pm (phi s.g) * J((step k s).g | s.g.natAbs) := by
      rw [mul_assoc, e, ← mul_assoc, pm_mul_self, one_mul]
    rw [b, jacobi_recip h a, e']
    unfold stepTerm lowTerm rise psi
    cases phi s.g <;> cases bitOf s.f 1 <;> cases bitOf s.g 1 <;> cases isNeg s.f <;>
      cases isNeg s.g <;> simp
  · rw [b, same, ← jacobi_two h, ← jacobiSym.mul_left, c, jacobi_add_mul]

/-- A rule that always subtracts on an exchange. -/
def Rule.Subtracts (r : Rule) : Prop := ∀ k, (r k).swapAdd = false

theorem Rule.Subtracts.drop {r : Rule} (h : r.Subtracts) (m : Nat) : (r.drop m).Subtracts :=
  fun _ => h _

theorem halfDelta_subtracts : halfDelta.Subtracts := fun _ => rfl
theorem oneDelta_subtracts : oneDelta.Subtracts := fun _ => rfl

/-- `n` steps change the symbol by `(-1)^T`, `T` the sum of the steps' exponents. -/
theorem jacobi_run {r : Rule} (hr : r.Subtracts) (s : State) (h : s.f % 2 = 1) (n : Nat) :
    J(s.g | s.f.natAbs) =
      pm (symbolSum r s n) * J((run r s n).g | (run r s n).f.natAbs) := by
  induction n with
  | zero => simp [symbolSum, xorSum]
  | succ n ih =>
    rw [ih, jacobi_step (r n) (hr n) _ (run_odd r s h n), ← mul_assoc, ← pm_xor]; rfl

/-- STATUS: For a rule that subtracts on an exchange (half-delta, original; not period three)
and odd `f`: if `f = ±1` after `n` steps, the Jacobi symbol `(g / |f|)` of the inputs is `(-1)^T`
with `T` the sum of the steps' exponents. -/
theorem jacobi_of_unit {r : Rule} (hr : r.Subtracts) (s : State) (h : s.f % 2 = 1) (n : Nat)
    (hu : (run r s n).f = 1 ∨ (run r s n).f = -1) :
    J(s.g | s.f.natAbs) = pm (symbolSum r s n) := by
  rw [jacobi_run hr s h n, show (run r s n).f.natAbs = 1 by omega, jacobiSym.one_right, mul_one]

/-- The symbol read as a statement about squares. -/
theorem isSquare_iff_of_pm {p : Nat} [Fact p.Prime] {x : Int} {T : Bool} (h : J(x | p) = pm T) :
    IsSquare (x : ZMod p) ↔ T = false := by
  rw [← jacobiSym.legendreSym.to_jacobiSym] at h
  cases T
  · have h0 : (x : ZMod p) ≠ 0 := by
      intro c; rw [(legendreSym.eq_zero_iff p x).2 c] at h; simp at h
    simpa using (legendreSym.eq_one_iff p h0).1 h
  · simpa using (legendreSym.eq_neg_one_iff p).1 h

/-- STATUS: For a rule that subtracts on an exchange (half-delta, original; not period three)
and an odd prime `p`: steps from `(p, x)` that end with `f = ±1` decide whether `x` is a
square modulo `p`: it is one exactly when the sum `T` is even. -/
theorem isSquare_iff_symbolSum {r : Rule} (hr : r.Subtracts) (p : Nat) [Fact p.Prime]
    (hp : p % 2 = 1) (x : Int) (n : Nat)
    (hu : (run r (start p x) n).f = 1 ∨ (run r (start p x) n).f = -1) :
    IsSquare (x : ZMod p) ↔ symbolSum r (start p x) n = false :=
  isSquare_iff_of_pm (by
    simpa [start] using jacobi_of_unit hr (start p x) (by simp only [start]; omega) n hu)

-- 5 is a square modulo 11 and 7 is not.
example : symbolSum halfDelta (start 11 5) 9 = false ∧ symbolSum halfDelta (start 11 7) 9 = true ∧
    (run halfDelta (start 11 5) 9).f.natAbs = 1 ∧ (run halfDelta (start 11 7) 9).f.natAbs = 1 := by
  decide

/-! ## Positive divsteps -/

/-- One allowed operation keeps `f` odd and `(-1)^jac (g / f)`. -/
theorem PosOp.invariant (o : PosOp) (s : PosState) (h : s.f % 2 = 1) (ok : o.ok s = true) :
    (o.apply s).f % 2 = 1 ∧
      pm (o.apply s).jac * J(((o.apply s).g : Int) | (o.apply s).f) = pm s.jac * J((s.g : Int) | s.f) := by
  have hb : ∀ (n j : Nat), n.testBit j = bitOf (n : Int) j := by
    intro n j
    rw [Nat.testBit_eq_decide_div_mod_eq, bitOf, Bool.eq_iff_iff]
    simp only [decide_eq_true_eq, beq_iff_eq]; norm_cast
  have hf : (s.f : Int) % 2 = 1 := by omega
  rcases o with z | _ | w
  · refine ⟨h, ?_⟩
    have e : (s.g : Int) = 2 ^ z * ((s.g / 2 ^ z : Nat) : Int) := by
      have : s.g % 2 ^ z = 0 := by simpa [PosOp.ok] using ok
      exact_mod_cast (Nat.mul_div_cancel' (Nat.dvd_of_mod_eq_zero this)).symm
    have two := jacobi_two hf
    rw [Int.natAbs_natCast] at two
    have pw : pm (phi s.f) ^ z = pm (z.testBit 0 && phi s.f) := by
      cases phi (s.f : Int)
      · simp
      · rcases Nat.even_or_odd z with c | c
        · simp [c.neg_one_pow, Nat.testBit_zero, Nat.even_iff.1 c]
        · simp [c.neg_one_pow, Nat.testBit_zero, Nat.odd_iff.1 c]
    conv_rhs => rw [e, jacobiSym.mul_left, jacobiSym.pow_left, two, pw]
    simp only [PosOp.apply, pm_xor, hb s.f, phi, mul_assoc]
  · have hg : s.g % 2 = 1 := by simpa [PosOp.ok] using ok
    refine ⟨hg, ?_⟩
    have q := jacobi_recip hf (g := s.g) (by omega)
    simp only [Int.natAbs_natCast] at q
    have n1 : isNeg (s.f : Int) = false := by simp [isNeg]
    simp only [PosOp.apply, pm_xor, hb, q, n1, mul_assoc, Bool.false_and, pm_false, one_mul]
  · refine ⟨h, ?_⟩
    have := jacobi_add_mul s.f s.g w
    simp only [Int.natAbs_natCast] at this
    simp only [PosOp.apply]; push_cast; rw [this]

/-- STATUS: Variable-time Jacobi symbol by positive divsteps (as in libsecp256k1's `jacobi64_maybe_var`): after any
allowed sequence of exact shifts, exchanges and additions from `(m, x)`, `m` odd, that ends with
`f = 1`, the symbol `(x / m)` is `(-1)^jac`.  Termination is not claimed. -/
theorem posRun_sound (l : List PosOp) (m x : Nat) (hm : m % 2 = 1) (t : PosState)
    (h : posRun l ⟨m, x, false⟩ = some t) (h1 : t.f = 1) : J((x : Int) | m) = pm t.jac := by
  have key : ∀ (l : List PosOp) (s : PosState), s.f % 2 = 1 → posRun l s = some t →
      pm t.jac * J((t.g : Int) | t.f) = pm s.jac * J((s.g : Int) | s.f) := by
    intro l
    induction l with
    | nil => intro s _ e; cases e; rfl
    | cons o l ih =>
      intro s hs e
      unfold posRun at e
      split_ifs at e with ok
      obtain ⟨a, b⟩ := o.invariant s hs ok
      rw [ih _ a e, b]
  have := key l _ hm h
  simpa [h1] using this.symm

example : posRun [.swap, .add 1, .shift 1, .swap, .add 1, .shift 4, .swap] ⟨11, 7, false⟩ =
    some ⟨1, 9, true⟩ := by decide

end NistP.Inversion
