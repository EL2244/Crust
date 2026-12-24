import Refine.SeedEngine.Statement.Tree
import Refine.SeedEngine.Proof.K
/-! # Layers and sums as functions of the index -/
noncomputable section
namespace Refine.SeedEngine.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine _root_.SeedEngine Finset

/-- The layer above. -/
def up (f : ℕ → K) (n : ℕ) : K := f (2 * n) * f (2 * n + 1)
/-- Bit 1 of the index, bound at s. -/
def bindAt (s : K) (f : ℕ → K) (n : ℕ) : K :=
  f (4 * (n / 2) + n % 2) + s * (f (4 * (n / 2) + n % 2) + f (4 * (n / 2) + 2 + n % 2))
/-- The coefficient of X² in group x. -/
def squareOf (f : ℕ → K) (x : ℕ) : K := (f (4 * x) + f (4 * x + 2)) * (f (4 * x + 1) + f (4 * x + 3))
/-- One plus the product of a pair in group x. -/
def sideOf (o : Option ℕ) (f : ℕ → K) (x : ℕ) : K :=
  match o with
  | none => 0
  | some a => f (4 * x + a) * f (4 * x + a + 1) + 1
/-- The leaves of n words, and then ones. -/
def fill (n : ℕ) (T : ℕ → K) (i : ℕ) : K := if i < 64 * n then T i else 1
/-- The table of eq. -/
def eqs (u : List K) : List K := (List.range (2 ^ u.length)).map (eqAt u)

/-- L holds f, which is one from the length of L on. -/
structure IsLayer (L : link.tree.Layer) (f : ℕ → K) : Prop where
  room : L.len.val + 4 ≤ L.v.val.length
  holds : ∀ n < L.len.val + 4, elK L.v.val[n]! = f n
  ones : ∀ n, L.len.val ≤ n → f n = 1

/-- S serves the point u in runs of 2^bits groups, and holds the sums A and B. -/
structure IsSums (S : link.tree.Sums) (u : List K) (bits : ℕ) (o : Option ℕ) (A B : K) : Prop where
  bits_le : bits ≤ 6
  low : elsK S.low.val = eqs (u.take bits)
  middle : elsK S.middle.val = eqs ((u.drop bits).take 8)
  high : elsK S.high.val = eqs (u.drop (bits + 8))
  side : S.side.map (·.val) = o
  small : o = none ∨ o = some 0 ∨ o = some 2
  square : sumK S.square = A
  last : sumK S.end = B

theorem extendIndex_eq (u : List K) (T : ℕ → K) : extendIndex u T = ∑ n ∈ range (2 ^ u.length), eqAt u n * T n := rfl
@[simp] theorem elsK_length (l : List k.K) : (elsK l).length = l.length := by simp [elsK]
theorem elsK_get {l : List k.K} {n : ℕ} (h : n < l.length) : (elsK l).getD n 0 = elK l[n]! := by
  simp [elsK, List.getD_eq_getElem?_getD, List.getElem?_eq_getElem h, getElem!_pos l n h]
/-- A list over K is fixed by its length and its entries. -/
theorem elsK_eq {l : List k.K} {n : ℕ} {f : ℕ → K} (h : l.length = n) (e : ∀ i < n, elK l[i]! = f i) :
    elsK l = (List.range n).map f := by
  refine List.ext_getElem (by simp [h]) fun i h1 h2 => ?_
  have hi : i < l.length := by simpa using h1
  simpa [elsK, getElem!_pos l i hi] using e i (h ▸ hi)
theorem elK_of_elsK {l : List k.K} {n : ℕ} {f : ℕ → K} (e : elsK l = (List.range n).map f) :
    l.length = n ∧ ∀ i < n, elK l[i]! = f i := by
  have h : l.length = n := by simpa using congrArg List.length e
  refine ⟨h, fun i hi => ?_⟩
  rw [← elsK_get (h ▸ hi), e]
  simp [List.getD_eq_getElem?_getD, hi]
theorem cloneK (x : k.K) : k.K.Insts.CoreCloneClone.clone x = ok x := rfl
theorem two_K : (2 : K) = 0 := CharTwo.two_eq_zero
/-- zero tells whether an element is zero. -/
@[step] theorem zero_spec (x : k.K) : link.tree.zero x ⦃ r => (r = true ↔ elK x = elK k.K.ZERO) ⦄ := by
  have lx : x.val.length = 4 := x.property
  obtain ⟨a, b, c, d, e⟩ : ∃ a b c d, x.val = [a, b, c, d] := by
    match h : x.val, lx with
    | [a, b, c, d], _ => exact ⟨a, b, c, d, rfl⟩
  have top (s : ℕ) (hs : s < 2 ^ 64) : (s ||| (2 ^ 64 - s) % 2 ^ 64) >>> 63 = 0 ↔ s = 0 := by
    have h1 := @Nat.left_le_or s ((2 ^ 64 - s) % 2 ^ 64)
    have h2 := @Nat.right_le_or s ((2 ^ 64 - s) % 2 ^ 64)
    refine ⟨fun h => ?_, fun h => by rw [h]; rfl⟩
    rw [Nat.shiftRight_eq_div_pow] at h
    omega
  unfold link.tree.zero
  simp only [ct.open, bind_tc_ok]
  step as ⟨i0, h0⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2, _⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4, _⟩
  step as ⟨i5, h5⟩
  step as ⟨any, h6, _⟩
  step as ⟨i6, h7⟩
  step as ⟨i7, h8, _⟩
  step as ⟨i8, h9, _⟩
  simp only [e, List.getElem_cons_zero, List.getElem_cons_succ] at h0 h1 h3 h5
  subst h0 h1 h3 h5
  simp only [UScalar.val_or] at h2 h4 h6 h8
  have : i8.val = 0 ↔ any.val = 0 := by rw [h9, h8, h7]; exact top _ (by scalar_tac)
  rw [decide_eq_true_eq, UScalar.eq_equiv, elK_inj.eq_iff, show (0#u64 : U64).val = 0 from rfl, this, h6, h4, h2]
  simp only [Nat.or_eq_zero_iff]
  unfold k.K.ZERO
  refine ⟨fun ⟨⟨⟨p0, p1⟩, p2⟩, p3⟩ => Aeneas.Std.Array.ext _ _ ?_, fun h => ?_⟩
  · rw [e]; simp [UScalar.eq_equiv, *]
  · rw [h] at e
    simp only [Array.repeat, List.replicate, List.cons.injEq, and_true] at e
    obtain ⟨rfl, rfl, rfl, rfl⟩ := e
    simp

end Refine.SeedEngine.Proof
