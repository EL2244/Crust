import Refine.MoulinCore.Proof.Field.Words
import Moulin.Proof.Signer.Whole.AlgRingRoot
open Moulin.Proof.Nonce
namespace Refine.Moulin.Circ
open Rust moulin_core
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_core Moulin.Proof

def Ints (l : List I64) (n : ℕ) (f : ℕ → ℤ) : Prop := l.length = n ∧ ∀ i < n, l[i]!.val = f i
theorem Ints.congr {l n f g} (h : Ints l n f) (e : ∀ i < n, f i = g i) : Ints l n g := ⟨h.1, fun i hi => e i hi ▸ h.2 i hi⟩
theorem Ints.set {l n f} (h : Ints l n f) {j : ℕ} {x : I64} {g : ℕ → ℤ} (hx : x.val = g j) (e : ∀ i < n, i ≠ j → f i = g i) :
    Ints (l.set j x) n g := ⟨by simp [h.1], fun i hi => by
  by_cases c : i = j
  · subst c; rw [← hx]; simp [h.1, hi]
  · rw [← e i hi c, ← h.2 i hi]; simp [List.getElem?_set_ne (Ne.symm c)]⟩
theorem Ints.get {l n f} (h : Ints l n f) {i : ℕ} (hi : i < l.length) : l[i].val = f i := by
  rw [← h.2 i (h.1 ▸ hi)]; simp [hi]

theorem sylvester_val : hadamard.SYLVESTER.val = 256 := by unfold hadamard.SYLVESTER; rfl
theorem paley_val : hadamard.PALEY.val = 44 := by unfold hadamard.PALEY; rfl
@[step] theorem order_spec : hadamard.ORDER ⦃ r => r.val = 11264 ⦄ := by
  have := sylvester_val; have := paley_val
  unfold hadamard.ORDER; step as ⟨r, e⟩; simp_all
@[step] theorem field_spec : hadamard.FIELD ⦃ r => r.val = 43 ⦄ := by
  have := paley_val
  unfold hadamard.FIELD; step as ⟨r, e⟩; simp_all

@[step] theorem square_spec (x : Usize) : hadamard.square x ⦃ r => (r = true ↔ ∃ y : ℕ, y < 43 ∧ 1 ≤ y ∧ y * y % 43 = x.val) ⦄ := by
  unfold hadamard.square hadamard.square_loop
  refine loop.spec_decr_nat (fun y => 43 - y.val) (fun y => 1 ≤ y.val ∧ y.val ≤ 43 ∧ ∀ z < y.val, 1 ≤ z → z * z % 43 ≠ x.val) _ _ _ ?_
    ⟨by simp, by simp, by simp⟩
  rintro y ⟨h1, h2, h3⟩
  unfold hadamard.square_loop.body
  step as ⟨f, hf⟩
  split
  · have : y.val < 43 := by scalar_tac
    have : y.val * y.val ≤ 43 * 43 := Nat.mul_le_mul h2 h2
    step as ⟨a, ha⟩
    step as ⟨g, hg⟩
    step as ⟨b, hb⟩
    split
    · next e =>
      simp only [spec_ok]
      exact iff_of_true trivial ⟨y.val, ‹_›, h1, by rw [← e, hb, ha, hg]⟩
    · next e =>
      step as ⟨c, hc⟩
      refine ⟨by omega, by omega, fun z hz h0 => ?_, by omega⟩
      by_cases q : z = y.val
      · subst q; intro q; exact e (UScalar.eq_of_val_eq (by rw [hb, ha, hg, q]))
      · exact h3 z (by omega) h0
  · simp only [spec_ok]
    exact iff_of_false (by simp) fun ⟨z, a, b, c⟩ => h3 z (by scalar_tac) b c
theorem sq_agree : ∀ a : ℕ, a < 44 → ∀ b : ℕ, b < 44 → a ≠ b → a ≠ 0 → b ≠ 0 →
    ((∃ y : ℕ, y < 43 ∧ 1 ≤ y ∧ y * y % 43 = (b + 43 - a) % 43) ↔ sq43 (b + 43 - a) = true) := by
  have (d : ℕ) : (∃ y : ℕ, y < 43 ∧ 1 ≤ y ∧ y * y % 43 = d) ↔ ((List.range 43).any fun y => 1 ≤ y && y * y % 43 == d) = true := by simp
  have all : ∀ a < 44, ∀ b < 44, (a == b || a == 0 || b == 0 ||
    ((List.range 43).any fun y => 1 ≤ y && y * y % 43 == (b + 43 - a) % 43) == sq43 (b + 43 - a)) = true := by decide +kernel
  intro a ha b hb n1 n2 n3
  have e := all a ha b hb
  simp only [Bool.or_eq_true, beq_iff_eq, n1, n2, n3, false_or] at e
  rw [this, e]
@[step] theorem pal_spec (a b : Usize) (ha : a.val < 44) (hb : b.val < 44) : hadamard.pal a b ⦃ r => r.val = Pal a.val b.val ⦄ := by
  unfold hadamard.pal
  split
  · simp [*, Pal]
  split
  · simp [*, Pal]
  have n1 : a.val ≠ b.val := by scalar_tac
  have n2 : a.val ≠ 0 := by scalar_tac
  split
  · simp [*, Pal]
  have n3 : b.val ≠ 0 := by scalar_tac
  step as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step as ⟨i2, h2⟩
  step as ⟨i3, h3⟩
  step as ⟨i4, h4⟩
  step as ⟨s, hs⟩
  rw [h4, h2, h1, hi, h3, sq_agree _ ha _ hb n1 n2 n3] at hs
  split <;> simp_all [Pal]
@[step] theorem row_spec (a : Usize) (ha : a.val < 44) : hadamard.row a ⦃ r => Ints r.val 44 (Pal a.val) ⦄ := by
  have := paley_val
  unfold hadamard.row hadamard.row_loop
  refine loop.spec_decr_nat (fun z => 44 - z.2.val) (fun z => z.2.val ≤ 44 ∧ ∀ i < z.2.val, z.1.val[i]!.val = Pal a.val i) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro ⟨r, b⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold hadamard.row_loop.body
  split
  · have : b.val < 44 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨r1, h⟩
    step as ⟨c, hc⟩
    refine ⟨by omega, fun j hj => ?_, by omega⟩
    by_cases q : j = b.val
    · subst q; rw [h, ← hi]; simp_lists
    · rw [h, ← h2 j (by omega)]; simp_lists
  · simp only [spec_ok]
    exact ⟨by simp, fun i hi => h2 i (by scalar_tac)⟩
@[step] theorem table_spec : hadamard.PAL ⦃ r => ∀ a < 44, Ints r.val[a]!.val 44 (Pal a) ⦄ := by
  have := paley_val
  unfold hadamard.PAL hadamard.table hadamard.table_loop
  refine loop.spec_decr_nat (fun z => 44 - z.2.val) (fun z => z.2.val ≤ 44 ∧ ∀ i < z.2.val, Ints z.1.val[i]!.val 44 (Pal i)) _ _ _ ?_
    ⟨by simp, by simp⟩
  rintro ⟨r, b⟩ ⟨h1, h2⟩
  dsimp only at h1 h2 ⊢
  unfold hadamard.table_loop.body
  split
  · have : b.val < 44 := by scalar_tac
    step as ⟨i, hi⟩
    step as ⟨r1, h⟩
    step as ⟨c, hc⟩
    refine ⟨by omega, fun j hj => ?_, by omega⟩
    by_cases q : j = b.val
    · subst q; rw [h]; simp_lists; exact hi
    · rw [h]; have := h2 j (by omega); simp_lists at this ⊢; exact this
  · simp only [spec_ok]
    exact fun i hi => h2 i (by scalar_tac)
end Refine.Moulin.Circ
