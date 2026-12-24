import TfCore.Basic
import Refine.Mqom.Spec.Statements
import Selection.Proof.Mqom.Correct
/-! What the proofs share. -/
namespace Refine.Mqom
open Faest hiding Params
open Aeneas Aeneas.Std Aeneas.Std.WP Result Selection Selection.Mqom Selection.Eval TfCore mqom
variable {P : Params} {p : params.Params} {D : K → K → K}

/-- The cipher and the hashes other than `Hash₁`, `Hash₂` and `Hash₄`. -/
abbrev fns (P : Params) (D : K → K → K) : Fns P := othersOf (standard P D)

def cipher (k u : K) : K := ⟨aes 128 k.val u.val⟩
theorem ev_enc (k u : K) : ev (fns P D) (enc k u) = cipher k u := rfl
theorem ev_hash (t x) : ev (fns P D) (Selection.Mqom.hash t x) = xof t.domain x _ := rfl

theorem gives_iff {α : Type} {q : Prog (scheme P).All α} (hq : Deterministic q) {a : α} :
    Gives D q a ↔ ev (standard P D) q = a := by
  rw [Gives, lift_det hq]; exact ⟨fun h => by injection h, fun h => by rw [h]⟩

theorem Set.cases (h : Set P p) : P = .fast ∨ P = .short := by cases h <;> simp
theorem Set.tau (h : Set P p) : p.tau.val = P.tau := by cases h <;> simp [params.FAST, params.SHORT, Mqom.Params.tau]
theorem Set.depth (h : Set P p) : p.depth.val = P.ell := by cases h <;> simp [params.FAST, params.SHORT, Mqom.Params.ell]
theorem Set.grinding (h : Set P p) : p.grinding.val = P.w := by cases h <;> simp [params.FAST, params.SHORT, Mqom.Params.w]
theorem Set.field (h : Set P p) : (P = .fast ∧ p.field = .Gf256) ∨ (P = .short ∧ p.field = .Gf65536) := by
  cases h <;> simp [params.FAST, params.SHORT]
theorem Set.sizes (h : Set P p) : P.n = 64 ∧ P.base = 4 ∧ P.tail = 128 ∧ 2 ≤ P.tau ∧ P.tau ≤ 17 ∧ 8 ≤ P.ell ∧ P.ell ≤ 11 ∧
    P.m ≤ 32 ∧ 0 < P.m ∧ P.eta ≤ 16 ∧ P.m * P.b = 256 ∧ P.eta * P.b = 128 := by cases h <;> decide

theorem bits_spec (h : Set P p) : p.field.bits ⦃ y => y.val = P.b ⦄ := by
  rcases h.field with ⟨rfl, e⟩ | ⟨rfl, e⟩ <;> simp [e, field.Field.bits, Mqom.Params.b]
theorem nibbles_spec (h : Set P p) : p.field.nibbles ⦃ y => y.val = P.b / 4 ⦄ := by
  unfold field.Field.nibbles; step with bits_spec h; step; simp [*]
theorem leaves_spec (h : Set P p) : p.leaves ⦃ y => y.val = 2 ^ P.ell ⦄ := by
  have := h.depth; have := h.sizes
  have : 2 ^ P.ell ≤ 2 ^ 11 := Nat.pow_le_pow_right (by omega) (by omega)
  have := System.Platform.numBits_eq
  unfold params.Params.leaves; step
  · scalar_tac
  · simp [*, Nat.one_shiftLeft]; apply Nat.mod_eq_of_lt; scalar_tac
theorem equations_spec (h : Set P p) : p.equations ⦃ y => y.val = P.m ⦄ := by
  unfold params.Params.equations; step with nibbles_spec h
  rcases h.cases with rfl | rfl <;> simp only [params.VARIABLES, Mqom.Params.b] at * <;> step <;> simp [*] <;> rfl
theorem eta_spec (h : Set P p) : p.eta ⦃ y => y.val = P.eta ⦄ := by
  unfold params.Params.eta; step with bits_spec h
  rcases h.cases with rfl | rfl <;> simp only [Mqom.Params.b] at * <;> step <;> simp [*] <;> rfl
theorem table_rows_spec (h : Set P p) : p.table_rows ⦃ y => y.val = P.tau * P.ell + 1 ⦄ := by
  have := h.tau; have := h.depth; have := h.sizes
  have : P.tau * P.ell ≤ 17 * 11 := Nat.mul_le_mul (by omega) (by omega)
  unfold params.Params.table_rows; step*
theorem signature_bytes_spec (h : Set P p) : p.signature_bytes ⦃ y => y.val = 52 + 16 * (P.ell + 4) * P.tau ⦄ := by
  have := h.tau; have := h.depth
  unfold params.Params.signature_bytes
  rcases h.cases with rfl | rfl <;> simp only [Mqom.Params.tau, Mqom.Params.ell] at * <;> step*

theorem toBits_dig (d : Digest) : toBits (dig d) = bits d.val := Faest.toBits_ofBits (by simp)
theorem dig_injective {a b : Digest} (h : dig a = dig b) : a = b :=
  Std.Array.ext a b (bits_injective (by rw [← toBits_dig, h, toBits_dig]))

theorem word_zero : word (0 : L P) = 0#u16 := by cases P <;> rfl
theorem word_add (a b : L P) : word (a + b) = word a ^^^ word b := congrArg UScalar.mk (BitVec.setWidth_xor ..)

theorem Words.length {l n} {g : Nat → L P} (h : Words l n g) : l.length = n := by rw [h]; simp [tab]
theorem Words.get {l n} {g : Nat → L P} (h : Words l n g) {i : Nat} (hi : i < n) : l[i]! = word (g i) := by
  simp [show l = _ from h, tab, hi]
theorem Words.intro {l : List U16} {n} {g : Nat → L P} (hl : l.length = n) (h : ∀ i < n, l[i]! = word (g i)) :
    Words l n g := List.ext_getElem (by simp [tab, hl]) fun i h1 _ => by
  simpa [tab, h1] using h i (hl ▸ h1)
theorem Words.congr {l n} {g g' : Nat → L P} (h : Words l n g) (hg : ∀ i < n, g i = g' i) : Words l n g' :=
  .intro h.length fun i hi => by rw [h.get hi, hg i hi]
theorem Words.slice {l n} {g : Nat → L P} (h : Words l n g) {a k : Nat} (hk : a + k ≤ n) :
    Words ((l.drop a).take k) k fun i => g (a + i) := .intro (by simp [h.length]; omega) fun i hi => by
  rw [← h.get (by omega)]; simp [List.getElem!_eq_getElem?_getD, hi]

def triple (a : Std.Array K 3#usize) : K × K × K := (a.val[0]!, a.val[1]!, a.val[2]!)

end Refine.Mqom
