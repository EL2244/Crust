import NistP.Small.Dump.Images
import NistP.Small.X86.Main
/-! # The words that a call on secrets is given can hold inputs that meet the premise of its promise -/
namespace NistP.Small.X86.Joint
open Isa NistP.SmallBase
set_option maxRecDepth 100000
set_option Elab.async false
variable {C : Curve} {D : Dump} {X : Format C.p}

def fields : ℕ → List (ℕ × List ℕ) → Bool
  | _, [] => true
  | w, f :: r => f.2 == [w % 2 ^ f.1] && fields (w / 2 ^ f.1) r
theorem fields_sound : ∀ {l w}, fields w l = true → Fields w l
  | [], _, _ => trivial
  | _ :: _, _, h => by simp only [fields, Bool.and_eq_true, beq_iff_eq] at h; exact ⟨h.1, fields_sound h.2⟩

/-- The words front, n words of tables and the words back hold the inputs ι below 100 and the secret comb. -/
def fit (D : Dump) (i n : ℕ) (front back : List W) (ι : ℕ → List ℕ) : Bool := (D.run i).given.all fun
  | .data c pos h => if h < 100 then c == 0 && pos.all (· < front.length) && ι h == [number (words front pos)]
      else pos.all (fun k => front.length ≤ k && k < front.length + n) && (D.tablesGiven 0 (D.comb 1)).contains (.data c (pos.map (· - front.length)) h)
  | .bytes pos h first count => h < 100 && front.length + n ≤ pos && fields (back.getD (pos - front.length - n) 0).toNat ((List.range count).map fun j => (8, ((ι h).map ([·])).getD (first + j) []))
  | _ => false

theorem held {img} (im : Image C D X img) {i n front back ι} (h : fit D i n front back ι) :
    ∃ x ι', (∀ g ∈ (D.run i).given, g.Holds X ι' x) ∧ (∀ h < 100, ι' h = ι h) ∧ HasComb D.consts 1 ι' C.G := by
  obtain ⟨κ, ⟨F, t, a, b, c⟩, T⟩ := im
  refine ⟨front ++ (words img (List.range n) ++ back), fun h => if h < 100 then ι h else κ h, fun g m => ?_, fun h l => by simp [l], F, t, a, b, ?_⟩
  · have := List.all_eq_true.1 h g m
    cases g with
    | data c pos k =>
      dsimp only at this
      split at this <;> simp only [Bool.and_eq_true, beq_iff_eq, List.all_eq_true, decide_eq_true_eq, List.contains_iff_mem] at this <;> rename_i l <;> simp only [Given.Holds, l, ite_true, ite_false]
      · obtain ⟨⟨rfl, a⟩, b⟩ := this
        rw [show words (front ++ (words img (List.range n) ++ back)) pos = words front pos from List.map_congr_left fun j hj => List.getD_append _ _ _ _ (a j hj)]
        exact b
      · have e := T _ this.2
        rw [show words (front ++ (words img (List.range n) ++ back)) pos = words img (pos.map (· - front.length)) by
          rw [words, words, words, List.map_map]
          refine List.map_congr_left fun j hj => ?_
          have := this.1 j hj
          rw [List.getD_append_right _ _ _ _ this.1, List.getD_append _ _ _ _ (by simp; omega)]
          simp [List.getD_eq_getElem?_getD, show j - front.length < n by omega]]
        exact e
    | bytes pos k first count =>
      simp only [Bool.and_eq_true, decide_eq_true_eq] at this
      simp only [Given.Holds, this.1.1, ite_true]
      rw [List.getD_append_right _ _ _ _ (by omega), List.getD_append_right _ _ _ _ (by simp [words]; omega)]
      simpa [words] using fields_sound this.2
    | elem | num => cases this
  · simp only [show (1 : ℕ) ≠ 2 by decide, show (1 : ℕ) ≠ 3 by decide, ite_false] at c ⊢
    exact ⟨fun m hm => by simpa [show ¬ 100 + 2 * m < 100 by omega, show ¬ 101 + 2 * m < 100 by omega] using c.1 m hm, c.2⟩

/-- The number 1 as a string, and as words -/
def one (C : Curve) : Bytes := beBytes C.bytes 1
def packed (C : Curve) : List W := .replicate ((C.bytes - 1) / 8) 0 ++ [.ofNat 64 (256 ^ ((C.bytes - 1) % 8))]
def given (C : Curve) (h : ℕ) : List ℕ := if h = 12 then [1] else values (one C)
def both (C : Curve) (D : Dump) : Bool := fit D 0 (D.run 0).tables [] (packed C) (given C) && fit D 2 (D.run 2).tables (1 :: .replicate 8 0) (packed C ++ packed C) (given C)

/-- Words hold inputs as program i is given them, and these meet the premise of its promise. -/
def Both (C : Curve) (D : Dump) (X : Format C.p) : Prop := ∀ i ∈ [0, 2], ∃ x ι, (∀ g ∈ (D.run i).given, g.Holds X ι x) ∧ Meets C D.consts ι i

theorem Both.of {img} (im : Image C D X img) (h : both C D) : Both C D X := by
  rw [both, Bool.and_eq_true] at h
  have lo : (one C).length = C.bytes := length_beBytes ..
  have := C.n_prime.one_lt
  intro i hi
  simp only [List.mem_cons, List.not_mem_nil, or_false] at hi
  rcases hi with rfl | rfl
  · obtain ⟨x, ι, a, b, c⟩ := held im h.1
    exact ⟨x, ι, a, fun q => by have := q [] (one C) (b 0 (by decide)) lo c; split at this <;> simp [refusal] at this⟩
  · obtain ⟨x, ι, a, b, c⟩ := held im h.2
    exact ⟨x, ι, a, fun q => by have := q [] (one C) (one C) 1 (b 0 (by decide)) (b 1 (by decide)) (b 12 (by decide)) lo lo (by omega) c; split at this <;> simp [refusal] at this⟩

/-- STATUS: witness: in each field, words hold the key 1, the nonce 1, the digest 1 and the comb of G as the programs for public key and signing are given them. -/
theorem joint : Both P384 Dumps.ifma384 formatIfma384 ∧ Both P521 Dumps.ifma521 formatIfma521 ∧ Both P384 Dumps.avx2384 Avx2.format384 ∧ (∀ dg, Both P521 Dumps.avx2521 (Avx2.format521 dg)) ∧
    Both P384 Dumps.mulx384 formatMulx384 ∧ Both P521 Dumps.mulx521 formatMulx521 ∧ Both P384 Dumps.ifma128384 formatIfma384 ∧ Both P521 Dumps.ifma128521 formatIfma521 :=
  ⟨.of Dumps.ifma384_image (by kernel_decide), .of Dumps.ifma521_image (by kernel_decide), .of Dumps.avx2384_image (by kernel_decide), fun _ => .of Dumps.avx2521_image (by kernel_decide),
    .of Dumps.mulx384_image (by kernel_decide), .of Dumps.mulx521_image (by kernel_decide), .of Dumps.ifma128384_image (by kernel_decide), .of Dumps.ifma128521_image (by kernel_decide)⟩
end NistP.Small.X86.Joint
