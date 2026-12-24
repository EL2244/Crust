import Refine.Digest.Statement

/-! # Bytes, and the draws of a stream -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP Finset aggregate_digest _root_.Digest

theorem bytesOf_get {N : Usize} (b : Fin N.val → Fin 256) (p : ℕ) (hp : p < N.val) :
    ((bytesOf b).val[p]!).val = (b ⟨p, hp⟩).val := by
  have e : (bytesOf b).val = List.ofFn fun i => (⟨BitVec.ofNat 8 (b i)⟩ : U8) := by simp [bytesOf]
  rw [e, getElem!_pos _ _ (by simpa using hp), List.getElem_ofFn]
  exact Nat.mod_eq_of_lt (b _).isLt

/-- Bytes that agree in every bit are equal. -/
theorem bytes_ext {N : Usize} {b b' : Fin N.val → Fin 256} (h : ∀ j < 8 * N.val,
    (bytesOf b).val[j / 8]!.val.testBit (j % 8) = (bytesOf b').val[j / 8]!.val.testBit (j % 8)) : b = b' := by
  funext p
  refine Fin.ext (Nat.eq_of_testBit_eq fun k => ?_)
  by_cases hk : k < 8
  · have := h (8 * p + k) (by omega)
    rwa [show (8 * p.val + k) / 8 = p by omega, show (8 * p.val + k) % 8 = k by omega, bytesOf_get _ _ p.isLt,
      bytesOf_get _ _ p.isLt] at this
  · have big : 256 ≤ 2 ^ k := Nat.pow_le_pow_right (n := 2) (by decide) (show 8 ≤ k by omega)
    rw [Nat.testBit_lt_two_pow ((b p).isLt.trans_le big), Nat.testBit_lt_two_pow ((b' p).isLt.trans_le big)]

theorem card_bytes (n : ℕ) : Nat.card (Fin n → Fin 256) = 2 ^ (8 * n) := by
  rw [Nat.card_fun, Nat.card_fin, Nat.card_fin, pow_mul]
  rfl

theorem number_lt_pow (l : List U8) : number l < 256 ^ l.length := by
  induction l with
  | nil => simp [number]
  | cons a l ih =>
    have := a.hBounds
    simp only [number, List.foldr_cons, List.length_cons, pow_succ] at ih ⊢
    simp only [UScalarTy.numBits] at this
    omega

/-- Byte k of a number is its digit k in base 256. -/
theorem number_digit (l : List U8) (k : ℕ) : number l / 256 ^ k % 256 = l[k]!.val := by
  induction l generalizing k with
  | nil => simp [number]
  | cons a l ih =>
    have := a.hBounds
    simp only [UScalarTy.numBits] at this
    have e : number (a :: l) = a.val + 256 * number l := rfl
    rcases k with _ | k
    · simp only [e, pow_zero, Nat.div_one, List.getElem!_cons_zero]; omega
    · rw [List.getElem!_cons_succ, ← ih k, e, pow_succ', ← Nat.div_div_eq_div_mul]
      congr 2
      omega

theorem draws_digit (x : Array U8 57936#usize) (i : Fin 9656) (k : ℕ) (hk : k < 6) :
    (draws x i).val / 256 ^ k % 256 = x.val[6 * i.val + k]!.val := by
  have hl := number_lt_pow ((x.val.drop (6 * i.val)).take 6)
  have h6 : 256 ^ ((x.val.drop (6 * i.val)).take 6).length ≤ 256 ^ 6 :=
    Nat.pow_le_pow_right (by decide) (List.length_take_le _ _)
  rw [draws, Fin.val_ofNat, Nat.mod_eq_of_lt (b := 2 ^ 48) (hl.trans_le h6), number_digit]
  simp [List.getElem!_eq_getElem?_getD, hk]

theorem draws_bytes_injective : Function.Injective fun b => draws (bytesOf (N := 57936#usize) b) :=
  fun b b' h => funext fun p => by
    have hp : p.val < 57936 := p.isLt
    have h1 := draws_digit (bytesOf b) ⟨p / 6, by omega⟩ (p % 6) (by omega)
    have h2 := draws_digit (bytesOf b') ⟨p / 6, by omega⟩ (p % 6) (by omega)
    rw [show draws (bytesOf b) = draws (bytesOf b') from h, h2, Nat.div_add_mod, bytesOf_get _ _ p.isLt,
      bytesOf_get _ _ p.isLt] at h1
    exact Fin.ext h1.symm

theorem draws_bijective : Function.Bijective fun b => draws (bytesOf (N := 57936#usize) b) :=
  (Nat.bijective_iff_injective_and_card _).2
    ⟨draws_bytes_injective, by rw [card_bytes, Nat.card_fun, Nat.card_fin, Nat.card_fin, ← pow_mul]; rfl⟩

theorem bytes_of_draws (b : Fin 57936 → Fin 256) : (fun i : Fin 57936 =>
    Fin.ofNat 256 ((draws (bytesOf (N := 57936#usize) b) (.ofNat _ (i / 6))).val / 256 ^ (i.val % 6))) = b := by
  funext p
  have hp : p.val < 57936 := p.isLt
  have h := draws_digit (bytesOf (N := 57936#usize) b) ⟨p / 6, by omega⟩ (p % 6) (by omega)
  rw [Nat.div_add_mod] at h
  have e : (Fin.ofNat 9656 (p.val / 6)) = ⟨p / 6, by omega⟩ := Fin.ext (Nat.mod_eq_of_lt (by omega))
  exact Fin.ext (by rw [e]; exact h.trans (bytesOf_get (N := 57936#usize) b p.val p.isLt))

theorem draws_of_bytes (x : Stream) : draws (bytesOf (N := 57936#usize) fun i : Fin 57936 =>
    Fin.ofNat 256 ((x (.ofNat _ (i / 6))).val / 256 ^ (i.val % 6))) = x := by
  obtain ⟨b, hb⟩ := draws_bijective.2 x
  have hb : draws (bytesOf (N := 57936#usize) b) = x := hb
  rw [← hb, bytes_of_draws b]

end Refine.Digest
