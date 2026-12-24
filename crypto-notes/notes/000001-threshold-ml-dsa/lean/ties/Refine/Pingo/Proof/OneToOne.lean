import Refine.Pingo.Statement.Fold
import Refine.Pingo.Proof.Wire.Bits
import Mathlib.Data.Nat.Digits.Lemmas
/-! # Distinct inputs give distinct strings -/
noncomputable section
namespace Refine.Pingo
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Fips204.Keccak (leftEncode encodeString)
namespace Once

theorem leftEncode_eq (x : ℕ) : leftEncode x = .ofNat 256 (max (Nat.digits 256 x).length 1) ::
    ((if x = 0 then [0] else (Nat.digits 256 x).reverse).map (.ofNat 256)) := by
  (rewrite [Fips204.Keccak.leftEncode_fun]; beta_reduce)
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : (Nat.digits 256 x).length ≠ 0 := by simpa [Nat.digits_eq_nil_iff_eq_zero] using h
    simp [max_eq_left (Nat.one_le_iff_ne_zero.2 this)]
theorem tail_length (x : ℕ) : (if x = 0 then [0] else (Nat.digits 256 x).reverse).length = max (Nat.digits 256 x).length 1 := by
  split
  · rename_i h; subst h; simp
  · rename_i h
    have : (Nat.digits 256 x).length ≠ 0 := by simpa [Nat.digits_eq_nil_iff_eq_zero] using h
    simp [max_eq_left (Nat.one_le_iff_ne_zero.2 this)]
theorem tail_value (x : ℕ) : Nat.ofDigits 256 (((if x = 0 then [0] else (Nat.digits 256 x).reverse).map
    (Fin.ofNat 256)).map Fin.val).reverse = x := by
  split
  · rename_i h; subst h; simp
  · rw [List.map_map, ← List.map_reverse, List.reverse_reverse, List.map_congr_left (g := id), List.map_id, Nat.ofDigits_digits]
    intro d hd
    exact Nat.mod_eq_of_lt (Nat.digits_lt_base (by norm_num) hd)
theorem leftEncode_prefix {x y : ℕ} {u v : Bytes} (hx : x < 2 ^ 64) (hy : y < 2 ^ 64)
    (h : leftEncode x ++ u = leftEncode y ++ v) : x = y ∧ u = v := by
  have lx : (Nat.digits 256 x).length ≤ 8 := (Nat.digits_length_le_iff (by norm_num) _).2 (by simpa using hx)
  have ly : (Nat.digits 256 y).length ≤ 8 := (Nat.digits_length_le_iff (by norm_num) _).2 (by simpa using hy)
  rw [leftEncode_eq, leftEncode_eq, List.cons_append, List.cons_append, List.cons.injEq] at h
  have e : max (Nat.digits 256 x).length 1 = max (Nat.digits 256 y).length 1 := by
    have := congrArg Fin.val h.1
    simp only [Fin.ofNat, Nat.mod_eq_of_lt (show max (Nat.digits 256 x).length 1 < 256 by omega),
      Nat.mod_eq_of_lt (show max (Nat.digits 256 y).length 1 < 256 by omega)] at this
    exact this
  obtain ⟨a, b⟩ := List.append_inj h.2 (by rw [List.length_map, List.length_map, tail_length, tail_length, e])
  exact ⟨by rw [← tail_value x, a, tail_value], b⟩
theorem strings_inj : ∀ {l l' : List Bytes}, (∀ a ∈ l, a.length < 2 ^ 61) → (∀ a ∈ l', a.length < 2 ^ 61) →
    l.flatMap encodeString = l'.flatMap encodeString → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l, _, _, h => by simp [encodeString, leftEncode] at h
  | a :: l, [], _, _, h => by simp [encodeString, leftEncode] at h
  | a :: l, b :: l', h1, h2, h => by
    simp only [List.flatMap_cons, encodeString, List.append_assoc] at h
    have ha := h1 a (by simp)
    have hb := h2 b (by simp)
    obtain ⟨e, h⟩ := leftEncode_prefix (by omega) (by omega) h
    obtain ⟨e, h⟩ := List.append_inj h (by omega)
    rw [e, strings_inj (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h]
/-- Items of one length, each with one form. -/
theorem flat_inj {α : Type} (f : α → Bytes) (k : ℕ) (hk : 0 < k) (hf : ∀ a, (f a).length = k) (p : α → Prop)
    (inj : ∀ a b, p a → p b → f a = f b → a = b) : ∀ {l l' : List α}, (∀ a ∈ l, p a) → (∀ a ∈ l', p a) → l.flatMap f = l'.flatMap f → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l, _, _, h => by have := congrArg List.length h; simp [hf] at this; omega
  | a :: l, [], _, _, h => by have := congrArg List.length h; simp [hf] at this; omega
  | a :: l, b :: l', h1, h2, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨e, h⟩ := List.append_inj h (by rw [hf, hf])
    rw [inj a b (h1 a (by simp)) (h2 b (by simp)) e, flat_inj f k hk hf p inj (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h]
theorem le_inj {n a b : ℕ} (ha : a < 256 ^ n) (hb : b < 256 ^ n) (h : le n a = le n b) : a = b := by
  have := congrArg number h
  rwa [number_le, number_le, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at this
theorem two_inj {a b : ℕ} (ha : a < 2 ^ 16) (hb : b < 2 ^ 16) (h : two a = two b) : a = b := le_inj (n := 2) ha hb h
theorem put16_inj (a b : ℤ) (ha : Relation.Fits 128 a) (hb : Relation.Fits 128 b) (h : put16 a = put16 b) : a = b := by
  have := le_inj (n := 16) (by omega) (by omega) h
  simp only [Relation.Fits] at ha hb
  omega
end Once

open Once in
theorem oneToOne : OneToOne := by
  refine ⟨fun _ ha _ hb h => strings_inj ha hb h, ?_, fun _ ha _ hb h => flat_inj put16 16 (by norm_num) (fun _ => le_length ..) _ put16_inj ha hb h,
    fun a b h => ?_, ?_, ?_⟩
  · rintro ⟨a, x⟩ ⟨h1, h2⟩ ⟨b, y⟩ ⟨h3, h4⟩ h
    obtain ⟨e, h⟩ := List.append_inj h (h1.trans h3.symm)
    exact Prod.ext e (flat_inj two 2 (by norm_num) (fun _ => le_length ..) _ (fun _ _ => two_inj) h2 h4 h)
  · have big : prime < 256 ^ 32 := by norm_num [prime]
    exact ZMod.val_injective _ (le_inj ((ZMod.val_lt a).trans big) ((ZMod.val_lt b).trans big) h)
  · rintro ⟨a, x, k, u⟩ ⟨h1, h2, h3⟩ ⟨b, y, m, v⟩ ⟨h4, h5, h6⟩ h
    simp only [statement, List.append_assoc] at h
    obtain ⟨e1, h⟩ := List.append_inj h (h1.trans h4.symm)
    obtain ⟨e2, h⟩ := List.append_inj h (h2.trans h5.symm)
    obtain ⟨e3, h⟩ := List.append_inj h (by simp [two])
    rw [e1, e2, show k = m from two_inj h3 h6 e3, h]
  · rintro ⟨a, k, u⟩ ⟨h1, h2⟩ ⟨b, m, v⟩ ⟨h4, h5⟩ h
    simp only [List.append_assoc] at h
    obtain ⟨e1, h⟩ := List.append_inj h (h1.trans h4.symm)
    obtain ⟨e3, h⟩ := List.append_inj h (by simp)
    rw [e1, show k = m from le_inj (n := 8) h2 h5 e3, h]

end Refine.Pingo
