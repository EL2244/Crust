import Refine.GyreHelped.Statement.Hash
import Mathlib.Data.Nat.Digits.Lemmas
import Fips204.Proof.Keccak
/-! # The framing of hash inputs is a prefix code -/
noncomputable section
namespace Refine.GyreHelped.Frame
open Fips204.Keccak
open Common (Bytes)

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
theorem encodeString_prefix {a b u v : Bytes} (ha : a.length < 2 ^ 61) (hb : b.length < 2 ^ 61)
    (h : encodeString a ++ u = encodeString b ++ v) : a = b ∧ u = v := by
  simp only [encodeString, List.append_assoc] at h
  obtain ⟨e, h⟩ := leftEncode_prefix (by omega) (by omega) h
  exact List.append_inj h (by omega)
theorem flat_inj : ∀ {l l' : List Bytes}, (∀ a ∈ l, a.length < 2 ^ 61) → (∀ a ∈ l', a.length < 2 ^ 61) →
    l.flatMap encodeString = l'.flatMap encodeString → l = l'
  | [], [], _, _, _ => rfl
  | [], a :: l, _, _, h => by simp [encodeString, leftEncode] at h
  | a :: l, [], _, _, h => by simp [encodeString, leftEncode] at h
  | a :: l, b :: l', h1, h2, h => by
    simp only [List.flatMap_cons] at h
    obtain ⟨e, h⟩ := encodeString_prefix (h1 a (by simp)) (h2 b (by simp)) h
    rw [e, flat_inj (fun x hx => h1 x (by simp [hx])) (fun x hx => h2 x (by simp [hx])) h]

end Refine.GyreHelped.Frame

open Fips204.Keccak Refine.GyreHelped.Frame in
theorem Refine.GyreHelped.frames : Refine.GyreHelped.Frames := by
  refine ⟨fun l p h => by rw [stream, cshake256, cshake256N, if_neg fun c => h c.2]; rfl, fun l l' p p' h h' e => ?_⟩
  have cap {u : List Common.Bytes} (k : ∀ s ∈ u, Small s) : ∀ s ∈ u, s.length < 2 ^ 61 := fun s hs => (k s hs).trans (by norm_num)
  simp only [absorbed, bytepad, List.append_assoc, List.append_cancel_left_eq] at e
  obtain ⟨rfl, e⟩ := encodeString_prefix (cap h l (by simp)) (cap h' l' (by simp)) e
  exact ⟨rfl, flat_inj (fun s hs => cap h s (by simp [hs])) (fun s hs => cap h' s (by simp [hs])) (List.append_cancel_left e)⟩
