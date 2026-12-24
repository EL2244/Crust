import Mathlib.Tactic
import Sylvanite.Spec.Pack
import Sylvanite.Spec.Lemmas.Eqns.Spec.Pack
/-!
Fixed-length base-b digits and packing into 64-bit words: on in-range lists `unpack` inverts `pack`, `pack` is
injective at equal lengths, and `unpack` accepts only canonical encodings.
-/
namespace Sylvanite
open Nat

@[simp] theorem length_digitsN (b n x) : (digitsN b n x).length = n := by simp [digitsN]

theorem digitsN_succ (b n x) : digitsN b (n + 1) x = x % b :: digitsN b n (x / b) := by
  simp [digitsN, List.range_succ_eq_map, Nat.div_div_eq_div_mul, pow_succ']

theorem digitsN_lt {b n x y} (hb : 0 < b) (h : y ∈ digitsN b n x) : y < b := by
  simp only [digitsN, List.mem_map] at h
  obtain ⟨i, -, rfl⟩ := h; exact Nat.mod_lt _ hb

theorem ofDigits_digitsN (b n x) : ofDigits b (digitsN b n x) = x % b ^ n := by
  induction n generalizing x with
  | zero => simp [digitsN, Nat.mod_one]
  | succ n ih => rw [digitsN_succ, ofDigits_cons, ih, pow_succ', Nat.mod_mul]

theorem digitsN_ofDigits {b} {l : List ℕ} (h : ∀ y ∈ l, y < b) :
    digitsN b l.length (ofDigits b l) = l := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    have ha := h a (by simp)
    rw [List.length_cons, digitsN_succ, ofDigits_cons, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt ha,
      Nat.add_mul_div_left _ _ (by omega), Nat.div_eq_of_lt ha, zero_add,
      ih fun y hy => h y (by simp [hy])]

theorem ofDigits_lt {b} {l : List ℕ} (hb : 0 < b) (h : ∀ y ∈ l, y < b) : ofDigits b l < b ^ l.length := by
  conv_lhs => rw [← digitsN_ofDigits h, ofDigits_digitsN]
  exact Nat.mod_lt _ (by positivity)

@[simp] theorem length_pack (bits v) : (pack bits v).length = packedWords bits v.length := by
  simp [pack]

theorem pack_lt {bits v y} (h : y ∈ pack bits v) : y < 2 ^ 64 := digitsN_lt (by positivity) h

theorem ofDigits_pack {bits} {v : List ℕ} (h : ∀ y ∈ v, y < 2 ^ bits) :
    ofDigits (2 ^ 64) (pack bits v) = ofDigits (2 ^ bits) v := by
  rw [pack, ofDigits_digitsN, Nat.mod_eq_of_lt]
  refine (ofDigits_lt (by positivity) h).trans_le ?_
  rw [← pow_mul, ← pow_mul]
  exact Nat.pow_le_pow_right (by omega) (by rw [packedWords, mul_comm]; omega)

/-- Unpacking recovers what was packed. -/
theorem unpack_pack {bits bound} {v : List ℕ} (h : ∀ y ∈ v, y < 2 ^ bits) (hb : ∀ y ∈ v, y < bound) :
    unpack bits v.length bound (pack bits v) = some v := by
  simp only [unpack, ofDigits_pack h, digitsN_ofDigits h]
  rw [if_pos ⟨length_pack _ _, by rw [pow_mul]; exact ofDigits_lt (by positivity) h, hb⟩]

/-- What `unpack` accepts is the one encoding of its result. -/
theorem pack_of_unpack {bits n bound} {w v : List ℕ} (hw : ∀ y ∈ w, y < 2 ^ 64)
    (h : unpack bits n bound w = some v) :
    pack bits v = w ∧ v.length = n ∧ ∀ y ∈ v, y < bound ∧ y < 2 ^ bits := by
  simp only [unpack] at h
  split_ifs at h with c
  obtain ⟨c1, c2, c3⟩ := c
  obtain rfl := Option.some.inj h
  refine ⟨?_, by simp, fun y hy => ⟨c3 y hy, digitsN_lt (by positivity) hy⟩⟩
  rw [pack, ofDigits_digitsN, ← pow_mul, Nat.mod_eq_of_lt c2, length_digitsN, ← c1, digitsN_ofDigits hw]

theorem pack_injective {bits} {u v : List ℕ} (hu : ∀ y ∈ u, y < 2 ^ bits) (hv : ∀ y ∈ v, y < 2 ^ bits)
    (hl : u.length = v.length) (h : pack bits u = pack bits v) : u = v := by
  have a := unpack_pack hu hu
  rw [h, hl, unpack_pack hv hv] at a
  exact (Option.some.inj a).symm

end Sylvanite
