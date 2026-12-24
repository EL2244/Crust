import Rime.Counted.Proof.Bytes.Marks
import Rime.Counted.Witness.Proof.Code
import Rime.Proof.HashBytes.ReadShape
open Cost Rime.Encoding
noncomputable section
namespace Rime.Counted.Strings
open Classical Finset Function
open Rime
open Common (Bytes)
open Rime.Encoding (setNo digs wide wraps members)
variable {α ι : Type} {n m k : ℕ} {v y : Bytes}

theorem onto_card [Fintype α] {f : α → Bytes} (len : ∀ a, (f a).length = m) (i : Injective f) (c : Fintype.card α = 256 ^ m)
    (h : v.length = m) : ∃ a, f a = v := by
  let g (a : α) : B m := (of_len (len a)).choose
  have e (a) : (g a).bytes = f a := (of_len (len a)).choose_spec
  obtain ⟨d, rfl⟩ := of_len h
  obtain ⟨a, rfl⟩ := ((Fintype.bijective_iff_injective_and_card g).2
    ⟨fun a b u => i (by rw [← e, ← e, u]), c.trans (Whole.card_B m).symm⟩).2 d
  exact ⟨a, (e a).symm⟩
theorem flat_onto {f : α → Bytes} (h : ∀ c : Bytes, c.length = m → ∃ a, f a = c) :
    ∀ {k} {v : Bytes}, v.length = m * k → ∃ l : List α, l.length = k ∧ l.flatMap f = v
  | 0, v, e => ⟨[], rfl, (List.length_eq_zero_iff.1 e).symm⟩
  | k + 1, v, e => by
    rw [mul_add, mul_one] at e
    obtain ⟨a, ha⟩ := h (v.take m) (by simp; omega)
    obtain ⟨l, hl, e'⟩ := flat_onto h (k := k) (v := v.drop m) (by simp; omega)
    exact ⟨a :: l, by simp [hl], by rw [List.flatMap_cons, ha, e', List.take_append_drop]⟩
theorem each_onto (len : ι → ℕ) : ∀ (l : List ι), l.Nodup → ∀ v : Bytes, v.length = (l.map len).sum →
    ∃ f : ι → Bytes, (∀ j, (f j).length = len j) ∧ l.flatMap f = v
  | [], _, v, e => ⟨fun j => List.replicate (len j) 0, by simp, (List.length_eq_zero_iff.1 e).symm⟩
  | a :: l, d, v, e => by
    rw [List.map_cons, List.sum_cons] at e
    obtain ⟨f, hf, e'⟩ := each_onto len l d.of_cons (v.drop (len a)) (by simp; omega)
    refine ⟨update f a (v.take (len a)), fun j => ?_, ?_⟩
    · by_cases c : j = a
      · subst c; simp; omega
      · rw [update_of_ne c, hf]
    · rw [List.flatMap_cons, update_self, List.flatMap_congr (g := f) fun j hj => update_of_ne (by rintro rfl; exact d.notMem hj) _ _, e',
        List.take_append_drop]
theorem fun_onto {f : α → Bytes} (h : ∀ c : Bytes, c.length = m → ∃ a, f a = c) (e : v.length = m * k) :
    ∃ g : Fin k → α, (List.ofFn g).flatMap f = v := by
  obtain ⟨l, rfl, u⟩ := flat_onto h e; exact ⟨l.get, by rw [List.ofFn_get, u]⟩
theorem digs_onto (e : v.length = 64 * k) : ∃ l, l.length = k ∧ digs l = v := flat_onto (fun _ => of_len) e
theorem flat_keys (e : v.length = 32 * k) : ∃ l, l.length = k ∧ flat l = v := flat_onto (fun _ => of_len) e
theorem wide_onto (e : v.length = 4416) : ∃ w, wide w = v := onto_card wide_len wide_inj (Whole.card_wide rfl) e
theorem wraps_len {t : ℕ} (w : Fin k → Wrap t) : (wraps w).length = 192 * bits t * k := by
  rw [wraps, flat_len _ _ Whole.wrap_len, List.length_ofFn]
theorem wraps_onto {t : ℕ} (ht : 0 < t) (e : v.length = 192 * bits t * k) : ∃ w : Fin k → Wrap t, wraps w = v :=
  onto_card wraps_len (wraps_inj ht) (Whole.card_many (Whole.card_wrap t)) e
theorem members_len (S : Finset (Fin n)) (d : S → Dig) : (members S d).length = 64 * #S := by
  rw [members, List.length_flatMap, ← List.ofFn_eq_map, List.sum_ofFn]
  rw [sum_congr rfl fun j _ => show _ = if j ∈ S then 64 else 0 by split_ifs <;> simp]
  simp [mul_comm]
theorem members_onto (S : Finset (Fin n)) (e : v.length = 64 * #S) : ∃ d, members S d = v :=
  onto_card (members_len S) (members_inj S) (by rw [Fintype.card_fun, Whole.card_B, Fintype.card_coe, pow_mul]) e

theorem mask_iff {j : ℕ} : setMask n m / 2 ^ j % 2 ^ 1 = 1 ↔ ∃ S : {S : Finset (Fin n) // #S = m}, setNo S.1 = j := by
  have i : Injective fun S : {S : Finset (Fin n) // #S = m} => setNo S.1 := fun S S' e => code_inj (congrArg Val.num e)
  rw [setMask, ← sum_image (g := fun S : {S : Finset (Fin n) // #S = m} => setNo S.1) (f := (2 ^ ·)) i.injOn, pow_one,
    ← decide_eq_true_iff (p := _ = 1), ← Nat.testBit_eq_decide_div_mod_eq, ← Nat.mem_bitIndices, ← List.mem_toFinset,
    Finset.toFinset_bitIndices_sum_two_pow]
  simp
theorem setNo_lt (S : Finset (Fin n)) : setNo S < 2 ^ n := by
  rw [setNo_map]; exact Nat.geomSum_lt le_rfl fun k hk => by obtain ⟨i, -, rfl⟩ := mem_map.1 hk; exact i.2

theorem field_body (y : Bytes) {a b : ℕ} (i : ℕ) (hb : b ≤ 25) :
    Stream.field (y.getD · 0) a b i = body y / 2 ^ (8 * a + b * i) % 2 ^ b := by
  have byte (j) : (y.getD j 0).val = body y / 256 ^ j % 256 := by rw [← body_getD, pow8]; rfl
  rw [Stream.field, Whole.field_bytes (N := body y) (Nat.mod_lt _ (by norm_num)) hb (fun _ => byte _) (fun _ => byte _)
    (fun _ => byte _) fun _ => byte _, show 8 * (a + b * i / 8) + b * i % 8 = 8 * a + b * i by omega]
theorem at_self (y : Bytes) : Whole.At (y.getD · 0) 0 y := fun j h => by simp [List.getD_eq_getElem?_getD, h]
theorem under_iff : ∀ k p, under23 k p ↔ ∀ i < 2 ^ k, p / 2 ^ (23 * i) % 2 ^ 23 < 8380417
  | 0, p => by simp [under23]
  | k + 1, p => by
    rw [under23, under_iff k, under_iff k]
    have low (i) (h : i < 2 ^ k) : p % 2 ^ (23 * 2 ^ k) / 2 ^ (23 * i) % 2 ^ 23 = p / 2 ^ (23 * i) % 2 ^ 23 := by
      obtain ⟨d, e⟩ : ∃ d, 23 * 2 ^ k = 23 * i + (23 + d) := ⟨23 * 2 ^ k - 23 * i - 23, by omega⟩
      rw [e, pow_add, Nat.mod_mul_right_div_self, Nat.mod_mod_of_dvd _ (pow_dvd_pow 2 (by omega))]
    have high (i) : p / 2 ^ (23 * 2 ^ k) / 2 ^ (23 * i) = p / 2 ^ (23 * (2 ^ k + i)) := by
      rw [Nat.div_div_eq_div_mul, ← pow_add, mul_add]
    refine ⟨fun ⟨a, b⟩ i hi => ?_, fun h => ⟨fun i hi => low i hi ▸ h i (by omega), fun i hi => high i ▸ h _ (by omega)⟩⟩
    by_cases c : i < 2 ^ k
    · exact low i c ▸ a i c
    · have := b (i - 2 ^ k) (by omega); rwa [high, show 2 ^ k + (i - 2 ^ k) = i by omega] at this
theorem under_wides {l : List ι} (hl : l.length ≤ 10) (w : ι → Wide) :
    under23 14 (body (l.flatMap fun C => wide (w C))) ↔ ∀ C ∈ l, ∀ i, (w C i).val < 8380417 := by
  have val (j) (h : j < l.length) (i : Fin (6 * 256)) : (w l[j] i).val =
      body (l.flatMap fun C => wide (w C)) / 2 ^ (23 * (1536 * j + i)) % 2 ^ 23 := by
    have := ((at_self _).part (f := fun C => wide (w C)) (fun _ => wide_len _) j h).wide
    rw [← this, Stream.wide, field_body _ _ (by norm_num), Fin.val_ofNat, Nat.mod_mod,
      show 8 * (0 + 4416 * j) + 23 * i.val = 23 * (1536 * j + i) by omega]
  rw [under_iff]
  refine ⟨fun h C hC i => ?_, fun h i hi => ?_⟩
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hC
    have := i.2; rw [val j hj]; exact h _ (by omega)
  · by_cases c : i / 1536 < l.length
    · have := h _ (List.getElem_mem c) ⟨i % 1536, by omega⟩
      rwa [val _ c, Nat.div_add_mod] at this
    · have := body_lt (l.flatMap fun C => wide (w C))
      rw [flat_len _ _ fun _ => wide_len _] at this
      rw [Nat.div_eq_of_lt (this.trans_le (Nat.pow_le_pow_right two_pos (by omega)))]; norm_num
end Rime.Counted.Strings
