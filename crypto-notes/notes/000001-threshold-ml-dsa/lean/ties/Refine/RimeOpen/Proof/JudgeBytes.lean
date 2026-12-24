import Refine.RimeOpen.Proof.Commit
/-! # The outcomes that the bytes of a Sign value stand for -/
noncomputable section
namespace Rime.Tie.OpenTie
variable [Form]
set_option linter.unusedSectionVars false
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result Rust rime Rime.Encoding Rime.Open
open Common hiding fixed
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {O : Oracles φ κ} {y : group.Group} {g : Group (G φ κ)}

/-- The bytes that an outcome with this code brings, and those of the first m outcomes. -/
def width (c : ℕ) : ℕ := if c = 1 then 3200 else if c = 2 then 48 else 0
def placeN (l : List ℕ) (m : ℕ) : ℕ := ((l.take m).map width).sum
def decodeAt (c : ℕ) (b : Bytes) : Outcome :=
  if c = 1 then .answer fun i => 2 ^ 19 - ((streamOf b).field 0 20 i.val : ℕ) else if c = 2 then .excuse (fix 48 b)
  else if c = 0 then .idle else .mark
def Small : Outcome → Prop | .answer z => ∀ i, (z i).natAbs < 2 ^ 19 | _ => True
theorem slot_le (c : ℕ) : width c ≤ 3200 := by unfold width; split_ifs <;> omega
theorem placeN_succ {l : List ℕ} {m : ℕ} (h : m < l.length) : placeN l (m + 1) = placeN l m + width l[m]! := by
  rw [placeN, List.take_add_one, List.getElem?_eq_getElem h, getElem!_pos l m h, List.map_append, List.sum_append]; simp [placeN]
theorem placeN_le (l : List ℕ) : ∀ m, placeN l m ≤ 3200 * m
  | 0 => by simp [placeN]
  | m + 1 => by
    have := placeN_le l m
    by_cases h : m < l.length
    · rw [placeN_succ h]; have := slot_le l[m]!; omega
    · rw [placeN, List.take_of_length_le (by omega), ← List.take_of_length_le (l := l) (i := m) (by omega)]; unfold placeN at this; omega
theorem placeN_mono (l : List ℕ) {m : ℕ} : ∀ {n}, m ≤ n → n ≤ l.length → placeN l m ≤ placeN l n := fun {n} h hn => by
  induction h with
  | refl => rfl
  | step _ ih => rw [placeN_succ hn]; have := ih (by omega); omega
theorem outcome_len (v : Outcome) : (outcomeBytes v).length = width (codeOf v) := by
  cases v <;> simp [outcomeBytes, codeOf, width, bitPack_length]
theorem decode_code {c : ℕ} (hc : c < 4) (b : Bytes) : codeOf (decodeAt c b) = c := by
  interval_cases c <;> rfl
theorem decode_bytes {c : ℕ} (hc : c < 4) {b : Bytes} (hb : b.length = width c) : outcomeBytes (decodeAt c b) = b := by
  interval_cases c
  · exact (List.eq_nil_of_length_eq_zero hb).symm
  · refine Eq.trans ?_ (bitPack_field (n := 160) (b := 20) (by norm_num) b hb)
    exact congrArg (bitPack 20) (funext fun i => by simp)
  · exact bytes_fix_self _ hb
  · exact (List.eq_nil_of_length_eq_zero hb).symm
theorem decode_self {v : Outcome} (h : Small v) : decodeAt (codeOf v) (outcomeBytes v) = v := by
  cases v with
  | answer z =>
    refine congrArg Outcome.answer (funext fun i => ?_)
    have a := h i
    have e := field_bitPack (n := 160) (b := 20) (by norm_num) (fun i => (2 ^ 19 - z i).toNat) (fun i => by have := h i; omega) i
    rw [outcomeBytes]; erw [e]; omega
  | excuse cs => exact congrArg Outcome.excuse (fix_B _)
  | _ => rfl
/-- The outcomes that the codes l and the bytes after them stand for. -/
def decodeAll (K : ℕ) (l : List ℕ) (b : Bytes) (m : Fin K) : Outcome := decodeAt l[m.val]! ((b.drop (placeN l m)).take (width l[m.val]!))
theorem flat_take {K : ℕ} {l : List ℕ} {f : Fin K → Bytes} (hl : l.length = K) (hf : ∀ m, (f m).length = width l[m.val]!) :
    ∀ m ≤ K, (((List.finRange K).take m).flatMap f).length = placeN l m
  | 0, _ => by simp [placeN]
  | m + 1, h => by
    rw [take_next h, List.flatMap_append, List.length_append, flat_take hl hf m (by omega), placeN_succ (by omega)]; simp [hf]
theorem flat_slot {K : ℕ} {l : List ℕ} {f : Fin K → Bytes} (hl : l.length = K) (hf : ∀ m, (f m).length = width l[m.val]!) (m : Fin K) :
    (((List.finRange K).flatMap f).drop (placeN l m)).take (width l[m.val]!) = f m := by
  rw [← List.take_append_drop (m + 1) (List.finRange K), take_next m.isLt, List.flatMap_append, List.flatMap_append, List.append_assoc,
    List.drop_left' (flat_take hl hf m m.isLt.le), List.flatMap_singleton, List.take_left' (hf m)]
theorem flat_slots {K : ℕ} {l : List ℕ} (hl : l.length = K) (b : Bytes) : ∀ m ≤ K,
    (((List.finRange K).take m).flatMap fun k : Fin K => (b.drop (placeN l k)).take (width l[k.val]!)) = b.take (placeN l m)
  | 0, _ => by simp [placeN]
  | m + 1, h => by
    rw [take_next h, List.flatMap_append, flat_slots hl b m (by omega), placeN_succ (by omega), List.take_add]; simp
theorem decodeAll_bytes {K : ℕ} {l : List ℕ} (hl : l.length = K) (h4 : ∀ m : Fin K, l[m.val]! < 4) {b : Bytes} (hb : b.length = placeN l K) :
    ((List.finRange K).flatMap fun m => outcomeBytes (decodeAll K l b m)) = b := by
  have := flat_slots hl b K le_rfl
  rw [List.take_of_length_le (by simp), List.take_of_length_le hb.le] at this
  refine Eq.trans (List.flatMap_congr fun m _ => decode_bytes (h4 m) ?_) this
  have := placeN_mono l (m := m + 1) m.isLt hl.ge
  rw [placeN_succ (by omega)] at this
  simp only [List.length_take, List.length_drop]; omega
theorem codes_joined {K : ℕ} (c : Fin K → ℕ) : ∑ k : Fin K, c k * 4 ^ k.val = joined 2 (fun k => if h : k < K then c ⟨k, h⟩ else 0) K := by
  rw [joined, ← Fin.sum_univ_eq_sum_range (fun k => (if h : k < K then c ⟨k, h⟩ else 0) * 2 ^ (2 * k))]
  exact Finset.sum_congr rfl fun k _ => by simp [pow_mul]
theorem codes_number {K : ℕ} {c : Fin K → ℕ} (h : ∀ k, c k < 4) : Rust.number (codesBytes c) < 2 ^ (2 * K) ∧
    ∀ k : Fin K, Rust.number (codesBytes c) / 2 ^ (2 * k.val) % 2 ^ 2 = c k := by
  have a : ∀ k < K, (if h : k < K then c ⟨k, h⟩ else 0) < 2 ^ 2 := fun k hk => by simpa [hk] using h _
  have lt := joined_lt a
  have e : Rust.number (codesBytes c) = joined 2 (fun k => if h : k < K then c ⟨k, h⟩ else 0) K := by
    rw [codesBytes, number_le, codes_joined, Nat.mod_eq_of_lt]
    exact lt.trans_le (by rw [pow256]; exact Nat.pow_le_pow_right (by norm_num) (by omega))
  exact ⟨e ▸ lt, fun k => by rw [e, joined_digit a k.isLt]; simp⟩
theorem codes_of {K : ℕ} {x : Bytes} (hx : x.length = (2 * K + 7) / 8) (h : Rust.number x < 2 ^ (2 * K)) :
    codesBytes (fun k : Fin K => Rust.number x / 2 ^ (2 * k.val) % 2 ^ 2) = x := by
  have e : ∑ k : Fin K, Rust.number x / 2 ^ (2 * k.val) % 2 ^ 2 * 4 ^ k.val = Rust.number x := by
    have := joined_digits 2 (Rust.number x) K
    rw [Nat.mod_eq_of_lt h, joined, ← Fin.sum_univ_eq_sum_range (fun k => Rust.number x / 2 ^ (2 * k) % 2 ^ 2 * 2 ^ (2 * k))] at this
    rw [← this]; exact Finset.sum_congr rfl fun k _ => by rw [this, pow_mul]; rfl
  rw [codesBytes, e, ← hx, le_of_number]
theorem list_at (l : Digests ℓ) (k : Index ℓ) : ((listBytes l).drop (128 * k.val)).take 128 = (l k).1.bytes ++ (l k).2.bytes := by
  have e : listBytes l = (List.finRange _).flatMap fun k => B.bytes (fix 128 ((l k).1.bytes ++ (l k).2.bytes)) := by
    rw [listBytes, List.ofFn_eq_map, List.flatMap_map]
    exact List.flatMap_congr fun k _ => (bytes_fix_self _ (by simp)).symm
  rw [e, row_slot _ _ (j := k) (by simp), bytes_fix_self _ (by simp)]
end Rime.Tie.OpenTie
