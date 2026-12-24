import Refine.RimeWiderBound.Statement.Steps
import Refine.RimeWider.Proof.Sets
/-! # The exclusive or over the other signers -/
noncomputable section
namespace Refine.RimeWider.Bound
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar rime_wider
open Common hiding fixed part
open Fips204 (part)
open Rime (xorBytes)

theorem xor_length (x y : Bytes) : (xorBytes x y).length = min x.length y.length := by simp [xorBytes]
/-- The members among the first k that differ from i. -/
def upTo (S : Parties) (i k : ℕ) : List ℕ := ((members S).take k).filter (· ≠ i)
theorem upTo_succ {S : Parties} (i : ℕ) {k : ℕ} (h : k < (members S).length) :
    upTo S i (k + 1) = upTo S i k ++ if (members S)[k] = i then [] else [(members S)[k]] := by
  rw [upTo, List.take_succ_eq_append_getElem h, List.filter_append]
  split <;> simp [upTo, *]
theorem upTo_all (S : Parties) (i : ℕ) : upTo S i (members S).length = (members S).erase i := by
  rw [upTo, List.take_length, (Sets.members_nodup S).erase_eq_filter]
  exact List.filter_congr fun x _ => by by_cases c : x = i <;> simp [c]
theorem others_length {S : Parties} {i : ℕ} (h : i ∈ S) : ((members S).erase i).length = S.card - 1 := by
  rw [List.length_erase_of_mem (mem_members.2 h), members_length]
theorem upTo_lt {S : Parties} {i k : ℕ} (hi : i ∈ S) (h : k < (members S).length) (ne : (members S)[k] ≠ i) :
    (upTo S i k).length + 1 ≤ S.card - 1 := by
  have s : (upTo S i (k + 1)).Sublist (upTo S i (members S).length) := (List.take_sublist_take_left (by omega)).filter _
  have := s.length_le
  rwa [upTo_all, others_length hi, upTo_succ i h, if_neg ne, List.length_append] at this
theorem fold_length {n : ℕ} {f : ℕ → Bytes} : ∀ (l : List ℕ) {x : Bytes}, x.length = n → (∀ j ∈ l, (f j).length = n) →
    (l.foldl (fun y j => xorBytes y (f j)) x).length = n
  | [], _, h, _ => h
  | j :: l, x, h, k => fold_length l (by rw [xor_length, h, k j List.mem_cons_self, min_self]) fun i hi => k i (List.mem_cons_of_mem _ hi)
/-- The place of member m in the list without member a. -/
theorem idx_erase {l : List ℕ} (nd : l.Nodup) {a m : ℕ} (ha : a < l.length) (hm : m < l.length) (ne : a ≠ m) :
    (l.erase l[a]).idxOf l[m] = if m < a then m else m - 1 := by
  rw [nd.erase_getElem a ha]
  have lt : (if m < a then m else m - 1) < (l.eraseIdx a).length := by rw [List.length_eraseIdx_of_lt ha]; split <;> omega
  have : (l.eraseIdx a)[if m < a then m else m - 1] = l[m] := by
    rw [List.getElem_eraseIdx]
    split_ifs <;> first | rfl | omega | (congr 1; omega)
  rw [← this, (nd.eraseIdx a).idxOf_getElem]
theorem xor_twice {x y : Bytes} (h : x.length = y.length) : xorBytes (xorBytes x y) y = x := by
  refine List.ext_getElem (by simp [xor_length, h]) fun i h1 h2 => Fin.ext ?_
  have b (u v : Fin 256) : (u.val ^^^ v.val) % 256 = u.val ^^^ v.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) u.isLt v.isLt)
  simp only [xorBytes, List.getElem_zipWith, Fin.val_ofNat, b, Nat.xor_xor_cancel_right]
  exact Nat.mod_eq_of_lt (Fin.isLt _)
theorem xor_swap (x y z : Bytes) : xorBytes (xorBytes x y) z = xorBytes (xorBytes x z) y := by
  refine List.ext_getElem (by simp only [xor_length]; omega) fun i h1 h2 => Fin.ext ?_
  have b (u v : Fin 256) : (u.val ^^^ v.val) % 256 = u.val ^^^ v.val := Nat.mod_eq_of_lt (Nat.xor_lt_two_pow (n := 8) u.isLt v.isLt)
  simp only [xorBytes, List.getElem_zipWith, Fin.val_ofNat, b, Nat.xor_assoc]
  rw [Nat.xor_comm (y[i]'_).val]
theorem fold_in (f : ℕ → Bytes) (z : Bytes) : ∀ (l : List ℕ) (x : Bytes),
    l.foldl (fun y j => xorBytes y (f j)) (xorBytes x z) = xorBytes (l.foldl (fun y j => xorBytes y (f j)) x) z
  | [], _ => rfl
  | j :: l, x => by rw [List.foldl_cons, xor_swap, fold_in f z l, List.foldl_cons]
/-- The same values twice give the start back. -/
theorem fold_twice {n : ℕ} {f : ℕ → Bytes} : ∀ (l : List ℕ) {x : Bytes}, x.length = n → (∀ j ∈ l, (f j).length = n) →
    l.foldl (fun y j => xorBytes y (f j)) (l.foldl (fun y j => xorBytes y (f j)) x) = x
  | [], _, _, _ => rfl
  | j :: l, x, h, k => by
    have k' : ∀ i ∈ l, (f i).length = n := fun i hi => k i (List.mem_cons_of_mem _ hi)
    rw [List.foldl_cons, List.foldl_cons, fold_in, fold_twice l (by rw [xor_length, h, k j List.mem_cons_self, min_self]) k',
      xor_twice (h.trans (k j List.mem_cons_self).symm)]
end Refine.RimeWider.Bound
