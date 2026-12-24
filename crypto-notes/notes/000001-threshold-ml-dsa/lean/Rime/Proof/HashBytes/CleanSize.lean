import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Proof.Encoding.OneBase
import Rime.Proof.Encoding.OneSpec
noncomputable section
namespace Rime.Whole
open Classical Finset Function Shared.Games Common Rime.Encoding
theorem flat_le_mem {α : Type} {f : α → Bytes} {m : ℕ} {l : List α} (h : ∀ x ∈ l, (f x).length ≤ m) : (l.flatMap f).length ≤ m * l.length := by
  induction l with
  | nil => exact le_rfl
  | cons a l ih =>
    have := h a (by simp); have := ih fun x e => h x (by simp [e])
    rw [List.flatMap_cons, List.length_append, List.length_cons, Nat.mul_succ]; omega
theorem frame_lt {s : String} {p : List Bytes} (hs : (padded s).length = 64) (hp : p.length ≤ 8) (h : ∀ x ∈ p, x.length ≤ 2 ^ 40) :
    (frame s p).length < 2 ^ 64 := by
  have := flat_le_mem (f := fun x => le64 x.length ++ x) (m := 2 ^ 41) (l := p) fun x e => by
    have := h x e; rw [List.length_append, le64_length]; omega
  rw [frame_eq, List.length_append, hs]; omega
theorem wraps_le {t k : ℕ} (ht : t ≤ 5) (hk : k ≤ 1000) (x : Fin k → Wrap t) : (wraps x).length ≤ 2 ^ 40 := by
  have hb : bits t ≤ 13 := Nat.size_le.2 (by omega)
  have := flat_le_mem (f := wrapBytes (t := t)) (m := 2496) (l := List.ofFn x) fun z _ => by rw [wrapBytes, bitPack_length]; omega
  rw [List.length_ofFn] at this; exact this.trans (by omega)
theorem members_le {n : ℕ} (hn : n ≤ 5) (S : Finset (Fin n)) (d : S → Dig) : (members S d).length ≤ 2 ^ 40 := by
  have := flat_le_mem (f := fun j => if h : j ∈ S then (d ⟨j, h⟩).bytes else []) (m := 64) (l := List.finRange n) fun j _ => by
    split_ifs <;> simp
  rw [List.length_finRange] at this; exact this.trans (by omega)
theorem list_le {ℓ : Line} (hk : ℓ.K ≤ 900) (l : Open.Digests ℓ) : (listBytes l).length ≤ 2 ^ 40 := by
  have := flat_le_mem (f := fun x : Dig × Dig => x.1.bytes ++ x.2.bytes) (m := 128) (l := List.ofFn l) fun _ _ => by simp
  rw [List.length_ofFn] at this; exact this.trans (by omega)
theorem cts_le {k : ℕ} (hk : k ≤ 1000) {c : Fin k → Bytes} (h : ∀ i, (c i).length = 48) : (List.ofFn c).flatten.length ≤ 2 ^ 40 := by
  have := flat_le_mem (f := id) (m := 48) (l := List.ofFn c) fun x e => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 e; exact (h i).le
  rw [List.length_ofFn, List.flatMap_id] at this; exact this.trans (by omega)
theorem sizeOpen {ℓ : Line} {W : World ℓ.n} (hn : ℓ.n ≤ 5) (ht : ℓ.t ≤ 5) (hk : ℓ.K ≤ 900) (x : Open.Point ℓ W)
    (h : ∀ gid mu S pick cms sealed, x = .ct gid mu S pick cms sealed → mu.length = 64) : (inputOpen x).length < 2 ^ 64 := by
  cases x <;> refine frame_lt (by decide +kernel) (by simp) ?_ <;>
    simp only [List.forall_mem_cons, bytes_length, le16_length, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  case handle l => exact list_le hk l
  case ct => exact ⟨by omega, (h _ _ _ _ _ _ rfl).le.trans (by omega), by omega, by omega, members_le hn .., wraps_le ht (by omega) _⟩
  all_goals omega
theorem padded_length {s : String} (h : s.length ≤ 64) : (padded s).length = 64 := by
  simp only [padded, ascii, List.length_append, List.length_map, String.length_toList, List.length_replicate]; omega
theorem sizeMasked {ρ : Row} {W : World ρ.n} (hn : ρ.n ≤ 5) (ht : ρ.t ≤ 5) (hk : ρ.K ≤ 900) {pre : String} (hf : pre.length ≤ 16)
    (x : Masked.Point ρ W) (s : SizedMasked x)
    (h : ∀ gid mu S cms sealed, x = .session gid mu S cms sealed → mu.length = 64) : (inputMasked pre x).length < 2 ^ 64 := by
  have hd (s : String) (l : s.length ≤ 48) : (padded (pre ++ s)).length = 64 :=
    padded_length (by rw [String.length_append]; omega)
  cases x <;> refine frame_lt (hd _ (by decide)) (by simp) ?_ <;>
    simp only [List.forall_mem_cons, bytes_length, le16_length, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  case session => exact ⟨by omega, (h _ _ _ _ _ rfl).le.trans (by omega), by omega, members_le hn .., wraps_le (by decide) (by omega) _⟩
  case challenges => exact ⟨by omega, cts_le (by omega) s⟩
  all_goals omega
end Rime.Whole
