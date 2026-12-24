import Common.Hops.Proof.Eval
import Common.Tools.Prog
import Rime.Estimates.Proof.HashBytes.Base
noncomputable section
namespace Rime.Estimates.Whole
open Classical Finset Function Shared.Games Common Rime.Estimates.Encoding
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
theorem wraps_le {t k : ℕ} (ht : t ≤ 5) (hk : k ≤ 1000) (x : Fin k → Rime.Wrap t) : (wraps x).length ≤ 2 ^ 40 := by
  have hb : bits t ≤ 13 := Nat.size_le.2 (by omega)
  have := flat_le_mem (f := wrapBytes (t := t)) (m := 2496) (l := List.ofFn x) fun z _ => by rw [wrapBytes, bitPack_length]; omega
  rw [List.length_ofFn] at this; exact this.trans (by omega)
theorem members_le {n : ℕ} (hn : n ≤ 10) (S : Finset (Fin n)) (d : S → Dig) : (members S d).length ≤ 2 ^ 40 := by
  have := flat_le_mem (f := fun j => if h : j ∈ S then (d ⟨j, h⟩).bytes else []) (m := 64) (l := List.finRange n) fun j _ => by
    split_ifs <;> simp
  rw [List.length_finRange] at this; exact this.trans (by omega)
theorem cts_le {k : ℕ} (hk : k ≤ 1000) {c : Fin k → Bytes} (h : ∀ i, (c i).length = 48) : (List.ofFn c).flatten.length ≤ 2 ^ 40 := by
  have := flat_le_mem (f := id) (m := 48) (l := List.ofFn c) fun x e => by obtain ⟨i, rfl⟩ := List.mem_ofFn.1 e; exact (h i).le
  rw [List.length_ofFn, List.flatMap_id] at this; exact this.trans (by omega)
end Rime.Estimates.Whole
