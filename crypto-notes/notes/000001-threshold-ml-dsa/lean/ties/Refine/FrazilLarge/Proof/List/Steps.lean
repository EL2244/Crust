import Refine.FrazilLarge.Proof.List.Base
/-! # Steps in turn, and the tail of a string -/
noncomputable section
namespace Refine.FrazilLarge.Lists
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil_large Refine.SeedEngine Refine.SeedEngine.Proof Refine.LargeEngine Classical
open frazil_large.profile (Profile)
open frazil_large.list (Signer Position)
open frazil_large.stock (Attempt Kit Load)
open seed_engine (Abort)
open Common (Bytes)
open Refine.Mldsa (read Gives)
open Refine.Frazil (Ident Chosen challengeBytes under)

variable {α β : Type}
theorem mapM_step {f : α → Try β} {L : List α} {k : ℕ} (hk : k < L.length) {z ys} (e : L.mapM f = some z)
    (h : (L.take k).mapM f = some (.ok ys)) : (∃ e, f L[k] = some (.error e) ∧ z = .error e) ∨
      ∃ b, f L[k] = some (.ok b) ∧ (L.take (k + 1)).mapM f = some (.ok (ys ++ [b])) := by
  have split : L = L.take k ++ L[k] :: L.drop (k + 1) := by simp
  rw [split, List.mapM_append, h, List.mapM_cons] at e
  rw [List.take_succ_eq_append_getElem hk, List.mapM_append, h, List.mapM_cons]
  generalize f L[k] = x at e ⊢
  rcases x with _ | e' | b
  · cases e
  · exact .inl ⟨e', rfl, (Option.some.inj e).symm⟩
  · exact .inr ⟨b, rfl, rfl⟩
theorem foldlM_step {f : β → ℕ → Try β} {c k : ℕ} (hk : k < c) {a₀ a z} (e : (List.range c).foldlM f a₀ = some z)
    (h : (List.range k).foldlM f a₀ = some (.ok a)) : (∃ e, f a k = some (.error e) ∧ z = .error e) ∨
      ∃ b, f a k = some (.ok b) ∧ (List.range (k + 1)).foldlM f a₀ = some (.ok b) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_lt hk
  rw [show k + d + 1 = k + (d + 1) from rfl, List.range_add, List.foldlM_append, h, List.range_succ_eq_map, List.map_cons] at e
  rw [List.range_succ, List.foldlM_append, h]
  change (f a k >>= _) = _ at e
  change _ ∨ ∃ b, _ ∧ (f a k >>= _) = _
  generalize f a k = x at e ⊢
  rcases x with _ | e' | b
  · cases e
  · exact .inl ⟨e', rfl, (Option.some.inj e).symm⟩
  · exact .inr ⟨b, rfl, rfl⟩
theorem tail_split {v : List U8} {A B : Bytes} {a : ℕ} (e : bytes v = A ++ B) (ha : a = A.length) :
    bytes (v.drop a) = B ∧ ∀ y : List U8, y.length = B.length → bytes (v.setSlice! a y) = A ++ bytes y := by
  have l : v.length = a + B.length := by simpa [ha] using congrArg List.length e
  refine ⟨by rw [bytes_drop, e, List.drop_left' ha.symm], fun y hy => ?_⟩
  rw [List.setSlice!, show min y.length (v.length - a) = y.length by omega, List.take_length, List.drop_of_length_le (by omega), List.append_nil,
    bytes_append, bytes_take, e, List.take_left' ha.symm]
theorem slice_all (l : List α) {n : ℕ} (h : l.length ≤ n) : l.slice 0 n = l := by simp [List.slice, List.take_of_length_le h]
theorem rank_lt {p : Profile} {j : ℕ} {l : list.List} (h : FitList p j (opened l)) : l.rank.val < l.signers.val.length ∧
    l.signers.val[l.rank.val]!.val = j ∧ l.signers.val.length = p.t.val ∧ (nats l.signers.val).Nodup := by
  obtain ⟨⟨rise, len, mem⟩, rank⟩ := h.signers
  have lt := List.idxOf_lt_length_of_mem mem
  have get := List.getElem_idxOf lt
  simp only [opened] at rise len rank lt get
  simp only [← rank] at get
  rw [← rank, nats_length] at lt
  exact ⟨lt, by rw [← get, getElem!_pos l.signers.val _ lt]; simp [nats], by simpa using len, rise.1.imp Nat.ne_of_lt⟩

end Refine.FrazilLarge.Lists
