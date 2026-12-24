import Refine.Nunatak.Proof.Total.Contract
/-! # The names bound the party's marks -/
noncomputable section
namespace Refine.Nunatak
open Aeneas Aeneas.Std Result Common Rust _root_.Nunatak _root_.Nunatak.Protocol Classical Wire

theorem mem_of_look {α β : Type} [BEq α] [LawfulBEq α] {l : List α} {s : List β} (len : l.length = s.length) {a : α} {r : β}
    (h : s[l.idxOf a]? = some r) : a ∈ l := List.idxOf_lt_length_iff.1 (len ▸ (List.getElem?_eq_some_iff.1 h).1)
variable {O : Oracles} {K : Keys} {p : Party} {x : nunatak.party.Party} {N : Notes} {st : Protocol.State etaMac}
/-- The names of the party's batches, nonces and attempts are names of the model. -/
theorem Tracks.named (T : Tracks O K p x N st) : (∀ b ∈ x.batches.val, bytes b.sid.val ∈ N.names.batches) ∧
    (∀ m ∈ (N.party p).nonces, m.id ∈ N.names.nonces.map (·.1)) ∧
    ∀ t < (N.party p).attempts.length, (N.party p).id t ∈ N.names.attempts := by
  obtain ⟨-, -, -, lb, ln, la⟩ := T.2.names
  refine ⟨fun b hb => ?_, fun m hm => ?_, fun t ht => ?_⟩
  · obtain ⟨B, e, -⟩ := T.1.batches b hb
    exact mem_of_look lb e
  · obtain ⟨k, e, -⟩ := T.2.nonces m hm
    exact mem_of_look (by simpa using congrArg List.length ln) e
  · obtain ⟨m, -, r, e, -⟩ := T.2.attempts t _ (List.getElem?_eq_getElem ht)
    exact mem_of_look la e
theorem Tracks.notes (T : Tracks O K p x N st) : (N.party p).batches.map (·.1) = x.batches.val.map (fun b => bytes b.sid.val) ∧
    (N.party p).nonces.map (·.id) = x.nonces.val.map (fun m => oldName m.name) ∧
    (N.party p).attempts.length = x.attempts.val.length := by
  have h := T.1.marks.1
  simp only [marks, Prod.mk.injEq] at h
  obtain ⟨a, b, c⟩ := h
  rw [← a, ← b, ← c]
  simp [Function.comp_def]
variable [nunatak.Ext] {S : List Bytes}
theorem Marked'.counts (h : Marked' S x) : x.batches.val.length ≤ S.length ∧ x.nonces.val.length ≤ 64 * S.length ∧
    x.attempts.val.length ≤ 64 * S.length ∧ ∀ b ∈ x.batches.val, bytes b.sid.val ∈ S := by
  obtain ⟨K, p, N, st, T, ⟨-, -, o₃, o₄⟩, rfl⟩ := h
  obtain ⟨a, b, c⟩ := T.named
  obtain ⟨u, v, w⟩ := T.notes
  obtain ⟨d₁, d₂, d₃⟩ := T.2.apart
  have l₁ := (List.subperm_of_subset d₁ (l₂ := N.names.batches) fun s hs => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 (u ▸ hs); exact a y hy).length_le
  have l₂ := (List.subperm_of_subset d₂ (l₂ := N.names.nonces.map (·.1)) fun s hs => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs; exact b y hy).length_le
  have l₃ := (List.subperm_of_subset d₃ (l₂ := N.names.attempts) fun s hs => by
    obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hs; exact c y (List.mem_range.1 hy)).length_le
  rw [u] at l₁
  rw [v] at l₂
  simp only [List.length_map, List.length_range, w] at l₁ l₂ l₃
  exact ⟨l₁, by omega, by omega, a⟩
theorem Marked'.nonces (h : Marked' S x) : (∀ m ∈ x.nonces.val, bytes m.name.sid.val ∈ S ∧ m.name.number.val < 64) ∧
    (x.nonces.val.map (·.name)).Nodup := by
  obtain ⟨K, p, N, st, T, ⟨o, -⟩, rfl⟩ := h
  have v := T.notes.2.1
  refine ⟨fun m hm => ?_, .of_map oldName (by rw [List.map_map]; exact v ▸ T.2.apart.2.1)⟩
  obtain ⟨k, hk, e⟩ := List.mem_map.1 (v ▸ List.mem_map_of_mem (f := fun m : nunatak.party.NonceMark => oldName m.name) hm)
  obtain ⟨z, hz, e'⟩ := List.mem_map.1 (T.named.2.1 k hk)
  have := o z hz
  rwa [e', e] at this
theorem Marked'.nodup (h : Marked' S x) : S.Nodup := by
  obtain ⟨K, p, N, st, T, -, rfl⟩ := h
  exact T.2.names.1

end Refine.Nunatak
