import Refine.NunatakCores.Statement.Pool
noncomputable section
namespace Refine.NunatakCores
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Classical
open Common (Bytes)

section Lists
variable {α β : Type}
theorem out_concat (l : List α) (x : α) (i : ℕ) : out (l ++ [x]) i = l.set i x := by
  simp only [out, List.getLast?_concat, Option.elim_some]
  by_cases h : i < l.length
  · rw [List.set_append_left _ _ h, List.dropLast_concat]
  · rw [List.set_append_right _ _ (by omega), List.set_eq_of_length_le (l := l) (by omega)]
    cases i - l.length <;> simp
@[simp] theorem out_nil (i : ℕ) : out ([] : List α) i = [] := rfl
theorem out_length (l : List α) (i : ℕ) : (out l i).length = l.length - 1 := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩ <;> simp [out_concat]
theorem out_map (f : α → β) (l : List α) (i : ℕ) : out (l.map f) i = (out l i).map f := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
  · rfl
  · simp [out_concat, List.map_set]
theorem out_perm {l : List α} {i : ℕ} (h : i < l.length) : (out l i).Perm (l.eraseIdx i) := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
  · simp at h
  · rw [List.concat_eq_append] at *
    rw [out_concat]
    by_cases c : i < l.length
    · rw [List.eraseIdx_append_of_lt_length c]
      exact (List.set_perm_cons_eraseIdx c x).trans (List.perm_append_singleton _ _).symm
    · obtain rfl : i = l.length := by simp at h; omega
      rw [List.set_eq_of_length_le le_rfl, List.eraseIdx_append_of_length_le le_rfl]
      simp
theorem perm_cons_out {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) : l.Perm (a :: out l i) := by
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 h
  exact (List.getElem_cons_eraseIdx_perm hi).symm.trans ((out_perm hi).symm.cons _)
theorem out_subperm (l : List α) (i : ℕ) : (out l i).Subperm l := by
  by_cases h : i < l.length
  · exact (out_perm h).subperm.trans (List.eraseIdx_sublist l i).subperm
  · rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
    · exact List.Subperm.refl _
    · rw [List.concat_eq_append] at *
      rw [out_concat, List.set_eq_of_length_le (by simp at h; omega)]
      exact (List.sublist_append_left _ _).subperm
theorem mem_out {l : List α} {i : ℕ} {x : α} (h : x ∈ out l i) : x ∈ l := (out_subperm l i).subset h
theorem mem_out_of_ne {l : List α} {i : ℕ} {a x : α} (h : l[i]? = some a) (hx : x ∈ l) (hne : x ≠ a) : x ∈ out l i :=
  (List.mem_cons.1 ((perm_cons_out h).subset hx)).resolve_left hne
theorem out_before {l : List α} {i j : ℕ} (hi : i < l.length) (hj : j < i) : (out l i)[j]? = l[j]? := by
  rcases List.eq_nil_or_concat l with rfl | ⟨l, x, rfl⟩
  · rfl
  · rw [List.concat_eq_append] at *
    rw [out_concat, List.getElem?_set_ne (by omega), List.getElem?_append_left (by simp at hi; omega)]
theorem out_filter {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) (p : α → Bool) (hp : p a = false) :
    ((out l i).filter p).Perm (l.filter p) := by
  simpa [hp] using ((perm_cons_out h).filter p).symm
theorem not_mem_out {l : List α} {i : ℕ} {a : α} (h : l[i]? = some a) (hn : l.Nodup) : a ∉ out l i :=
  (List.nodup_cons.1 ((perm_cons_out h).nodup_iff.1 hn)).1
theorem nodup_of_subperm {l l' : List α} (h : l.Subperm l') (hn : l'.Nodup) : l.Nodup := by
  obtain ⟨t, p, s⟩ := h
  exact p.nodup_iff.1 (hn.sublist s)
end Lists

@[simp] theorem Kept.freed_id (s : Stand) (h : Kept) : (h.freed s).id = h.id := by unfold Kept.freed; split <;> rfl
@[simp] theorem Kept.freed_item (s : Stand) (h : Kept) : (h.freed s).item = h.item := by unfold Kept.freed; split <;> rfl
theorem Kept.freed_state (s : Stand) (h : Kept) : (h.freed s).state = if h.state = s then .free else h.state := by
  unfold Kept.freed; split <;> rfl
theorem Kept.freed_of_ne {s : Stand} {h : Kept} (hs : h.state ≠ s) : h.freed s = h := if_neg hs

namespace Memory
variable {φ : Type} {m : Memory φ}
theorem find_some {x : Ident} {i : ℕ} (h : m.find x = some i) : ∃ k ∈ m.items[i]?, k.id = x := by
  have := List.mem_of_getLast? h
  simpa using (List.mem_filter.1 this).2
theorem find_none {x : Ident} (h : m.find x = none) : x ∉ m.names := by
  intro hx
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hx
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hk
  have : i ∈ (List.range m.items.length).filter fun j => ∃ h ∈ m.items[j]?, h.id = m.items[i].id := by simp [hi]
  rw [List.getLast?_eq_none_iff.1 h] at this
  simp at this
theorem attempt_some {s : Bytes} {k i : ℕ} (h : m.attempt s k = some i) : ∃ a ∈ m.attempts[i]?, a.key.2 = k ∧ s <+: a.key.1 := by
  obtain ⟨hi, h1, -⟩ := List.findIdx?_eq_some_iff_getElem.1 h
  exact ⟨_, List.getElem?_eq_getElem hi, by simpa using h1⟩
theorem attempt_none {s : Bytes} {k : ℕ} (h : m.attempt s k = none) : ∀ a ∈ m.attempts, ¬ (a.key.2 = k ∧ s <+: a.key.1) := by
  intro a ha
  simpa using List.findIdx?_eq_none_iff.1 h a ha
theorem close_eq {i : ℕ} {a : Opened φ} (h : m.attempts[i]? = some a) :
    m.close i = ⟨m.items.map (Kept.freed (.bound a.key)), out m.attempts i⟩ := by simp [close, h]
theorem close_none {i : ℕ} (h : m.attempts[i]? = none) : m.close i = m := by simp [close, h]
theorem closeHolder_cases (m : Memory φ) (s : Stand) : m.closeHolder s = m ∨ ∃ i, m.closeHolder s = m.close i := by
  cases s with
  | bound x =>
    cases h : m.attempt x.1 x.2 with
    | none => left; simp [closeHolder, h]
    | some i => right; exact ⟨i, by simp [closeHolder, h]⟩
  | _ => left; rfl
theorem drop_eq {i : ℕ} {h : Kept} (e : m.items[i]? = some h) : m.drop i = (m.erase i).closeHolder h.state := by simp [drop, e]
theorem drop_none {i : ℕ} (e : m.items[i]? = none) : m.drop i = m := by simp [drop, e]
theorem spend_some {i part : ℕ} {h : Kept} {m' : Memory φ} (e : m.spend i part = some (h, m')) :
    ∃ a j, m.attempts[i]? = some a ∧ a.names[part]? = some h.id ∧ m.find h.id = some j ∧ m.items[j]? = some h ∧
      h.state = .bound a.key ∧ m' = m.erase j := by
  simp only [spend, Option.bind_eq_bind, Option.bind_eq_some_iff] at e
  obtain ⟨a, ha, x, hx, j, hj, k, hk, e⟩ := e
  split at e
  · simp only [Option.some.injEq, Prod.mk.injEq] at e
    obtain ⟨rfl, rfl⟩ := e
    obtain ⟨k', hk', rfl⟩ := find_some hj
    obtain rfl : k' = k := by simpa [hk] using hk'.symm
    exact ⟨a, j, ha, hx, hj, hk, ‹_›, rfl⟩
  · simp at e

/-- An invariant of a sweep, by the steps that are left and the place. -/
theorem sweep_ind {hit : Memory φ → ℕ → Prop} {act : Memory φ → ℕ → Memory φ} (I : ℕ → ℕ → Memory φ → Prop)
    (hact : ∀ n i m, I (n + 1) i m → hit m i → I n i (act m i)) (hskip : ∀ n i m, I (n + 1) i m → ¬ hit m i → I n (i + 1) m) :
    ∀ n i m, I n i m → ∃ j, I 0 j (sweep hit act n i m)
  | 0, i, _, h => ⟨i, h⟩
  | n + 1, i, m, h => by
    rw [sweep]
    split
    · exact sweep_ind I hact hskip n i _ (hact n i m h ‹_›)
    · exact sweep_ind I hact hskip n (i + 1) _ (hskip n i m h ‹_›)
theorem sweep_inv {hit : Memory φ → ℕ → Prop} {act : Memory φ → ℕ → Memory φ} (I : Memory φ → Prop)
    (hact : ∀ i m, I m → hit m i → I (act m i)) (n i : ℕ) (m : Memory φ) (h : I m) : I (sweep hit act n i m) :=
  (sweep_ind (fun _ _ m => I m) (fun _ i m => hact i m) (fun _ _ _ h _ => h) n i m h).elim fun _ h => h
end Memory

end Refine.NunatakCores
