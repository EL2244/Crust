import Refine.Serac.Proof.Rules.Base
noncomputable section
namespace Refine.Serac
open Aeneas Aeneas.Std Rust serac Refine.SeedEngine Classical
open Refine.NunatakCores (Ident Stand out out_concat out_length out_map out_subperm mem_out mem_out_of_ne out_before out_filter not_mem_out
  nodup_of_subperm subperm_map)
open Common (Bytes)

namespace Memory
variable {φ : Type} {ok : Stand → Prop} {m m' m'' : Memory φ}
/-- Each item of m' is an item of m, in the same state or in one that ok allows, and each attempt, kit and pool of m' is one of m. -/
structure Below (ok : Stand → Prop) (m m' : Memory φ) : Prop where
  items : ∀ h' ∈ m'.items, ∃ h ∈ m.items, h'.id = h.id ∧ h'.item = h.item ∧ (h'.state = h.state ∨ ok h'.state)
  names : m'.names.Subperm m.names
  attempts : m'.attempts.Subperm m.attempts
  kits : m'.kits.Subperm m.kits
  pools : m'.pools.Subperm m.pools
theorem Below.refl (m : Memory φ) : Below ok m m := ⟨fun h hh => ⟨h, hh, rfl, rfl, .inl rfl⟩, .refl _, .refl _, .refl _, .refl _⟩
theorem Below.trans (a : Below ok m m') (b : Below ok m' m'') : Below ok m m'' := by
  refine ⟨fun h hh => ?_, b.names.trans a.names, b.attempts.trans a.attempts, b.kits.trans a.kits, b.pools.trans a.pools⟩
  obtain ⟨h1, m1, e1, e2, e3⟩ := b.items h hh
  obtain ⟨h2, m2, f1, f2, f3⟩ := a.items h1 m1
  refine ⟨h2, m2, e1.trans f1, e2.trans f2, ?_⟩
  rcases e3 with e3 | e3
  · rw [e3]; exact f3
  · exact .inr e3
theorem Below.mono {ok' : Stand → Prop} (h : ∀ s, ok s → ok' s) (a : Below ok m m') : Below ok' m m' :=
  ⟨fun x hx => (a.items x hx).imp fun _ y => ⟨y.1, y.2.1, y.2.2.1, y.2.2.2.imp_right (h _)⟩, a.names, a.attempts, a.kits, a.pools⟩
theorem Below.subset (a : Below ok m m') : m'.attempts ⊆ m.attempts := a.attempts.subset
theorem Below.keys (a : Below ok m m') : m'.keys.Subperm m.keys := subperm_map _ a.attempts
theorem Below.apart (a : Below ok m m') (hok : ∀ x, ok (.bound x) → x.1.length = 64) (h : m.Apart) : m'.Apart := by
  obtain ⟨h1, h2, h3, h4, h5, h6⟩ := h
  refine ⟨nodup_of_subperm a.names h1, nodup_of_subperm (subperm_map _ a.kits) h2, nodup_of_subperm (subperm_map _ a.pools) h3,
    nodup_of_subperm a.keys h4, fun x hx => h5 x (a.keys.subset hx), fun k hk x e => ?_⟩
  obtain ⟨k', hk', -, -, s | s⟩ := a.items k hk
  · exact h6 k' hk' x (s ▸ e)
  · exact hok x (e ▸ s)
theorem Below.shrinks (a : Below ok m m') (hok : ∀ x, ¬ ok (.bound x)) (h : m.Apart) : m.Shrinks m' :=
  ⟨a.apart (fun x e => (hok x e).elim) h, fun k hk => (a.items k hk).imp fun _ y => ⟨y.1, y.2.1, y.2.2.1⟩, a.kits.subset, a.pools.subset,
    a.subset⟩
theorem Below.count (a : Below ok m m') : m'.count ≤ m.count := by
  have h1 := a.names.length_le
  have h2 := a.kits.length_le
  have h3 := a.pools.length_le
  have h4 := a.attempts.length_le
  simp only [Memory.names, List.length_map] at h1
  simp only [Memory.count]
  omega

theorem freed_below (m : Memory φ) (s : Stand) {l : List (Opened φ)} (hl : l.Subperm m.attempts) :
    Below (· = .free) m ⟨m.items.map (Kept.freed s), m.kits, m.pools, l⟩ := by
  refine ⟨fun h hh => ?_, by simpa [names, Function.comp_def] using List.Subperm.refl _, hl, .refl _, .refl _⟩
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hh
  refine ⟨k, hk, by simp, by simp, ?_⟩
  rw [Kept.freed_state]
  split <;> simp
theorem close_below (m : Memory φ) (i : ℕ) : Below (· = .free) m (m.close i) := by
  cases h : m.attempts[i]? with
  | none => rw [close_none h]; exact .refl m
  | some a => rw [close_eq h]; exact freed_below m _ (out_subperm _ _)
theorem closeHolder_below (m : Memory φ) (s : Stand) : Below (· = .free) m (m.closeHolder s) := by
  rcases m.closeHolder_cases s with e | ⟨i, e⟩ <;> rw [e]
  exacts [.refl m, close_below m i]
theorem erase_below (m : Memory φ) (i : ℕ) : Below ok m (m.erase i) :=
  ⟨fun h hh => ⟨h, mem_out hh, rfl, rfl, .inl rfl⟩, subperm_map _ (out_subperm _ _), .refl _, .refl _, .refl _⟩
theorem kit_below (m : Memory φ) (i : ℕ) : Below ok m { m with kits := out m.kits i } :=
  ⟨fun h hh => ⟨h, hh, rfl, rfl, .inl rfl⟩, .refl _, .refl _, out_subperm _ _, .refl _⟩
theorem empty_below (m : Memory φ) : Below ok m {} := ⟨by simp, List.nil_subperm, List.nil_subperm, List.nil_subperm, List.nil_subperm⟩
theorem put_names (m : Memory φ) (i : ℕ) (s : Stand) : (m.put i s).names = m.names := by
  refine List.ext_getElem? fun j => ?_
  simp only [names, put, List.getElem?_map, List.getElem?_modify]
  cases m.items[j]? <;> simp
  split <;> rfl
theorem mem_put {i : ℕ} {s : Stand} {h' : Kept} (hh : h' ∈ (m.put i s).items) :
    h' ∈ m.items ∨ ∃ h ∈ m.items[i]?, h' = { h with state := s } := by
  obtain ⟨j, hj⟩ := List.getElem?_of_mem hh
  simp only [put, List.getElem?_modify] at hj
  obtain ⟨h, e, rfl⟩ := Option.map_eq_some_iff.1 hj
  split
  · subst_vars; exact .inr ⟨h, e, rfl⟩
  · exact .inl (List.mem_of_getElem? e)
theorem put_below (m : Memory φ) (i : ℕ) (s : Stand) : Below (· = s) m (m.put i s) := by
  refine ⟨fun h hh => ?_, by rw [put_names], .refl _, .refl _, .refl _⟩
  rcases mem_put hh with c | ⟨k, hk, rfl⟩
  exacts [⟨h, c, rfl, rfl, .inl rfl⟩, ⟨k, List.mem_of_getElem? hk, rfl, rfl, .inr rfl⟩]
theorem drop_below (m : Memory φ) (i : ℕ) : Below (· = .free) m (m.drop i) := by
  cases h : m.items[i]? with
  | none => rw [drop_none h]; exact .refl m
  | some a => rw [drop_eq h]; exact (erase_below m i).trans (closeHolder_below _ _)
theorem dropItems_below (m : Memory φ) (x : Ident) : Below (· = .free) m (m.dropItems x) :=
  sweep_inv (Below (· = .free) m) (fun i m' h _ => h.trans (drop_below m' i)) _ _ _ (.refl m)
theorem dropNamed_below (m : Memory φ) (x : Ident) : Below (· = .free) m (m.dropNamed x) :=
  have a := dropItems_below m x
  ⟨a.items, a.names, a.attempts, without_subperm _ _, without_subperm _ _⟩
theorem closeFlights_below (m : Memory φ) : Below (· = .free) m m.closeFlights :=
  sweep_inv (Below (· = .free) m) (fun i m' h _ => h.trans (close_below m' i)) _ _ _ (.refl m)
theorem fail_below (m : Memory φ) : Below ok m m.fail :=
  ⟨fun h hh => ⟨h, (without_subperm _ _).subset hh, rfl, rfl, .inl rfl⟩, subperm_map _ (without_subperm _ _), .refl _, .refl _, .refl _⟩
theorem spend_below {i part : ℕ} {h : Kept} (e : m.spend i part = some (h, m')) : Below ok m m' := by
  obtain ⟨a, j, -, -, -, -, -, rfl⟩ := spend_some e
  exact erase_below m j
theorem spend_attempts {i part : ℕ} {h : Kept} (e : m.spend i part = some (h, m')) : m'.attempts = m.attempts := by
  obtain ⟨a, j, -, -, -, -, -, rfl⟩ := spend_some e
  rfl
/-- One step of lock. -/
def lockOne (m : Memory φ) (i : ℕ) : Memory φ := m.items[i]?.elim m fun h => (m.closeHolder h.state).put i .locked
theorem lock_cons (m : Memory φ) (i : ℕ) (l : List ℕ) : m.lock (i :: l) = (m.lockOne i).lock l := rfl
theorem lockOne_below (m : Memory φ) (i : ℕ) : Below (fun s => s = .free ∨ s = .locked) m (m.lockOne i) := by
  unfold lockOne
  cases m.items[i]? with
  | none => exact .refl m
  | some h => exact ((closeHolder_below m _).mono fun _ => .inl).trans ((put_below _ i _).mono fun _ => .inr)
theorem lock_below (m : Memory φ) (places : List ℕ) : Below (fun s => s = .free ∨ s = .locked) m (m.lock places) := by
  induction places generalizing m with
  | nil => exact .refl m
  | cons i l ih => exact (lockOne_below m i).trans (ih _)
end Memory

end Refine.Serac
