import LedgerRules.TowerNode
/-! The table is complete and fits a top. -/
namespace CompiledCircuits
open LedgerRules.ChainCircuits List
variable {W : Type} [DecidableEq W] {o : LedgerRules.Ops W} {P : Par} {Hs : Hist} {vs as} {s : St W (Hs.S W)} (N : Sound o P Hs) (h : Spec o P Hs vs as s)
include N h
theorem near {y} (m : y ∈ s.ancs) : y.1 ≤ s.n ∧ s.n < (P.x y.1 + 2) * P.E ∧ P.x y.1 * P.E ≤ y.1 :=
  have ⟨⟨_, e, _⟩, l⟩ := h.known.1 m; ⟨h.n ▸ h.anc.le e, by have := N.exp.2 (P.x y.1); have := h.n; omega, (Nat.div_mul_le_self ..).trans (by omega)⟩
theorem ancs_len : s.ancs.length ≤ 2 * P.E := by
  have n : (s.ancs.map (·.1)).Nodup := by
    have e : as.map (·.n) = range as.length := ext_getElem (by simp) fun i _ _ => by simp [(h.anc.opn i _ (getElem?_eq_getElem (by simpa using ‹i < (as.map _).length›))).1]
    rw [h.ancs, map_reverse, nodup_reverse, map_map]; exact (e ▸ nodup_range).sublist (filter_sublist.map _)
  simpa using (subperm_of_subset (l₂ := range' (s.n + 1 - 2 * P.E) (2 * P.E)) n fun _ u => by
    obtain ⟨y, m, rfl⟩ := mem_map.1 u; have := near N h m; rw [Nat.add_mul] at this; rw [mem_range'_1]; omega).length_le
/-- each known anchor, at or below the anchors of k and not below the index of one of its bodies, is in the table -/
theorem table_full {k : Pack W} (a : ∀ y ∈ k, y.2 ∈ s.ancs) {z} (m : z ∈ s.ancs) (b : ∀ y ∈ k, z.1 ≤ y.2.1) {y} (u : y ∈ k) (c : y.1.x.toNat ≤ P.x z.1) : z.2 ∈ k.table P s.ancs := by
  have e : k.map (·.2.1) ≠ [] := ne_nil_of_mem (mem_map_of_mem u)
  obtain ⟨i, p⟩ := Option.isSome_iff_exists.1 (isSome_min?_of_ne_nil e); obtain ⟨j, q⟩ := Option.isSome_iff_exists.1 (isSome_max?_of_ne_nil e)
  obtain ⟨_, p', rfl⟩ := mem_map.1 (min?_mem p); obtain ⟨_, q', rfl⟩ := mem_map.1 (max?_mem q)
  rw [Pack.table, take_of_length_le ((length_filter_le ..).trans (ancs_len N h)), p, q]
  refine mem_reverse.2 (mem_map_of_mem (mem_filter.2 ⟨m, ?_⟩))
  simp only [Bool.and_eq_true, decide_eq_true_eq, Option.getD_some]
  have := (near N h (a _ q')).1; have := (near N h m).2.1
  exact ⟨⟨b _ p', Nat.le_of_lt_succ (Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; show _ < (_ + 2) * _; omega))⟩, (min?_getD_le_of_mem (mem_map_of_mem u)).trans c⟩
omit N h [DecidableEq W]
theorem table_len (k : Pack W) (l) : (k.table P l).length ≤ 2 * P.E := by simp [Pack.table]
#print axioms table_full
end CompiledCircuits
