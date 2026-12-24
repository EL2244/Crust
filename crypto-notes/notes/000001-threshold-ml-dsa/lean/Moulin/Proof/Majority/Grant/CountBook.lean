import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Moulin.Proof.Chain.EndAll
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BasePlus
import MoulinUnaided.Proof.Majority.Field
noncomputable section
namespace Moulin.Proof.Taken.Grant.Count
open Classical Shared.Games Common
open List (Subperm)
variable {S T E Q Q' β γ N : Type}

abbrev Row (S T : Type) := S × T × Option (S → ℕ ⊕ ℕ)
variable (lead : T → Option S) (seats : T → Finset S) (key : T → Bool)
structure Tight (rows : List (Row S T × Bool)) (tags : List (Row S T)) (passed : List ℕ) (m : List (S × T)) (o : List T) : Prop where
  own : ∀ (i : ℕ) (y : Row S T × Bool), rows[i]? = some y → (∀ n ∈ y.1.2.2, n y.1.1 = .inl i) ∧ (y.2 → y.1.2.2.isSome)
  tags : ∀ τ ∈ tags, τ.2.2.isSome → τ ∈ rows.map (·.1)
  starts : Subperm ((rows.map fun y => (y.1.1, y.1.2.1)).filter (key ·.2)) m
  passes : ∃ L : List (ℕ × T × (S → ℕ ⊕ ℕ)), (L.map (·.1)).Nodup ∧ o = L.map (·.2.1) ∧ ∀ e ∈ L, e.1 ∈ passed ∧ key e.2.1 ∧
    (∃ h ∈ lead e.2.1, e.2.2 h = .inl e.1) ∧ ∀ j ∈ seats e.2.1, (j, e.2.1, some e.2.2) ∈ rows.map (·.1)
variable {lead seats key} {rows : List (Row S T × Bool)} {tags : List (Row S T)} {passed : List ℕ} {m m' : List (S × T)} {o : List T}
theorem Tight.more (h : Tight lead seats key rows tags passed m o) (e : Subperm m m') : Tight lead seats key rows tags passed m' o :=
  ⟨h.own, h.tags, h.starts.trans e, h.passes⟩
theorem Tight.push (h : Tight lead seats key rows tags passed m o) (j t) :
    Tight lead seats key (rows ++ [((j, t, none), false)]) tags passed ((if key t then [(j, t)] else []) ++ m) o := by
  have up {x} (e : x ∈ rows.map (·.1)) : x ∈ (rows ++ [(((j, t, none) : Row S T), false)]).map (·.1) := by
    rw [List.map_append]; exact List.mem_append_left _ e
  obtain ⟨L, a, b, c⟩ := h.passes
  refine ⟨fun i y e => ?_, fun τ e s => up (h.tags τ e s), ?_, L, a, b, fun e he => ⟨(c e he).1, (c e he).2.1, (c e he).2.2.1,
    fun j hj => up ((c e he).2.2.2 j hj)⟩⟩
  · rw [List.getElem?_append] at e
    split at e
    · exact h.own i y e
    · cases List.mem_singleton.1 (List.mem_of_getElem? e)
      exact ⟨nofun, nofun⟩
  · rw [List.map_append, List.filter_append]
    refine (List.perm_append_comm.subperm).trans (Subperm.append ?_ h.starts)
    by_cases e : key t <;> simp [e]
theorem Tight.set (h : Tight lead seats key rows tags passed m o) {c : ℕ} {y z : Row S T × Bool} (hy : rows[c]? = some y)
    (seat : z.1.1 = y.1.1)
    (task : z.1.2.1 = y.1.2.1) (first : z.1.2.2 = y.1.2.2 ∨ y.1.2.2 = none ∧ ∀ n ∈ z.1.2.2, n y.1.1 = .inl c)
    (kept : z.2 → z.1.2.2.isSome) {l} (hl : ∀ τ ∈ l, τ = z.1) : Tight lead seats key (rows.set c z) (l ++ tags) passed m o := by
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hy
  have new : z.1 ∈ (rows.set c z).map (·.1) := List.mem_map_of_mem (List.mem_set lt z)
  have up {x : Row S T} (s : x.2.2.isSome) (e : x ∈ rows.map (·.1)) : x ∈ (rows.set c z).map (·.1) := by
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 e
    obtain ⟨i, li, rfl⟩ := List.getElem_of_mem hw
    by_cases ic : c = i
    · subst ic
      rcases first with f | f
      · exact (Prod.ext seat (Prod.ext task f) : z.1 = _) ▸ new
      · rw [f.1] at s; cases s
    · exact List.mem_map_of_mem (List.mem_of_getElem? ((List.getElem?_set_ne ic).trans (List.getElem?_eq_getElem li)))
  obtain ⟨L, a, b, d⟩ := h.passes
  refine ⟨fun i w e => ?_, fun τ e s => (List.mem_append.1 e).elim (fun e => hl τ e ▸ new) fun e => up s (h.tags τ e s), ?_, L, a, b,
    fun e he => ⟨(d e he).1, (d e he).2.1, (d e he).2.2.1, fun j hj => up rfl ((d e he).2.2.2 j hj)⟩⟩
  · by_cases ic : c = i
    · subst ic
      rw [List.getElem?_set_self lt] at e
      cases e
      refine ⟨fun n hn => ?_, kept⟩
      rw [seat]
      exact first.elim (fun f => (h.own c _ hy).1 n (f ▸ hn)) fun f => f.2 n hn
    · exact h.own i w (List.getElem?_set_ne ic ▸ e)
  · rw [List.map_set, seat, task]
    have := List.set_getElem_self (as := rows.map fun y => (y.1.1, y.1.2.1)) (i := c) (by simpa using lt)
    rw [List.getElem_map] at this
    exact this.symm ▸ h.starts

end Moulin.Proof.Taken.Grant.Count
