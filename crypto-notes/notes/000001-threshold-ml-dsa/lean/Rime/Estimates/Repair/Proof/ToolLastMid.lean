import Rime.Estimates.Repair.Proof.ToolLastRel
import Rime.Estimates.Repair.Proof.ToolLastSolve
noncomputable section
namespace Rime.Estimates.Repair.Last
open Classical Function Shared.Games Common Rime.Tool.Hyb Rime.Estimates.Repair.Lasting
open scoped ENNReal
variable {K : Kem} {L D : Type} {a b : ℕ}

theorem upd_none {Z : Type} {V : Z → Type} {T : Tab V} {z z' : Z} (h : T z' = none) (ne : z ≠ z') (w : Option (V z)) :
    update T z w z' = none := by
  rw [update_of_ne ne.symm]; exact h
theorem tab_none {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {z : Z} {T : Tab V} (h : T z = none) :
    tab ν z T = (ν z).map fun v => (v, update T z (some v)) := by
  unfold tab; rw [h]; rfl
theorem agree_grow {Z : Type} {V : Z → Type} {A B : Z → Prop} {T T' : Tab V} (h : Agree A T T') (z : Z) (w : Option (V z))
    (hAB : ∀ y, A y → B y) (hz : B z) : Agree B (update T z w) T' := fun y hy => by
  rw [update_of_ne (fun e => hy (by rw [e]; exact hz))]; exact h y fun a => hy (hAB y a)
theorem inp_fst {β : Bool} {x : Dig} {m u : Key} : (inp K β x m u).1 = (K.gen x).1 := rfl
theorem again_snoc_self {s : Book K L D} {l : L} {d : D} {q : K.CT × Key} :
    ({ s with made := s.made ++ [(l, d, q)] } : Book K L D).again l d ≠ none := by
  simp only [Book.again, ne_eq, Option.map_eq_none_iff, List.find?_eq_none, not_forall, not_not]
  exact ⟨(l, d, q), List.mem_append_right _ (List.mem_singleton_self _), by simp⟩
theorem given_snoc_self {s : Book K L D} {l : L} {d : D} {q : K.CT × Key} :
    ({ s with made := s.made ++ [(l, d, q)] } : Book K L D).given l q.1 ≠ none := by
  simp only [Book.given, ne_eq, Option.map_eq_none_iff, List.find?_eq_none, not_forall, not_not]
  exact ⟨(l, d, q), List.mem_append_right _ (List.mem_singleton_self _), by simp⟩
def One (v j : ℕ) (lv : L) (s : Book K L D) : Prop := lv ∈ s.keys ∧ s.keys.idxOf lv = v ∧ s.count lv ≤ j
theorem one_add {v j : ℕ} {lv : L} {s : Book K L D} (h : One v j lv s) (l : L) : One v j lv (s.add l) :=
  ⟨((grows_add s l).1 lv h.1).1, ((grows_add s l).1 lv h.1).2.trans h.2.1, h.2.2⟩
theorem one_seen {v j : ℕ} {lv : L} {s : Book K L D} (h : One v j lv s) (q : L × K.CT) :
    One v j lv { s with seen := q :: s.seen } := h
theorem one_made {v j : ℕ} {lv l : L} {d : D} {s : Book K L D} (h : One v j lv s) (hl : l = lv → s.count l < j)
    (q : K.CT × Key) : One v j lv { s with made := s.made ++ [(l, d, q)] } := by
  refine ⟨h.1, h.2.1, ?_⟩
  have := h.2.2; unfold Book.count at this ⊢; rw [List.countP_append]
  by_cases e : l = lv
  · have h1 := hl e; subst e; unfold Book.count at h1; simp; omega
  · simp [e, this]
theorem done_snoc {v j : ℕ} {l : L} {d : D} {s : Book K L D} (h : One v j l s) (hc : s.count l = j) (q : K.CT × Key) :
    Done v j ({ s with made := s.made ++ [(l, d, q)] } : Book K L D) :=
  ⟨l, h.1, h.2.1, by unfold Book.count at hc ⊢; rw [List.countP_append]; simp; omega⟩
end Rime.Estimates.Repair.Last
