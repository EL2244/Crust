import Gyre.Engine.Proof.ReleaseMove
/-! # The list of calls as first releases are added -/
noncomputable section
namespace Gyre.Engine
open Common Gyre.Circuit Classical Finset
variable {p : Setup} {Γ : Suite} {H : Bytes → Out} {E : Rho → Mat} {ω : Coins p} {s t : State p} {g : ℕ}

theorem born_back (B : Basic Γ H E ω s) (e : Extends s t) {i name} (h : (s.stored i name).isSome)
    (hg : t.born[g]? = some name.members) : s.born[g]? = some name.members := by
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 h
  obtain ⟨a, ha⟩ := List.getElem?_of_mem (B.stored _ _ _ (stored_mem hv)).1
  have h2 := e.born_get ha
  have nd : t.born.Nodup := nodup_eraseDups _
  obtain ⟨h3, h4⟩ := List.getElem?_eq_some_iff.1 h2
  obtain ⟨h5, h6⟩ := List.getElem?_eq_some_iff.1 hg
  obtain rfl := (List.Nodup.getElem_inj_iff nd).1 (h4.trans h6.symm)
  exact ha
theorem signs_member (B : Basic Γ H E ω s) (e : Extends s t) {sid j x} (hx : s.member sid j = some x) :
    Signs g t sid ↔ Signs g s sid := by
  refine ⟨fun ⟨name, w, b, h1, h2⟩ => ⟨name, w, b, h1, ?_⟩, e.signs⟩
  obtain ⟨n, -, hn, -, ht, -⟩ := member_spec hx
  exact born_back B e (B.holds x (List.mem_of_getElem? hn) name w b (ht.trans h1)) h2
theorem signs_first (B : Basic Γ H E ω s) (e : Extends s t) {y} (hy : y ∈ s.first) : Signs g t y.1 ↔ Signs g s y.1 := by
  obtain ⟨-, -, j, v, h⟩ := B.first.2 y.1 y.2.1 y.2.2 hy
  obtain ⟨x, hx, -⟩ := B.said _ _ _ h
  exact signs_member B e hx

section Fold
variable {β : Type} [DecidableEq β]
def addCalls (l : List (β × ℕ)) (x : β × View p × ℕ) : List (β × ℕ) :=
  l ++ (List.range x.2.2).map fun i => (x.1, (l.filter (·.1 = x.1)).length + i)
theorem fold_prefix (X : List (β × View p × ℕ)) (l : List (β × ℕ)) : l <+: X.foldl addCalls l := by
  induction X generalizing l with
  | nil => exact List.prefix_rfl
  | cons x X ih => exact (List.prefix_append _ _).trans (ih _)
theorem fold_length (X : List (β × View p × ℕ)) (l : List (β × ℕ)) :
    (X.foldl addCalls l).length = l.length + (X.map (·.2.2)).sum := by
  induction X generalizing l with
  | nil => simp
  | cons x X ih => simp [ih, addCalls, Nat.add_assoc]
theorem fold_count (b : β) (X : List (β × View p × ℕ)) (l : List (β × ℕ)) :
    ((X.foldl addCalls l).filter (·.1 = b)).length = (l.filter (·.1 = b)).length + ((X.filter (·.1 = b)).map (·.2.2)).sum := by
  induction X generalizing l with
  | nil => simp
  | cons x X ih =>
    rw [List.foldl_cons, ih, addCalls, List.filter_append, List.length_append, List.filter_cons]
    by_cases h : x.1 = b
    · rw [(List.filter_eq_self (l := List.map _ _)).2 (by simp [h])]; simp [h, Nat.add_assoc]
    · rw [(List.filter_eq_nil_iff (l := List.map _ _)).2 (by simp [h])]; simp [h]
end Fold
theorem calls_eq (g : ℕ) (s : State p) : calls g s = (s.first.reverse.filter fun x => Signs g s x.1).foldl addCalls [] := by
  unfold calls; congr
theorem filter_signs (B : Basic Γ H E ω s) (e : Extends s t) :
    (s.first.reverse.filter fun x => Signs g t x.1) = s.first.reverse.filter fun x => Signs g s x.1 :=
  List.filter_congr fun y hy => by simp [signs_first B e (List.mem_reverse.1 hy)]
theorem calls_prefix (B : Basic Γ H E ω s) (e : Extends s t) : calls g s <+: calls g t := by
  obtain ⟨X, hX⟩ := e.first
  rw [calls_eq, calls_eq, ← hX, List.reverse_append, List.filter_append, List.foldl_append, filter_signs B e]
  exact fold_prefix _ _
theorem calls_cons (B : Basic Γ H E ω s) (e : Extends s t) {y} (h : t.first = y :: s.first) :
    calls g t = if Signs g t y.1 then addCalls (calls g s) y else calls g s := by
  rw [calls_eq, calls_eq, h, List.reverse_cons, List.filter_append, List.foldl_append, filter_signs B e]
  by_cases hs : Signs g t y.1 <;> simp [hs]
theorem calls_same (B : Basic Γ H E ω s) (e : Extends s t) (h : t.first = s.first) : calls g t = calls g s := by
  rw [calls_eq, calls_eq, h, filter_signs B e]
theorem calls_length (g : ℕ) (s : State p) : (calls g s).length ≤ (s.first.map (·.2.2)).sum := by
  rw [calls_eq, fold_length, List.length_nil, zero_add, ← List.sum_reverse (s.first.map _), ← List.map_reverse]
  exact ((List.filter_sublist).map _).sum_le_sum (by simp)
theorem calls_count {sid : Sid p} (hs : Signs g s sid) :
    ((calls g s).filter (·.1 = sid)).length = ((s.first.filter (·.1 = sid)).map (·.2.2)).sum := by
  rw [calls_eq, fold_count, List.filter_filter, ← List.sum_reverse ((s.first.filter _).map _), ← List.map_reverse,
    ← List.filter_reverse]
  simp only [List.filter_nil, List.length_nil, zero_add]
  congr 2
  exact List.filter_congr fun y _ => by by_cases h : y.1 = sid <;> simp [h, hs]

theorem Extends.excused (e : Extends s t) {name m} (h : s.Excused name m) : t.Excused name m := by
  obtain ⟨w, B, M, V, h⟩ := h
  exact ⟨w, B, M, V, h.trans (Nat.add_le_add_left (card_le_card fun j hj =>
    mem_filter.2 ⟨mem_univ _, e.said.subset (mem_filter.1 hj).2⟩) _)⟩
variable {ω₂ : Coins p} {s' t' : State p} {z : Side p}
/-- A change that stores nothing and begins no set under the planted key leaves the side state valid. -/
theorem Beside.keep (h : Beside (Γ := Γ) H E g ω ω₂ s s' z) (B : Basic Γ H E ω s) (e : Extends s t) (hd : t.disk = s.disk)
    (ht : t' = { t with disk := t.disk.map fun x => (x.1, x.2.1, fun i => (keyPoly Γ H E ω₂ x.2.1 i).eval (point x.1)) })
    (hf : t.first = s.first ∨ ∃ y, t.first = y :: s.first ∧ (y.2.2 = 0 ∨ ¬ Signs g t y.1)) :
    Beside (Γ := Γ) H E g ω ω₂ t t' z := by
  have hc : calls g t = calls g s := by
    rcases hf with hf | ⟨y, hf, hy⟩
    · exact calls_same B e hf
    · rw [calls_cons B e hf]
      rcases hy with hy | hy
      · simp [addCalls, hy]
      · rw [if_neg hy]
  have hst : ∀ i name, t.stored i name = s.stored i name := fun i name => by simp only [State.stored, hd]
  refine ⟨ht, hc ▸ h.count, fun y => (h.cache y).trans ⟨?_, ?_⟩, fun m hm name hb ⟨i, hi⟩ => ?_, fun m hm => ?_⟩
  · rintro ⟨sid, V, k, c, h1, h2, h3⟩
    exact ⟨sid, V, k, c, e.signs h1, e.first.subset h2, h3⟩
  · rintro ⟨sid, V, k, c, h1, h2, h3, h4⟩
    have : (sid, V, k) ∈ s.first := by
      rcases hf with hf | ⟨y, hf, hy⟩
      · exact hf ▸ h2
      · rw [hf] at h2
        rcases List.mem_cons.1 h2 with rfl | h2
        · exact hy.elim (fun a => absurd a h3) fun a => absurd h1 a
        · exact h2
    exact ⟨sid, V, k, c, (signs_first B e this).1 h1, this, h3, h4⟩
  · rw [hst] at hi
    exact e.excused (h.log m hm name (born_back B e hi hb) ⟨i, hi⟩)
  · obtain ⟨name, i, h1, h2⟩ := h.holder m hm
    exact ⟨name, i, e.born_get h1, e.isSome h2⟩

variable {n : ℕ} {x : Proc p} {sid : Sid p} {kind : ℕ} {locked : Bool} {k : ℕ} {y : List Fq}
theorem released_extends (hx : s.procs[n]? = some x) (hh : x.halted = false) : Extends s (s.released n x sid kind locked k y) := by
  unfold State.released
  have e1 : Extends s (if kind = 4 then s.next n x .told else s) := by
    split; exacts [extends_next hx hh _, .refl _]
  refine (e1.trans ?_).trans (extends_say ..)
  cases locked; exacts [.refl _, extends_mark ..]
theorem released_disk : (s.released n x sid kind locked k y).disk = s.disk := by
  unfold State.released; dsimp only; split <;> split <;> rfl
theorem released_first : (s.released n x sid kind locked k y).first =
    if locked ∧ ¬ ∃ k, (sid, x.view, k) ∈ s.first then (sid, x.view, k) :: s.first else s.first := by
  unfold State.released
  cases locked <;> by_cases h : kind = 4 <;> by_cases h' : ∃ k, (sid, x.view, k) ∈ s.first <;>
    simp only [h, State.say, State.mark, State.next] <;> simp [h']
theorem released_said : (x.party, sid, .shares x.view y) ∈ (s.released n x sid kind locked k y).said := List.mem_cons_self
theorem released_map (f : Party p × Name p × Vec 5 Fq → Party p × Name p × Vec 5 Fq) :
    ({ s with disk := s.disk.map f } : State p).released n x sid kind locked k y =
      { s.released n x sid kind locked k y with disk := (s.released n x sid kind locked k y).disk.map f } := by
  unfold State.released
  cases locked <;> by_cases h : kind = 4 <;> simp only [h] <;> rfl
end Gyre.Engine
