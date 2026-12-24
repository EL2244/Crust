import LedgerRules.WireForms
import LedgerRules.GameMeaning
/-! Sorting meets the block's sorting check (Blk.sorted) when txids are distinct. -/
set_option linter.unusedSectionVars false
namespace LedgerRules.ChainCircuits
open List
variable {W : Type} [DecidableEq W] {o : Ops W} (P : Par)
omit [DecidableEq W] in
theorem rises_of {l : List W} (h : l.Pairwise (o.lt · · = true)) : rises o l := by
  induction l with
  | nil => rfl
  | cons a l ih => cases l with
    | nil => rfl
    | cons b l => simp only [rises, Bool.and_eq_true]; exact ⟨rel_of_pairwise_cons h (.head _), ih h.of_cons⟩
omit [DecidableEq W] in
theorem sort_rises (t : StrictTotal o.lt) (k : α → W) {l : List α} (n : (l.map k).Nodup) :
    rises o ((l.mergeSort fun a b => !o.lt (k b) (k a)).map k) := by
  have s := pairwise_mergeSort (le := fun a b => !o.lt (k b) (k a)) (fun a b c x y => by
      rcases t.2.2 (k a) (k b) with e | e | e
      · simpa [e] using y
      · cases h : o.lt (k c) (k a); · rfl
        simp [t.2.1 _ _ _ h e] at y
      · simp [e] at x) (fun a b => by
      cases h : o.lt (k b) (k a); · rfl
      cases g : o.lt (k a) (k b); · rfl
      have := t.2.1 _ _ _ h g; simp [t.1] at this) l
  have d := ((mergeSort_perm l fun a b => !o.lt (k b) (k a)).map k).symm.nodup n
  refine rises_of (pairwise_map.2 ((s.and (pairwise_map.1 d)).imp fun {a b} h => ?_))
  rcases t.2.2 (k a) (k b) with e | e | e
  · exact absurd e h.2
  · exact e
  · simp [e] at h
theorem ids_sort (p : Pack W) : ((p.sort o P).ids o P).Perm (p.ids o P) := (mergeSort_perm ..).map _
theorem heads_nodup : ∀ {l : List (List W)} (z : W), l.flatten.Nodup → (∀ x ∈ l, x ≠ []) → (l.map (·.headD z)).Nodup := by
  intro l z n e
  refine Nodup.sublist ?_ n
  clear n
  induction l with
  | nil => exact .slnil
  | cons x l ih => cases x with
    | nil => exact absurd rfl (e _ (.head _))
    | cons a x => exact .cons_cons _ ((ih fun y m => e y (.tail _ m)).trans (sublist_append_right ..))
theorem heads_eq (f : α → List W) (z : W) : ∀ {l : List α}, (∀ x ∈ l, f x ≠ []) → l.filterMap (f · |>.head?) = l.map (f · |>.headD z)
  | [], _ => rfl
  | a :: l, e => by
    have := e a (.head _); rw [filterMap_cons, map_cons, heads_eq f z fun y m => e y (.tail _ m)]
    cases h : f a <;> simp_all
theorem flat_perm {f g : α → List W} (h : ∀ a, (f a).Perm (g a)) : ∀ l : List α, (l.flatMap f).Perm (l.flatMap g)
  | [] => .nil
  | a :: l => (h a).append (flat_perm h l)
/-- the closer's order: sort each pack, then the packs -/
theorem sorted_sort (t : StrictTotal o.lt) {b : Blk W} (n : (b.flatMap (·.ids o P)).Nodup) (e : ∀ p ∈ b, p ≠ []) :
    Blk.sorted o P (sortBy o P id (b.map (·.sort o P))) := by
  have ne : ∀ p ∈ b.map (·.sort o P), p.ids o P ≠ [] := fun p m g => by
    obtain ⟨q, mq, rfl⟩ := mem_map.1 m
    have := (ids_sort (o := o) P q).length_eq; rw [g] at this
    exact e q mq (eq_nil_of_length_eq_zero (by simpa [Pack.ids] using this.symm))
  have pm : (sortBy o P id (b.map (·.sort o P))).Perm (b.map (·.sort o P)) := mergeSort_perm ..
  simp only [Blk.sorted, Bool.or_eq_true, Bool.and_eq_true, all_eq_true]
  refine .inr ⟨fun p m => ?_, ?_⟩
  · obtain ⟨q, mq, rfl⟩ := mem_map.1 (pm.mem_iff.1 m)
    exact sort_rises t _ (Nodup.sublist (sublist_flatten_of_mem (mem_map_of_mem mq)) n)
  · rw [heads_eq _ (zero o) fun p m => ne p (pm.mem_iff.1 m)]
    refine sort_rises t (fun p : Pack W => (p.ids o P).headD (zero o)) ?_
    have := heads_nodup (l := (b.map (·.sort o P)).map (·.ids o P)) (zero o) ?_ (fun x m => by obtain ⟨p, mp, rfl⟩ := mem_map.1 m; exact ne p mp)
    · simpa [map_map, Function.comp_def] using this
    · rw [map_map]; exact (flat_perm (ids_sort (o := o) P) b).symm.nodup n
#print axioms sorted_sort
end LedgerRules.ChainCircuits
