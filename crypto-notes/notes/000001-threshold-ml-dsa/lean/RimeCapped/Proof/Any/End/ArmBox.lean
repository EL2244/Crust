import RimeCapped.Proof.Any.End.Terms
/-! # Any T of N: the late box under another arm of one team -/
noncomputable section
namespace RimeCapped.Any.End
open Classical Finset Function Common Row
open RimeCapped.End (Table hro)
open scoped ENNReal
variable {G : Sharing} {S : Source G} (m : Name G) (t : Team G) (arm : Option (Box.Arm G)) (b : Box.State S)

theorem map_update {ι α : Type} [DecidableEq ι] (f : ι → Option α) (g : ι → α → α) (j : ι) (w : α) :
    (fun i => (update f j (some w) i).map (g i)) = update (fun i => (f i).map (g i)) j (some (g j w)) := by
  funext i; by_cases h : i = j
  · subst h; simp
  · simp [update_of_ne h]
theorem relead_neg {n : Name G} (h : ¬ Member t n) (e : Box.Entry G) : relead m t arm n e = e := by simp only [relead, if_neg h]
theorem entries_rearm {n : Name G} (h : ¬ Member t n) : (rearm m t arm b).entries n = b.entries n := by
  simp only [rearm]
  cases b.entries n
  · rfl
  · rw [Option.map_some, relead_neg m t arm h]
theorem armed_rearm {n : Name G} (h : n ≠ m) : (rearm m t arm b).armed n = b.armed n := update_of_ne h _ _
theorem fits_rearm {i ℓ} {arm' : Option (Box.Arm G)} (h : ∀ x ∈ arm', ∀ l, ¬ Member t (x.mates l)) :
    Fits (rearm m t arm b) i ℓ arm' ↔ Fits b i ℓ arm' :=
  and_congr Iff.rfl (forall₂_congr fun x hx => and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl
    (forall_congr' fun l => by rw [entries_rearm m t arm b (h x hx l)]))))
theorem rearm_drawn {i ℓ} {arm' : Option (Box.Arm G)} (hm : Member t m) (hn : ¬ Member t (i, (b.books i).att))
    (h : ∀ x ∈ arm', ∀ l, ¬ Member t (x.mates l)) (k) :
    rearm m t arm (drawnBox b i ℓ arm' k) = drawnBox (rearm m t arm b) i ℓ arm' k := by
  have ne : (i, (b.books i).att) ≠ m := fun e => hn (e ▸ hm)
  simp only [rearm, drawnBox, update_comm ne]
  congr 1
  funext n
  by_cases c : Member t n
  · have c' : ¬ ∃ x ∈ arm', ∃ l, x.members (i, (b.books i).att) l = n := by
      rintro ⟨x, hx, l, rfl⟩
      revert c
      exact Fin.cases hn (h x hx) l
    have ne' : n ≠ (i, (b.books i).att) := fun e => hn (e ▸ c)
    simp only [update_of_ne ne', c', if_false, Option.map_map]; rfl
  · have e : relead m t arm n = id := funext (relead_neg m t arm c)
    rw [e, Option.map_id, id]
    congr 1
    by_cases ne' : n = (i, (b.books i).att)
    · subst ne'; simp only [update_self]
    · simp only [update_of_ne ne', e, Option.map_id, id]
theorem refine_rearm (A : Mat) (h : ∀ k x, b.armed k = some x → x.plan = none) (n I) :
    Box.answer false S A (.refine n I) (rearm m t arm b) =
      (Box.answer false S A (.refine n I) b).map fun r => (r.1, rearm m t arm r.2) := by
  have h' : ∀ k x, (rearm m t arm b).armed k = some x → x.plan = none := fun k x hx => by
    by_cases e : k = m
    · subst e
      simp only [rearm, update_self] at hx
      obtain ⟨y, -, rfl⟩ := Option.map_eq_some_iff.1 hx; rfl
    · exact h k x ((armed_rearm m t arm b e).symm.trans hx)
  rw [box_refine _ _ h, box_refine _ _ h', show (rearm m t arm b).entries n = (b.entries n).map (relead m t arm n) from rfl]
  cases b.entries n with
  | none => exact Eq.symm (by exact PMF.pure_map _ _)
  | some e =>
    by_cases c : e.refined = none
    · rw [Option.map_some, Option.filter_some_pos (by exact decide_eq_true c), Option.filter_some_pos (by exact decide_eq_true c)]
      simp only [Option.elim_some, PMF.map_comp, comp_def, rearm, refinedBox, map_update]; rfl
    · rw [Option.map_some, Option.filter_some_neg (by exact decide_eq_false c), Option.filter_some_neg (by exact decide_eq_false c)]
      exact Eq.symm (by exact PMF.pure_map _ _)
theorem ready_rearm {n c} (h : ∀ e, b.entries n = some e → ((∀ x ∈ (relead m t arm n e).lead.bind (rearm m t arm b).armed, x.arm.c = c) ↔
    ∀ x ∈ e.lead.bind b.armed, x.arm.c = c)) :
    ready (rearm m t arm b) n c = (ready b n c).map fun x => (relead m t arm n x.1, x.2) := by
  rw [ready, ready, show (rearm m t arm b).entries n = (b.entries n).map (relead m t arm n) from rfl]
  cases e : b.entries n with
  | none => rfl
  | some v =>
    have i : (¬ (relead m t arm n v).responded ∧ ((rearm m t arm b).books n.1).MayAnswer (relead m t arm n v).slot ∧ Peak G.ρ.P c ∧
        ∀ x ∈ (relead m t arm n v).lead.bind (rearm m t arm b).armed, x.arm.c = c) ↔
        (¬ v.responded ∧ (b.books n.1).MayAnswer v.slot ∧ Peak G.ρ.P c ∧ ∀ x ∈ v.lead.bind b.armed, x.arm.c = c) :=
      and_congr Iff.rfl (and_congr Iff.rfl (and_congr Iff.rfl (h v e)))
    simp only [Option.map_some, Option.filter_some, decide_eq_true_eq, i]
    split_ifs
    · simp only [Option.bind_some, Option.map_map]; rfl
    · rfl
theorem summed_rearm (A : Mat) {n} (h : n ≠ m) (e I) : summed A (rearm m t arm b) n (relead m t arm n e) I = summed A b n e I := by
  have k (x) : (rearm m t arm b).kept n x I = b.kept n x I := by
    simp only [Box.State.kept, rearm, Option.bind_map]; rfl
  have i (x) : (rearm m t arm b).index x = b.index x := by
    simp only [Box.State.index, rearm, Option.map_map]; rfl
  simp only [summed, armed_rearm m t arm b h, k, i]; rfl
theorem summed_self (A : Mat) (e I) : summed A (rearm m t none b) m e I = .pure none := by
  simp only [summed, rearm, update_self]; rfl
theorem rearm_answered {n} (h : n ≠ m) (e I c z) :
    rearm m t arm (answeredBox b n e I c z) = answeredBox (rearm m t arm b) n (relead m t arm n e) I c z := by
  cases z
  · simp only [rearm, answeredBox, map_update]; rfl
  · simp only [rearm, answeredBox, map_update, Option.elim_some, update_comm h]; rfl
theorem rearm_answered_self {x φ : Centre} (b : Box.State (own G x φ)) (e I c z) :
    rearm m t arm (answeredBox b m e I c z) = answeredBox (rearm m t arm b) m (relead m t arm m e) I c none := by
  cases z
  · simp only [rearm, answeredBox, map_update]; rfl
  · simp only [rearm, answeredBox, map_update, Option.elim_some, Option.elim_none, update_idem]; rfl
theorem shows_rearm {e : Box.Entry G} (h : e.lead ≠ some m) : shows (rearm m t arm b) e = shows b e := by
  have r (k) : (∃ v ∈ (rearm m t arm b).entries k, v.responded) ↔ ∃ v ∈ b.entries k, v.responded := by
    simp only [rearm]
    cases b.entries k <;> simp [relead]
  unfold shows
  cases c : e.lead with
  | none => rfl
  | some k => simp only [Option.bind_some, armed_rearm m t arm b fun e' : k = m => h (c.trans (congrArg some e')), r]
end RimeCapped.Any.End
