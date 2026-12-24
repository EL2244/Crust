import LargeTables.Proof.Honest.Places.Shapes

/-! # An honest batch: the values of kept wires -/
noncomputable section
namespace LargeTables
open Finset Function Classical Common SeedEngine
namespace Setting
variable {G : Setting}
/-- The pads of all holders cancel. -/
theorem sum_padded {β : Type} [AddCommGroup β] (π : Sym2 G.H → β) : ∑ j, padded j π = 0 := by
  have e (j : G.H) : padded j π = ∑ l, ((if j < l then π s(j, l) else 0) - if l < j then π s(l, j) else 0) := by
    rw [padded, ← sum_erase (a := j) univ (by simp)]
    refine sum_congr rfl fun l hl => ?_
    rcases lt_or_gt_of_ne (ne_of_mem_erase hl) with h | h
    · simp [signed, h, h.not_gt, Sym2.eq_swap]
    · simp [signed, h, h.not_gt]
  simp only [e, sum_sub_distrib]
  rw [sum_comm, sub_self]
namespace Fixed
open Program
variable {F : G.Fixed} {ρ : G.Rg} {M : G.Moving}
theorem msgs_places (h1 : 1 ≤ M.taken) (h2 : M.taken < F.P.depth) (j : G.H) : ∃ macs, F.msgs M j = .places macs
    (F.P.veiled (F.drafts j) (F.pts M.slices j) (M.taken + 1))
    (fun ρ v => ((F.P.valued j (F.drafts j) (F.pts M.slices j) (M.taken + 1) ρ v).map (· + padded j (F.t.pad F.rid · ρ v))).getD 0)
    (F.P.lifted (F.drafts j) (F.pts M.slices j) (M.taken + 1)) :=
  ⟨_, by
    unfold msgs Live.message
    exact (if_neg (show ¬ M.taken + 1 = 1 by omega)).trans (if_pos (show M.taken + 1 ≤ F.P.depth by omega))⟩
theorem Alg.fit (ok : F.Ok) {r sl} (h : F.Alg r sl) : Fit (F.P.Stands r) univ (F.pts sl) (through univ (F.pts sl)) := Fit.through h.fits ok.low
theorem slotsOf_form (ok : F.Ok) {r sl} (h : F.Alg r sl) {φ : G.Form ρ} (hφ : ∀ t ∈ φ, t.In (F.P.Stands r)) (s : G.σ) :
    slotsOf ρ (fun j => Form.at φ (F.pts sl j)) s = Form.at φ (through univ (F.pts sl) s) :=
  ((h.fit ok).form hφ).extend subset_rfl ok.ok.two_lt s
theorem sum_reads (P : G.Program) (l : List (G.V ρ × G.Pos ρ × G.Cover ρ)) (w : G.Slotted) :
    ((P.reads (.elements l)).map fun t => t.1 * (G.kind ρ).out ((t.2.2.factors (w t.2.1.1)).1 * (t.2.2.factors (w t.2.1.1)).2) t.2.1.2).sum =
    (l.map fun t => t.1 * (G.kind ρ).out (Form.at (((P.cover ρ t.2.2).map (·.2)).getD []) (w t.2.1.1)) t.2.1.2).sum := by
  simp only [Program.reads]
  induction l with
  | nil => rfl
  | cons t l ih =>
    simp only [List.flatMap_cons, List.map_append, List.sum_append, ih, List.map_cons, List.sum_cons, List.map_map, Function.comp_def]
    congr 1
    induction ((P.cover ρ t.2.2).map (·.2)).getD [] with
    | nil => simp [Form.at]
    | cons a φ ih => simp only [Form.at, List.map_cons, List.sum_cons, map_add, Pi.add_apply, mul_add] at ih ⊢; rw [ih]
/-- What the coordinator finds missing is the form less the word of the mask. -/
theorem missing_eq (ok : F.Ok) (h : F.Alg M.taken M.slices) {v : G.Value ρ} {u : G.Kept ρ} (e : F.P.value ρ v = some u)
    (hr : F.P.round u.wire = M.taken + 1) : let w := through univ (F.pts M.slices)
    missing F.c (F.msgs M) ρ v u =
      ((F.P.reads u.how).map fun t => t.1 * (G.kind ρ).out ((t.2.2.factors (w t.2.1.1)).1 * (t.2.2.factors (w t.2.1.1)).2) t.2.1.2).sum -
      (G.kind ρ).out (slotsOf ρ (fun j => (F.drafts j - F.c j).1 ρ (.prog u.wire)) u.pos.1) u.pos.2 := by
  intro w
  obtain ⟨role, -, -, -, reads, covers⟩ := ok.good.values ρ v u e
  have wk := (ok.good.wires ρ u.wire).2.2
  rw [role] at wk; simp only [hr] at wk reads covers
  choose macs hm using msgs_places (M := M) (F := F) (by omega) (by omega)
  unfold missing
  cases how : u.how with
  | values l =>
    rw [how] at reads
    have k (t) (ht : t ∈ l) : ∑ j, (G.kind ρ).out (weight ρ j t.2.1.1 * Form.at [t.2.2] (F.pts M.slices j)) t.2.1.2 =
        (G.kind ρ).out ((t.2.2.factors (w t.2.1.1)).1 * (t.2.2.factors (w t.2.1.1)).2) t.2.1.2 := by
      have := slotsOf_form ok h (φ := [t.2.2]) (fun a ha => by rw [List.mem_singleton.1 ha]; exact (reads t ht).in) t.2.1.1
      rw [← Finset.sum_apply, ← map_sum]
      exact congrArg ((G.kind ρ).out · t.2.1.2) (this.trans (by simp [Form.at, w]))
    have k' : ∑ j, (l.map fun t => t.1 * (G.kind ρ).out (weight ρ j t.2.1.1 * Form.at [t.2.2] (F.pts M.slices j)) t.2.1.2).sum =
        (l.map fun t => t.1 * (G.kind ρ).out ((t.2.2.factors (w t.2.1.1)).1 * (t.2.2.factors (w t.2.1.1)).2) t.2.1.2).sum := by
      clear reads how
      induction l with
      | nil => simp
      | cons t l ih => simp only [List.map_cons, List.sum_cons, sum_add_distrib, ← mul_sum, k t (by simp), ih fun a ha => k a (by simp [ha])]
    simp only [hm, valued, e, how, hr, Option.bind_some, if_true, Option.map_some, Option.getD_some, sum_add_distrib, sum_sub_distrib, sum_padded, k',
      Program.reads, Prod.fst_sub, Pi.sub_apply, slotsOf, Ring.extend_sub, map_sub]
    rw [← Finset.sum_apply, ← map_sum]
    simp only [Ring.extend, weight]; ring
  | elements l =>
    rw [sum_reads, (ok.words ρ).2.2.1 v u l e how, eq_sub_iff_add_eq, ← List.sum_map_add]
    refine congrArg List.sum (List.map_congr_left fun t ht => ?_)
    obtain ⟨φ, c⟩ := covers l how t ht
    have := slotsOf_form ok h (φ := φ) (fun a ha => ((ok.good.covers ρ _ _ _ c).2.2.2 a ha).in) t.2.1.1
    simp only [hm, veiled, c, Option.map_some, Option.getD_some, if_true, ← this, slotsOf, Ring.extend_sub, Ring.extend_add, Prod.snd_sub, Prod.fst_sub,
      Pi.sub_apply, map_sub, map_add, Pi.add_apply, w]
    ring
theorem out_added (ok : F.Ok) {v : G.Value ρ} {u : G.Kept ρ} (e : F.P.value ρ v = some u) :
    (G.kind ρ).out (F.added M u.wire u.pos.1) u.pos.2 = missing F.c (F.msgs M) ρ v u := by
  rw [added, Finset.sum_apply, map_sum, Finset.sum_apply, sum_eq_single v _ (by simp)]
  · simp [e, (ok.good.values ρ v u e).2.2.2.1 v u e rfl]
  · intro v' _ ne
    rcases e' : F.P.value ρ v' with _ | u'
    · simp
    · by_cases c : u'.wire = u.wire
      · simp [c, (ok.good.values ρ v' u' e').2.2.2.1 v u e c.symm, ne.symm]
      · simp [c]
theorem value_next (ok : F.Ok) (h : F.Alg M.taken M.slices) {v : G.Value ρ} {u : G.Kept ρ} (e : F.P.value ρ v = some u)
    (hr : F.P.round u.wire = M.taken + 1) : F.P.rowValue (through univ (F.pts (F.next M))) (.value v) = 0 := by
  obtain ⟨role, pos, -, -, reads, -⟩ := ok.good.values ρ v u e
  have sl : F.P.slice (.prog u.wire) = M.taken + 1 := by simp only [Program.slice]; rw [role]; exact hr
  have t := congrFun (Ring.fill_shape (F.P.shape ρ u.wire) ok.card (ok.deg _) 0 (added_mem (M := M) ok u.wire).1).2 u.pos.1
  rw [Ring.Shape.values_on _ _ _ pos] at t
  rw [F.P.rowValue_value _ e, List.map_congr_left fun a ha => by
    rw [(Low.left ((hr ▸ reads a ha).in)).congr (through_next ok _), (Low.right ((hr ▸ reads a ha).in)).congr (through_next ok _)]]
  simp only [through, next_prog sl]
  rw [Ring.extend_add, t, map_add, Pi.add_apply, out_added ok e, missing_eq ok h e hr]
  simp only [through, slotsOf]; ring
end Fixed
end Setting
end LargeTables
