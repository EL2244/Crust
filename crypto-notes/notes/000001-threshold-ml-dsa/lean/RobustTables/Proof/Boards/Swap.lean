import RobustTables.Proof.Boards.Defs
import MoulinTables.Proof.Wire.Locks.Swap
import MoulinTables.Proof.Wire.Locks.Join

/-! # With tests on keys, the two hosts agree until a guess is true -/
noncomputable section
namespace RobustTables.Boards
open Common Common.KeyOnly MoulinTables MoulinTables.Wire MoulinTables.Wire.Locks Finset Function Classical
open MoulinCores (Blur)
open MoulinCores.Wire.Locks (blur_test)
open scoped ENNReal
namespace Swap
variable {p : Profile} {X : Firm p} {C' : Finset p.Party} {T : Tbl X.R} {S : Side X.R} {K : Cells X.R}

/-- On cells that hold the secrets of the view, a value is the key exactly if all its guesses are true. -/
theorem right_iff {y : Probe X} {s : Secrets X.R} {σ : Setting X.R} (a : Holds K y.v s) (hj : y.j ∉ C') :
    y.k.Right C' σ s y.v y.i y.j ↔ y.Shaped ∧ ∀ g ∈ y.guesses, K (.key g.1) = some g.2 := by
  obtain ⟨v, i, j, k⟩ := y
  cases k with
  | chain k =>
    have e : σ.chain C' v s i j = chainOf s v i j := by
      simp only [Setting.chain, chainOf, firsts, Named.gateKey, Named.guardKey, Named.seeds, if_neg hj]
    have r := real_point (C' := C') (y := .body v i j) hj a
    simp only [Firm.Keyed.Right, e, Probe.Shaped, Probe.guesses]
    refine ⟨fun c => c ▸ r.2, fun c => ?_⟩
    have := real_unique (z := .body v i j k) ⟨hj, c⟩ r rfl
    injection this
  | seed b k =>
    cases b
    · simp only [Firm.Keyed.Right, Named.seeds, if_neg hj, Probe.Shaped, Probe.guesses, List.mem_singleton, forall_eq, true_and,
        Bool.false_eq_true, if_false]
      rw [(a.2 i j).1, Option.some.injEq, eq_comm]
    · simp only [Firm.Keyed.Right, Named.accept, Named.seeds, if_neg hj, Probe.Shaped, Probe.guesses, List.mem_singleton, forall_eq, true_and,
        if_true]
      rw [(a.2 i j).2.1, Option.some.injEq, eq_comm]

theorem probe_step (y : Probe X) (h : Rel C' T S K) :
    Both (fun r (r' : (Prop × Side X.R) × Cells X.R) => Bad (r'.1.2, r'.2) ∨ r.1 = r'.1.1 ∧ Rel C' r.2 r'.1.2 r'.2) (lawWith tab (y.truth C') T)
      (lawWith (ro (Cell.law X.R)) (secretCells y.v >>= fun _ => probeCells C' y S) K) := by
  simp only [Probe.truth, Firm.probed, map_eq_pure_bind, lawWith_seq, lawWith_pure]
  refine (look_secrets h y.v).seq ?_
  rintro ⟨s, T₁⟩ ⟨_, K₁⟩ ⟨rfl, h₁, -, a₁⟩
  unfold probeCells
  split_ifs with c
  · exact Both.pure (.inr ⟨eq_false fun t => c.elim t.1 fun n => n ((right_iff a₁ t.1).1 t.2).1, h₁⟩)
  rw [not_or, not_not] at c
  split
  · rename_i g e
    refine Both.pure ?_
    by_cases t : y.k.Right C' (({} : Desk X.R).setting []) s y.v y.i y.j
    · exact .inl ⟨g, List.mem_cons_self, ((right_iff a₁ c.1).1 t).2 g (List.mem_of_find?_eq_some e)⟩
    · exact .inr ⟨eq_false fun x => t x.2, h₁.logs g⟩
  · rename_i e
    have d (g) (m : g ∈ y.guesses) : K₁ (.key g.1) ≠ none := h₁.opened _ (by simpa using List.find?_eq_none.1 e g m)
    rw [lawWith_map, all_drawn _ d, PMF.pure_map]
    exact Both.pure (.inr ⟨propext ⟨fun t => ((right_iff a₁ c.1).1 t.2).2, fun t => ⟨c.1, (right_iff a₁ c.1).2 ⟨c.2, t⟩⟩⟩, h₁⟩)

theorem step (x : Op' X) (T : Tbl X.R) (s : Side X.R × Cells X.R) (o : Owned' C' x) (h : Rel C' T s.1 s.2) (nb : ¬ Bad s) :
    Both (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Rel C' r.2 r'.2.1 r'.2.2) (first' C' x T) (second' C' true x s) := by
  cases x with
  | inl x => exact swap_step x T s o h nb
  | inr y =>
    rw [← PMF.map_id (first' C' (.inr y) T)]
    exact Both.map (probe_step y h)

theorem log_probe (y : Probe X) (S : Side X.R) : Leaves (fun r => ∀ g ∈ S.log, g ∈ r.2.log) (probeCells C' y S) := by
  unfold probeCells
  split_ifs
  · exact fun _ e => e
  split
  · exact fun _ => List.mem_cons_of_mem _
  · exact leaves_seq _ fun _ _ e => e
theorem stays (x : Op' X) (s : Side X.R × Cells X.R) (b : Bad s) : ∀ r ∈ (second' C' true x s).support, Bad r.2 := by
  cases x with
  | inl x => exact bad_stays x s b
  | inr y =>
    intro r hr
    obtain ⟨w, hw, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    obtain ⟨g, m, e⟩ := b
    exact ⟨g, lawWith_leaves (leaves_seq (secretCells y.v) fun _ => log_probe y s.1) _ w hw g m, cells_grow _ _ w hw _ _ e⟩

theorem eager (E : Ops' X Prop) (o : Only (Owned' C') E) :
    win₁' C' E ≤ win₂' C' true E + lose₂' C' true E ∧ win₂' C' true E ≤ win₁' C' E + lose₂' C' true E := by
  have start : Rel C' (fun _ => none : Tbl X.R) {} fun _ => none :=
    ⟨fun _ => .inl ⟨rfl, fun _ _ _ => rfl⟩, fun _ => .inl ⟨rfl, fun _ _ _ => rfl⟩, fun z => by split_ifs <;> rfl, nofun, fun _ _ e => absurd rfl e,
      fun _ e => absurd rfl e⟩
  obtain ⟨a, b⟩ := until_both (Rel := fun T s => Rel C' T s.1 s.2) step stays E o (s := fun _ => none) (t := ({}, fun _ => none)) (.inr start)
  refine ⟨a.trans ?_, ?_⟩
  · rw [mean_add]; exact add_le_add le_rfl (mean_mono _ fun r _ => bad_risk r.2)
  · refine le_trans ?_ (add_le_add b le_rfl)
    rw [lose₂', ← mean_add]
    refine mean_mono _ fun r _ => ?_
    by_cases c : Bad r.2
    · exact (ind_le_one _).trans (((ind_pos c).ge.trans (bad_risk _)).trans le_add_self)
    · simp only [c, not_false_iff, and_true]; exact le_self_add

/-! ## Late draws -/
theorem blur (x : Op' X) (S : Side X.R) : Blur (Cell.law X.R) (onCells' C' true x S) (onCells' C' false x S) := by
  cases x with
  | inl x => exact blur_eager x S
  | inr y => exact MoulinCores.Blur.drop _ _
theorem win_late (E : Ops' X Prop) : win₂' C' true E = win₂' C' false E := by
  have := blur_test (ν := Cell.law X.R) (blur (C' := C')) E {} (fun _ => none) fun r => pure r.1
  have e (a : Prop) (T : Cells X.R) : lazy (Cell.law X.R) (pure a : Code X.R Prop) T True = ind a := by
    rw [← mean_ind_true]; exact mean_pure _ _
  simp only [e] at this; exact this
theorem lose_late (E : Ops' X Prop) : lose₂' C' true E = lose₂' C' false E :=
  blur_test (ν := Cell.law X.R) (blur (C' := C')) E {} (fun _ => none) fun r => anyTrue r.2.log
end Swap

theorem swap' : Swap' := fun p X C' E o => by
  have := Swap.eager E o
  rwa [Swap.win_late, Swap.lose_late] at this

end RobustTables.Boards
