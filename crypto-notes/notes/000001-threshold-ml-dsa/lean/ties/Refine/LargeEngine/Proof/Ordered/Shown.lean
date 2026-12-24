import Refine.LargeEngine.Proof.Ordered.Counts
/-! The public values and the lists of the check. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply

theorem tests_le {P : Plan} (h : Formed P) : P.tests.val.length ≤ 5 := by
  have := congrArg List.length h.rings
  rw [List.length_map] at this
  exact this.trans_le (List.length_filter_le ..)
theorem blocks_le {P : Plan} (h : Formed P) {T : program.Test} (hT : T ∈ P.tests.val) {R : program.Rows} (e : T.rows = some R) :
    ∀ b ∈ R.blocks.val, 2 ≤ b.val ∧ b.val ≤ 8 := fun b hb => by
  have := (h.tests T hT).2
  simp only [e] at this
  exact (Build.layout_facts P.steps.val T.ring (Build.weights_le P) h.mass).1 _ (this.2.2.1 ▸ List.mem_map_of_mem hb)
def shownBy (P : Plan) (s : Stage) (T : program.Test) : List (Ring × ℕ × ℕ) := T.rows.toList.flatMap fun R => match s with
  | .Level l => if l.val < R.blocks.val.length then [(T.ring, 1, degreeOf T.ring * (2 * (nats R.blocks.val)[l.val]! - 2))] else []
  | .Form => [(T.ring, P.terms.slots.val * coords T.ring, degreeOf T.ring)]
  | .Blind => [(T.ring, 1, degreeOf T.ring)]
  | _ => []

variable [W : Fact Words64]
theorem shown_spec (P : Plan) (hP : Formed P) (s : Stage) :
    places.shown P s ⦃ x => x.val.map (fun y => (y.1, y.2.1.val, y.2.2.val)) = shown P s ⦄ := by
  have := tests_le hP
  have := sizes hP.terms
  unfold places.shown places.shown_loop
  refine index_loop _ (fun k (x : Stage × alloc.vec.Vec (Ring × Usize × Usize)) => x.1 = s ∧ x.2.val.length ≤ k ∧
    x.2.val.map (fun y => (y.1, y.2.1.val, y.2.2.val)) = (P.tests.val.take k).flatMap (shownBy P s)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨s, out⟩ hi nx ⟨rfl, h1, h2⟩
    have hi : i.val < P.tests.val.length := by simpa using hi
    dsimp only at h1 h2
    have bl := @blocks_le P hP _ (List.getElem_mem hi)
    simp only [places.shown_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.idx _ _ hi, List.take_succ_eq_append_getElem hi,
      List.flatMap_append, ← h2, List.flatMap_singleton]
    generalize P.tests.val[i.val] = T at *
    obtain ⟨ρ, f, _ | R⟩ := T
    · exact (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, by simp [shownBy]⟩
    have d := Build.degree_pos ρ
    have w := coords_le ρ
    cases s
    case Level l =>
      simp only [UScalar.lt_equiv, alloc.vec.Vec.len_val, alloc.vec.Vec.length]
      split
      · rename_i c
        have := bl rfl _ (List.getElem_mem c)
        refine spec_bind (Ring.degree_spec ρ) fun a ha => ?_
        simp only [Build.idx _ _ c, bind_tc_ok]
        refine spec_bind (mul_ok _ _ (by simp; omega)) fun b hb => spec_bind (sub_ok _ _ (by simp [hb]; omega)) fun b' hb' => ?_
        simp only [UScalar.ofNatCore_val_eq] at hb hb'
        have := Nat.mul_le_mul (show a.val ≤ 256 by omega) (show b'.val ≤ 16 by omega)
        exact spec_bind (mul_ok _ _ (by omega)) fun e he => spec_bind (push_ok _ _ (by omega)) fun o ho =>
          (spec_ok _).2 ⟨_, rfl, rfl, by simp [ho]; omega, by simp [ho, shownBy, c, he, ha, hb', hb, nats]⟩
      · rename_i c
        exact (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, by simp [shownBy, c]⟩
    case Form =>
      refine spec_bind (Ring.planes_spec ρ) fun a ha => ?_
      have := Nat.mul_le_mul (show P.terms.slots.val ≤ 256 by omega) (show a.val ≤ 8 by omega)
      exact spec_bind (mul_ok _ _ (by omega)) fun b hb => spec_bind (Ring.degree_spec ρ) fun e he => spec_bind (push_ok _ _ (by omega)) fun o ho =>
        (spec_ok _).2 ⟨_, rfl, rfl, by simp [ho]; omega, by simp [ho, shownBy, he, ha, hb]⟩
    case Blind =>
      exact spec_bind (Ring.degree_spec ρ) fun e he => spec_bind (push_ok _ _ (by omega)) fun o ho =>
        (spec_ok _).2 ⟨_, rfl, rfl, by simp [ho]; omega, by simp [ho, shownBy, he]⟩
    all_goals exact (spec_ok _).2 ⟨_, rfl, rfl, by dsimp only; omega, by simp [shownBy]⟩
  · rintro it it' ⟨s, out⟩ nx ⟨rfl, h1, h2⟩
    simp only [places.shown_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h2.trans ?_⟩
    rw [List.take_of_length_le (by simp)]; rfl
theorem listed_spec (P : Plan) (hP : Formed P) (s : Stage) :
    places.listed P s ⦃ x => x.val.map (fun y => (y.ring, y.count.val, y.degree.val)) = listedParts P s ⦄ := by
  have := tests_le hP
  unfold places.listed places.listed_loop
  refine index_loop _ (fun k (x : alloc.vec.Vec list.Part) => x.val.length ≤ k ∧ x.val.map (fun y => (y.ring, y.count.val, y.degree.val)) =
    ((P.tests.val.take k).filter fun T => s = .Form ∨ T.rows.isSome).map fun T =>
      (T.ring, degreeOf T.ring / coords T.ring, if s = .Form then deg P.terms else P.terms.f.val)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' out hi nx ⟨h1, h2⟩
    have hi : i.val < P.tests.val.length := by simpa using hi
    simp only [places.listed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, Build.idx _ _ hi, List.take_succ_eq_append_getElem hi,
      List.filter_append, List.map_append, ← h2, stage_eq, decide_eq_true_eq]
    generalize P.tests.val[i.val] = T at *
    have w := coords_pos T.ring
    split
    · rename_i c
      exact spec_bind (Terms.degree_spec _ hP.terms) fun d hd => spec_bind (Ring.degree_spec _) fun a ha => spec_bind (Ring.planes_spec _) fun b hb =>
        spec_bind (div_ok _ _ (by omega)) fun e he => spec_bind (push_ok _ _ (by omega)) fun o ho =>
        (spec_ok _).2 ⟨_, rfl, by simp [ho]; omega, by simp [ho, c, he, ha, hb, hd]⟩
    rename_i c
    split
    · rename_i c'
      exact spec_bind (Ring.degree_spec _) fun a ha => spec_bind (Ring.planes_spec _) fun b hb =>
        spec_bind (div_ok _ _ (by omega)) fun e he => spec_bind (push_ok _ _ (by omega)) fun o ho =>
        (spec_ok _).2 ⟨_, rfl, by simp [ho]; omega, by simp [ho, c, show T.rows.isSome = true from c', he, ha, hb]⟩
    · rename_i c'
      exact (spec_ok _).2 ⟨_, rfl, by omega, by simp [c, show ¬ T.rows.isSome = true from c']⟩
  · rintro it it' out nx ⟨h1, h2⟩
    simp only [places.listed_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, h2.trans ?_⟩
    rw [List.take_of_length_le (by simp)]; rfl

end Refine.LargeEngine.Proof.Places
