import Refine.LargeEngine.Proof.Ordered.Kit
/-! The classes of a round. -/
noncomputable section
namespace Refine.LargeEngine.Proof.Places
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open large_engine.points (Terms)
open large_engine.program (Plan Step To Form Star Op Wire)
open large_engine.places (Stage)
open Refine.LargeEngine.Calls Refine.LargeEngine.Proof.Supply

/-- The places of a kind and ring among the first n. -/
def among (P : Plan) (round kind : ℕ) (ρ : Ring) (n : ℕ) : List ℕ :=
  (List.range n).filter fun i => let s := stepAt P i; s.round.val = round ∧ s.ring = ρ ∧ kindNumber s = kind
def classesOf (P : Plan) (round kind : ℕ) (ρ : Ring) : List Class :=
  let l := among P round kind ρ P.steps.val.length
  if kind = 2 then l.map fun i => ⟨kind, ρ, [i], (stepAt P i).count.val⟩
  else if l = [] then [] else [⟨kind, ρ, l, (l.map fun i => (stepAt P i).count.val).sum⟩]
theorem classes_eq (P : Plan) (round : ℕ) :
    classes P round = (List.range 12).flatMap fun k => classesOf P round (k / 4) ([Ring.Bit, .Small, .Wide, .Q].getD (k % 4) .Bit) := by
  change ((List.range 3).flatMap fun kind => [Ring.Bit, .Small, .Wide, .Q].flatMap (classesOf P round kind)) = _
  generalize classesOf P round = f
  simp [List.range_succ]
theorem classesOf_length (P : Plan) (round kind : ℕ) (ρ : Ring) : (classesOf P round kind ρ).length ≤ P.steps.val.length + 1 := by
  have : (among P round kind ρ P.steps.val.length).length ≤ _ := some_length _ _
  unfold classesOf
  dsimp only
  split_ifs <;> simp <;> omega

variable [W : Fact Words64]
theorem among_spec (P : Plan) (h : mass P < 2 ^ 35) (round kind : Usize) (ρ : Ring) (out : alloc.vec.Vec places.Class)
    (ho : out.val.length < 2 ^ 60) : places.classes_loop0_loop0 ⟨0#usize, P.steps.len⟩ P.steps round out kind ρ (alloc.vec.Vec.new Usize) 0#usize
      ⦃ a v n => let l := among P round.val kind.val ρ P.steps.val.length
        if kind.val = 2 then a.val.map classOf = out.val.map classOf ++ l.map (fun i => ⟨kind.val, ρ, [i], (stepAt P i).count.val⟩) ∧ n.val = 0
        else a = out ∧ nats v.val = l ∧ n.val = (l.map fun i => (stepAt P i).count.val).sum ⦄ := by
  have := Build.steps_le P
  have := lanes_le P
  unfold places.classes_loop0_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec places.Class × alloc.vec.Vec Usize × Usize) => let l := among P round.val kind.val ρ k
    if kind.val = 2 then s.1.val.map classOf = out.val.map classOf ++ l.map (fun i => ⟨kind.val, ρ, [i], (stepAt P i).count.val⟩) ∧ s.2.2.val = 0
    else s.1 = out ∧ nats s.2.1.val = l ∧ s.2.2.val = (l.map fun i => (stepAt P i).count.val).sum) _ _ _ _ (by simp)
    (by simp [among, nats]) ?_ ?_
  · rintro i it it' ⟨a, v, n⟩ hi nx hs
    have hi : i.val < P.steps.val.length := by simpa using hi
    dsimp only at hs
    have up : ((among P round.val kind.val ρ (i.val + 1)).map _).sum ≤ _ := some_le _ (fun i => (stepAt P i).count.val) (show i.val + 1 ≤ _ from hi)
    have len : (among P round.val kind.val ρ i.val).length ≤ _ := some_length _ i.val
    have next : among P round.val kind.val ρ (i.val + 1) = among P round.val kind.val ρ i.val ++
        if (stepAt P i.val).round.val = round.val ∧ (stepAt P i.val).ring = ρ ∧ kindNumber (stepAt P i.val) = kind.val then [i.val] else [] := by
      simp only [among, filter_succ, decide_eq_true_eq]
    rw [next] at up
    simp only [places.classes_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, step_ok P i hi, Ring.eq_eq, next]
    refine spec_bind (Pₘ := fun x : Usize => x.val = kindNumber (stepAt P i.val)) (by unfold kindNumber; cases (stepAt P i.val).kind <;> simp)
      fun this ht => ?_
    simp only [UScalar.eq_equiv, decide_eq_true_eq, ht, UScalar.ofNatCore_val_eq]
    by_cases c : (stepAt P i.val).round.val = round.val ∧ (stepAt P i.val).ring = ρ ∧ kindNumber (stepAt P i.val) = kind.val
    · rw [if_pos c] at up
      rw [if_pos c.1, if_pos c.2.1, if_pos c.2.2, if_pos c]
      by_cases two : kind.val = 2
      · rw [if_pos two] at hs ⊢
        have := congrArg List.length hs.1
        simp only [List.length_map, List.length_append] at this
        simp only [lift, bind_tc_ok]
        refine spec_bind (push_ok _ _ (by omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [if_pos two]
        refine ⟨?_, hs.2⟩
        rw [ho, List.map_append, hs.1, List.map_append, List.append_assoc]; rfl
      · rw [if_neg two] at hs ⊢
        obtain ⟨rfl, h1, h2⟩ := hs
        rw [← h1, nats, List.length_map] at len
        simp only [List.map_append, List.sum_append, ← h2, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil] at up
        refine spec_bind (push_ok _ _ (by omega)) fun o ho => spec_bind (add_ok _ _ (by omega)) fun m hm => (spec_ok _).2 ⟨_, rfl, ?_⟩
        rw [if_neg two]
        exact ⟨rfl, by simp [ho, ← h1, nats], by simp [hm, h2]⟩
    · rw [if_neg c, List.append_nil]
      split
      · split
        · rw [if_neg fun e => c ⟨‹_›, ‹_›, e⟩]
          exact (spec_ok _).2 ⟨_, rfl, hs⟩
        · exact (spec_ok _).2 ⟨_, rfl, hs⟩
      · exact (spec_ok _).2 ⟨_, rfl, hs⟩
  · rintro it it' ⟨a, v, n⟩ nx hs
    simp only [places.classes_loop0_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using hs⟩
theorem classes_spec (P : Plan) (hP : Formed P) (round : Usize) : places.classes P round ⦃ x => x.val.map classOf = classes P round.val ⦄ := by
  have := Build.steps_le P
  have := hP.mass
  have four : (Array.to_slice base.RINGS).len.val = 4 := by simp [Array.to_slice]
  unfold places.classes places.classes_loop0
  simp only [lift, bind_tc_ok]
  refine spec_bind (mul_ok _ _ (by simp [four])) fun n hn => ?_
  rw [four] at hn
  refine index_loop _ (fun k (s : alloc.vec.Vec places.Class) => s.val.length ≤ k * 2 ^ 36 ∧ s.val.map classOf =
    (List.range k).flatMap fun k => classesOf P round.val (k / 4) ([Ring.Bit, .Small, .Wide, .Q].getD (k % 4) .Bit)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro k it it' out hk nx ⟨h1, h2⟩
    have hk : k.val < 12 := by simpa [hn] using hk
    simp only [places.classes_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    refine spec_bind (div_ok _ _ (by omega)) fun kind hkind => spec_bind (rem_ok _ _ (by omega)) fun j hj => ?_
    rw [four] at hkind hj
    refine spec_bind (Array.index_usize_spec _ j (by simp; omega)) fun ρ hρ => spec_bind (among_spec P hP.mass round kind ρ out (by omega)) ?_
    have e : [Ring.Bit, .Small, .Wide, .Q].getD (k.val % 4) .Bit = ρ := by
      rw [hρ, ← hj, List.getD_eq_getElem _ _ (by simp; omega)]; simp only [RINGS_val]
    have len := classesOf_length P round.val kind.val ρ
    have fin (o : alloc.vec.Vec places.Class) (ho : o.val.map classOf = out.val.map classOf ++ classesOf P round.val kind.val ρ) :
        o.val.length ≤ (k.val + 1) * 2 ^ 36 ∧ o.val.map classOf =
          (List.range (k.val + 1)).flatMap fun k => classesOf P round.val (k / 4) ([Ring.Bit, .Small, .Wide, .Q].getD (k % 4) .Bit) := by
      have := congrArg List.length ho
      simp only [List.length_map, List.length_append] at this
      exact ⟨by omega, by rw [ho, List.range_succ, List.flatMap_append, h2, List.flatMap_singleton, e, hkind]⟩
    rintro ⟨a, v, m⟩ hs
    simp only [uncurry'_pair] at hs
    simp only [Std.uncurry_apply_pair, gt_iff_lt, UScalar.lt_equiv, UScalar.ofNatCore_val_eq]
    by_cases two : kind.val = 2
    · rw [if_pos two] at hs
      rw [if_neg (by omega)]
      exact (spec_ok _).2 ⟨_, rfl, fin a (by rw [hs.1, classesOf, if_pos two])⟩
    · rw [if_neg two] at hs
      obtain ⟨rfl, h3, h4⟩ := hs
      by_cases none : among P round.val kind.val ρ P.steps.val.length = []
      · rw [if_neg (by simp [h4, none])]
        exact (spec_ok _).2 ⟨_, rfl, fin a (by rw [classesOf, if_neg two, if_pos none, List.append_nil])⟩
      · obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ none
        have := Build.le_sum (fun i => (stepAt P i).count.val) hi
        have := (hP.steps i (List.mem_range.1 (List.mem_filter.1 hi).1)).2.2.1
        rw [if_pos (by omega)]
        exact spec_bind (push_ok _ _ (by omega)) fun o ho => (spec_ok _).2 ⟨_, rfl, fin o (by
          rw [ho, classesOf, if_neg two, if_neg none, List.map_append, List.map_singleton, classOf, h3, h4])⟩
  · rintro it it' out nx hs
    simp only [places.classes_loop0.body, nx, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, by rw [hs.2, classes_eq, hn]; rfl⟩

end Refine.LargeEngine.Proof.Places
