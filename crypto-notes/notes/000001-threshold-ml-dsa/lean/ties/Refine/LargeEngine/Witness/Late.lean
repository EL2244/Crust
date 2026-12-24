import Refine.LargeEngine.Witness.Lists
/-! # States after the levels, set by hand -/
noncomputable section
namespace Refine.LargeEngine.Reached
open Aeneas Aeneas.Std Aeneas.Std.WP Rust large_engine Classical Refine.SeedEngine
open large_engine.base (Ring)
open large_engine.keys (Keys)
open large_engine.program (Plan)
open Proof

variable [W : Fact Words64]
/-- The code holds a prover after each number of levels, whatever the coins. -/
theorem folded {P : Plan} (hP : Formed P) (bits : OnBits P) {d : Slice base.Data} {pts : List Vector} (hd : AreData d.val pts) (st : Stands P pts)
    {me : Usize} (hme : me.val < P.terms.n.val) : ∀ l ≤ 20, ∃ x c, Proves P me.val x c l False
  | 0, _ => by
    obtain ⟨c, e⟩ := Option.isSome_iff_exists.1 (((Sides.canCheck_holds W.out _ hP).2 pts me.val (bytes (Array.repeat 64#usize 0#u8).val)).1
      fun T hT => by simp [tests_bit hP bits T hT]).1
    obtain ⟨x, -, h⟩ := spec_imp_exists ((onCheck_holds W.out P d pts me hP hd st hme).1 _ 0#u64 c e)
    exact ⟨x, c, h⟩
  | l + 1, hl => by
    obtain ⟨x, c, h⟩ := folded hP bits hd st hme l (by omega)
    have v : (word l).val = l := Build.word_val (by omega)
    have on := (onCheck_holds W.out P d pts me hP hd st hme).2
    rw [← v] at h
    obtain ⟨⟨_, x⟩, -, -, h⟩ := spec_imp_exists (on x c _ _ h).1
    generalize (c.level P pts me.val (word l).val).2 = c at h
    have bit : ∀ r ∈ c, r.ring = .Bit := fun r hr => (h.tests.2 r hr).trans (testAt_bit hP bits _)
    have few : c.length ≤ 5 := by
      have := congrArg List.length h.tests.1
      have := tests_le hP
      have := Start.filter_le (fun i => (testAt P i).rows.isSome) P.tests.val.length
      simp only [List.length_map, withRows] at *
      omega
    let b := (layout P.steps.val .Bit).blocks[(word l).val]!
    have hb : b ≤ 8 := by
      have := (Build.layouts_holds W.out P .Bit hP.toShaped hP.mass).2.2.1
      by_cases i : (word l).val < (layout P.steps.val .Bit).blocks.length
      · exact (this _ (by simp [b, i])).2
      · simp [b, i]
    have := List.length_filter_le (HasLevel P (word l).val) c
    obtain ⟨a, ha⟩ := zeros_some (fun _ => 1) (fun _ => 256 * (2 * b - 2)) (List.range (c.filter (HasLevel P (word l).val)).length)
      (fun _ _ => by omega) (by simp; omega)
    obtain ⟨y, e⟩ := Option.isSome_iff_exists.1 (((Sides.canCheck_holds W.out _ hP).2 pts me.val (bytes (Array.repeat 64#usize 0#u8).val)).2
      c (word l).val _ fun r hr => by simp [bit r hr])
    obtain ⟨⟨_, x⟩, -, -, h⟩ := spec_imp_exists ((on x c _ _ h).2.1 trivial a.deref _ _ y (by rwa [deref_val])
      (List.forall₂_iff_get.2 ⟨by simp, fun i h _ => by
        rw [bit _ (List.mem_filter.1 (List.get_mem ..)).1]
        exact ⟨.zero 1 (256 * (2 * b - 2)), by simp, rfl, rfl⟩⟩) e)
    exact ⟨x, _, v ▸ h⟩
theorem blank_some (n planes count : ℕ) (h : n < 2 ^ 16 ∧ planes < 2 ^ 16 ∧ count < 2 ^ 16) :
    ∃ d : alloc.vec.Vec base.Data, AreData d.val (blank n planes count) := by
  simpa [blank] using zeros_some (fun _ => planes) (fun _ => count) (List.range n) (fun _ _ => by omega) (by simp; omega)
/-- The listed points and the last values are zero. -/
def Blank (s : Party) : Prop :=
  s.listed = blank (partsAt s.plan (stage s.plan s.round)).length 8 32 ∧ s.last = blank (rowsIn s.plan).length 1 256
/-- A party after Notes, with the round and the prover set to those of a round after the levels. -/
theorem late {s : Party} {k : Keys} (h : s.Held k) (bits : OnBits s.plan) (hr : s.plan.last.val < s.round) {R : ℕ}
    (hR : rounds s.plan ≤ R + 3 ∧ R ≤ rounds s.plan) : ∃ x : Party, x.Held k ∧ x.plan = s.plan ∧ x.round = R ∧ Blank x := by
  obtain ⟨⟨r, h⟩, hs, hp, own, keys⟩ := h
  obtain ⟨hP, me, -⟩ := id hs.plan
  have := hP.mass
  have := Build.last_le s.plan
  have := levels_ok hP
  have n : rounds s.plan = s.plan.last.val + 1 + levels s.plan + 4 := rfl
  have st := hs.stands hr
  obtain ⟨p, c, hc⟩ := folded hP bits (d := r.points.deref) (by rw [deref_val]; exact h.points) st (h.names.2.1 ▸ me) (levels s.plan) (by omega)
  have go : stage s.plan R ≠ .Over := fun p => by have := stage_over.1 p; omega
  have few := (parts_small hP bits (stage s.plan R)).1
  have := (List.length_filterMap_le _ _).trans (tests_le hP) (a := (rowsIn s.plan).length)
  obtain ⟨a, ha⟩ := blank_some (partsAt s.plan (stage s.plan R)).length 8 32 (by omega)
  obtain ⟨b, hb⟩ := blank_some (rowsIn s.plan).length 1 256 (by omega)
  refine ⟨{ s with round := R, prover := some c, listed := _, last := _ },
    ⟨⟨{ r with turns := .new _, round := word R, prover := some p, listed := a, last := b },
    ⟨h.names.1, h.names.2.1, h.names.2.2.1, Build.word_val (by omega), h.names.2.2.2.2⟩, h.bytes, h.points, h.drafts,
      ⟨by simp [TurnsOk], by simp⟩, ?_, ha, hb⟩, ⟨⟨hP, me, by dsimp only; omega, by dsimp only; omega⟩, hs.bytes,
      ⟨st.1, fun i hi => .inr (st.2 i hi)⟩, fun _ => hs.drafts hp, ⟨fun _ => ⟨by dsimp only; omega, go⟩, fun _ => rfl⟩,
      ⟨by simpa [blank] using few, fun x hx => by rw [List.eq_of_mem_replicate hx]; simp [Vector.grid, Grid.zero]⟩,
      fun _ => List.forall₂_iff_get.2 ⟨by simp [blank], fun i hi _ => ?_⟩⟩, go, owns_same own ⟨rfl, rfl, rfl⟩, keys⟩, rfl, rfl, rfl, rfl⟩
  · dsimp only
    rw [Nat.min_eq_right (by omega), eq_false (show ¬ R + 3 < rounds s.plan by omega), ← h.names.2.1]
    exact hc
  · obtain ⟨T, hT, e, -⟩ := rowsIn_ok hP (List.get_mem _ ⟨i, hi⟩)
    rw [← e, tests_bit hP bits T hT]
    exact ⟨.zero 1 256, by simp [blank], rfl, rfl⟩
/-- At Form some reply passes. -/
theorem goes_form {s : Party} {k : Keys} (h : s.Held k) (bits : OnBits s.plan) (fresh : Array U8 32#usize) [F : Fact (¬ Unfilled (bytes fresh.val))]
    (hr : s.round + 2 = rounds s.plan)
    (z : Blank s) : ∃ x, s.Goes k (bytes fresh.val) x ∧ x.Held k ∧ x.plan = s.plan ∧ x.round = s.round + 1 :=
  goes_of h bits fresh (by omega) fun c => by
    have hP := h.2.1.plan.1
    have := hP.last
    have := (parts_small hP bits .Form).2.2
    obtain ⟨b, lb, eb⟩ := list_taken hP bits .Form (h.2.2.2.1.2 h.2.2.2.2).1 (s.listNamed .Form)
    obtain ⟨n, hn, v, ev⟩ := shown_zeros hP .Form
    rw [← show s.listed = blank (partsAt s.plan .Form).length 8 32 by rw [z.1, stage_form.2 hr]] at eb
    refine ⟨b ++ zeros n, by simp [zeros]; omega, { s.moved ((b ++ zeros n).take (handedBytes (partsAt s.plan .Form)) ++ zeros n) with last := v },
      ?_, ⟨rfl, rfl, rfl, rfl⟩, c⟩
    unfold Party.take
    dsimp only
    rw [stage_form.2 hr, if_neg (by unfold rounds at hr; simp; omega)]
    dsimp only
    rw [need_true (by simp [lb]), List.take_left' lb, List.drop_left' lb, eb, ev]
    rfl
omit W in
theorem zero_at {v : List Vector} (h : ∀ x ∈ v, x.grid.val = fun _ _ => 0) (i : ℕ) : (gridAt v i).val = fun _ _ => 0 := by
  unfold gridAt
  by_cases c : i < v.length
  · rw [List.getD_eq_getElem _ _ c]; exact h _ (List.getElem_mem c)
  · rw [List.getD_eq_default _ _ (by omega)]; rfl
/-- At Last some reply passes, and the party has passed. -/
theorem passes {s : Party} {k : Keys} (h : s.Held k) (bits : OnBits s.plan) (fresh : Array U8 32#usize) [F : Fact (¬ Unfilled (bytes fresh.val))]
    (hr : s.round = rounds s.plan)
    (z : Blank s) : ∃ (b : Slice U8) (x : Party), b.val.length < 2 ^ 56 ∧ (s.step k (bytes b.val) (bytes fresh.val)).run = some (.ok (none, x)) ∧
      (∃ r, IsParty r x) ∧ x.Ready ∧ x.Passed := by
  obtain ⟨⟨r, hr'⟩, hs, hp, own, keys⟩ := h
  have hP := hs.plan.1
  have := hP.last
  have := (parts_small hP bits .Last).2.2
  obtain ⟨b, lb, eb⟩ := list_taken hP bits .Last (own.2 keys).1 (s.listNamed .Last)
  obtain ⟨a, rfl, la⟩ := slice_of (b := b) (by omega)
  rw [← show s.listed = blank (partsAt s.plan .Last).length 8 32 by rw [z.1, stage_last.2 hr]] at eb
  have took : s.take k (bytes a.val) = pure { s with prover := none, drafts := [], points := s.points.map Vector.cut } := by
    unfold Party.take
    dsimp only
    rw [stage_last.2 hr, if_neg (by unfold rounds at hr; simp; omega), eb]
    show need _ _ >>= _ = _
    rw [need_true]
    · rfl
    intro x hx
    rw [roles_bit hr' hP bits _ (List.fst_mem_of_mem_zipIdx hx), LargeEngine.Passes]
    unfold tensor
    rw [zero_at, zero_at]
    · intro i _
      simp [ofCoefs, joinOf, pairing, low, coef_zero (ρ := .Bit) (by simp)]
    · intro y hy
      rw [z.2] at hy
      rw [List.eq_of_mem_replicate hy]; rfl
    · intro y hy
      obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hy
      rw [List.eq_of_mem_replicate (List.of_mem_zip hv).2]; rfl
  have fin : stage s.plan (s.round + 1) = .Over := stage_over.2 (by omega)
  have e : (s.step k (bytes a.val) (bytes fresh.val)).run =
      some (.ok (none, { s with prover := none, drafts := [], points := s.points.map Vector.cut, round := s.round + 1 })) := by
    rw [Party.step, Start.need_run, if_pos ⟨keys, F.out⟩, took, pure_bind, Party.send]
    simp only [fin]
    rfl
  obtain ⟨⟨o, r'⟩, -, -, h1, h2⟩ := spec_imp_exists (Start.step_running hr' hs hp k own a la fresh e)
  exact ⟨a, _, la, e, ⟨r', h1⟩, h2, fin⟩

end Refine.LargeEngine.Reached
