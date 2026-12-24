import Refine.MoulinMajority.Proof.Decode.DecodeParts
import Refine.MoulinMajority.Proof.Decode.Solve
open MoulinMajority
/-! # The decoder -/
noncomputable section
namespace Refine.Moulin.Plan
open Rust moulin_core moulin_majority
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Finset Polynomial
variable {F K : Type} {I : field.Scalar F} [_root_.Field K] (A : Arith I K)

/-- decode gives a polynomial within the radius, or none exists. -/
theorem decode_spec (xs ys : Slice F) (degree errors : Usize) (hx : A.Good xs.val) (hy : A.Good ys.val)
    (hd : (xs.val.map A.val).Nodup) (hn : degree.val + 2 * errors.val + 2 ≤ Usize.max) :
    decode.decode I xs ys degree errors ⦃ r => match r with
      | some a => A.Good a.val ∧ a.val.length = degree.val + 1 ∧ ys.val.length = xs.val.length ∧
          degree.val + 1 + 2 * errors.val ≤ xs.val.length ∧ Judge.misses (A.poly a.val) (A.pts xs.val ys.val) ≤ errors.val
      | none => ys.val.length ≠ xs.val.length ∨ xs.val.length < degree.val + 1 + 2 * errors.val ∨
          ∀ a : K[X], a.natDegree ≤ degree.val → errors.val < Judge.misses a (A.pts xs.val ys.val) ⦄ := by
  unfold decode.decode
  dsimp only
  split_ifs with c1
  · exact (spec_ok _).2 (.inl (by scalar_tac))
  have hl : ys.val.length = xs.val.length := by scalar_tac
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  step as ⟨i3, e3⟩
  split_ifs with c2
  · exact (spec_ok _).2 (.inr (.inl (by scalar_tac)))
  have hn' : degree.val + 1 + 2 * errors.val ≤ xs.val.length := by scalar_tac
  step as ⟨i4, e4⟩
  step as ⟨q, eq⟩
  have hq : q.val = errors.val + degree.val + 1 := by omega
  have hX := hx.has
  have hY := hl ▸ hy.has
  set n := xs.val.length with hn0
  set x := A.get xs.val
  set y := A.get ys.val
  have hinj : Set.InjOn x (range n) := fun i hi j hj e => by
    have hi : i < n := by simpa using hi
    have hj : j < n := by simpa using hj
    rw [← (hX.at hi).2, ← (hX.at hj).2] at e
    exact (List.Nodup.getElem_inj_iff hd (hi := by simpa using hi) (hj := by simpa using hj)).1 (by simpa using e)
  have key : decode.decode_loop I ⟨0#usize, Slice.len xs⟩ xs ys errors q (alloc.vec.Vec.new (alloc.vec.Vec F)) ⦃ r =>
      A.Grid r.val n (errors.val + q.val + 1) fun i => bw errors.val q.val (x i) (y i) ⦄ := by
    unfold decode.decode_loop
    refine span_loop _ (fun i s => A.Grid s.val i (errors.val + q.val + 1) fun i => bw errors.val q.val (x i) (y i))
      _ _ _ _ (by simp) (Arith.grid_nil _ _) ?_ ?_
    · intro i it it' s _ hi e hs
      simp only [decode.decode_loop.body, nextOf] at e ⊢
      rw [e]; simp only [bind_tc_ok]
      have hi' : i.val < xs.val.length := by simpa using hi
      have hi'' : i.val < ys.val.length := by omega
      have := hs.1
      have := xs.property
      step as ⟨t, ht⟩
      step as ⟨t1, ht1⟩
      step with row_spec t t1 errors q (ht ▸ (hX.at hi').1) (ht1 ▸ (hY.at hi'').1) (by omega) (by omega) as ⟨v, hv⟩
      step as ⟨w, hw⟩
      rw [hw]; exact hs.snoc (by rwa [ht, ht1, (hX.at hi').2, (hY.at hi'').2] at hv)
    · intro it s e hs
      simp only [decode.decode_loop.body, nextOf] at e ⊢
      rw [e]; simpa using hs
  step with key as ⟨rows, hrows⟩
  step as ⟨N, eN⟩
  rw [← eN] at hrows
  step with solve_spec rows N hrows as ⟨o, ho⟩
  rw [eN, hq] at ho
  have hfar (a : K[X]) : ¬ #{i ∈ range n | a.eval (x i) ≠ y i} ≤ errors.val → errors.val < Judge.misses a (A.pts xs.val ys.val) := by
    rw [misses_pts hX hY]; omega
  rcases o with _ | v
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
    exact .inr (.inr fun a ha => hfar a fun hm => (bw_exists ha hm).elim ho)
  obtain ⟨z, hz, hs⟩ := ho
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  have := hz.2.1
  step as ⟨s, es, _⟩
  have hs1 : A.Has s.val errors.val z := by rw [es]; simpa [List.slice] using hz.take (m := errors.val) (by omega)
  step with alloc.slice.Slice.to_vec_spec _ s (fun x _ => A.clone x) as ⟨l, el⟩
  step with Arith.one A as ⟨o, ho, ho'⟩
  have hl1 : A.Has l.val errors.val fun k => if k < errors.val then z k else 1 := by
    rw [el] at hs1; exact hs1.congr fun k hk => (if_pos hk).symm
  have := hl1.2.1
  step as ⟨l1, el1⟩
  have hl2 := hl1.snoc ho (by rw [ho', if_neg (lt_irrefl _)])
  rw [← el1] at hl2
  step as ⟨s1, es1, _⟩
  have hs2 : A.Has s1.val (errors.val + degree.val + 1) fun k => z (errors.val + k) := by
    rw [es1]; simpa using hz.drop errors.val
  step with divide_spec s1 (alloc.vec.Vec.deref l1) hs2 (by rw [deref_val]; exact hl2) (by simp) (by omega) as ⟨o1, ho1⟩
  rcases o1 with _ | c
  · simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok,
      core.option.Option.Insts.CoreOpsTry_traitFromResidualOptionInfallible.from_residual, spec_ok]
    exact .inr (.inr fun a ha => hfar a fun hm => ho1 (by rw [bw_quotient hinj hn' ha hm hs]; exact dvd_mul_left _ _))
  obtain ⟨w, hw, hw'⟩ := ho1
  rw [show errors.val + degree.val + 1 - errors.val = degree.val + 1 by omega] at hw hw'
  simp only [core.option.Option.Insts.CoreOpsTry_traitTry.branch, bind_tc_ok]
  step with meets_spec (alloc.vec.Vec.deref c) xs ys (by rw [deref_val]; exact hw.1) hX hY as ⟨k, hk⟩
  rw [deref_val] at hk
  have hsum := card_filter_add_card_filter_not (s := range n) fun i => (A.poly c.val).eval (x i) = y i
  rw [card_range] at hsum
  step as ⟨j, hj⟩
  have hj' : j.val = #{i ∈ range n | (A.poly c.val).eval (x i) ≠ y i} := by
    have : (Slice.len xs).val = n := by simp [n]
    have : k.val + #{i ∈ range n | (A.poly c.val).eval (x i) ≠ y i} = n := by rw [hk]; convert hsum
    omega
  split_ifs with c3
  · exact (spec_ok _).2 ⟨hw.1, hw.2.1, hl, hn', by rw [misses_pts hX hY, ← hj']; scalar_tac⟩
  · refine (spec_ok _).2 (.inr (.inr fun a ha => hfar a fun hm => c3 ?_))
    have e : A.poly c.val = a := mul_right_cancel₀ (locator_monic errors.val z).1.ne_zero (by
      rw [← bw_quotient hinj hn' ha hm hs, hw', hw.poly]; rfl)
    rw [e] at hj'; scalar_tac
end Refine.Moulin.Plan
