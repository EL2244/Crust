import Refine.Glaze.Proof.PoolSteps.Base
/-! # Pool7, and retire -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
namespace PoolSteps

/-- The reader of one opened check share. -/
abbrev opening : Bytes → Except Abort (F3 × Bytes) := Parse.all do pure (three (← Parse.elements 3), ← Parse.take 32)
theorem all_cases {α : Type} (p : Parse α) (b : Bytes) : p.all b = .error .malformed ∨ ∃ y, p.all b = .ok y := by
  unfold Parse.all; split
  exacts [.inr ⟨_, rfl⟩, .inl rfl]
theorem mapM_snoc {α β : Type} (f : α → Except Abort β) (l : List α) (b : α) :
    (l ++ [b]).mapM f = (do let x ← l.mapM f; let y ← f b; pure (x ++ [y])) := by
  rw [List.mapM_append]
  cases l.mapM f
  · rfl
  · simp only [List.mapM_cons, List.mapM_nil]; cases f b <;> rfl

/-- What the loop over the first k openings holds. -/
def Opened (p : session.Pool) (all : List Bytes) (k : ℕ) (st : Std.Array Fp 3#usize × Vec (Std.Array U8 64#usize) × Bool) : Prop :=
  Canons st.1.val ∧ st.2.1.val.length ≤ k ∧
  ((st.2.2 = false ∧ (all.take k).mapM opening = .error .malformed) ∨ (st.2.2 = true ∧ ∃ x, (all.take k).mapM opening = .ok x ∧
    x.length = k ∧ threeOf st.1 = (x.map (·.1)).sum ∧
    strs st.2.1.val = (List.range k).map fun i => checkCommit cshake (poolOf p).id (poolOf p).set[i]! x[i]!.1 x[i]!.2))

theorem opened_loop_spec (hw : Words64) (p : session.Pool) (all : Vec (Std.Array U8 50#usize)) (t : Usize)
    (ht : t.val = p.set.val.length) (ha : all.val.length = t.val) (sum : Std.Array Fp 3#usize) (hs : Canons sum.val)
    (h0 : threeOf sum = 0) (made : Vec (Std.Array U8 64#usize)) (hm : made.val = []) :
    session.Pool.opened_sum_loop ⟨0#usize, t⟩ p.id p.set all sum made true ⦃ r => Opened p (strs all.val) t.val r ⦄ := by
  unfold session.Pool.opened_sum_loop
  refine index_loop _ (Opened p (strs all.val)) _ _ _ _ (by simp)
    ⟨hs, by simp [hm], .inr ⟨rfl, [], rfl, rfl, h0, by simp [hm, strs]⟩⟩ ?_ ?_
  · rintro i it it' ⟨sum, made, below⟩ hi e ⟨c, lm, hv⟩
    have := t.hBounds
    dsimp only at c lm hv
    simp only [session.Pool.opened_sum_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a1, e1⟩
    have et : (strs all.val).take (i.val + 1) = (strs all.val).take i.val ++ [bytes a1.val] := by
      rw [List.take_add_one, List.getElem?_eq_getElem (by rw [strs_length]; omega), e1]; simp [strs]
    step with read_opening_spec hw a1 as ⟨r, hr⟩
    change Res _ r (opening _) at hr
    rcases all_cases _ (bytes a1.val) with eo | ⟨y, eo⟩ <;> change opening _ = _ at eo <;> rw [eo] at hr <;>
      rcases r with ⟨share, salt⟩ | a
    · exact hr.elim
    · refine (spec_ok _).2 ⟨_, rfl, c, by dsimp only; omega, .inl ⟨rfl, ?_⟩⟩
      rw [et, mapM_snoc, eo]
      rcases hv with ⟨-, hv⟩ | ⟨-, x, hv, -⟩ <;> rw [hv] <;> rfl
    · obtain ⟨c1, r1, r2⟩ := hr
      dsimp only at c1 r1 r2 ⊢
      step as ⟨i1, e2⟩
      step with check_commit_spec hw p.id i1 share salt c1 as ⟨a2, e3⟩
      step as ⟨made1, e4⟩
      step with link_add_spec sum share c c1 as ⟨sum1, c2, e5⟩
      refine ⟨_, rfl, c2, by simp [e4]; omega, ?_⟩
      rw [et, mapM_snoc, eo]
      rcases hv with ⟨rfl, hv⟩ | ⟨rfl, x, hv, lx, sx, mx⟩
      · exact .inl ⟨rfl, by rw [hv]; rfl⟩
      · refine .inr ⟨rfl, x ++ [y], by rw [hv]; rfl, by simp [lx], by simp [e5, sx, r1], ?_⟩
        dsimp only
        rw [List.range_succ, List.map_append, e4, strs, List.map_append, ← strs, mx]
        congr 1
        · refine List.map_congr_left fun j hj => ?_
          have hj : j < x.length := by simpa [lx] using hj
          rw [getElem!_pos (x ++ [y]) j (by simp; omega), List.getElem_append_left hj, getElem!_pos x j hj]
        · simp only [List.map_cons, List.map_nil, e3, r1, r2]
          rw [show (poolOf p).set[i.val]! = i1.val by rw [e2]; exact nats_get _ _ (by omega),
            getElem!_pos (x ++ [y]) i.val (by simp; omega), List.getElem_append_right (by omega)]
          simp [lx, poolOf]
    · exact hr.elim
  · rintro it it' ⟨sum, made, below⟩ e hv
    simp only [session.Pool.opened_sum_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, hv⟩

theorem three_zero {f : Fp} (c : Canon f) (h : fp f = 0) :
    Canons (Std.Array.repeat 3#usize f).val ∧ threeOf (Std.Array.repeat 3#usize f) = 0 := by
  have e : (Std.Array.repeat 3#usize f).val = [f, f, f] := by simp [List.replicate]
  refine ⟨by rw [e]; intro w hw; simp at hw; rwa [hw], ?_⟩
  rw [threeOf, e, three, LinearEquiv.map_eq_zero_iff]
  funext j
  fin_cases j <;> simp [h]

theorem opened_sum_spec (hw : Words64) {O : Outside} (hH : O.H = cshake) (p : session.Pool) (ht : p.set.val.length < 2 ^ 16)
    (msg : Slice U8) (hm : msg.length < 2 ^ 32) {T : Toss} (commits : Slice (Std.Array U8 64#usize))
    (hc : commits.val.length = p.set.val.length) (hL : (poolOf p).link = .settling T (strs commits.val)) :
    session.Pool.opened_sum p msg commits ⦃ r =>
      Res (fun a y => Canons a.val ∧ y = (T, threeOf a)) r ((poolOf p).opened O (bytes msg.val)) ⦄ := by
  unfold session.Pool.opened_sum
  step with reader_new_spec msg hm as ⟨r, _, _, hr⟩
  step with arrays_spec hw hr 50#usize p.set.len (by simp; omega) as ⟨r1, r2, hx⟩
  rw [vec_len_val, ← set_length] at hx
  rcases read_whole hx with ⟨e, rfl | ⟨a, rfl, e'⟩⟩ | ⟨a, y, rfl, rfl, e0, e, e'⟩
  · simp only [branch_err, residual_err, bind_tc_ok, spec_ok, Pool.opened, hL, e]; rfl
  · simp only [branch_ok, show r2.done = _ from e', branch_err, residual_err, bind_tc_ok, spec_ok, Pool.opened, hL, e]; rfl
  · have ha : a.val.length = p.set.val.length := by simpa [strs_length, set_length] using (many_length e0).1
    simp only [branch_ok, show r2.done = _ from e', bind_tc_ok]
    step with new_spec as ⟨f, cf, hf⟩
    obtain ⟨z1, z2⟩ := three_zero cf (by simpa using hf)
    step with opened_loop_spec hw p a p.set.len (by simp) (by simpa using ha) _ z1 z2 _ (with_capacity_val _)
      as ⟨sum, made, below, hv⟩
    obtain ⟨c, -, ⟨rfl, hv⟩ | ⟨rfl, x, hv, lx, sx, mx⟩⟩ := hv <;>
      rw [vec_len_val, ← ha, ← strs_length, List.take_length] at hv
    · simp only [Bool.false_eq_true, ↓reduceIte, spec_ok, Pool.opened, hL, e, ok_bind, hv]; rfl
    · dsimp only at c sx mx
      have lm : made.val.length = p.set.val.length := by simpa [strs_length] using congrArg List.length mx
      simp only [↓reduceIte]
      step with first_miss_spec p made.deref commits p.set.len (by simp) (by simpa using lm) (by simpa using hc)
        as ⟨miss, m1, m2, m3⟩
      rw [deref_val, mx, vec_len_val, ← set_length, ← hH] at m2 m3
      split
      · rename_i c
        step with m3 (by rw [set_length]; simpa using c) as ⟨b, hb⟩
        simp only [Pool.opened, hL, e, ok_bind, hv, hb]; rfl
      · rename_i c'
        simp only [spec_ok, Pool.opened, hL, e, ok_bind, hv, m2 (by rw [set_length]; simp at c' m1; omega)]
        exact ⟨c, by rw [sx]⟩

theorem array_ne_fp {N : Usize} (a b : Std.Array Fp N) :
    core.array.equality.PartialEqArray.ne glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a b = ok (decide (a ≠ b)) := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec
    glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a.to_slice b.to_slice
    fun x y => by simp [core.cmp.PartialEq.ne.default, glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp.eq])
  have : a.to_slice = b.to_slice ↔ a = b := by
    rw [Slice.eq_iff]; exact ⟨fun h => Aeneas.Std.Array.ext _ _ (by simpa using h), fun h => by rw [h]⟩
  have e' : r = decide (a = b) := by rw [Bool.eq_iff_iff, h, this]; simp
  have : core.array.equality.PartialEqArray.eq glaze_proof.field.Fp.Insts.CoreCmpPartialEqFp a b = ok (decide (a = b)) := by
    rw [← e', ← e]
    simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  simp [core.array.equality.PartialEqArray.ne, this]

end PoolSteps
open PoolSteps

theorem ready_spec [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    p.ready msg ⦃ r p' => PoolWords p' ∧ match (poolOf p).opened O (bytes msg.val) with
      | .error e => outcome id r = .error e ∧ poolOf p' = poolOf p
      | .ok (t, sum) => if sum = 0 then r = .Ok true ∧ poolOf p' = { poolOf p with link := .ready, toss := some t } else r = .Ok false ⦄ := by
  have hw := S.words
  have ⟨ht, hp⟩ := h.members
  have words := h.words
  unfold session.Pool.ready
  rcases hl : p.link with _ | _ | _ | _ | _ | ⟨seed, lambda, links, commits⟩ | _
  case Settling =>
    have hL := link_of hl
    have hg := h.good.link
    have hk := words.link
    rw [hL] at hg
    rw [hl] at hk
    have lc : commits.val.length = p.set.val.length := by simpa [strs_length, poolOf] using hg.2.2
    obtain ⟨r, er, hr⟩ := spec_imp_exists (opened_sum_spec hw S.computes.H p ht msg hm (T := tossOf seed lambda links)
      commits.deref (by simpa using lc) (by rw [hL, deref_val]; rfl))
    simp only [er, bind_tc_ok, uncurry_apply_pair, core.mem.replace]
    rw [same_link hl]
    revert hr
    rcases (poolOf p).opened O (bytes msg.val) with e | y <;> rcases r with a | a <;> intro hr
    · exact hr.elim
    · cases (show abort a = e from hr)
      simp only [branch_err, residual_err, bind_tc_ok, spec_ok]
      exact ⟨words, rfl, rfl⟩
    · obtain ⟨c, rfl⟩ := hr
      simp only [branch_ok, bind_tc_ok]
      step with new_spec as ⟨f, cf, hf⟩
      obtain ⟨z1, z2⟩ := three_zero cf (by simpa using hf)
      have iff := threeOf_inj c z1
      rw [z2] at iff
      simp only [array_ne_fp, bind_tc_ok, decide_eq_true_eq]
      split
      · rename_i c'
        exact (spec_ok _).2 ⟨words, (if_neg fun x => c' (iff.1 x)).mpr rfl⟩
      · rename_i c'
        refine (spec_ok _).2 ⟨⟨words.coins, trivial, ?_, words.state⟩, ?_⟩
        · rintro t ⟨rfl⟩; exact hk
        · exact (if_pos (iff.2 (not_not.1 c'))).mpr ⟨rfl, rfl⟩
    · exact hr.elim
  all_goals
    have hL := link_of hl
    have E : (poolOf p).opened O (bytes msg.val) = .error .coordinator := by simp only [Pool.opened, hL, linkOf]; rfl
    simp only [bind_tc_ok, uncurry_apply_pair, branch_err, residual_err, spec_ok, E]
    rw [same_link hl]
    exact ⟨words, rfl, rfl⟩

theorem retire_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (b : Usize) :
    Runs (p.retire g b) (Run.keep (poolOf p) (((fun x => ([], x.2)) <$> (poolOf p).retire (setting g) b.val : Except _ _)))
      (Gave fun _ => ([] : Bytes)) := by
  refine Runs.keep ?_
  have words := h.words
  unfold session.Pool.retire
  split
  · rename_i c
    exact (spec_ok _).2 (.refuse words (by rw [Pool.retire, need_error (by simp [poolOf] at c ⊢; omega)]; rfl) rfl)
  rename_i c
  have hb : b.val < p.blocks.val := by simpa using c
  dsimp only
  split
  · rename_i c'
    simp [core.option.Option.is_none] at c'
    exact (spec_ok _).2 (.refuse words (by rw [Pool.retire, need_error (by simp [poolOf, c'])]; rfl) rfl)
  rename_i c'
  obtain ⟨a1, a2, a3⟩ := h.good.attempts
  obtain ⟨b1, -, b3⟩ := h.good.each
  simp only [poolOf, List.length_map, strs_length, owned] at a1 a2 a3 b1 b3
  step as ⟨x, back, _, hback⟩
  have hw' : PoolWords { p with state := back .Used } := by
    refine ⟨words.coins, words.link, words.toss, fun y hy => ?_⟩
    rw [hback] at hy
    rcases List.mem_or_eq_of_mem_set (by simpa using hy) with hy | rfl
    exacts [words.state y hy, trivial]
  step with wipe_spec S.words g { p with state := back .Used } b hw' (by simpa [b1] using hb)
    (by simp only [alloc.vec.Vec.length, a1]; exact Nat.mul_le_mul_right _ hb) a2 a3 as ⟨p', e1, w1, _⟩
  refine .reply w1 ?_
  rw [Pool.retire, need_ok ⟨hb, by simp [core.option.Option.is_none] at c'; simpa [poolOf, Option.isSome_iff_ne_none] using c'⟩, e1]
  show Except.ok (_, Pool.wipe _ _ _) = Except.ok (_, Pool.wipe _ _ _)
  congr 3
  simp [poolOf, Pool.put, hback, List.map_set, blockOf]

end Refine.Glaze
