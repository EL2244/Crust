import Refine.Glaze.Proof.PoolSteps.Base
/-! # Pool2 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open PoolSteps

theorem echo_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    Runs (p.echo msg) (Run.keep (poolOf p) ((poolOf p).echo (bytes msg.val) : Except _ _)) (Gave text) := by
  refine Runs.keep ?_
  have hw := S.words
  have big := hw.max
  have ⟨ht, hp⟩ := h.members
  have words := h.words
  unfold session.Pool.echo
  rcases hl : p.link with _ | _ | _ | _ | _ | _ | _
  case Started =>
    have hL := link_of hl
    simp only [bind_tc_ok, uncurry_apply_pair, ↓reduceIte]
    step with reader_new_spec msg hm as ⟨r, _, _, hr⟩
    step as ⟨i, hi⟩
    have hi' : i.val = 3 * (poolOf p).set.length := by simpa [set_length] using hi
    have hx' := arrays_spec hw hr 64#usize i (by simp [set_length] at hi' ⊢; omega)
    step with hx' as ⟨r1, r2, hx⟩
    rw [hi'] at hx
    rcases read_whole hx with ⟨e, rfl | ⟨a, rfl, e'⟩⟩ | ⟨a, y, rfl, rfl, e0, e, e'⟩
    · simp only [branch_err, residual_err, bind_tc_ok, spec_ok]
      exact .refuse words (by simp only [Pool.echo, hL, linkOf, e]; rfl) (same_link hl)
    · simp only [branch_ok, show r2.done = _ from e', branch_err, residual_err, bind_tc_ok, spec_ok]
      exact .refuse words (by simp only [Pool.echo, hL, linkOf, e]; rfl) (same_link hl)
    · have hn : a.val.length = 3 * p.set.val.length := by simpa [strs_length, set_length] using (many_length e0).1
      simp only [branch_ok, show r2.done = _ from e', bind_tc_ok]
      step with thirds_spec hw a.deref 0#usize p.set.len (by simp) (by simpa using hn) as ⟨x0, h0⟩
      step with thirds_spec hw a.deref 1#usize p.set.len (by simp) (by simpa using hn) as ⟨x1, h1⟩
      step with thirds_spec hw a.deref 2#usize p.set.len (by simp) (by simpa using hn) as ⟨x2, h2⟩
      have l0 : x0.val.length = p.set.val.length := by simpa [strs_length] using congrArg List.length h0
      have l1 : x1.val.length = p.set.val.length := by simpa [strs_length] using congrArg List.length h1
      have l2 : x2.val.length = p.set.val.length := by simpa [strs_length] using congrArg List.length h2
      simp only [deref_val, vec_len_val, ← set_length] at h0 h1 h2
      have E : (poolOf p).echo (bytes msg.val) = (do
          need ((strs x0.val)[p.place.val]! = root (treeOf p.tree) ∧ (strs x1.val)[p.place.val]! = bytes p.toss_commit.val ∧
            (strs x2.val)[p.place.val]! = bytes p.check_commit.val) .coordinator
          pure (bytes p.toss_secret.val, poolOf { p with roots := x0, toss_commits := x1, check_commits := x2, link := .Echoed })) := by
        simp only [Pool.echo, hL, linkOf, e]
        simp only [poolOf, h0, h1, h2]; rfl
      rw [strs_get _ _ (by omega), strs_get _ _ (by omega), strs_get _ _ (by omega)] at E
      step as ⟨a0, g0⟩
      step with root_spec _ h.tree_shape as ⟨a1, g1⟩
      step as ⟨a2, g2⟩
      rw [← g1, ← g2, ← g0, bytes_array_inj, bytes_array_inj, bytes_array_inj] at E
      simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
      split
      · exact (spec_ok _).2 (.refuse words (by rw [E, need_error (by tauto)]; rfl) (same_link hl))
      step as ⟨a3, g3⟩
      split
      · exact (spec_ok _).2 (.refuse words (by rw [E, need_error (by rw [← g3]; tauto)]; rfl) (same_link hl))
      step as ⟨a4, g4⟩
      split
      · exact (spec_ok _).2 (.refuse words (by rw [E, need_error (by rw [← g4]; tauto)]; rfl) (same_link hl))
      step as ⟨s3, g5⟩
      step as ⟨v, hv⟩
      refine .reply ⟨words.coins, trivial, words.toss, words.state⟩ ?_
      rw [E, need_ok (by rw [← g3, ← g4]; tauto), text, hv, g5, to_slice_val]; rfl
  all_goals
    have hL := link_of hl
    simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, spec_ok]
    exact .refuse words (by simp only [Pool.echo, hL, linkOf]; rfl) (same_link hl)

end Refine.Glaze
