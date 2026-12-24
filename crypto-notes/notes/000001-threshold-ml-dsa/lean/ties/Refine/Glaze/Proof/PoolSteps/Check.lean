import Refine.Glaze.Proof.PoolSteps.Secrets
/-! # Pool5 and Pool6 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open PoolSteps

theorem check_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (seed : Seed) :
    Runs (p.check K msg seed) (Run.keep (poolOf p) ((poolOf p).check O (keyOf K) (bytes msg.val) (bytes seed.val))) (Gave text) := by
  have hw := S.words
  have big := hw.max
  have hH := S.computes.H
  have ⟨ht, hp⟩ := h.members
  have hc := h.count S
  have words := h.words
  unfold session.Pool.check Pool.check
  rcases hl : p.link with _ | _ | _ | ⟨toss, lambda, links⟩ | _ | _ | _
  case Opened =>
    have hL := link_of hl
    have hg := h.good.link
    have hk := words.link
    rw [hL] at hg
    rw [hl] at hk
    have ls : links.val.length = p.coins.val.length := by simpa [tossOf, poolOf] using hg.2
    obtain ⟨-, -, l3⟩ := h.good.lists (by rw [hL]; nofun)
    simp only [poolOf, strs_length, nats_length] at l3
    simp only [bind_tc_ok, uncurry_apply_pair, ↓reduceIte, hL, linkOf, core.mem.replace]
    rw [same_link hl]
    refine Runs.step (spec_mono (secrets_spec hw hH (named _ (by simp)) p ht msg hm _ (by simpa using l3)) ?_)
    rw [deref_val]
    show ∀ r, Res _ r ((poolOf p).secrets O _ (poolOf p).checkCommits _) → _
    rcases (poolOf p).secrets O _ (poolOf p).checkCommits _ with e | y <;> rintro (a | a) hr
    · exact hr.elim
    · cases (show abort a = e from hr)
      simp only [branch_err, residual_err, bind_tc_ok, lift_error]
      exact refused words rfl
    · obtain ⟨rfl, ha⟩ := hr
      simp only [branch_ok, bind_tc_ok, lift_ok, hH, tossOf, List.length_map]
      refine Runs.step ?_
      step with check_seed_spec { p with link := .Ready } toss a.deref l3 (by simpa using ha) as ⟨cs, hcs⟩
      rw [deref_val] at hcs
      change _ = digest cshake _ ([(poolOf p).id, _] ++ (List.range (poolOf p).set.length).flatMap fun i =>
        [two (poolOf p).set[i]!, (poolOf p).checkCommits[i]!, (strs a.val)[i]!]) at hcs
      rw [← hcs, ← vec_len_val links]
      refine (coefficients_runs hw cs links.len (by simp; omega)).keep_bind ?_
      rintro rho _ - ⟨c1, rfl, lr⟩
      refine Runs.step ?_
      step with view_spec hw toss cs links.deref (by simpa using hk.2) (by simp; omega) as ⟨view, hview⟩
      refine Runs.step ?_
      step with check_share_spec hw p.coins.deref lambda links.deref rho.deref (by simpa using words.coins) hk.1
        (by simpa using hk.2) (by simpa using c1) (by simpa using ls) (by simp at lr ⊢; omega) as ⟨a0, c2, ha0⟩
      simp only [deref_val] at hview ha0
      rw [← hview]
      have hpairs : ∀ j ∈ nats p.set.deref.val, j < K.pairs.deref.length := by
        intro j hj
        have h1 := (h.good.set.2.2.2.2 j (by simpa [poolOf] using hj)).1
        have h2 := h.good.fits.2.2.2.2.2.2.1
        simp only [keyOf, strs_length] at h2
        simpa [h2] using h1
      have hpad := check_pad_runs K.pairs.deref K.id p.set.deref p.id view hpairs
      simp only [deref_val] at hpad
      refine hpad.keep_bind ?_
      rintro a1 _ - ⟨c3, rfl⟩
      refine Runs.reply ?_
      step with link_add_spec a0 a1 c2 c3 as ⟨share, c4, hshare⟩
      step as ⟨s8, e8⟩
      step as ⟨s9, e9⟩
      step as ⟨i1, e1⟩
      step as ⟨a2, e2⟩
      step as ⟨s10, e10⟩
      step as ⟨s11, e11⟩
      have e12 : s11.val = [s8, s9, s10] := by rw [e11]; simp
      step with draw_new_spec (named "glaze/check-salt" (by simp)) s11 (by rw [e12, e8, e9, e10]; simp) as ⟨d, hd⟩
      step with key_spec d hd as ⟨salt, d', hsalt, _⟩
      step with check_commit_spec hw p.id K.id share salt c4 as ⟨a3, ha3⟩
      step as ⟨commit, e13⟩
      step as ⟨s12, e14⟩
      step as ⟨v, e15⟩
      simp only [parts, e12, List.map_cons, List.map_nil, e8, e9, e10, to_slice_val, two_of e1 e2] at hsalt
      refine ⟨?_, ?_, words.relink ⟨hk.1, hk.2, c4⟩⟩
      · show Except.ok _ = Except.ok _
        rw [text, e15, e14, to_slice_val, e13, ha3, hshare, ha0, hsalt]; rfl
      · simp only [poolOf, linkOf, tossOf, e13, ha3, hshare, ha0, hsalt, keyOf]
    · exact hr.elim
  all_goals
    have hL := link_of hl
    simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hL, linkOf, keep_throw]
    exact refused words (same_link hl)

theorem settle_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    Runs (p.settle msg) (Run.keep (poolOf p) ((poolOf p).settle (bytes msg.val) : Except _ _)) (Gave text) := by
  refine Runs.keep ?_
  have hw := S.words
  have big := hw.max
  have ⟨ht, hp⟩ := h.members
  have words := h.words
  unfold session.Pool.settle
  rcases hl : p.link with _ | _ | _ | _ | ⟨seed, lambda, links, share, salt, commit⟩ | _ | _
  case Committed =>
    have hL := link_of hl
    have hk := words.link
    rw [hl] at hk
    step with reader_new_spec msg hm as ⟨r, _, _, hr⟩
    step with arrays_spec hw hr 64#usize p.set.len (by simp; omega) as ⟨r1, r2, hx⟩
    rw [vec_len_val, ← set_length] at hx
    rcases read_whole hx with ⟨e, rfl | ⟨a, rfl, e'⟩⟩ | ⟨a, y, rfl, rfl, e0, e, e'⟩
    · simp only [branch_err, residual_err, bind_tc_ok, spec_ok]
      exact .refuse words (by simp only [Pool.settle, hL, linkOf, e]; rfl) rfl
    · simp only [branch_ok, show r2.done = _ from e', branch_err, residual_err, bind_tc_ok, spec_ok]
      exact .refuse words (by simp only [Pool.settle, hL, linkOf, e]; rfl) rfl
    · have hn : a.val.length = p.set.val.length := by simpa [strs_length, set_length] using (many_length e0).1
      simp only [branch_ok, show r2.done = _ from e', bind_tc_ok]
      have E : (poolOf p).settle (bytes msg.val) = (do
          need ((strs a.val)[p.place.val]! = bytes commit.val) .coordinator
          pure (putF3 (threeOf share) ++ bytes salt.val, poolOf { p with link := .Settling seed lambda links a })) := by
        simp only [Pool.settle, hL, linkOf, e]; rfl
      rw [strs_get _ _ (by omega), bytes_array_inj] at E
      step as ⟨a0, g0⟩
      simp only [array_ne, bind_tc_ok, decide_eq_true_eq]
      split
      · exact (spec_ok _).2 (.refuse words (by rw [E, need_error (by rw [← g0]; tauto)]; rfl) rfl)
      have := FP_val
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step as ⟨s, e3⟩
      step with put_fps_spec hw (alloc.vec.Vec.with_capacity U8 i2) s (by rw [e3, to_slice_val]; exact hk.2.2)
        (by simp [e3]) as ⟨out1, e4⟩
      have l1 : out1.val.length = 18 := by simpa [text, putF_length, e3] using congrArg List.length e4
      step as ⟨s1, e5⟩
      step with extend_spec out1 s1 (by simp [e5]; omega) as ⟨out2, e6⟩
      refine .reply (words.relink ⟨hk.1, hk.2.1⟩) ?_
      rw [E, need_ok (by rw [← g0]; tauto), text, e6, bytes_append, show bytes out1.val = _ from e4, e3, e5, putF3_of]
      simp only [to_slice_val, text, with_capacity_val, bytes_nil, List.nil_append]; rfl
  all_goals
    have hL := link_of hl
    simp only [spec_ok]
    exact .refuse words (by simp only [Pool.settle, hL, linkOf]; rfl) rfl

end Refine.Glaze
