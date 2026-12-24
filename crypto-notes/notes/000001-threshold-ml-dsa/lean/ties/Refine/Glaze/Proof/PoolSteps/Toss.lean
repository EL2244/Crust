import Refine.Glaze.Proof.PoolSteps.Secrets
/-! # Pool3 and Pool4 -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open PoolSteps

theorem toss_loop_spec (hw : Words64) (sent : Vec (Std.Array Fp 4#usize)) (h : Rows sent.val) (hl : sent.val.length < 2 ^ 26)
    (n : Usize) (hn : n.val = sent.val.length) (out : Vec U8) (h0 : out.val = []) :
    session.Pool.impl.toss_loop ⟨0#usize, n⟩ sent out ⦃ v => text v = putFours (sent.val.map fourOf) ⦄ := by
  unfold session.Pool.impl.toss_loop
  refine index_loop _ (fun k (v : Vec U8) => text v = putFours ((sent.val.take k).map fourOf) ∧ v.val.length = 24 * k)
    _ _ _ _ (by simp) (by simp [h0, text, putFours]) ?_ ?_
  · rintro i it it' v hi e ⟨hv, lv⟩
    simp only [session.Pool.impl.toss_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    step as ⟨a, e1⟩
    step as ⟨s, e2⟩
    have hs : s.val = a.val := by rw [e2, to_slice_val]
    step with put_fps_spec hw v s (by rw [hs, e1]; exact h _ (List.getElem_mem _)) (by simp [hs]; omega) as ⟨v1, e3⟩
    refine ⟨_, rfl, ?_, ?_⟩
    · rw [e3, hv, List.take_add_one, List.getElem?_eq_getElem (by omega), hs, ← ofFn_fourOf, e1]
      simp only [putFours, List.map_append, List.flatMap_append, Option.toList_some, List.map_cons, List.map_nil,
        List.flatMap_cons, List.flatMap_nil, List.append_nil]
    · have := congrArg List.length e3
      simp [text, putF_length, hs] at this
      omega
  · rintro it it' v e ⟨hv, -⟩
    simp only [session.Pool.impl.toss_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by rw [hv, hn, List.take_length]⟩

theorem toss_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    Runs (session.Pool.impl.toss p g msg) (Run.keep (poolOf p) ((poolOf p).tossed O (setting g) (bytes msg.val))) (Gave text) := by
  have hw := S.words
  have big := hw.max
  have hH := S.computes.H
  have ⟨ht, hp⟩ := h.members
  have hc := h.count S
  have words := h.words
  unfold session.Pool.impl.toss Pool.tossed
  rcases hl : p.link with _ | _ | _ | _ | _ | _ | _
  case Echoed =>
    have hL := link_of hl
    obtain ⟨l1, l2, -⟩ := h.good.lists (by rw [hL]; nofun)
    simp only [poolOf, strs_length, nats_length] at l1 l2
    simp only [bind_tc_ok, uncurry_apply_pair, ↓reduceIte, hL, linkOf]
    rw [same_link hl]
    refine Runs.step (spec_mono (secrets_spec hw hH (named _ (by simp)) p ht msg hm _ (by simpa using l2)) ?_)
    rw [deref_val]
    show ∀ r, Res _ r ((poolOf p).secrets O _ (poolOf p).tossCommits _) → _
    rcases (poolOf p).secrets O _ (poolOf p).tossCommits _ with e | y <;> rintro (a | a) hr
    · exact hr.elim
    · cases (show abort a = e from hr)
      simp only [branch_err, residual_err, bind_tc_ok, lift_error]
      exact refused words rfl
    · obtain ⟨rfl, ha⟩ := hr
      simp only [branch_ok, bind_tc_ok, lift_ok, hH]
      refine Runs.step ?_
      step with toss_seed_spec p g a.deref l1 l2 (by simpa using ha) as ⟨seed, hseed⟩
      rw [deref_val] at hseed
      change _ = digest cshake _ ((setting g).tr :: _ ++ [_] ++ _) at hseed
      rw [← hseed]
      refine (link_challenge_runs seed).keep_bind ?_
      rintro lambda _ - ⟨c1, rfl⟩
      refine Runs.reply ?_
      step with shares_spec p.coins.deref lambda (by simpa using words.coins) c1 as ⟨sent, c2, hsent⟩
      rw [deref_val] at hsent
      have ls : sent.val.length = p.coins.val.length := by simpa using congrArg List.length hsent
      have := FP_val
      step as ⟨i1, e1⟩
      step as ⟨i2, e2⟩
      step with toss_loop_spec hw sent c2 (by omega) sent.len (by simp) _ (with_capacity_val _) as ⟨out, hout⟩
      refine ⟨?_, ?_, words.relink ⟨c1, c2⟩⟩
      · show Except.ok _ = Except.ok _
        rw [hout, hsent]; rfl
      · simp only [poolOf, linkOf, tossOf, hsent]
    · exact hr.elim
  all_goals
    have hL := link_of hl
    simp only [bind_tc_ok, uncurry_apply_pair, Bool.false_eq_true, ↓reduceIte, hL, linkOf, keep_throw]
    exact refused words (same_link hl)

theorem open_links_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) :
    Runs (p.open_links msg) (Run.keep (poolOf p) ((poolOf p).openLinks (bytes msg.val) : Except _ _)) (Gave text) := by
  refine Runs.keep ?_
  have hw := S.words
  have big := hw.max
  have hc := h.count S
  have words := h.words
  unfold session.Pool.open_links
  rcases hl : p.link with _ | _ | ⟨seed, lambda, sent⟩ | _ | _ | _ | _
  case Tossed =>
    have hL := link_of hl
    have hg := h.good.link
    have hk := words.link
    rw [hL] at hg
    rw [hl] at hk
    have ls : sent.val.length = p.coins.val.length := by simpa [tossOf, poolOf] using hg.2
    step with reader_new_spec msg hm as ⟨r, _, _, hr⟩
    step as ⟨i, hi⟩
    have hi' : i.val = 4 * (tossOf seed lambda sent).links.length := by simpa [tossOf] using hi
    step with fps_spec hw hr i (by simp at hi; omega) as ⟨r1, r2, hx⟩
    rw [hi'] at hx
    rcases read_whole hx with ⟨e, rfl | ⟨a, rfl, e'⟩⟩ | ⟨a, y, rfl, ⟨ca, rfl⟩, e0, e, e'⟩
    · simp only [branch_err, residual_err, bind_tc_ok, spec_ok]
      exact .refuse words (by simp only [Pool.openLinks, hL, linkOf, e]; rfl) rfl
    · simp only [branch_ok, show r2.done = _ from e', branch_err, residual_err, bind_tc_ok, spec_ok]
      exact .refuse words (by simp only [Pool.openLinks, hL, linkOf, e]; rfl) rfl
    · have hn : a.val.length = 4 * sent.val.length := by simpa [tossOf] using elements_length e0
      simp only [branch_ok, show r2.done = _ from e', bind_tc_ok]
      step with fours_spec hw a.deref sent.len (by simpa using hn) (canons_deref ca) as ⟨v, c1, hv⟩
      step as ⟨s1, e1⟩
      step as ⟨v1, e2⟩
      refine .reply (words.relink ⟨hk.1, c1⟩) ?_
      simp only [Pool.openLinks, hL, linkOf, e, ok_bind]
      simp only [poolOf, linkOf, tossOf, hv, text, e2, e1, to_slice_val, deref_val, vec_len_val, List.length_map]; rfl
  all_goals
    have hL := link_of hl
    simp only [spec_ok]
    exact .refuse words (by simp only [Pool.openLinks, hL, linkOf]; rfl) rfl

end Refine.Glaze
