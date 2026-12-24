import Refine.Glaze.Proof.Commit.Loop
import Refine.Glaze.Proof.Commit.Reveal
import Refine.Glaze.Proof.Link
/-! # Commit and Reveal -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Start
theorem commit_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (seed : Seed) :
    Runs (p.commit g K msg seed) (Run.keep (poolOf p) ((poolOf p).commit O (setting g) (keyOf K) (bytes msg.val) (bytes seed.val))) (Gave text) := by
  have hw := S.words
  have G := h.good
  unfold session.Pool.commit Pool.commit
  generalize hq : Parse.all _ (bytes msg.val) = q
  refine Runs.step (spec_mono (reader_new_spec msg hm) ?_)
  rintro r ⟨-, -, l0⟩
  refine read_then (array_spec l0 32#usize) (fun e _ => ?_) fun id s1 a r1 e1 ha l1 _ => ?_
  · simp at e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e]
    simp only [uncurry_apply_pair, branch_err, Start.residual, bind_tc_ok]
    exact refused h.words _
  simp at e1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (u16_spec l1) (fun e _ => ?_) fun b s2 b' r2 e2 hb l2 _ => ?_
  · obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e1, e]
    simp only [uncurry_apply_pair, branch_err, Start.residual, bind_tc_ok]
    exact refused h.words _
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  refine done_then l2 (fun e => ?_) fun e => ?_
  · obtain ⟨x, y, rfl⟩ := List.exists_cons_of_ne_nil e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e1, e2]
    simp only [branch_err, Start.residual, bind_tc_ok]
    exact refused h.words _
  subst e
  obtain rfl : q = .ok (id, b) := by rw [← hq]; simp [Parse.all, e1, e2]
  simp only [branch_ok, bind_tc_ok, lift_ok, array_ne]
  have hb' : (UScalar.cast .Usize b').val = b := by rw [← hb]; scalar_tac
  generalize UScalar.cast .Usize b' = bb at hb' ⊢
  have hid : (poolOf p).id = bytes p.id.val := rfl
  have hbl : (poolOf p).blocks = p.blocks.val := rfl
  split
  · rename_i c
    rw [Pool.names, need_neg (fun x => by rw [← ha, hid, bytes_inj] at x; exact of_decide_eq_true c (Aeneas.Std.Array.ext _ _ x.1))]
    exact refused h.words _
  rename_i c
  obtain rfl : a = p.id := by simpa using c
  split
  · rename_i c
    rw [Pool.names, need_neg (fun x => by have := x.2; rw [hbl] at this; simp only [ge_iff_le, UScalar.le_equiv] at c; omega)]
    exact refused h.words _
  rename_i c'
  have hlt : b < p.blocks.val := by simp only [ge_iff_le, UScalar.le_equiv] at c'; omega
  have hst : p.state.val.length = p.blocks.val := by simpa [poolOf] using G.each.2.2
  have hlive := G.state b hlt
  rw [Pool.names, need_pos ⟨ha.symm, hlt⟩, lift_ok]
  rw [state_at p (by omega)] at hlive ⊢
  refine Runs.step ?_
  step as ⟨b3, e3⟩
  subst hb' ha
  rw [← e3] at hlive ⊢
  cases b3 with
  | Committed => simp only [bind_tc_ok]; exact refused h.words _
  | Bound => simp only [bind_tc_ok]; exact refused h.words _
  | Proved => simp only [bind_tc_ok]; exact refused h.words _
  | Used => simp only [bind_tc_ok]; exact refused h.words _
  | Fresh =>
  have hto : (poolOf p).toss = p.toss.map fun t => tossOf t.seed t.lambda t.links := rfl
  simp only [bind_tc_ok, blockOf, if_true, hto]
  split
  · rename_i c
    rw [c]; exact refused h.words _
  rename_i toss et
  rw [et]
  simp only [Option.map_some, orElse, Option.elim_some, lift_ok, keep_option]
  refine Runs.step (spec_mono (draw_new_spec (named "glaze/commit" (by simp)) _ (by simp)) fun d hd => ?_)
  have ef : parts (Std.Array.make 4#usize [seed.to_slice, p.id.to_slice, (core.num.U16.to_le_bytes (UScalar.cast .U16 K.id)).to_slice,
      (core.num.U16.to_le_bytes (UScalar.cast .U16 bb)).to_slice]).to_slice.val =
      [bytes seed.val, bytes p.id.val, two (keyOf K).id, two bb.val] := by simp [parts, two_cast, keyOf]
  rw [ef, ← S.computes.H] at hd
  refine Runs.step (spec_mono (key_spec d hd) ?_)
  rintro ⟨pad, d1⟩ ⟨ep, hd1⟩
  simp only [uncurry_apply_pair]
  refine Runs.step ?_
  step as ⟨z, ez⟩
  refine Runs.step ?_
  step as ⟨a3, ea⟩
  refine Runs.step ?_
  step as ⟨a4, ec⟩
  simp only [ct.open, to_vec_eq, bind_tc_ok]
  refine Runs.step ?_
  step as ⟨k, ek⟩
  refine Runs.bind (commit_loop_runs S h toss.seed p.id bb hlt hlive hd1 z _ (by simp) _ rfl k ek) ?_
  rintro ⟨out, drawn⟩ ⟨xs, j⟩ - ⟨h1, h2⟩
  simp only [uncurry_apply_pair]
  change Runs _ (some (Except.ok _, _)) _
  refine Runs.some ?_
  step as ⟨_, back, _, eb⟩
  subst eb ea
  rw [← et]
  have hv : ∀ x, (p.state.set bb x).val = p.state.val.set bb.val x := by simp
  have hz : bytes z.val.val = read (stream O.H "glaze/commit" [bytes seed.val, bytes p.id.val, two (keyOf K).id, two bb.val]) 0 32 := by
    rw [← ep, ez]
  refine ⟨?_, ?_, put_words h.words _ _ _ (hv _) trivial⟩
  · dsimp only at h1 h2
    simp only [outcome, h2, hz]
    simp only [text, vec_mk_val, to_slice_val, ec, hz, ← S.computes.H]
    rfl
  · rw [put_eq p _ _ _ (hv _)]
    dsimp only at h1
    simp only [blockOf, h1, ec, hz, ← S.computes.H]
    rfl
theorem reveal_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (approved : Slice U8) :
    Runs (p.reveal g msg approved) (Run.keep (poolOf p) ((poolOf p).reveal O (setting g) (bytes msg.val) (bytes approved.val) : Except _ _)) (Gave text) :=
  Start.reveal_runs S h msg hm approved

end Refine.Glaze
