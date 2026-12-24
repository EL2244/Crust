import Refine.Glaze.Proof.Draw
import Refine.Glaze.Proof.Start.Base
/-! # Reveal -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R)
open Mldsa (Gives Took read intProduct par ri)
open glaze_proof.field (Fp)
open Start

theorem Start.reveal_runs [Ext] {g K O ρ} (S : Premises g K O ρ) {p} (h : Held g K O ρ p) (msg : Slice U8) (hm : msg.length < 2 ^ 32) (approved : Slice U8) :
    Runs (p.reveal g msg approved) (Run.keep (poolOf p) ((poolOf p).reveal O (setting g) (bytes msg.val) (bytes approved.val) : Except _ _)) (Gave text) := by
  have hw := S.words
  have hmax := hw.max
  have G := h.good
  have hset : p.set.val.length < 2 ^ 16 := by simpa [poolOf] using G.set.2.2.1
  have hlen : (poolOf p).set.length = p.set.val.length := by simp [poolOf]
  have hpb : g.per_block.val ≤ 2 ^ 10 := S.group.perBlock
  unfold session.Pool.reveal Pool.reveal
  generalize hq : Parse.all _ (bytes msg.val) = q
  refine Runs.step (spec_mono (reader_new_spec msg hm) ?_)
  rintro r ⟨-, -, l0⟩
  refine read_then (array_spec l0 32#usize) (fun e _ => ?_) fun id s1 a r1 e1 ha l1 _ => ?_
  · simp at e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e]
    simp only [uncurry_apply_pair, branch_err, residual, bind_tc_ok]
    exact refused h.words _
  simp at e1
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (u16_spec l1) (fun e _ => ?_) fun b s2 b' r2 e2 hb l2 _ => ?_
  · obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, e1, e]
    simp only [uncurry_apply_pair, branch_err, residual, bind_tc_ok]
    exact refused h.words _
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, lift]
  refine read_then (u32_spec l2) (fun e _ => ?_) fun n s3 n' r3 e3 hn l3 _ => ?_
  · obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, Parse.string, e1, e2, e]
    simp only [uncurry_apply_pair, branch_err, residual, bind_tc_ok]
    exact refused h.words _
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have hn' : (UScalar.cast .Usize n').val = n := by rw [← hn]; scalar_tac
  refine read_then (take_spec l3 _) (fun e _ => ?_) fun M s4 M' r4 e4 hM l4 _ => ?_
  · rw [hn'] at e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, Parse.string, e1, e2, e3, e]
    simp only [uncurry_apply_pair, branch_err, residual, bind_tc_ok]
    exact refused h.words _
  rw [hn'] at e4
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine read_then (arrays_spec hw l4 64#usize _ (by simp; omega)) (fun e _ => ?_) fun cms s5 cms' r5 e5 hc l5 _ => ?_
  · simp at e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, Parse.string, hlen, e1, e2, e3, e4, e]
    simp only [uncurry_apply_pair, branch_err, residual, bind_tc_ok]
    exact refused h.words _
  simp at e5
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (cells_bytes_spec g S.group) ?_)
  rintro i1 ⟨c1, c2⟩
  have : g.per_block.val * i1.val ≤ 2 ^ 10 * 2 ^ 12 := Nat.mul_le_mul hpb c2.le
  refine Runs.step ?_
  step as ⟨i2, c3⟩
  have c4 : i2.val = (setting g).perBlock * ((setting g).cells * (setting g).bits / 8) := by rw [c3, c1]; rfl
  refine read_then (take_spec l5 _) (fun e _ => ?_) fun sums s6 sums' r6 e6 hs l6 _ => ?_
  · rw [c4] at e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, Parse.string, hlen, e1, e2, e3, e4, e5, e]
    simp only [uncurry_apply_pair, branch_err, residual, bind_tc_ok]
    exact refused h.words _
  rw [c4] at e6
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok, to_vec_eq]
  refine done_then l6 (fun e => ?_) fun e => ?_
  · obtain ⟨x, y, rfl⟩ := List.exists_cons_of_ne_nil e
    obtain rfl : q = .error .malformed := by rw [← hq]; simp [Parse.all, Parse.string, hlen, e1, e2, e3, e4, e5, e6]
    simp only [branch_err, residual, bind_tc_ok]
    exact refused h.words _
  subst e
  obtain rfl : q = .ok (id, b, M, cms, sums) := by rw [← hq]; simp [Parse.all, Parse.string, hlen, e1, e2, e3, e4, e5, e6]
  simp only [branch_ok, bind_tc_ok, ok_bind, array_ne]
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
  rw [Pool.names, need_pos ⟨ha.symm, hlt⟩, ok_bind]
  refine Runs.step (spec_mono (slice_ne M' approved) fun b2 e => ?_)
  split
  · rename_i c
    rw [need_neg (by rw [← hM]; exact e.1 c)]
    exact refused h.words _
  rename_i c
  rw [need_pos (by rw [← hM]; exact not_not.1 fun x => c (e.2 x)), ok_bind]
  have hst : p.state.val.length = p.blocks.val := by simpa [poolOf] using G.each.2.2
  have hto : (poolOf p).toss = p.toss.map fun t => tossOf t.seed t.lambda t.links := rfl
  rw [state_at p (by omega), hto]
  split
  · rename_i c
    rw [c]; exact refused h.words _
  rename_i toss ct
  rw [ct]
  simp only [Option.map_some, orElse, Option.elim_some, ok_bind]
  refine Runs.step ?_
  step as ⟨b3, e3'⟩
  subst hb'
  rw [← e3']
  cases b3 with
  | Fresh => exact refused h.words _
  | Bound => exact refused h.words _
  | Proved => exact refused h.words _
  | Used => exact refused h.words _
  | Committed drawn pad cm =>
  simp only [blockOf]
  have hcl : cms'.val.length = p.set.val.length := by have := (many_length e5).1; rw [← hc] at this; simpa [strs] using this
  have hpl : p.place.val < p.set.val.length := by simpa [poolOf] using G.place.1
  refine Runs.step ?_
  step as ⟨x, ex⟩
  have hx : cms[(poolOf p).place]! = bytes x.val := by rw [← hc, ex]; exact strs_at _ _
  rw [hx]
  split
  · rename_i c
    rw [need_neg (fun y => by rw [bytes_inj] at y; exact of_decide_eq_true c (Aeneas.Std.Array.ext _ _ y))]
    exact refused h.words _
  rename_i c
  obtain rfl : x = cm := by simpa using c
  rw [need_pos rfl, ok_bind]
  change Runs _ (some (Except.ok _, _)) _
  refine Runs.some ?_
  have hsl : sums'.val.length < 2 ^ 61 := by
    have := (take_length e6).1; rw [← hs, ← c4, bytes_length] at this; scalar_tac
  step as ⟨b5, back, e5', eb⟩
  rw [← e3'] at e5'
  subst e5' eb
  step as ⟨mu, emu⟩
  step with content_of_spec _ _ _ _ _ _ (alloc.vec.Vec.deref ⟨sums'⟩) (by simpa using hsl) as ⟨content, ec⟩
  have : bb.val < (p.state.set bb .Used).length := by simpa using hlt.trans_eq hst.symm
  step as ⟨b6, back1, e6', eb1⟩
  step as ⟨a1, ea1⟩
  subst eb1 ea1
  rw [← ct]
  have hv : ∀ x, ((p.state.set bb .Used).set bb x).val = p.state.val.set bb.val x := by simp
  refine ⟨by simp [outcome, text], ?_, put_words h.words _ _ _ (hv _) nofun⟩
  rw [put_eq p _ _ _ (hv _)]
  simp only [deref_val, vec_mk_val] at ec
  simp only [blockOf, boundOf, ec, emu, S.computes.H, S.computes.shake, hM, hc, hs, vec_mk_val, ha]
  rfl

end Refine.Glaze
