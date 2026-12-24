import Refine.PingoHelped.Proof.Ahead.NamesSizes
/-! # Helpers ahead: readers of messages -/
noncomputable section
namespace Refine.PingoHelped.Ahead
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical Refine.Pingo pingo
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open List (range finRange ofFn)
open glaze_helped (ahead.binary.Big ahead.Sizes)
open Glaze (Runs)
open Refine.Pingo.Signer (sizes)
open glaze_helped.ahead
variable {Γ : Family}

open Refine.Pingo.Signer (kappaWidths entryWidths)
theorem sure_run {β : Type} (x : Except Abort β) (s : Bytes) : (sure' x s).run = some (x.map (·, s)) := rfl
theorem cut_length (n len : ℕ) (b : Bytes) : (cut n len b).length = n := by simp [cut]
theorem cut_get (n len : ℕ) (b : Bytes) (i : ℕ) (h : i < (cut n len b).length) : (cut n len b)[i] = (b.drop (len * i)).take len := by simp [cut]
theorem digests_spec (hw : Words64) (x : Slice U8) (n : Usize) (h : x.length = 64 * n.val) :
    glaze_helped.ahead.digests x n ⦃ v => v.val.map (bytes ·.val) = cut n.val 64 (bytes x.val) ⦄ := by
  have m := hw.max
  have := x.property
  have h' : x.val.length = 64 * n.val := h
  unfold glaze_helped.ahead.digests digests_loop
  refine spec_bind (alloc.vec.from_elem_spec _ _ n (array_clone _)) fun o ⟨_, lo⟩ => ?_
  refine index_loop _ (fun k (v : alloc.vec.Vec Digest) => v.val.length = n.val ∧ ∀ i < k, ∀ u ∈ v.val[i]?, bytes u.val = ((bytes x.val).drop (64 * i)).take 64)
    _ _ _ _ (by simp) ⟨lo, by simp⟩ ?_ ?_
  · rintro i it it' v hi e ⟨g1, g2⟩
    simp only [digests_loop.body, e, bind_tc_ok, lift]
    step as ⟨a, back, ha, hb⟩
    simp only [Array.to_slice_mut]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    step as ⟨s, hs, ls⟩
    step with core.slice.Slice.copy_from_slice.step_spec _ a.to_slice s (by simp; scalar_tac) as ⟨t, ht⟩
    refine ⟨_, rfl, by simp [hb, g1], fun j hj u hu => ?_⟩
    rw [hb] at hu
    simp only [alloc.vec.Vec.set_val_eq, List.getElem?_set] at hu
    split at hu
    · rename_i q
      rw [if_pos (by omega)] at hu
      cases hu
      rw [back_val _ _ (by rw [ht]; scalar_tac), ht, hs, ← q]
      simp [List.slice, e1, e3, e2, bytes_take, bytes_drop]
    · exact g2 j (by omega) u hu
  · rintro it it' v e ⟨g1, g2⟩
    simp only [digests_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, List.ext_getElem (by simp [g1, cut]) fun i h1 h2 => ?_⟩
    rw [cut_get, List.getElem_map]
    exact g2 i (by simpa [g1] using h1) _ (List.getElem?_eq_getElem _)
variable (hw : Words64) {d : params.Derived} (hd : OnRow d Γ.row) {Z : Form} {z : Sizes} (hz : IsSizes z Γ Z)
include hw hd hz
theorem read_roots_spec (x : Slice U8) (s : Bytes) : Runs (read_roots d z x) (within (bytes x.val) (Z.readRoots Γ) s).run (Res fun a y => IsRoots Z a y.1 ∧ y.2 = s) := by
  have m := hw.max
  have sm : z.series.val < 2 ^ 16 := hz.2.1 ▸ hz.2.2.2.2.2.2.1
  rw [An.run_within]
  refine An.runs_map (Q := Res fun u v => IsRoots Z u v.1) ?_ ?_
  swap
  · rintro (u | e) (e' | v) - h <;> first | exact h | exact ⟨h, rfl⟩
  unfold read_roots Form.readRoots signed
  simp only [bind_assoc, pure_bind, lift, bind_tc_ok]
  refine Runs.step (spec_mono (reader_new_spec x) ?_)
  rintro r ⟨-, h0⟩
  refine Runs.step (spec_mono (kappa_len_eq hw hd) fun n ⟨hn, _⟩ => ?_)
  rw [run_bind, ← hn]
  refine (take_reads h0 n).bind (fun u r1 v s1 _ q1 h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  have w := kappa_widths hd
  refine Runs.step (spec_mono (unpack_masked_spec hw u _ _ (by simp) (by unfold Narrow; rw [w]; exact kappa_narrow hd)) fun k hk => ?_)
  rw [w, q1.1] at hk
  rw [run_bind, run_orElse]
  rcases eg : getSigned (kappaWidths Γ) v with _ | y <;> rw [eg] at hk <;> rcases k with k | e <;> simp only [Res, formed, Option.elim] at hk
  · subst hk; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  have g1 := (getSigned_some (fun n hn => (kappa_narrow hd n hn).1) eg).2.1
  simp only [branch_ok, bind_tc_ok, Option.elim, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step ?_
  step as ⟨i, hi⟩
  rw [run_bind, ← hz.2.1, ← show i.val = 64 * z.series.val from hi]
  refine (take_reads h1 i).bind (fun u2 r2 v2 s2 _ q2 h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (done_spec h2) ?_)
  rintro _ rfl
  rw [run_bind, run_done]
  split
  · simp only [branch_ok, bind_tc_ok]
    refine Runs.step (spec_mono (digests_spec hw u2 z.series (by show u2.val.length = _; rw [← bytes_length, q2.1, q2.2, hi])) fun t ht => ?_)
    exact Runs.ok ⟨hk, q2.1 ▸ ht, by simpa [kappaWidths] using g1, by rw [← hz.2.1]; exact cut_length ..⟩
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
theorem read_proof_spec (x : Slice U8) (s : Bytes) : Runs (read_proof d z x) (within (bytes x.val) (readProof Z Γ) s).run (Res fun a y => IsProof Z a y.1 ∧ y.2 = s) := by
  have m := hw.max
  rw [An.run_within]
  refine An.runs_map (Q := Res fun u v => IsProof Z u v.1) ?_ ?_
  swap
  · rintro (u | e) (e' | v) - h <;> first | exact h | exact ⟨h, rfl⟩
  obtain ⟨dp, ed, hdp, ld⟩ := spec_imp_exists (depth_eq hw hz)
  obtain ⟨sh, es, hsh, ls⟩ := spec_imp_exists (shown_eq hz)
  obtain ⟨a, ea, ha⟩ := spec_imp_exists sizes_eq
  have w := entry_widths hd ha
  have w2 : Narrow a.to_slice.val d.extra := by unfold Narrow; rw [w]; exact entry_narrow hd
  unfold read_proof readProof signed
  simp only [bind_assoc, pure_bind, lift, bind_tc_ok, ed, es, ea]
  refine Runs.step (spec_mono (reader_new_spec x) ?_)
  rintro r ⟨-, h0⟩
  rw [run_bind]
  refine (array_reads h0 32#usize).bind (fun u r1 v s1 _ q1 h1 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_
  step as ⟨i, hi⟩
  rw [run_bind, ← hdp, ← show i.val = 64 * dp.val from hi]
  refine (take_reads h1 i).bind (fun u2 r2 v2 s2 _ q2 h2 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (masked_len_spec hw _ _ (by simp) w2) fun n hn => ?_)
  rw [w] at hn
  rw [run_bind, ← hn]
  refine (take_reads h2 n).bind (fun u3 r3 v3 s3 _ q3 h3 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (unpack_masked_spec hw u3 _ _ (by simp) w2) fun k hk => ?_)
  rw [w, q3.1] at hk
  rw [run_bind, run_orElse]
  rcases eg : getSigned (entryWidths Γ) v3 with _ | y <;> rw [eg] at hk <;> rcases k with k | e <;> simp only [Res, formed, Option.elim] at hk
  · subst hk; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  obtain ⟨-, g1, g2⟩ := getSigned_some (fun n hn => (entry_narrow hd n hn).1) eg
  have wl : (entryWidths Γ).length = 311 := by simp [entryWidths, An.sizes_length]
  simp only [branch_ok, bind_tc_ok, Option.elim, Option.bind_eq_bind, Option.bind_some]
  rw [run_bind]
  refine (score_reads h3).bind (fun u4 r4 v4 s4 _ q4 h4 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step ?_
  step as ⟨j, hj⟩
  rw [run_bind, ← hsh, ← show j.val = 32 * sh.val from hj]
  refine (take_reads h4 j).bind (fun u5 r5 v5 s5 _ q5 h5 _ => ?_) fun e _ _ => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  refine Runs.step (spec_mono (read_spec hw u5 sh (by omega)) fun f hf => ?_)
  rw [q5.1] at hf
  rw [run_bind, sure_run]
  rcases eg : getAll sh.val v5 with e' | y' <;> rw [eg] at hf <;> rcases f with f | e <;> simp only [Res] at hf
  · subst hf; simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
  simp only [branch_ok, bind_tc_ok, Except.map, Option.bind_eq_bind, Option.bind_some]
  refine Runs.step (spec_mono (done_spec h5) ?_)
  rintro _ rfl
  rw [run_bind, run_done]
  split
  · simp only [branch_ok, bind_tc_ok]
    refine Runs.step (spec_mono (digests_spec hw u2 dp (by show u2.val.length = _; rw [← bytes_length, q2.1, q2.2, hi])) fun t ht => ?_)
    refine Runs.ok ⟨q1, q2.1 ▸ ht, hk, q4.1, hf.1, hdp ▸ cut_length .., g1.trans wl, fun o ho => ?_, hf.2.trans hsh⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem (show o ∈ y from ho)
    have f := g2 i (by omega)
    have w := (entry_narrow hd _ (List.getElem_mem (show i < (entryWidths Γ).length by omega))).2
    rw [getElem!_pos y i hi, getElem!_pos _ i (by omega)] at f
    have p : (2 : ℤ) ^ ((entryWidths Γ)[i]'(by omega) - 1) ≤ 2 ^ 119 := pow_le_pow_right₀ (by norm_num) (by omega)
    simp only [Relation.Fits] at f
    rw [abs_lt]; constructor <;> omega
  · simp only [branch_err, bind_tc_ok, residual_err]; exact Runs.ok rfl
theorem listed_reads (H : Holder Γ) (j : Usize) (hj : j.val = H.K.j) (hs : Signs H.rig) (own : Slice U8) (ho : own.length < 2 ^ 32) {r s} (h : Left r s) :
    Reading (fun a l => owned a.val = l ∧ l.length = Γ.row.active ∧ ∀ v ∈ l, v.length = own.length) (blocks.listed z j own r) r (H.listed (bytes own.val)) s := by
  have m := hw.max
  have t := row_facts hd
  have zs := hz.2.2.2.2.2.1
  have js : j.val < Γ.row.active := hj ▸ hs
  have ho' : own.val.length < 2 ^ 32 := ho
  unfold blocks.listed Holder.listed Reading
  refine Runs.step ?_
  step as ⟨i, hi, _⟩
  have b : own.val.length * i.val ≤ 2 ^ 32 * 17 := Nat.mul_le_mul (by omega) (by omega)
  refine Runs.step ?_
  step as ⟨n, hn⟩
  have hn : n.val = (bytes own.val).length * (Γ.row.active - 1) := by rw [hn, hi, zs]; simp
  rw [run_bind, ← hn, ← hj]
  refine (take_reads h n).bind (fun u r1 v s1 b1 q1 h1 _ => ?_) fun e _ b1 => by
    simp only [uncurry_apply_pair, branch_err, bind_tc_ok, residual_err]; exact Runs.ok ⟨b1, rfl⟩
  simp only [uncurry_apply_pair, branch_ok, bind_tc_ok]
  generalize eL : (cut (Γ.row.active - 1) (bytes own.val).length v).insertIdx j.val (bytes own.val) = L
  have lL : L.length = Γ.row.active := by rw [← eL, List.length_insertIdx_of_le_length (by rw [cut_length]; omega), cut_length]; omega
  have lu : u.val.length = own.val.length * (Γ.row.active - 1) := by rw [← bytes_length, q1.1, q1.2, hn, bytes_length]
  have gL (a : ℕ) (ha : a < L.length) : L[a] = if a = j.val then bytes own.val else (v.drop (own.val.length * if a < j.val then a else a - 1)).take own.val.length := by
    subst eL
    rw [List.getElem_insertIdx]
    split_ifs <;> first | omega | simp [cut_get]
  have w : blocks.listed_loop ⟨0#usize, z.signers⟩ j own r1 own.len (alloc.vec.Vec.with_capacity _ z.signers) u ⦃ b a o => b = r1.b ∧ a = r1.at ∧ owned o.val = L ⦄ := by
    unfold blocks.listed_loop
    refine index_loop _ (fun k (o : alloc.vec.Vec (alloc.vec.Vec U8)) => owned o.val = L.take k) _ _ _ _ (by simp) rfl ?_ ?_
    · intro a it it' o ha e g
      have lo : o.val.length = a.val := by simpa [owned, lL, min_eq_left (show a.val ≤ Γ.row.active by omega)] using congrArg List.length g
      simp only [blocks.listed_loop.body, e, bind_tc_ok]
      have at' : (if a < j then ok a else ok (core.num.Usize.saturating_sub a 1#usize) : Result Usize) ⦃ x => x.val = if a.val < j.val then a.val else a.val - 1 ⦄ := by
        split
        · rw [if_pos (by scalar_tac)]; simp
        · rw [if_neg (by scalar_tac), spec_ok]
          have := a.hBounds
          simp only [core.num.Usize.saturating_sub, UScalar.saturating_sub]
          show (BitVec.ofNat _ _).toNat = _
          rw [BitVec.toNat_ofNat, Nat.mod_eq_of_lt (by omega)]; simp
      step with at' as ⟨x, hx⟩
      rw [List.take_succ_eq_append_getElem (by omega), gL, ← hx, ← g]
      split
      · simp only [to_vec_eq, bind_tc_ok]
        step as ⟨o', ho'⟩
        exact ⟨_, rfl, by rw [if_pos (by scalar_tac), ho']; simp [owned]⟩
      · have na : a.val ≠ j.val := by scalar_tac
        have xl : x.val + 1 ≤ Γ.row.active - 1 := by rw [hx]; split <;> omega
        have c1 : own.val.length * (x.val + 1) ≤ own.val.length * (Γ.row.active - 1) := Nat.mul_le_mul_left _ xl
        have c2 : own.val.length * (x.val + 1) ≤ 2 ^ 32 * 17 := Nat.mul_le_mul (by omega) (by omega)
        have c3 := Nat.mul_succ own.val.length x.val
        step as ⟨i1, e1⟩
        step as ⟨i2, e2⟩
        step as ⟨i3, e3⟩
        have e1 : i1.val = own.val.length * x.val := by simpa using e1
        have e3 : i3.val = own.val.length * (x.val + 1) := by simpa [e2] using e3
        step as ⟨y, hy, _⟩
        simp only [to_vec_eq, bind_tc_ok]
        step as ⟨o', ho'⟩
        refine ⟨_, rfl, ?_⟩
        rw [if_neg na, ho', ← q1.1]
        simp [owned, hy, List.slice, e1, e3, bytes_take, bytes_drop, Nat.mul_succ]
    · intro it it' o e g
      simp only [blocks.listed_loop.body, e, bind_tc_ok]
      rw [List.take_of_length_le (by omega)] at g
      exact (spec_ok _).2 ⟨(r1.b, r1.at, o), rfl, rfl, rfl, g⟩
  refine Runs.step (spec_mono w ?_)
  rintro ⟨_, _, o⟩ ⟨e1, e2, ho⟩
  cases e1; cases e2
  refine Runs.ok (y := Except.ok (L, s1)) ⟨b1, ho, lL, fun y hy => ?_, h1⟩
  obtain ⟨a, ha, rfl⟩ := List.getElem_of_mem (show y ∈ L from hy)
  rw [gL]
  split
  · simp
  · have xl : (if a < j.val then a else a - 1) + 1 ≤ Γ.row.active - 1 := by split <;> omega
    have c1 := Nat.mul_le_mul_left own.val.length xl
    rw [Nat.mul_succ] at c1
    rw [List.length_take, List.length_drop, q1.2, hn, bytes_length]
    show _ = own.val.length
    omega

end Refine.PingoHelped.Ahead
