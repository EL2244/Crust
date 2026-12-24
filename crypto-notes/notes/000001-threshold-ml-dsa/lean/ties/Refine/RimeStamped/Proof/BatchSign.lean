import Refine.RimeStamped.Proof.BatchCommit
/-! # batch.rs: the search for a counter, and the Sign requests -/
noncomputable section
namespace Rime.Mldsa87.StampedTie.Batch
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common Rust rime Rime.Mldsa87.Encoding Sess
variable {φ : Fns} {ρ : Row} {κ : Caps ρ.n} {O : Oracles φ κ} {S : SignerSet (G φ κ)} {y : group.Group} {g : Group (G φ κ)}

theorem counter_bytes (n : ℕ) : (counter n).bytes = le16 n := by simp [counter, B.bytes, le16_eq, Rust.le, List.range_succ]
variable [rime.Ext] (hX : Computes φ O) (hy : Keyed O y g) {c : Stamped.Batch ρ} {sd : Fin ρ.n → Seed}
include hX hy in
theorem search_spec (dg : Array U8 64#usize) (hd : dig dg = digestOf O g S c ⟨sd, 0, [], []⟩) (ctx msg : Slice U8)
    (short : ctx.val.length ≤ 189) (room : Room msg.length) : batch.search y dg ctx msg ⦃ r =>
      let asked (n : ℕ) : Asked ρ := ⟨sd, counter n, bytes ctx.val, bytes msg.val⟩
      ∃ n < 2 ^ 16, IsContent O g S c (asked n) r ∧ (∀ m < n, ¬ Passes O g S c (asked m)) ∧ (r.passes = false → n + 1 = 2 ^ 16) ⦄ := by
  have one (ctr : U16) := stamped_spec (q' := ⟨sd, counter ctr.val, bytes ctx.val, bytes msg.val⟩) hX hy dg hd ctr (counter_bytes _) ctx msg rfl rfl
    short (by have : msg.val.length + 2 ^ 22 ≤ Usize.max := room; omega)
  unfold batch.search batch.search_loop
  refine spec_bind (one _) fun x hx => spec_bind (loop.spec_decr_nat (fun s => 65535 - s.2.val)
    (fun s => IsContent O g S c ⟨sd, counter s.2.val, bytes ctx.val, bytes msg.val⟩ s.1 ∧
      ∀ m < s.2.val, ¬ Passes O g S c ⟨sd, counter m, bytes ctx.val, bytes msg.val⟩)
    (fun r => ∃ n < 2 ^ 16, IsContent O g S c ⟨sd, counter n, bytes ctx.val, bytes msg.val⟩
        ⟨r.1, r.2.1, r.2.2.1, r.2.2.2.1, r.2.2.2.2.1, r.2.2.2.2.2.1, r.2.2.2.2.2.2⟩ ∧
      (∀ m < n, ¬ Passes O g S c ⟨sd, counter m, bytes ctx.val, bytes msg.val⟩) ∧ (r.2.2.2.2.2.2 = false → n + 1 = 2 ^ 16))
    _ _ ?_ ⟨hx, by simp⟩) fun r h => (spec_ok _).2 h
  rintro ⟨⟨a1, a2, a3, a4, a5, a6, p⟩, ctr⟩ ⟨h1, h2⟩
  have := u16_lt ctr
  have top : core.num.U16.MAX.val = 65535 := by simp [core.num.U16.MAX, U16.rMax]
  unfold batch.search_loop.body
  cases p
  · dsimp only
    rw [if_neg nofun]
    split_ifs with b
    · have b : ctr.val < 65535 := by scalar_tac
      step as ⟨n, hn⟩
      refine spec_bind (one n) fun x hx => (spec_ok _).2 ⟨hx, fun m hm => ?_, by dsimp only; omega⟩
      rcases Nat.lt_succ_iff_lt_or_eq.1 (show m < ctr.val + 1 by dsimp only at hm; omega) with e | rfl
      exacts [h2 m e, fun e => nomatch h1.passes.2 e]
    · exact (spec_ok _).2 ⟨_, this, h1, h2, fun _ => by scalar_tac⟩
  · exact (spec_ok _).2 ⟨_, this, h1, h2, nofun⟩
include hX hy in
theorem sign_spec {x : batch.Ready} {hd} (hx : IsReady O g x S hd c sd) (ctx msg : Slice U8) (room : Room msg.length) :
    batch.Ready.sign x y ctx msg ⦃ r =>
    let asked (n : ℕ) : Asked ρ := ⟨sd, counter n, bytes ctx.val, bytes msg.val⟩
    let back (w : Why) : Prop := ∃ e, r = .Err e ∧ why e.abort = w ∧ e.ready = x
    if 189 < ctx.length then back .refused else
      ((List.range (2 ^ 16)).find? fun n => decide (Passes O g S c (asked n))).elim (back .nobody) fun n =>
        ∃ z, r = .Ok z ∧ Each z.2.val (listOf S.1) (fun j => (hd j).bytes ++ askedBytes S (asked n)) ∧ IsSigning O g z.1 S c (asked n) ⦄ := by
  obtain ⟨-, tn, n5, -⟩ := sizes ρ hy.row.mem
  have room' : msg.val.length + 2 ^ 22 ≤ Usize.max := room
  unfold batch.Ready.sign
  rw [ne_gid, hx.l.b.gid, hy.gid]
  simp only [ne_eq, not_true_eq_false, decide_false, bind_tc_ok, Bool.false_eq_true, if_false]
  refine spec_bind (Pₘ := fun i => i.val = 189) (by unfold content.CONTEXT content.STAMP; step; scalar_tac) fun i hi => ?_
  by_cases long : 189 < ctx.length
  · rw [if_pos (by scalar_tac), spec_ok, if_pos long]; exact ⟨_, rfl, rfl, rfl⟩
  rw [if_neg (by scalar_tac)]
  simp only [if_neg long]
  have short : ctx.val.length ≤ 189 := not_lt.1 long
  refine spec_bind (search_spec hX hy _ hx.dg ctx msg short room) ?_
  rintro w ⟨n, hn, hw, before, last⟩
  cases p : w.passes
  · rw [if_neg nofun, spec_ok, List.find?_eq_none.2 fun m hm => ?_]
    · exact ⟨_, rfl, rfl, rfl⟩
    · rcases Nat.lt_succ_iff_lt_or_eq.1 (show m < n + 1 by rw [last p]; exact List.mem_range.1 hm) with e | rfl
      exacts [by simpa using before m e, by simpa using fun e => nomatch p.symm.trans (hw.passes.2 e)]
  have pass := hw.passes.1 p
  rw [if_pos rfl, List.find?_range_eq_some.2 ⟨decide_eq_true pass, List.mem_range.2 hn, fun m hm => by simpa using before m hm⟩]
  have sl : w.stamp.val.length = 66 := by rw [← Rust.bytes_length, hw.stamp, List.length_append, length_B, length_B]
  have dl : x.sds.val.length = 48 * ρ.t := by
    rw [← Rust.bytes_length, hx.sds, List.length_flatMap]; simp [length_B, count S, mul_comm]
  step as ⟨s, hs⟩
  have hs : s.val = w.stamp.val.drop 64 := by simpa using hs
  refine spec_bind (pack_join_spec _ _ (by simp [hs, sl, dl]; omega)) fun head hh => ?_
  have hl : head.val.length = 48 * ρ.t + 2 := by simp [hh, hs, sl, dl]
  unfold batch.signing
  simp only [Std.lift, bind_tc_ok]
  refine spec_bind (Pₘ := fun z => Each z.2.val (listOf S.1) (fun j => (hd j).bytes ++ askedBytes S ⟨sd, counter n, bytes ctx.val, bytes msg.val⟩) ∧
    IsSigning O g z.1 S c ⟨sd, counter n, bytes ctx.val, bytes msg.val⟩) ?_ fun z h => (spec_ok _).2 ⟨_, rfl, h⟩
  refine spec_bind (alloc.vec.Vec.push_spec _ _ (by scalar_tac)) fun h1 e1 => spec_bind (Rust.extend_spec _ _ (by simp [e1, hl]; omega)) fun h2 e2 =>
    spec_bind (Rust.extend_spec _ _ (by simp [e2, e1, hl]; omega)) fun h3 e3 =>
    spec_bind (requests_spec _ (by rw [deref_val]; exact hx.l.b.handles) _ (by simp [e3, e2, e1, hl]; omega)) fun out ho =>
    spec_bind (pack_join_spec _ _ (by simp [sl]; omega)) fun v hv => spec_bind (to_vec_spec msg) fun v1 hv1 =>
    (spec_ok _).2 ⟨?_, ⟨_, hx.l⟩, hw, pass, by rw [hv, bytes_append, deref_val, hw.stamp]; rfl, by rw [hv1]⟩
  rw [deref_val, e3, e2, e1, hh, deref_val, hs] at ho
  simp only [bytes_append, bytes_drop, hx.sds, hw.stamp] at ho
  rw [List.drop_left' (length_B _)] at ho
  have b : bytes [UScalar.cast .U8 ctx.len] = [.ofNat 256 (bytes ctx.val).length] := by
    refine congrArg (· :: []) (Fin.ext ?_)
    simp [UScalar.cast_val_eq]
  rw [b] at ho
  simpa only [askedBytes, List.append_assoc, List.cons_append, List.nil_append] using ho
end Rime.Mldsa87.StampedTie.Batch
