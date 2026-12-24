import Refine.GlazeSamples.Proof.Transfers.First
/-! # The turns of a pair -/
noncomputable section
namespace Refine.GlazeSamples.Transfers.Turns
open GlazeLasting hiding check_eq
open GlazeLasting.Setup.Turns
open GlazeLasting.Setup hiding Run Chooser Holder End RunIs ChooserIs HolderIs EndIs turnBytes
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting Classical
open Common (Bytes)
open Glaze (F Words64)
open Trees (Grown)

theorem split_spec (s : Slice U8) (n : Usize) (h : n.val ≤ s.val.length) :
    core.slice.Slice.split_at s n ⦃ a b => a.val = s.val.take n.val ∧ b.val = s.val.drop n.val ⦄ := by
  simp [core.slice.Slice.split_at, h]
variable [X : Ext] [L : Sponges.Laws] [S : Streams.Laws] [T : Trees.Laws] {O : Grown} [G : Trees.Grows O] {p e d key} (h : EndIs p e) (hd : DrawsIs d key)
include h hd
theorem hold_spec (w : Words64) (turn : ℕ) (ht : turn = 2 ∨ turn = 5) (k : Usize) (hk : k.val = 1 + turn / 4) (side : p.grower ↔ turn = 5) (y : Slice U8)
    (hy : y.val.length = if turn = 2 then 19230 else 18528) : setup.transfers.Pair.hold p k d y ⦃ r => Stepped 32 e r (e.step O key turn (bytes y.val)) ⦄ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := h.names
  unfold setup.transfers.Pair.hold
  rw [End.step, if_neg (by omega), if_neg (by omega), if_pos ht]
  simp only [take_eq, Std.uncurry_apply_pair]
  have hh := h.under
  generalize p.under = a, e.under = b at hh
  rcases hh with ⟨u1, u2, u3, u4⟩ | _
  swap
  · simp only [due_none, bind_tc_ok, branch_err, GlazeLasting.Setup.Turns.residual, spec_ok]
    exact ⟨rfl, h.names⟩
  rename_i a b
  obtain ⟨c, s⟩ := a
  simp only [due_some, bind_tc_ok, branch_ok, due, Option.elim, ok_bind, sd, lift, Array.to_slice_mut, Std.uncurry_apply_pair]
  refine spec_bind (S.bytes _ _ hd (spells "run-seed" (by simp))) fun z ⟨z1, z2⟩ => ?_
  have lz : z.val.length = 32 := by simpa using z1
  replace z2 : bytes z.val = e.draw key "run-seed" 32 := by rw [z2, n3]; simp [End.draw]
  refine spec_bind (run_spec _ _ _ k _ (by omega) n5) fun r hr => ?_
  step as ⟨seed, hseed⟩
  subst seed
  refine spec_bind (take_spec (O := O) w hr y _ _ _ (by rw [hy, Run.size]; rcases ht with rfl | rfl <;> simp [hk])
    (by rw [deref_val, ← bytes_length, u1, u3]) (by rw [deref_val, ← bytes_length, u2, u4])) fun x hx => ?_
  rw [deref_val, deref_val, back_val _ _ lz, z2, n1, n2, n3, hk, show bytes c.val = _ from u1, show bytes s.val = _ from u2] at hx
  generalize Run.hold _ O _ _ _ = Y at hx ⊢
  cases x <;> cases Y <;> simp only [Alike] at hx
  · simp only [branch_ok, bind_tc_ok, ok_bind]
    step as ⟨v, hv⟩
    refine ⟨by rw [hv, to_slice_val, back_val _ _ lz, z2], ⟨h.names, h.next, h.handed, .none, h.receiving, h.chooser, .some ⟨hx.1, ?_⟩, h.sending⟩, by simp [End.draw]⟩
    rw [hx.2]; rcases ht with rfl | rfl <;> simp [side]
  · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, error_bind, spec_ok]
    exact ⟨hx, h.names⟩

theorem step_spec (w : Words64) (turn : Usize) (y : Slice U8) : setup.transfers.Pair.step p turn d y ⦃ r =>
    Stepped (turnBytes turn.val (Grows e.own e.partner)) e r (do
      need (e.next = some turn.val ∧ turn.val < 8) .State
      need ((bytes y.val).length = if turn.val = 0 then 0 else turnBytes (turn.val - 1) (¬ Grows e.own e.partner)) .Form
      let e := { e with next := some (turn.val + 1) }
      if Grows e.own e.partner ↔ turn.val % 2 = 1 then e.step O key turn.val (bytes y.val) else pure ([], e)) ⦄ := by
  obtain ⟨n1, n2, n3, n4, n5⟩ := h.names
  have big := max64 w; have bv := base_val; have wv := words_val; have nx := h.next
  unfold setup.transfers.Pair.step
  refine spec_bind (Pₘ := fun b : Bool => b = true ↔ e.next = some turn.val ∧ turn.val < 8) ?_ fun b hb => ?_
  · split <;> rename_i c
    · rw [UScalar.eq_equiv, nx] at c
      split <;> rename_i c'
      · have lt : turn.val < 8 := c'
        step with column_spec 1#usize p.count n5 as ⟨i, hi⟩
        step as ⟨j, hj⟩
        refine iff_of_true (by simp at hi ⊢; omega) ⟨?_, lt⟩
        cases q : e.next <;> simp [q] at c ⊢ <;> omega
      · exact (spec_ok _).2 (iff_of_false (by simp) fun q => c' q.2)
    · exact (spec_ok _).2 (iff_of_false (by simp) fun q => c (UScalar.eq_of_val_eq (by rw [nx, q.1]; rfl)))
  simp only [check_eq, bind_tc_ok, hb]
  split <;> rename_i due'
  swap
  · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, need_neg due', error_bind, spec_ok]
    exact ⟨rfl, h.names⟩
  simp only [branch_ok, bind_tc_ok, need_pos due', ok_bind]
  rw [due'.1, Option.getD_some] at nx
  have lt := due'.2
  step as ⟨i, hi⟩
  refine spec_bind (Pₘ := fun s : Usize => s.val = if turn.val = 0 then 0 else turnBytes (turn.val - 1) (¬ Grows e.own e.partner)) ?_ fun s hs => ?_
  · split <;> rename_i c
    · simp [c]
    · have : turn.val ≠ 0 := fun q => c (UScalar.eq_of_val_eq q)
      step as ⟨j, hj⟩
      refine spec_mono (size_spec O j _ _ n5) fun r hr => ?_
      rw [hr, if_neg this, hj, ← n4]; simp
  simp only [check_eq, bind_tc_ok, decide_eq_true_eq, UScalar.eq_equiv _ s, hs, Slice.len_val, bytes_length, Slice.length]
  by_cases form : y.val.length = if turn.val = 0 then 0 else turnBytes (turn.val - 1) (¬ Grows e.own e.partner)
  swap
  · simp only [if_neg form, branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, need_neg form, error_bind, spec_ok]
    exact ⟨rfl, h.names⟩
  simp only [if_pos form, branch_ok, bind_tc_ok, need_pos form, ok_bind]
  step as ⟨m, hm⟩
  have h' : EndIs { p with next := i } { e with next := some (turn.val + 1) } :=
    ⟨h.names, by simp [hi, nx], h.handed, h.under, h.receiving, h.chooser, h.holder, h.sending⟩
  have iff : (p.grower != decide (m = 1#usize)) = true ↔ ¬ (Grows e.own e.partner ↔ turn.val % 2 = 1) := by
    have : m = 1#usize ↔ m.val = 1 := UScalar.eq_equiv m 1#usize
    rw [← hm, ← n4]; cases p.grower <;> simp [this]
  split <;> rename_i c
  · rw [if_neg (iff.1 c), turnBytes, if_neg (iff.1 c)]; exact (spec_ok _).2 ⟨rfl, h', rfl⟩
  have acts := not_not.1 (mt iff.2 c)
  have side : p.grower = true ↔ turn.val % 2 = 1 := n4.trans acts
  have keep {n r x} (q : Stepped n { e with next := some (turn.val + 1) } r x) : Stepped n e r x := by
    obtain ⟨r, _⟩ := r
    cases r <;> cases x <;> exact q
  rw [if_pos acts, turnBytes, if_pos acts]
  have before : turn.val ≠ 0 → y.val.length = [1188, 17280 + 1950, 32, 560, 17280 + 1248, 32, 560].getD (turn.val - 1) 0 := fun q => by
    rw [form, if_neg q, turnBytes, if_pos (by rw [acts]; omega)]
  have hc := h.chooser; have hh := h.holder
  split <;> rename_i q
  · rw [q] at h' keep ⊢; exact spec_mono (choose_spec h' hd) fun r hr => keep (hr _)
  · rw [q] at h' keep before side ⊢; exact spec_mono (first_spec h' hd w y (before (by omega)) (side.2 rfl)) fun r => keep
  · rw [q] at h' keep before side ⊢
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    exact spec_mono (hold_spec h' hd w 2 (.inl rfl) k (by omega) (side.trans (by omega)) y (before (by omega))) fun r => keep
  · rw [q] at h' keep before side ⊢
    step as ⟨a, ha⟩
    step as ⟨k, hk⟩
    exact spec_mono (hold_spec h' hd w 5 (.inr rfl) k (by omega) (side.trans (by omega)) y (before (by omega))) fun r => keep
  · rw [q] at h' keep before side ⊢
    simp only [End.step, take_eq, Std.uncurry_apply_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true, Nat.reduceEqDiff, or_self]
    generalize p.chooser = a, e.chooser = b at hc
    rcases hc with ⟨c1, c2⟩ | _
    swap
    · simp only [due_none, bind_tc_ok, branch_err, GlazeLasting.Setup.Turns.residual, spec_ok]
      exact ⟨rfl, h.names⟩
    simp only [due_some, bind_tc_ok, branch_ok, due, Option.elim, ok_bind, sd, sn]
    step as ⟨n, hn⟩
    have n436 : n.val = 436 := by omega
    refine spec_bind (answer_spec' c1 y (before (by omega)) n (by rw [Run.size, c2, side.2 rfl]; simp; omega)) fun ⟨⟨c, s⟩, o⟩ ⟨⟨a1, a2, a3, a4⟩, b1, b2⟩ => ?_
    rw [n436] at a1 a2 a3 a4 b1
    have lc : c.val.length = 436 := by rw [← a3, ← a1, bytes_length]
    have ls : s.val.length = 32 * 436 := by rw [← a4, ← a2, bytes_length]
    simp only [Std.uncurry_apply_pair]
    step with split_spec (alloc.vec.Vec.deref c) p.count (by rw [deref_val]; omega) as ⟨s1, s2, e1, e2⟩
    step as ⟨k, hk⟩
    step with split_spec (alloc.vec.Vec.deref s) k (by rw [deref_val]; omega) as ⟨s4, s5, e4, e5⟩
    step as ⟨v2, f2⟩
    step as ⟨v3, f3⟩
    step as ⟨v4, f4⟩
    step as ⟨v5, f5⟩
    have k' : k.val = 32 * 220 := by omega
    refine ⟨b1, ⟨h.names, h'.next, h.handed, .some ⟨?_, ?_, ?_, ?_⟩, .some ⟨?_, ?_, ?_, ?_⟩, .none, h.holder, h.sending⟩, by rw [← b1, bytes_length]; exact b2⟩
    all_goals simp only [← a1, ← a2, f2, f3, f4, f5, e1, e2, e4, e5, deref_val, n5, k', bytes_take, bytes_drop, List.length_take, List.length_drop, bytes_length, lc, ls]
    all_goals rfl
  · rw [q] at h' keep before side ⊢
    simp only [End.step, take_eq, Std.uncurry_apply_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true, Nat.reduceEqDiff, or_self]
    generalize p.holder = a, e.holder = b at hh
    rcases hh with ⟨c1, c2⟩ | _
    swap
    · simp only [due_none, bind_tc_ok, branch_err, GlazeLasting.Setup.Turns.residual, spec_ok]
      exact ⟨rfl, h.names⟩
    have ng : p.grower = false := by simpa using side
    simp only [due_some, bind_tc_ok, branch_ok, due, Option.elim, ok_bind, sd, sn]
    step as ⟨n, hn⟩
    have n436 : n.val = 436 := by omega
    refine spec_bind (test_spec c1 y (before (by omega)) n (by rw [Run.size, c2, ng]; simp; omega)) fun x hx => ?_
    rw [n436] at hx
    generalize Holder.test _ _ _ = Y at hx ⊢
    cases x <;> cases Y <;> simp only [Alike] at hx
    swap
    · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, error_bind, spec_ok]
      exact ⟨hx, h.names⟩
    rename_i x Y
    have lx : x.val.length = 64 * 436 := by rw [← hx.2, ← hx.1, bytes_length]
    simp only [branch_ok, bind_tc_ok, ok_bind]
    step as ⟨k, hk⟩
    step with vec_to x k (by omega) as ⟨s1, e1⟩
    step as ⟨v, hv⟩
    step as ⟨k', hk'⟩
    step with vec_from x k' (by omega) as ⟨s2, e2⟩
    have h2 : EndIs { p with next := i, holder := none, sending := some v } { e with next := some (4 + 1), holder := none, sending := some (Y.take (64 * 220)) } :=
      ⟨h.names, h'.next, h.handed, h.under, h.receiving, h.chooser, .none, .some ⟨by rw [hv, e1, bytes_take, hx.1, hk, n5], by simp [hx.2]⟩⟩
    refine spec_bind (pair_grow (O := O) h2 hd w 2#usize (by simp [ng]) s2 (by simp [e2]; omega)) fun ⟨o, p'⟩ r => (spec_ok _).2 ?_
    rw [e2, bytes_drop, hx.1, hk', n5] at r
    exact r
  · rw [q] at h' keep before side ⊢
    simp only [End.step, take_eq, Std.uncurry_apply_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true, Nat.reduceEqDiff, or_self]
    generalize p.chooser = a, e.chooser = b at hc
    rcases hc with ⟨c1, c2⟩ | _
    swap
    · simp only [due_none, bind_tc_ok, branch_err, GlazeLasting.Setup.Turns.residual, spec_ok]
      exact ⟨rfl, h.names⟩
    simp only [due_some, bind_tc_ok, branch_ok, due, Option.elim, ok_bind]
    have := size_le
    refine spec_bind (answer_spec' c1 y (before (by omega)) p.count ((by omega : p.count.val ≤ 8 * 48).trans (Nat.mul_le_mul_left _ (size_le _).1)))
      fun ⟨x, o⟩ ⟨a, b1, b2⟩ => (spec_ok _).2 ?_
    rw [n5] at a b1
    exact ⟨b1, ⟨h.names, h'.next, h.handed, h.under, .some a, .none, h.holder, h.sending⟩, by rw [← b1, bytes_length]; exact b2⟩
  · rename_i e0 e1 e2 e5 e3 e4
    have q : turn.val = 7 := by
      have := Ne.intro e0; have := Ne.intro e1; have := Ne.intro e2; have := Ne.intro e5; have := Ne.intro e3; have := Ne.intro e4; have := Ne.intro q; omega
    rw [q] at h' keep before side ⊢
    simp only [End.step, take_eq, Std.uncurry_apply_pair, OfNat.ofNat_ne_zero, OfNat.ofNat_ne_one, if_false, if_true, Nat.reduceEqDiff, or_self]
    generalize p.holder = a, e.holder = b at hh
    rcases hh with ⟨c1, c2⟩ | _
    swap
    · simp only [due_none, bind_tc_ok, branch_err, GlazeLasting.Setup.Turns.residual, spec_ok]
      exact ⟨rfl, h.names⟩
    simp only [due_some, bind_tc_ok, branch_ok, due, Option.elim, ok_bind]
    refine spec_bind (test_spec c1 y (before (by omega)) p.count ((by omega : p.count.val ≤ 8 * 48).trans (Nat.mul_le_mul_left _ (size_le _).1))) fun x hx => ?_
    rw [n5] at hx
    generalize Holder.test _ _ _ = Y at hx ⊢
    cases x <;> cases Y <;> simp only [Alike] at hx
    · simp only [branch_ok, bind_tc_ok, ok_bind, spec_ok]
      exact ⟨rfl, ⟨h.names, h'.next, h.handed, h.under, h.receiving, h.chooser, .none, .some hx⟩, rfl⟩
    · simp only [branch_err, bind_tc_ok, GlazeLasting.Setup.Turns.residual, error_bind, spec_ok]
      exact ⟨hx, h.names⟩

theorem turn_spec (w : Words64) (turn : Usize) (y : Slice U8) : p.turn turn d y ⦃ r => let x := e.turn O key turn.val (bytes y.val)
    outcome (bytes ·.val) r.1 = x.1 ∧ EndIs r.2 x.2 ∧ ∀ out, x.1 = .ok out → out.length = turnBytes turn.val (Grows e.own e.partner) ⦄ := by
  unfold setup.transfers.Pair.turn End.turn
  refine spec_bind (step_spec (O := O) h hd w turn y) fun ⟨o, p'⟩ q => ?_
  dsimp only at q ⊢
  generalize (need _ _ >>= _ : Except error.Abort (Bytes × End)) = Y at q ⊢
  cases o <;> cases Y <;> simp only [Stepped] at q
  · simp only [Std.uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, Bool.false_eq_true, if_false, spec_ok]
    exact ⟨congrArg _ q.1, q.2.1, fun out e => Except.ok.inj e ▸ q.2.2⟩
  · simp only [Std.uncurry_apply_pair, core.result.Result.is_err, bind_tc_ok, if_true, spec_ok]
    exact ⟨congrArg _ q.1, ⟨q.2, by simp [core.num.Usize.MAX], .none, .none, .none, .none, .none, .none⟩, nofun⟩

omit X L S T G h hd in
theorem _root_.Refine.GlazeSamples.Transfers.claim : Claim := fun w O _ _ _ _ =>
  { grows := grows_spec
    size := size_spec O
    twins := twins_spec
    new := fun sid own partner x count _ _ hw ho hc => by
      unfold setup.transfers.Pair.new
      step with name_spec as ⟨n, hn⟩
      step with grows_spec as ⟨g, hg⟩
      exact ⟨⟨hn, rfl, rfl, hg, hc⟩, rfl, .some ⟨hw, ho⟩, .none, .none, .none, .none, .none⟩
    turn := fun turn y h hd => turn_spec h hd w turn y
    sending := fun h => (spec_ok _).2 ⟨h.sending, h.names, h.next, h.handed, h.under, h.receiving, h.chooser, h.holder, .none⟩
    receiving := fun h => (spec_ok _).2 ⟨h.receiving, h.names, h.next, h.handed, h.under, .none, h.chooser, h.holder, h.sending⟩ }
end Refine.GlazeSamples.Transfers.Turns
