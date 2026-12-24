import Refine.Aggregate.Proof.Rounds.Rounds
import Rust.AggregateVerify.Funs.OuterShared
/-! # The state after a nonce, whether its test passes or not -/
open Aggregate.Reader aggregate_verify aggregate_verify.outer.rounds aggregate_verify.subfield
namespace Refine.Flat.Code
open Aeneas Aeneas.Std Result Aggregate.Iop Aggregate.Iop.Compile Refine.Aggregate Refine.Aggregate.Rounds
open aggregate_verify.outer.rounds (Rounds)

variable [X : aggregate_verify.Ext] {g : Cell Srt → Val} {I : Implements X g} {bits : ℕ} {tr : outer.rounds.Rounds} {t : Tx}

theorem nonce_fits (h : Rep I bits tr t) (gv : U32) (h0 : gv.val ≠ 0) (hw : gv.val % 64 ≤ 58) (hs : ¬ t.short gv.val) :
    tr.nonce gv ⦃ r tr' => (r = .Ok () ↔ passes gv.val (valAt (g (t.nonced gv.val).link.next.last) 8)) ∧
      Rep I bits tr' ((t.nonced gv.val).drew (g (t.nonced gv.val).link.next.last) 1) ⦄ := by
  unfold Rounds.nonce
  have hb : tr.block.length = t.block.length := by rw [← h.block, wds_length]
  have ht := h.taken
  have f1 := h.size
  have f2 := h.fits.taken
  step as ⟨wi, hwi⟩
  have hwd : wi.val = width gv.val := by rw [hwi, width, if_neg h0]; rfl
  have hw1 : 5 ≤ wi.val ∧ wi.val ≤ 64 := by rw [hwi, Math.Field.nonceWidthN]; split <;> omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  rw [if_neg (fun x => hs ⟨h0, by scalar_tac⟩)]
  step as ⟨i4, hi4⟩
  step with block_word_spec as ⟨i5, hi5⟩
  step as ⟨i6, hi6⟩
  step as ⟨i7, hi7⟩
  step with block_word_spec as ⟨i8, hi8⟩
  step as ⟨i9, hi9, _⟩
  step as ⟨both, hboth⟩
  step as ⟨i10, hi10⟩
  step as ⟨i11, hi11, _⟩
  step as ⟨i12, hi12⟩
  step as ⟨i13, hi13⟩
  step as ⟨i14, hi14, _⟩
  step as ⟨x, hx⟩
  have hall : ∀ y ∈ tr.block.val.map (·.val), y < 2 ^ 64 := by
    simp only [List.mem_map]; rintro _ ⟨y, _, rfl⟩; exact y.bv.isLt
  have h8 : i8.val < 2 ^ 64 := by
    rw [hi8, List.getD_eq_getElem?_getD]
    cases e : (tr.block.val.map (·.val))[i7.val]? with
    | none => simp
    | some y => exact hall y (List.mem_of_getElem? e)
  have hn : wd x = t.nonceWord gv.val := by
    have h9 : i9.val = i8.val <<< 64 := by
      rw [hi9, Nat.mod_eq_of_lt]
      rw [Nat.shiftLeft_eq, show U128.size = 2 ^ 64 * 2 ^ 64 by simp [U128.size, U128.numBits]]
      exact Nat.mul_lt_mul_of_pos_right h8 (by norm_num)
    have h12 : i12.val = i11.val % 2 ^ 64 := by rw [hi12, UScalar.cast_val_eq]; rfl
    have key := nonce_bits _ hall tr.taken.val wi.val hw1.2
    apply Fin.ext
    rw [Tx.nonceWord, Fin.val_ofNat, ← h.block, wds_vals, ← ht, ← hwd, ← key, wd_val, hx, UScalar.val_and, h12, hi11,
      hboth, UScalar.val_or, h9, hi5, hi8, hi7, hi6, hi4, hi10, hi14, hi13, show U64.rMax = 2 ^ 64 - 1 by simp [U64.rMax]]
    exact (Nat.mod_eq_of_lt (lt_of_le_of_lt Nat.and_le_right (lt_of_le_of_lt (Nat.shiftRight_le _ _) (by norm_num)))).symm
  step with I.absorb x h.link (by have := h.fits.msg; omega) as ⟨c1, hc1⟩
  have hk : I.Rep c1 (t.nonced gv.val).link := by
    rw [hn] at hc1
    simpa only [Tx.nonced, if_neg h0] using hc1
  have hwi := Tx.Within.nonced h.fits h0 hs
  step with word_within (tr := { tr with chain := c1, taken := i1 }) hk hwi (fresh_nonced h0 t)
    as ⟨w, tr1, w1, w2, w3, w4, w5, w6⟩
  step as ⟨w', hw'⟩
  step as ⟨b1, hb1⟩
  have hw'' : w' = w := by simpa using hw'
  rw [hw'', ← wd_val, w1] at hb1
  rw [check_eq]
  have hr : Rep I bits tr1 ((t.nonced gv.val).drew (g (t.nonced gv.val).link.next.last) 1) := by
    refine ⟨w2, w3 ▸ h.block, w4 ▸ h.bits, ?_, w6 ▸ h.rest, hwi.drew (fresh_nonced h0 t) _ _, h.size⟩
    show tr1.taken.val = t.taken + width gv.val
    rw [w5, ← hwd]
    scalar_tac
  cases b1
  · simp only [Bool.false_eq_true, if_false, bind_tc_ok, WP.spec_ok, WP.uncurry']
    exact ⟨iff_of_false (fun e => nomatch e) fun x => by simpa using hb1.2 x, hr⟩
  · simp only [if_true, bind_tc_ok, WP.spec_ok, WP.uncurry']
    exact ⟨iff_of_true trivial (hb1.1 rfl), hr⟩

omit X in
theorem grinding_ok (w : U64) (h : 1 ≤ w.val % 64 ∧ w.val % 64 ≤ 56 ∧ w.val < 512) :
    outer.params.grinding w ⦃ r => ∃ x, r = .Ok x ∧ x.val = w.val ⦄ := by
  unfold outer.params.grinding
  step as ⟨i, hi⟩
  rw [if_pos (by scalar_tac)]
  step as ⟨i1, hi1⟩
  rw [if_pos (by scalar_tac)]
  step as ⟨i2, hi2⟩
  rw [if_pos (by scalar_tac)]
  step as ⟨x, hx⟩
  exact ⟨x, rfl, by rw [hx, UScalar.cast_val_eq]; exact Nat.mod_eq_of_lt (by simp [UScalarTy.numBits]; omega)⟩

theorem holds_nonce_spec (h : Rep I bits tr t) (gv : U32) (h0 : gv.val ≠ 0) (hw : gv.val % 64 ≤ 58) :
    tr.holds_nonce gv ⦃ b => b = true ↔ ¬ t.short gv.val ⦄ := by
  unfold Rounds.holds_nonce
  have hb : tr.block.length = t.block.length := by rw [← h.block, wds_length]
  have ht := h.taken
  have f1 := h.size
  have f2 := h.fits.taken
  step as ⟨wi, hwi⟩
  have hwd : wi.val = width gv.val := by rw [hwi, width, if_neg h0]; rfl
  have hw1 : 5 ≤ wi.val ∧ wi.val ≤ 64 := by rw [hwi, Math.Field.nonceWidthN]; split <;> omega
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  step as ⟨i3, hi3⟩
  simp only [decide_eq_true_eq, Tx.short, not_and, not_lt]
  exact ⟨fun x _ => by scalar_tac, fun x => by have := x h0; scalar_tac⟩

open Classical in
/-- A nonce past the block is refused and changes nothing. Any other is taken, and then tested. -/
theorem shared_nonce_spec (h : Rep I bits tr t) (gv : U32) (hb : 1 ≤ gv.val ∧ gv.val ≤ 56) :
    outer.shared.Transcript.nonce tr gv ⦃ r tr' => if t.short gv.val then r ≠ .Ok () ∧ tr' = tr else
      (r = .Ok () ↔ passes gv.val (valAt (g (t.nonced gv.val).link.next.last) 8)) ∧
        Rep I bits tr' ((t.nonced gv.val).drew (g (t.nonced gv.val).link.next.last) 1) ⦄ := by
  unfold outer.shared.Transcript.nonce
  obtain ⟨w, e, hw⟩ : ∃ w : U64, core.convert.IntoFrom.into core.convert.FromU64U32 gv = ok w ∧ w.val = gv.val :=
    ⟨_, rfl, by simp⟩
  rw [e, bind_tc_ok]
  obtain ⟨_, e2, x, rfl, hx⟩ := WP.spec_imp_exists (grinding_ok w (by omega))
  obtain rfl : x = gv := UScalar.eq_of_val_eq (hx.trans hw)
  simp only [e2, core.result.Result.Insts.CoreOpsTry.branch, bind_tc_ok]
  step with holds_nonce_spec h x (by omega) (by omega) as ⟨b, hb'⟩
  cases b
  · have : t.short x.val := by simpa using hb'
    simp [base.demand, this, core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual]
  · have hs := hb'.1 rfl
    simp only [base.demand, if_true, bind_tc_ok]
    step with nonce_fits h x (by omega) (by omega) hs as ⟨r2, tr2, h1, h2⟩
    simp only [if_neg hs]
    cases r2 with
    | Ok u =>
      simp only [bind_tc_ok, WP.spec_ok, WP.uncurry']
      exact ⟨iff_of_true trivial (h1.1 rfl), h2⟩
    | Err e =>
      have : ¬ passes _ _ := fun p => nomatch h1.2 p
      cases e <;> simpa [core.result.Result.Insts.CoreOpsTryTraitFromResidualResultInfallible.from_residual,
        outer.shared.Failed.Insts.CoreConvertFromError.from] using ⟨this, h2⟩

omit X in
/-- A loop over a range whose state holds the range last. -/
theorem last_loop {τ α β : Type} (body : τ × α × core.ops.range.Range Usize → Result (ControlFlow (τ × α × core.ops.range.Range Usize) β))
    (n : Usize) (Inv : ℕ → τ → α → Prop) (post : β → Prop)
    (step : ∀ (i : Usize) it it' u a, i.val < n.val → Inv i.val u a →
      core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (some i, it') →
      body (u, a, it) ⦃ r => ∃ u' a', r = .cont (u', a', it') ∧ Inv (i.val + 1) u' a' ⦄)
    (last : ∀ it u a, Inv n.val u a → core.iter.range.IteratorRange.next core.iter.range.StepUsize it = ok (none, it) →
      body (u, a, it) ⦃ r => ∃ y, r = .done y ∧ post y ⦄)
    (u : τ) (a : α) (h0 : Inv 0 u a) : loop body (u, a, ⟨0#usize, n⟩) ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => n.val - x.2.2.start.val)
    (fun x => x.2.2.end = n ∧ x.2.2.start.val ≤ n.val ∧ Inv x.2.2.start.val x.1 x.2.1) _ _ _ ?_ ⟨rfl, Nat.zero_le _, h0⟩
  rintro ⟨u, a, it⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  by_cases hi : it.start.val < n.val
  · obtain ⟨⟨o, it'⟩, e, rfl, e1, e2⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_some_spec it (by rw [h1]; exact hi))
    refine WP.spec_mono (step _ it it' u a hi h3 e) ?_
    rintro _ ⟨u', a', rfl, h⟩
    exact ⟨⟨e2.trans h1, by dsimp only; omega, by rw [← e1] at h; exact h⟩, by dsimp only; omega⟩
  · obtain ⟨⟨o, it'⟩, e, rfl, rfl⟩ :=
      WP.spec_imp_exists (core.iter.range.IteratorRange.next_Usize_none_spec it (by rw [h1]; omega))
    refine WP.spec_mono (last _ u a (by rwa [show n.val = it'.start.val by omega]) e) ?_
    rintro _ ⟨y, rfl, h⟩
    exact h

end Refine.Flat.Code
