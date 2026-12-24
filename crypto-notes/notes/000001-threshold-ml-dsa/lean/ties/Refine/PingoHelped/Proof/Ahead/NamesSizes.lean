import Refine.PingoHelped.Proof.Ahead.NamesHash
import Refine.PingoHelped.Proof.Desk.RelaySizes
import Refine.Pingo.Proof.Steps.Toss.Roots
import Refine.Pingo.Proof.Steps.Answer.Read
/-! # Helpers ahead: sizes and rounds -/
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
theorem Form.Fine.bounds {Z : Form} (h : Z.Fine) : 1 ≤ Z.series ∧ 1 ≤ Z.blocks ∧ 1 ≤ Z.attempts ∧ Z.blocks * Z.attempts ≤ 2 ^ 16 ∧ Z.depth ≤ 16 := by
  obtain ⟨-, -, -, -, p, q⟩ := h
  have a : 0 < Z.series * Z.blocks := Nat.pos_of_mul_pos_right p |> fun _ => Nat.pos_of_ne_zero fun e => by simp [e] at p
  have s : 0 < Z.series := Nat.pos_of_ne_zero fun e => by simp [e] at a
  have m : Z.blocks * Z.attempts ≤ 2 ^ 16 := (Nat.le_mul_of_pos_left _ s).trans (by rwa [← Nat.mul_assoc])
  exact ⟨s, Nat.pos_of_ne_zero fun e => by simp [e] at a, Nat.pos_of_ne_zero fun e => by simp [e] at p, m, (Nat.clog_le_iff_le_pow (by norm_num)).2 m⟩
variable (hw : Words64) {d : params.Derived} (hd : OnRow d Γ.row) {Z : Form} {z : Sizes} (hz : IsSizes z Γ Z)
include hd
theorem kappa_widths : widths names.KAPPA_SIZES.to_slice.val d.extra = kappaWidths Γ := by
  rw [to_slice_val, names.KAPPA_SIZES, Array.repeat_val, widths, nats, List.map_replicate, List.map_replicate, tabled.2.2.1, hd.1.extra]
  rfl
theorem kappa_narrow : ∀ n ∈ kappaWidths Γ, 1 ≤ n ∧ n ≤ 120 := fun n hn => by
  have := Nm.row_small hd
  rw [kappaWidths, List.mem_replicate] at hn
  rw [hn.2, Relation.kappaSize]; omega
theorem entry_narrow : ∀ n ∈ entryWidths Γ, 1 ≤ n ∧ n ≤ 120 := fun n hn => by
  obtain ⟨k, hk, rfl⟩ := List.mem_map.1 hn
  have := An.sizes_le k hk
  have := Nm.row_small hd
  omega
theorem entry_widths {a : Std.Array U8 311#usize} (ha : nats a.val = sizes) : widths a.to_slice.val d.extra = entryWidths Γ := by
  rw [to_slice_val, widths, ha, hd.1.extra]; rfl
theorem entry_sum : (entryWidths Γ).sum ≤ 311 * 120 := by
  have := List.sum_le_card_nsmul _ 120 fun n hn => (entry_narrow hd n hn).2
  rwa [entryWidths, List.length_map, An.sizes_length, smul_eq_mul] at this
include hw in
theorem kappa_len_eq : names.kappa_len d ⦃ n => n.val = ((kappaWidths Γ).sum + 7) / 8 ∧ n.val < 2 ^ 12 ⦄ := by
  have := Nm.row_small hd
  refine spec_mono (kappa_len_spec hw hd) fun k hk => ⟨by rw [kappa_sum, hk], ?_⟩
  rw [hk, Relation.kappaSize]; omega
include hw hz
omit hd in
theorem depth_eq : Sizes.depth z ⦃ n => n.val = Z.depth ∧ n.val ≤ 16 ⦄ := by
  have m := hw.max
  obtain ⟨-, -, z2, z3, -, -, f⟩ := hz
  obtain ⟨-, -, -, b, dd⟩ := f.bounds
  unfold Sizes.depth
  rw [← z2, ← z3] at b
  step as ⟨i, hi⟩
  refine spec_mono (depth_spec hw i (by omega)) fun n hn => ?_
  have : n.val = Z.depth := by rw [hn, hi, z2, z3]; rfl
  exact ⟨this, this ▸ dd⟩
omit hw hd in
theorem shown_eq : Sizes.shown z ⦃ n => n.val = Z.shown ∧ n.val ≤ 30 ⦄ := by
  unfold Sizes.shown Form.shown
  rw [hz.1]; cases Z.coin <;> simp [fold.POINTS, params.FOLD]
omit hd in
theorem places_eq : Sizes.places z ⦃ n => n.val = Z.places ⦄ := by
  have m := hw.max
  have en : params.ENTRIES ⦃ n => n.val = 311 ⦄ := by
    unfold params.ENTRIES
    have : params.LEAF.val = 258 := by simp [params.LEAF]
    have : params.LATER.val = 53 := by simp [params.LATER]
    step as ⟨n, hn⟩
    omega
  have a : fold.ROWS_OF_A.val = 17 := by simp [fold.ROWS_OF_A]
  have b : params.DIM.val = 257 := by simp [params.DIM]
  have c : fold.SECOND.val = 11 := by simp [fold.SECOND]
  have e : params.SCORE_BITS.val = 13 := by simp [params.SCORE_BITS]
  have f : params.FOLD.val = 19 := by simp [params.FOLD]
  unfold Sizes.places Form.places SUMMED
  rw [hz.1]
  cases Z.coin <;> simp only [Bool.false_eq_true, if_false, if_true, bind_assoc]
  · step with en as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    omega
  · step with en as ⟨i, hi⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk, _⟩
    step as ⟨l, hl⟩
    step as ⟨o, ho⟩
    step as ⟨p, hp⟩
    omega
theorem of_series_eq : Sizes.of_series z ⦃ n => n.val = Z.ofSeries Γ ∧ n.val ≤ 17 * 344 ⦄ := by
  have m := hw.max
  have t := row_facts hd
  have p : Z.places ≤ 343 := by unfold Form.places; split <;> omega
  have s := hz.2.2.2.2.2.1
  unfold Sizes.of_series
  step with places_eq hw hz as ⟨i, hi⟩
  step as ⟨j, hj⟩
  have : z.signers.val * j.val ≤ 17 * 344 := Nat.mul_le_mul (by omega) (by omega)
  step as ⟨k, hk⟩
  exact ⟨by rw [hk, hj, hi, s]; rfl, by omega⟩
omit hd in
theorem layout_eq : Sizes.layout z ⦃ ℓ => ℓ.blocks.val = Z.series * Z.blocks ∧ ℓ.attempts.val = Z.attempts ⦄ := by
  have m := hw.max
  obtain ⟨-, z1, z2, z3, -, -, -, -, -, f, -⟩ := hz
  unfold Sizes.layout
  rw [← z1, ← z2] at f ⊢
  step as ⟨i, hi⟩
  exact ⟨hi, z3⟩
/-- The small sizes. -/
theorem sizes_spec : Sizes.folds z ⦃ n => n.val = Z.folds ⦄ ∧ Sizes.shown z ⦃ n => n.val = Z.shown ⦄ ∧ Sizes.places z ⦃ n => n.val = Z.places ⦄ ∧
    Sizes.of_series z ⦃ n => n.val = Z.ofSeries Γ ⦄ ∧ Sizes.depth z ⦃ n => n.val = Z.depth ∧ n.val ≤ 16 ⦄ ∧
    Sizes.layout z ⦃ ℓ => ℓ.blocks.val = Z.series * Z.blocks ∧ ℓ.attempts.val = Z.attempts ⦄ ∧
    Sizes.roots z d ⦃ n => n.val = Z.rootsLength Γ ∧ n.val < 2 ^ 30 ⦄ ∧ Sizes.proof z d ⦃ n => n.val = Z.proofLength Γ ∧ n.val < 2 ^ 16 ⦄ ∧
    Sizes.deposits z ⦃ n => n.val = Z.deposits Γ ∧ n.val < 2 ^ 40 ⦄ := by
  have m := hw.max
  have t := row_facts hd
  obtain ⟨z0, z1, z2, z3, z4, z5, f⟩ := id hz
  obtain ⟨-, -, -, b, -⟩ := f.bounds
  have s := f.1
  refine ⟨?_, spec_mono (shown_eq hz) fun _ h => h.1, places_eq hw hz, spec_mono (of_series_eq hw hd hz) fun _ h => h.1, depth_eq hw hz,
    layout_eq hw hz, ?_, ?_, ?_⟩
  · have a : fold.POINTS.val = 30 := by simp [fold.POINTS]
    have c : fold.SECOND.val = 11 := by simp [fold.SECOND]
    unfold Sizes.folds Form.folds
    rw [z0]
    cases Z.coin <;> simp only [Bool.false_eq_true, if_false, if_true]
    · simp [params.FOLD]
    · step as ⟨i, hi⟩
      omega
  · unfold Sizes.roots Form.rootsLength
    step with kappa_len_eq hw hd as ⟨i, hi, li⟩
    step as ⟨j, hj⟩
    step as ⟨k, hk⟩
    omega
  · obtain ⟨a, ea, ha⟩ := spec_imp_exists sizes_eq
    have w := entry_widths hd ha
    have := entry_sum hd
    unfold Sizes.proof Form.proofLength
    simp only [ea, lift, bind_tc_ok]
    step with depth_eq hw hz as ⟨i, hi, li⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with masked_len_spec hw a.to_slice d.extra (by simp) (by unfold Narrow; rw [w]; exact entry_narrow hd) as ⟨i3, h3⟩
    rw [w] at h3
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step with shown_eq hz as ⟨i6, h6, l6⟩
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    omega
  · have k : params.KAPPA.val = 128 := by simp [params.KAPPA]
    unfold Sizes.deposits Form.deposits
    rw [← z2, ← z3] at b
    step with of_series_eq hw hd hz as ⟨i, hi, li⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨i3, h3⟩
    rw [k] at h3
    step as ⟨i4, h4⟩
    step as ⟨i5, h5⟩
    step as ⟨i6, h6⟩
    have : z.series.val * i6.val ≤ 2 ^ 16 * 2 ^ 17 := Nat.mul_le_mul (by omega) (by omega)
    step as ⟨i7, h7⟩
    step as ⟨i8, h8⟩
    step as ⟨i9, h9⟩
    refine ⟨?_, by omega⟩
    rw [h9, h8, h7, h6, h5, h4, h3, h2, h1, hi, z1, z2, z3, z5]
theorem coin_rounds_eq : Sizes.coin_rounds z d ⦃ n => n.val = Z.coinRounds Γ ∧ n.val ≤ 37 ⦄ := by
  have m := hw.max
  have hd' : Eng.OnRow d Γ.row := ⟨⟨hd.1.active, hd.1.nE, hd.1.far, .inl hd.1.T⟩, hd.2⟩
  have hn : 0 < Z.count ∧ Z.count ≤ 2 ^ 16 := hz.2.2.2.2.2.2.2.2.2.2
  obtain ⟨-, l10, -⟩ := Rl.plan hd' hn
  unfold Sizes.coin_rounds Form.coinRounds
  step with layout_eq hw hz as ⟨ℓ, l1, l2⟩
  step with Rl.levels_spec hd' hn (show ℓ.blocks.val * ℓ.attempts.val = Z.count by rw [l1, l2]; rfl) as ⟨v, hv⟩
  have vl : v.val.length = Engine.levels (Rig.batch Γ Z.count) := by simpa using congrArg List.length hv
  step as ⟨i, hi⟩
  simp only [alloc.vec.Vec.len_val, alloc.vec.Vec.length] at hi
  omega
theorem rounds_spec : Sizes.rounds z d ⦃ n => n.val = Z.rounds Γ ∧ n.val < 64 ⦄ ∧ ∀ r : Usize, 1 ≤ r.val →
    Sizes.of_coins z d r ⦃ a b => (a.val, b.val) = Z.ofCoins Γ r.val ∧ a.val < 2 ^ 30 ⦄ ∧ Sizes.of_powers z r ⦃ a b => (a.val, b.val) = Z.ofPowers Γ r.val ∧ a.val < 2 ^ 30 ⦄ := by
  have m := hw.max
  have t := row_facts hd
  have hd' : Eng.OnRow d Γ.row := ⟨⟨hd.1.active, hd.1.nE, hd.1.far, .inl hd.1.T⟩, hd.2⟩
  have hn : 0 < Z.count ∧ Z.count ≤ 2 ^ 16 := hz.2.2.2.2.2.2.2.2.2.2
  obtain ⟨z0, z1, -, -, z4, -, s, -⟩ := id hz
  have top : powers.TOP.val = 30 := by simp [powers.TOP]
  have R : powers.ROUNDS = ok 32#usize := by
    have : powers.ROUNDS ⦃ n => n.val = 32 ⦄ := by unfold powers.ROUNDS; step as ⟨n, h⟩; omega
    obtain ⟨y, e, h⟩ := spec_imp_exists this
    rw [e]; congr 1; exact UScalar.eq_of_val_eq (by simpa using h)
  have gt (r : Usize) : powers.got z.series r ⦃ x => x.val = got Z.series r.val ∧ x.val < 2 ^ 30 ⦄ := by
    unfold powers.got got
    split
    · step as ⟨x, hx⟩
      rw [if_pos (by scalar_tac)]; omega
    · rw [if_neg (by scalar_tac)]; simp
  refine ⟨?_, fun r hr => ⟨?_, ?_⟩⟩
  · unfold Sizes.rounds Form.rounds
    step with coin_rounds_eq hw hd hz as ⟨c, hc, lc⟩
    rw [z0]
    cases Z.coin <;> simp only [Bool.false_eq_true, if_false, if_true, R, bind_tc_ok]
    · exact (spec_ok _).2 ⟨hc, by omega⟩
    · split <;> refine (spec_ok _).2 ⟨?_, by scalar_tac⟩ <;> scalar_tac
  · unfold Sizes.of_coins Form.ofCoins
    step with coin_rounds_eq hw hd hz as ⟨c, hc, lc⟩
    split
    · step with layout_eq hw hz as ⟨ℓ, l1, l2⟩
      step with Rl.message_bits_spec hd' hn (show ℓ.blocks.val * ℓ.attempts.val = Z.count by rw [l1, l2]; rfl) r hr as ⟨x, hx, lx⟩
      step as ⟨y, hy⟩
      rw [if_pos (by scalar_tac), ← hx]
      have : y.val = (x.val + 7) / 8 := by simpa using hy
      exact ⟨by rw [this], by omega⟩
    · rw [if_neg (show ¬ r.val < Z.coinRounds Γ by scalar_tac)]
      split
      · step as ⟨x, hx, _⟩
        step as ⟨y, hy⟩
        rw [if_pos (by scalar_tac), ← z4]
        exact ⟨by rw [hy, hx]; rfl, by omega⟩
      · rw [if_neg (by scalar_tac)]; simp
  · unfold Sizes.of_powers Form.ofPowers
    rw [z0]
    cases Z.coin <;> simp only [Bool.false_eq_true, if_false, if_true, R, bind_tc_ok, false_and, true_and]
    · simp
    split
    · have st : powers.sent z.holders z.series r ⦃ x => x.val = sent Γ.row.T Z.series r.val ∧ x.val < 2 ^ 30 ⦄ := by
        unfold powers.sent sent
        simp only [R, bind_tc_ok]
        split
        · step as ⟨x, hx, _⟩
          step as ⟨y, hy⟩
          rw [if_pos (by scalar_tac)]; omega
        · rw [if_neg (by scalar_tac)]; exact gt r
      step with st as ⟨x, hx, lx⟩
      step with gt r as ⟨y, hy, _⟩
      rw [if_pos (by scalar_tac)]
      exact ⟨by rw [hx, hy], lx⟩
    · rw [if_neg (by scalar_tac)]; simp

end Refine.PingoHelped.Ahead
