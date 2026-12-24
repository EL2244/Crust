import Refine.MoulinBlock.Proof.Engine.Params
import Refine.MoulinUnaided.Proof.Engine.OpenNew
/-! # src/engine/openings.rs in long sessions: small steps, masks and the test of own terms -/
noncomputable section
namespace Refine.MoulinBlock.Engine.Op
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset Common
open _root_.MoulinBlock.Engine Refine.MoulinBlock.Facts Refine.MoulinUnaided Refine.MoulinUnaided.Ring
open Refine.MoulinUnaided.Wire (Calls Stream purpose ascii Holding Ends check)
open _root_.Moulin (Fp)
open moulin_mpc.ring.prime (Modulus)
open engine.long.openings
export Refine.MoulinUnaided.Engine.Op (fits add_is mul_is sub_is div_is rem_is push_is of_eq ite_spec bang_push n_val base_val digits_val
  lanes_val radix_val radix_word part_mut vec_part_mut check_is bmod_val Bigs.set movedAt moved_eq dg dg_le dg_zero Digits third refl low25
  low40 bmod64 widen two_words wide_signed co_mul_one co_fold fold_sum parts_meet matVec_one nega_add_right nega_zero_left thirds_nega
  third_le co_uncell val_le cap_one cap_two abs_sum_le abs_co_le centred_le rows_congr Words.set q1 two bound_ok centred_q cells_loop
  Waiting Loaded mods Block Cut Owned mods_mul wrap_modEq forty wrap_add Upto' write_row uncell_le rem_le bmod128 exact128 widen64
  widen_word if_step if_skip ne_spec below_of signed_eq big_eq flat_at)
export Refine.MoulinUnaided.Ring (Ints Words)
export Moulin.Engine (co_neg co_fold_zero)

theorem limbs_val : LIMBS.val = 8 := by unfold LIMBS; rfl
theorem points_val : POINTS.val = 32 := by unfold POINTS; rfl
theorem group_val : GROUP.val = 8 := by unfold GROUP; rfl
theorem openings_val : OPENINGS ⦃ n => n.val = 24 ⦄ := by unfold OPENINGS; exact mul_is (by rw [digits_val, lanes_val]) (by decide)

/-! The calls that read no size of a session are those of shorter sessions. -/
variable [X : Ext]
theorem joined_same : engine.long.openings.joined = engine.openings.joined := by with_unfolding_all rfl
theorem masks_sum_same : masks_loop0 = engine.openings.masks_loop0 := by with_unfolding_all rfl
theorem masks_move_same : masks_loop1 = engine.openings.masks_loop1 := by with_unfolding_all rfl
theorem reflect_same : reflect = engine.openings.reflect := by with_unfolding_all rfl
theorem constants_same : constants = engine.openings.constants := by with_unfolding_all rfl
theorem thirds_same : thirds = engine.openings.thirds := by with_unfolding_all rfl
theorem load_same : load = engine.openings.load := by with_unfolding_all rfl
omit X in
theorem digits_same : digits = engine.openings.digits := by with_unfolding_all rfl
theorem joined_spec {l : Slice ring.int192.I192} {n : ℕ} {x : ℕ → ℤ} (h : Bigs l.val n x) :
    engine.long.openings.joined l ⦃ r => Word r ((∑ k ∈ range n, 45 ^ k * x k : ℤ) : Fp) ⦄ :=
  joined_same ▸ MoulinUnaided.Engine.Op.joined_spec h
theorem test_own_spec {iv own : Slice _} {x y} (hi : Bigs iv.val 24 x) (ho : Bigs own.val 24 y)
    (small : ∀ c < 24, |x c| < 2 ^ 170 ∧ |y c| < 2 ^ 170) : test_own iv own ⦃ r => Ends (fun _ _ => True) r
      (check .OwnTerms (∀ c < 24, Inner (9 * 2 ^ 152) (9 * 2 ^ 136) (x c + y c))) ⦄ := by
  unfold test_own
  refine spec_bind openings_val fun n hn => ?_
  refine spec_bind (Pₘ := fun o => Mask o (∃ c < 24, ¬ Inner (9 * 2 ^ 152) (9 * 2 ^ 136) (x c + y c))) ?_ fun o ho' => ?_
  · unfold test_own_loop
    refine index_loop _ (fun k (o : U64) => Mask o (∃ c < k, ¬ Inner (9 * 2 ^ 152) (9 * 2 ^ 136) (x c + y c))) _ _ _ _ (by simp)
      (Mask.zero.congr (by simp)) ?_ ?_
    · intro c it it' o hc e h
      rw [hn] at hc
      simp only [test_own_loop.body, e, bind_tc_ok, Std.lift]
      refine spec_bind (At.slice iv (hi.1 ▸ hc)) fun a ha => spec_bind (At.slice own (ho.1 ▸ hc)) fun b hb => ?_
      refine spec_bind (big_add _ _) fun s hs => spec_bind intervals.1 fun v hv => ?_
      have := small c hc
      have le := abs_add_le (x c) (y c)
      rw [ha, hb, hi.2 c hc, ho.2 c hc, wrap_eq (by omega)] at hs
      refine spec_bind (outside_spec hv (by norm_num) s (by rw [hs]; omega)) fun w hw => (spec_ok _).2 ⟨_, rfl, (h.or hw).congr ?_⟩
      rw [hs, Nat.exists_lt_succ_right]; norm_num
    · intro it it' o e h
      simp only [test_own_loop.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, hn ▸ h⟩
  · simp only [core.hint.black_box, ct.open, bind_tc_ok, check_is, check, decide_eq_true_eq, ho'.eq_zero]
    refine (spec_ok _).2 ?_
    push_neg
    split_ifs <;> trivial
theorem masks_spec {H : Calls} (hH : Serves H) (d : engine.sample.Draws) : masks d ⦃ r => let dk := bytes d.val
    let cu (l : Fin 3) (k : Fin 8) := MoulinUnaided.Engine.interval H dk (9 * 2 ^ 152) "lane-interval" 0 (8 * l + k)
    let ga (l : Fin 3) (k : Fin 8) := chain H dk 51 1642492255488433999629502841505270534891003 "lane" 0 (8 * l + k)
    Bigs r.1.val 24 (fun c => nth (nth cu (c / 8)) (c % 8)) ∧
      Bigs r.2.val 24 fun c => nth (nth (fun l => moved (cu l + ga l) 0) (c / 8)) (c % 8) ⦄ := by
  unfold masks
  refine spec_bind intervals.1 fun v hv => spec_bind openings_val fun n hn => ?_
  refine spec_bind (interval_spec hH (s := "lane-interval") (by rw [toStr_bytes _ (by decide)]; decide) 0#usize n (by simp) (by omega) hv
    (.inl rfl)) fun iv ⟨hi, hi'⟩ => spec_bind chains.2.2.1 fun c hc => spec_bind openings_val fun n' hn' => ?_
  refine spec_bind (MoulinUnaided.Engine.big_spec hH (s := "lane") (by rw [toStr_bytes _ (by decide)]; decide) 0#usize n' (by simp) (by omega) hc) fun lm hl => ?_
  refine spec_bind openings_val fun n'' hn'' => ?_
  rw [hn] at hi; rw [hn'] at hl
  have b (c : ℕ) := chain_le H (bytes d.val) 51 1642492255488433999629502841505270534891003 "lane" (0#usize).val c
  have t : (top 51 1642492255488433999629502841505270534891003 : ℤ) < 2 ^ 149 := by exact_mod_cast tops.2.2.1
  have small (c : ℕ) := (abs_add_le _ _).trans_lt ((add_lt_add_of_le_of_lt (hi' c) ((b c).trans_lt t)).trans
    (show _ < (2 : ℤ) ^ 160 by norm_num))
  rw [masks_sum_same, masks_move_same]
  refine spec_bind (MoulinUnaided.Engine.Op.masks_sum hi hl small hn'') fun lm1 h1 => spec_bind (MoulinUnaided.Engine.Op.masks_move h1 small) fun lm2 h2 =>
    (spec_ok _).2 ⟨⟨hi.1, fun c hc => (hi.2 c hc).trans ?_⟩, h2.1, fun c hc => (h2.2 c hc).trans (moved_eq _ _ hc)⟩
  dsimp only
  rw [nth, dif_pos (show c % 8 < 8 by omega), nth, dif_pos (show c / 8 < 3 by omega), Nat.div_add_mod]; rfl
end Refine.MoulinBlock.Engine.Op
