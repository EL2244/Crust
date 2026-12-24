import Refine.MoulinUnaided.Proof.Program.PlaceSquares
import Refine.MoulinBlock.Proof.Program.Rows
import Refine.MoulinLines.Proof.Layout
import Block.Joined.Proof.Placing.Rule
/-! # The counts of a block -/
noncomputable section
namespace Refine.MoulinBlock.Prog.Pl
open Refine.MoulinUnaided Refine.MoulinUnaided.Prog
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_mpc moulin_block Finset
open Classical _root_.Block.Joined.Layout _root_.Block.Joined.Placing
export Refine.MoulinUnaided.Prog.Pl (fits add_is mul_is sub_is div_is rem_is ceil_is to_u32 to_usize assert_ok of_eq ite_spec max32 slots_val
  masks_val push_is vec_at slice_at array_at vec_put clone_vec bang_push bang_set nats_len nats_at nats_of nats_push nats_congr
  nats_vec_at nats_slice_at Two twos twos_push twos_len Tk Tk.none Tk.congr Tk.lt room room_le room_succ three_each stacks_clone
  coordinates_val key_rows test_row_masks lt_succ_or Shown RunsAre step_cases same_place count_same)
variable {k : Kind}
theorem c_cases (k : Kind) : k.c = 2 ∨ k.c = 3 := by cases k <;> simp [Kind.c]
/-- The counts of a block. -/
theorem sizes (hk : k = .block) : k.stacks = 27 ∧ k.full = 20 ∧ k.copies = 150 ∧ k.twinsAt = 162 ∧ k.plainAt = 326 ∧ k.cts = 652 ∧
    k.tries = 238 ∧ k.rowed = 103084 ∧ k.gaps = 16724 ∧ k.covers = 6 ∧ k.c = 3 ∧ k.pairs.length = 725 ∧ k.blind = 670400 ∧
    k.spare = 11944 ∧ k.each = 1 ∧ k.twins = 82 ∧ k.plains = 2946 ∧ k.needs = 5413055 := by subst hk; decide +kernel
theorem lines_val : moulin_lines.layout.Profile.lines moulin_lines.profile.D18 ⦃ n => n.val = 670400 ⦄ :=
  MoulinLines.fits18.lines_spec MoulinLines.good18
theorem coordinates_spec : moulin_lines.layout.Profile.coordinates moulin_lines.profile.D18 ⦃ n => n.val = 670208 ⦄ :=
  MoulinLines.fits18.coordinates_spec MoulinLines.good18
theorem outer_val : moulin_lines.layout.Profile.outer moulin_lines.profile.D18 ⦃ n => n.val = 4953953 ⦄ :=
  MoulinLines.fits18.outer_spec MoulinLines.good18
theorem attempts_val : moulin_lines.profile.D18.attempts.val = 238 := MoulinLines.fits18.attempts
theorem attempt_signs : placement.ATTEMPT_SIGNS ⦃ n => n.val = 764 ⦄ := by
  unfold placement.ATTEMPT_SIGNS
  refine spec_bind (mul_is (n := 552) (by simp [global_simps]) (by decide)) fun a ha => ?_
  refine spec_bind (add_is (n := 676) (by rw [ha]; simp [global_simps]) (by decide)) fun b hb => ?_
  exact spec_bind (mul_is (n := 88) (by simp [global_simps]) (by decide)) fun c hc => add_is (by rw [hb, hc]) (by decide)
theorem noise_masks_val : gadgets.NOISE_MASKS.val = 1165 := by unfold gadgets.NOISE_MASKS; rfl
theorem unmet_val : placement.UNMET.val = U32.max := by unfold placement.UNMET; exact max32
theorem copyAt_some {a : ℕ} {x} (h : copyAt k a = some x) : (Mask.copy x.1 x.2.1 x.2.2).Uses k ∧
    16384 * (3 * x.1.val + x.2.2.val % 3) + (1363 * x.2.1.val + x.2.2.val / 3) = a := by
  unfold copyAt at h
  split_ifs at h with c
  cases h; exact c.choose_spec
theorem copyAt_eq (hk : k = .block) {γ : Fin 4} {σ : Fin 12} {x : Fin 2816} {a : ℕ}
    (e : 16384 * (3 * γ.val + x.val % 3) + (1363 * σ.val + x.val / 3) = a) : copyAt k a = some (γ, σ, x) := by
  obtain ⟨⟨g, s, y⟩, hy⟩ : ∃ y, copyAt k a = some y := ⟨_, dif_pos ⟨(γ, σ, x), hk, e⟩⟩
  have := at_injective (k := k) (s := .copy g s y) (s' := .copy γ σ x) ⟨hk, s.2, y.2, g.2⟩ ⟨hk, σ.2, x.2, γ.2⟩ (by
    have := (copyAt_some hy).2; simp only [Site.at] at this ⊢; omega)
  simp only [Site.copy.injEq] at this
  rw [hy, Fin.ext this.1, Fin.ext this.2.1, Fin.ext this.2.2]
theorem first_succ (k : Kind) (s : ℕ) : k.first (s + 1) = k.first s + (3 + k.width s) := by
  unfold Kind.first Kind.width
  split_ifs with h
  · rw [min_eq_left (by omega), min_eq_left (by omega), show s + 1 - (k.full + 1) = 0 by omega, show s - (k.full + 1) = 0 by omega]; ring
  · rw [min_eq_right (by omega), min_eq_right (by omega), show s + 1 - (k.full + 1) = s - (k.full + 1) + 1 by omega]; ring
theorem width_le (k : Kind) (s : ℕ) : 0 < k.width s ∧ k.width s ≤ 3 := by
  have := width_cases (k := k) s; have := c_cases k; omega
theorem first_le {s : ℕ} (hs : s < k.stacks) : k.first s + 3 + k.width s ≤ k.copies := by
  have := (first_facts hs (j := 2 + k.width s) (by omega)).1; omega
end Refine.MoulinBlock.Prog.Pl
