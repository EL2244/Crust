import Refine.Rime87.Proof.Accept.First
/-! # accept.rs: the table of thresholds -/
namespace Rime.Mldsa87.MaskedForm.Tie
open Aeneas Aeneas.Std Aeneas.Std.WP Result Finset Common Rust rime Rime.Mldsa87.MaskedForm.Tie.Kern Powers

/-- The words p hold the game's p before the turn j, which lies below 2^256. -/
def Powers.Holds (Z j : ℕ) (p : Array U64 5#usize) : Prop := (num 5 p : ℤ) = power Z j ∧ num 5 p < pl 4
theorem Powers.Holds.square {Z j : ℕ} {p : Array U64 5#usize} (h : Holds Z j p) : accept.wide_square p ⦃ Holds Z (j + 1) ⦄ :=
  spec_mono (wide_square_spec p h.2) fun r hr => by
    refine ⟨by rw [hr, power, ← h.1, pl_four]; simp, ?_⟩
    rw [hr]; exact Nat.div_lt_of_lt_mul (Nat.mul_lt_mul'' h.2 h.2)
theorem Powers.Holds.words {Z j : ℕ} {p : Array U64 5#usize} (h : Holds Z j p) :
    (wd p 3 : ℤ) = power Z j / 2 ^ 192 ∧ (((wd p 3 * 2 ^ 64 + wd p 2) / 2 ^ 32 : ℕ) : ℤ) = power Z j / 2 ^ 160 := by
  have e : num 5 p = num 2 p + 2 ^ 128 * wd p 2 + 2 ^ 192 * wd p 3 := by
    rw [← num_low p h.2, num_succ 3, num_succ 2]; norm_num [pl]
  have b : num 2 p < 2 ^ 128 := (num_lt p 2).trans_eq (by norm_num [pl])
  have := wd_lt p 2
  rw [← h.1]
  omega

theorem trials_spec (z : U64) (h0 : 2 ^ 30 ≤ z.val) (h1 : z.val < 2 ^ 60) : accept.trials z ⦃ t => TrialsAre t z.val ⦄ := by
  unfold accept.trials accept.trials_loop
  refine spec_bind (first_power_spec z 1#u64 h0 h1 (by simp)) fun p hp => ?_
  rw [show (1#u64).val * z.val = z.val by simp] at hp
  refine range_loop _ 64 (fun i (s : Array U64 5#usize × Array U64 64#usize) => Holds z.val i s.1 ∧
    ∀ j < i, ((s.2.val[j]!).val : ℤ) = power z.val j / 2 ^ 192) _ _ _ rfl (by simp) ⟨hp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨p, t⟩ hi e ⟨g1, g2⟩
    unfold accept.trials_loop.body
    dsimp only at g1 g2 ⊢; rw [e]; simp only [bind_tc_ok]
    step with index_wd as ⟨a, ha⟩
    step as ⟨t', ht⟩
    refine spec_bind g1.square fun p' hp' => (spec_ok _).2 ⟨_, rfl, hp', fun j hj => ?_⟩
    dsimp only
    rw [ht, get_set _ _ _ (by simpa using hi)]
    split_ifs with h
    · rw [h, ha, g1.words.1]
    · exact g2 j (by omega)
  · rintro it ⟨p, t⟩ e ⟨-, g2⟩
    unfold accept.trials_loop.body
    dsimp only at g2 ⊢; rw [e]; simp only [bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j => by rw [powers_getD _ _ _ _ j.isLt, g2 j j.isLt]⟩
end Rime.Mldsa87.MaskedForm.Tie
