import SeedEngine.Specified.Witness.RealSalts
/-! # The engine as specified: fresh bytes that repeat

If the fresh bytes of a salt have one value, two draws give one salt, with no call of the hash by the environment. -/
noncomputable section
namespace SeedEngine.Specified.Witness
open Finset Function Classical Common Setting Streaming
open scoped ENNReal
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 600

section General
variable {G : Setting} [G.Chosen] {Y : Hashing G} {S : Streaming Y} (X : G.Profile) (I : Intake G) (C : Finset G.Sets) (F : S.short.Fn)
  (z : Y.Beside) (k : S.short.Named) (i : G.H)

/-- Party i draws twice. The event: both draws give one salt. -/
def realTwice : S.Holder Prop := do
  let _ ← call (R := Act.Ans) (.fix k)
  let s : Option G.Dg ← call (R := Act.Ans) (.draw i z)
  let s' : Option G.Dg ← call (R := Act.Ans) (.draw i z)
  pure (∃ a, s = some a ∧ s' = some a)

theorem realTwice_keeps : Keeps (realTwice z k i) ⟨0, 0, 2, 0, 0⟩ 0 0 := by
  refine ⟨⟨?_, ?_, ?_, ?_, fun _ _ _ => ?_⟩, ?_, ?_⟩
  on_goal 5 => exact (card_eq_zero.2 (by simp [Act.taken])).le
  all_goals refine ⟨?_, fun _ => ⟨?_, fun _ => ⟨?_, fun _ => trivial⟩⟩⟩ <;> simp [Act.mark, Act.hashes, Act.reads]

theorem realTwice_sure [Subsingleton Y.Fresh] (hi : i ∉ G.corrupt) (T : Finset G.KeyName) :
    keyed X I C F T (realTwice z k i) True = 1 := by
  rw [keyed, ← mean_ind_true, mean_bind]
  refine (mean_congr _ fun κ _ => ?_).trans (mean_const _ _)
  rw [mean_bind]
  refine (mean_congr _ fun r _ => ?_).trans (mean_const _ _)
  rw [mean_ind_true]
  have (c : Y.Raw) : Nonempty (Y.Ans c) := by cases c <;> infer_instance
  refine real_sure Y.law fun f => ?_
  simp only [realFixed, exposed, realTwice, serve_seq, serve_call, serve_pure, opened, salted, via_bind, via_call, via_pure,
    Keyed.answering, map_bind, map_pure, pure_bind, hi, Option.isSome_some, not_false_eq_true, and_self, if_true,
    via_sample, bind_assoc]
  intro b b'
  obtain rfl : b = b' := Subsingleton.elim _ _
  exact ⟨_, rfl, rfl⟩

theorem realTwice_rare (M : G.Program → G.Matching) :
    ideal X I C F M (realTwice z k i) True ≤ (Fintype.card G.Dg : ℝ≥0∞)⁻¹ := by
  rw [ideal, ← mean_ind_true, mean_bind]
  refine mean_le _ fun τ _ => ?_
  rw [mean_bind]
  refine mean_le _ fun g _ => ?_
  rw [Env.mean_law]
  refine mean_le _ fun u _ => ?_
  rw [simulated, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve]
  simp only [realTwice, mean_lawWith_call_seq, mean_lawWith_pure]
  refine mean_le _ fun _ _ => mean_le _ fun w _ => ?_
  obtain ⟨_ | a, w⟩ := w
  · exact (mean_le _ fun _ _ => (ind_neg nofun).le).trans zero_le
  refine le_trans (mean_mono _ fun s _ => ind_mono (p' := s.1 = some a) fun ⟨_, e, e'⟩ => e'.trans e.symm) ?_
  simp only [under, simulator, inward, intake, desk, front, serve_map, serve_call, via_map, via_call, mean_map, mean_lawWith_map,
    lawWith_call, keeps, func, user]
  split_ifs
  · simp only [mean_lawWith_map, mean_lawWith_sample, Option.some.injEq]
    exact ((mean_ind_eq _ _).trans (unif_apply _)).le
  · rw [mean_lawWith_pure, ind_neg nofun]
    exact zero_le
end General

/-- **Control: fresh bytes must not repeat.** In the setting of `realFresh_control` two draws give one salt surely in the real world, and with chance
at most `2⁻⁵¹²` in the ideal world. The environment makes no call of the hash, and the price without the term for fresh bytes is under `2⁻⁵⁰⁰`. -/
theorem realRepeat_control (I : Intake realG) (F : (realBare (realOneByte realG)).short.Fn) (k) :
    let A : (realBare (realOneByte realG)).Holder Prop := realTwice () k 1
    Keeps A ⟨0, 0, 2, 0, 0⟩ 0 0 ∧ keyed realX I {realG.plus} F (hiddenKeys {realG.plus}) A True = 1 ∧
      ideal realX I {realG.plus} F (fun _ => ⟨0, fun _ => (), 0, 0⟩) A True ≤ 1 / 2 ^ 512 ∧
      price (realOneByte realG) realX realZero ⟨0, 0, 2, 0, 0⟩ 0 0 -
        (2 : ℕ) * ((0 : ℕ) + (2 : ℕ)) / Fintype.card (realOneByte realG).Fresh < 1 / 2 ^ 500 := by
  have : Subsingleton (realOneByte realG).Fresh := inferInstanceAs (Subsingleton Unit)
  have s := (realThree.setting_sizes (realNames RealTail)).2.2.2.1
  refine ⟨realTwice_keeps .., realTwice_sure _ _ _ _ _ _ _ (by decide) _, (realTwice_rare ..).trans_eq ?_, ?_⟩
  · rw [s, one_div, Nat.cast_pow, Nat.cast_ofNat]
  · simp only [price, bound, readCost, realZero, Counts.all, Counts.calls, s, Nat.cast_zero, zero_mul, mul_zero, add_zero, zero_add,
      zero_div]
    push_cast
    norm_num

end SeedEngine.Specified.Witness
