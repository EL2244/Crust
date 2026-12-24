import Refine.SeedEngineFirm.Statement.Rest
import Refine.SeedEngine.Proof.Gr
/-! # Lifts on even squares -/
noncomputable section
namespace Refine.SeedEngineFirm.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust seed_engine
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Proof

namespace Rest
theorem even_word (x one : U64) (h : one = ~~~ 1#u64) : (x &&& one).val = x.val / 2 * 2 := by
  subst h
  have e : (~~~ 1#u64 : U64).val = 2 ^ 64 - 2 := by decide
  have b : x.val < 2 ^ 64 := by scalar_tac
  rw [UScalar.val_and, e]
  refine Nat.eq_of_testBit_eq fun i => ?_
  rw [Nat.testBit_and, show 2 ^ 64 - 2 = 2 * (2 ^ 63 - 1) by norm_num, mul_comm (x.val / 2)]
  rcases i with _ | i
  · simp [Nat.testBit_zero]
  · simp only [Nat.testBit_succ, Nat.mul_div_cancel_left _ (show 0 < 2 by norm_num), Nat.testBit_two_pow_sub_one]
    by_cases c : i < 63
    · simp [c]
    · have : x.val / 2 < 2 ^ i := lt_of_lt_of_le (show x.val / 2 < 2 ^ 63 by omega) (Nat.pow_le_pow_right (by norm_num) (by omega))
      simp [c, Nat.testBit_lt_two_pow this]

theorem even_loop (v : alloc.vec.Vec U64) : lifts.add_even_loop ⟨0#usize, v.len⟩ v ⦃ r => r.val.length = v.val.length ∧
    ∀ j < v.val.length, (nats r.val)[j]! = (nats v.val)[j]! / 2 * 2 ⦄ := by
  unfold lifts.add_even_loop
  refine index_loop _ (fun k (y : alloc.vec.Vec U64) => y.val.length = v.val.length ∧
    ∀ j < v.val.length, (y.val[j]!).val = if j < k then (v.val[j]!).val / 2 * 2 else (v.val[j]!).val) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' y hi nx ⟨l, p⟩
    have hi : i.val < v.val.length := by simpa using hi
    simp only [lifts.add_even_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, lift]
    step as ⟨a, back, ha, hb⟩
    refine ⟨_, rfl, by simp [hb, l], fun j hj => ?_⟩
    by_cases c : j = i.val
    · subst c
      have := p _ hj
      simp only [lt_irrefl, if_false] at this
      simp only [hb, alloc.vec.Vec.set_val_eq, Nat.lt_succ_self, if_true]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_self (by omega), Option.getD_some, even_word _ _ rfl, ha, ← this]
      simp [l, hj]
    · simp only [hb, alloc.vec.Vec.set_val_eq]
      rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, p j hj]
      split <;> split <;> first | rfl | omega
  · rintro it it' y nx ⟨l, p⟩
    simp only [lifts.add_even_loop.body, nx, bind_tc_ok, Std.uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, l, fun j hj => by
      have := p j hj
      rw [if_pos (by simpa using hj)] at this
      simpa [nats, l, hj] using this⟩
end Rest

theorem evenLifts : EvenLifts := fun m hm into rho squares kept weight h0 hi hr hk => by
  unfold lifts.add_even
  obtain ⟨v, e, hv⟩ := spec_imp_exists (alloc.slice.Slice.to_vec_spec core.clone.CloneU64 squares fun _ _ => rfl)
  have ev : v.val = squares.val := by rw [hv]; rfl
  simp only [e, bind_tc_ok]
  refine spec_bind (Rest.even_loop v) fun w ⟨l, p⟩ => ?_
  rw [ev] at l p
  have d : w.deref.val = w.val := by simp
  refine spec_bind (SeedEngine.Proof.Gr.lifts_holds.2 m hm into rho w.deref kept weight (by rw [d, l]; exact h0) (by rw [d, l]; exact hi) (by rw [d, l]; exact hr)
    (by rw [d, l]; exact hk)) fun ⟨r, out⟩ h => ?_
  have odd : ¬ ∃ θ ∈ nats w.deref.val, Odd θ := by
    rintro ⟨θ, hθ, o⟩
    obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hθ
    have hj' : j < squares.val.length := by simpa [d, l] using hj
    have := p j hj'
    rw [← d, getElem!_pos _ j hj] at this
    rw [this] at o
    exact absurd o (by simp)
  simp only [d, l] at h odd
  replace h := (if_neg odd).mp h
  obtain ⟨rfl, a, b⟩ := h
  show (do let b ← core.result.Result.is_ok (.Ok ()); massert (b = true); ok out) ⦃ _ ⦄
  simp only [core.result.Result.is_ok, bind_tc_ok, massert, if_true, spec_ok]
  exact ⟨a, fun n h1 h2 i hi => by rw [b n h1 h2 i hi, p i hi]⟩

end Refine.SeedEngineFirm.Proof
