import Graupel.Witness.Builds.Twin
import Graupel.Witness.Delivery.OnLuck
open Common.Hop
/-! # Graupel: with no noise on the lock, a lucky attempt opens -/
noncomputable section
namespace Graupel.Builds
open Classical Finset Function Common Common.Threshold Graupel.Control Graupel.Live Graupel.Luck.Some
open Graupel.Reuse (random_mono fixed_mono)
open scoped ENNReal
variable {E : Evaluator} (F : Primitives E) (f : Key → (x : PrfInput) → x.Ans) {msg : Bytes}

/-- The PRF f with no noise on the lock. -/
def quieted : Key → (x : PrfInput) → x.Ans := fun k x => match x with
  | .coins _ _ .lockNoise _ => fun _ => silent
  | x => f k x
theorem luck_le_opens (same : ∀ keys (s : State E) r x, (∀ v, x ≠ .values v) →
    (step s r x).via (primitives (withPrf F f) keys) = (step s r x).via (primitives (withPrf F (quieted f)) keys)) :
    luck (withPrf F f) 2 3 {2} pair {0} msg ≤ opens (withPrf F (quieted f)) msg := by
  have mean {α : Type} (g : (z : Oracle) → z.Ans) (p : Prog Oracle Oracle.Ans α) (k : α → Prog Oracle Oracle.Ans Prop) :
      fixed g (p >>= k) True = avg (fixed g p) fun a => fixed g (k a) True := by rw [Hop.fixed_bind]; exact PMF.bind_apply ..
  rw [luck_eq, opens_eq]
  refine (random_mono (p' := Live.opening (withPrf F f) 2 3 {2} pair {0} msg >>= fun y =>
    lucky (withPrf F f) 2 3 y.1 pair y.2.1 y.2.2 0) fun g => fixed_mono ?_).trans (random_mono fun g => ?_)
  · refine (sure_opening few many good (singleton_nonempty _) has).mono ?_
    rintro ⟨κ, r, w⟩ ⟨-, a, K, h⟩
    by_cases zero : Lucky (withPrf F f) g κ pair r w 0
    · rw [fixed_one ((sure_lucky κ pair r w 0).mono fun _ u => u.2 zero)]; exact PMF.coe_le_one ..
    refine (fixed_zero ((sure_some κ r w).mono fun _ u v => ?_)).trans_le zero_le
    obtain ⟨b, luck⟩ := u.1 v
    rcases h with failed | ⟨view, kept, told⟩
    · obtain ⟨_, -, _, -, _, _, _, live, -⟩ := luck
      obtain ⟨_, run, -⟩ := (live 0 first).2
      cases run.symm.trans (failed.2 0 first).2.1
    · by_cases e : b = 0
      · exact zero (e ▸ luck)
      · obtain ⟨_, pick, -⟩ := luck
        rw [told.out b (by simpa using e)] at pick
        cases pick
  rw [Live.opening, front, dealer, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, mean, mean]
  refine avg_le_avg fun κ _ => ?_
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, mean, mean]
  refine avg_le_avg fun a _ => ?_
  rw [LawfulMonad.bind_assoc, LawfulMonad.bind_assoc, mean, mean]
  refine avg_le_avg fun K _ => ?_
  rw [pure_bind, bind_map_left, bind_map_left, mean, mean]
  dsimp only
  rw [← firstRounds_carry F f 2 3 {2} fun j m => (good j m).2, ← firstRounds_carry F (quieted f) 2 3 {2} fun j m => (good j m).2]
  refine serve_twin same g _ (early_first ..) _ _ _ _ ⟨rfl, fun i hi m => ?_, by simp [Like, Dealt.start, sameEvent]⟩
    fun r s u ⟨states, _⟩ => ?_
  · simp only [Dealt.start, Log.Corrupt, List.mem_map, mem_toList] at m
    obtain ⟨j, m, e⟩ := m
    cases e
    exact hi m
  by_cases luck : Lucky (withPrf F f) g κ pair r s 0
  swap; · exact (fixed_zero ((sure_lucky κ pair r s 0).mono fun _ v w => luck (v.1 w))).trans_le zero_le
  rw [fixed_one ((sure_opensIn κ r u).mono fun _ v => v.2 ?_)]
  · exact PMF.coe_le_one ..
  obtain ⟨y, pick, v', value, kept, α, view, live, acc, quiet, -⟩ := luck
  obtain ⟨_, st, _⟩ := s; obtain ⟨_, st', _⟩ := u
  obtain rfl : st = st' := states
  refine ⟨y, pick, v', value, kept, α, view, live, acc, quiet.1, fun π _ => (sum_added_le ..).trans ?_⟩
  show ((#pair.signers : ℕ) : ℝ) / 2 ≤ 20
  rw [show #pair.signers = 2 by decide]; norm_num
end Graupel.Builds
