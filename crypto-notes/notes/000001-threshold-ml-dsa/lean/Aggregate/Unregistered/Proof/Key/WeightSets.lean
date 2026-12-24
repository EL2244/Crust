import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Unregistered.Statement.Key.WideDefs

namespace Aggregate.Circuit.Unregistered.Weight

def fresh : List ℕ → ℕ → Bool
  | [], _ => true
  | a :: l, m => !m.testBit a && fresh l (m ||| 2 ^ a)

theorem fresh_ok : ∀ (l : List ℕ) (m : ℕ), fresh l m = true → l.Nodup ∧ ∀ a ∈ l, m.testBit a = false
  | [], _, _ => by simp
  | a :: l, m, h => by
    simp only [fresh, Bool.and_eq_true, Bool.not_eq_true'] at h
    obtain ⟨hn, hm⟩ := fresh_ok l _ h.2
    refine ⟨List.nodup_cons.2 ⟨fun ha => ?_, hn⟩, fun b hb => ?_⟩
    · have := hm a ha
      simp [Nat.testBit_or] at this
    · rcases List.mem_cons.1 hb with rfl | hb
      · exact h.1
      · have := hm b hb
        rw [Nat.testBit_or, Bool.or_eq_false_iff] at this
        exact this.1

theorem pub_nodup : pubAt.Nodup := (fresh_ok pubAt 0 (by decide +kernel)).1

theorem pub_lt : ∀ a ∈ pubAt, a < 2 ^ 13 := fun a ha =>
  of_decide_eq_true (List.all_eq_true.1 (show pubAt.all (fun a => decide (a < 2 ^ 13)) = true by decide +kernel) a ha)

theorem copies_lt : ∀ p ∈ copies, p.1 < 2 ^ 13 ∧ p.2 < 2 ^ 13 := fun p hp =>
  of_decide_eq_true (List.all_eq_true.1
    (show copies.all (fun p => decide (p.1 < 2 ^ 13 ∧ p.2 < 2 ^ 13)) = true by decide +kernel) p hp)

end Aggregate.Circuit.Unregistered.Weight
