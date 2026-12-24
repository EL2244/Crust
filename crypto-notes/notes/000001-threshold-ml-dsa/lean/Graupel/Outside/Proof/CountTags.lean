import Graupel.Outside.Proof.CountBase
/-! The calls of the reduction to the PRF under the keys for tags -/
noncomputable section
namespace Graupel.Outside
open Classical Finset Common Common.Hop Counts
theorem tagCalls : TagCalls := fun S tag pair bad C X n t h => by
  have run (o : TagInput S → Bool) (a : ℕ) (ho : ∀ e i s, pair e i → e ∉ bad ∧ i ∉ C → (o (e, i, s)).toNat ≤ a) :
      Law.Calls o (toTagPrf bad C tag pair X) (128 * a * n + a * t) := by
    have value {e i s} (p : pair e i) {y : Key} : Law.Calls (Sum.elim o fun _ => false)
        (if e ∉ bad ∧ i ∉ C then call (Sum.inl (e, i, s)) else pure y : Prog (TagInput S ⊕ G) (Two (fun _ => Key) G.Ans) Key) a := by
      split_ifs with u
      exacts [calls_call _ (ho e i s p u), trivial]
    refine Counts.calls_map _ (calls_keeps _ (calls_le (calls_via_zero _ (fun _ => by exact calls_call _ le_rfl) 0) (fun d =>
      calls_add (n := 0) (calls_sample _) fun v => calls_add (m := 0) (calls_serve_three (c₃ := fun _ => false) (k₁ := 128 * a) (k₂ := a)
        (k₃ := 0) (m₃ := 0) (fun c b => Counts.calls_map _ ?_) (h _).1 (h _).2 (calls_none _ (fun _ => rfl) 0) _) fun _ => by exact trivial) (by omega)) _)
    rcases c with z | ⟨e, s⟩ | ⟨e, i, s, w⟩
    · exact calls_call _ (Nat.zero_le _)
    · refine Law.calls_mono (calls_each (n := a) fun i => ?_) (by simp [Vouchers.Use.isVouch])
      by_cases p : pair e i
      · rw [if_pos p]; exact Counts.calls_map _ (value p)
      · rw [if_neg p]; trivial
    · refine Law.calls_mono (n := a) ?_ (by simp [Vouchers.Use.isTest])
      by_cases p : pair e i
      · simp only [if_pos p]; exact Counts.calls_map _ (value p)
      · simp only [if_neg p]; trivial
  exact ⟨by simpa using run _ 1 fun _ _ _ _ _ => le_rfl, by simpa using run _ 0 fun e i s p u => by simp [p, u.1, u.2]⟩
end Graupel.Outside
