import RimeEarned.Witness.Claims
/-! # The count is reached, and it is passed without a rule -/
noncomputable section
namespace RimeEarned.Wit
open Classical Finset Function Relation

theorem reached : Reached := by
  refine ⟨fun K pr hD hC n => ?_, fun x hx => ?_⟩
  · suffices h : ∃ w : Credit.World Unit Unit, ReflTransGen (Credit.Step K pr) ⟨0, 0, 0, 0⟩ w ∧ w.att () = n * K ∧ w.copies () = 0 ∧
        w.res () = n * K / pr.D ∧ w.credit ((), ()) = n * K % pr.D from h.imp fun _ h => ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1⟩
    induction n with
    | zero => exact ⟨_, .refl, by simp⟩
    | succ n ih =>
      obtain ⟨w, r, a, c, s, k⟩ := ih
      have lt := Nat.mod_lt (n * K) hD
      have e : min pr.C (n * K % pr.D + K) = n * K % pr.D + K := min_eq_right (by omega)
      refine ⟨_, (r.tail (.open w () ())).tail (.respond _ () () ((n * K % pr.D + K) / pr.D) ?_), ?_, c, ?_, ?_⟩
      · simp only [update_self, k, e]; exact Nat.div_mul_le_self ..
      · simp only [update_self, a, Nat.add_mul, Nat.one_mul]
      · simp only [update_self, s, Nat.add_mul, Nat.one_mul]
        conv_rhs => rw [← Nat.div_add_mod (n * K) pr.D, Nat.add_assoc, Nat.mul_add_div hD]
      · simp only [update_self, k, e, Nat.add_mul, Nat.one_mul]
        rw [Nat.mul_comm _ pr.D, ← Nat.mod_def, Nat.mod_add_mod]
  · have : 1 ≤ x.2 ∧ x.1 + x.2 ≤ 16 * x.2 + 1 ∧ max x.1 (4 * x.2) ≤ 16 * x.2 := by revert x; decide
    exact ⟨this.1, this.2.1, this.2.2, .inl ⟨this.1, by simp [price]⟩⟩

theorem passed : Passed := by
  have three (r : Rule) (k u : Bool) : ∃ w, ReflTransGen (fun a b => Credit.Step 9 (price 19) a b ∨ Slip r a b) ⟨0, 0, 0, 0⟩ w ∧
      w.credit (k, u) = 27 ∧ (∀ k', w.att k' = if k' = k then 27 else 0) ∧ w.res = 0 ∧ w.copies = 0 :=
    ⟨_, ((ReflTransGen.single (.inl (.open _ k u))).tail (.inl (.open _ k u))).tail (.inl (.open _ k u)), by simp [price],
      fun k' => by by_cases e : k' = k <;> simp [e], rfl, rfl⟩
  refine ⟨fun r => ?_, _, .single (.respond _ true true 1 le_rfl), true, by simp⟩
  obtain ⟨w, h, c, a, s, p⟩ := three r true true
  cases r
  · exact ⟨_, .single (.inr (.test _ true true)), true, by simp⟩
  · exact ⟨_, (h.tail (.inr (.key _ true false true))).tail (.inl (.respond _ false true 1 (by simp [c, price]))), false, by simp [a, s, p]⟩
  · exact ⟨_, ((h.tail (.inr (.load _ true true false))).tail (.inl (.respond _ true true 1 (by simp [c, price])))).tail
      (.inl (.respond _ true false 1 (by simp [c, price]))), true, by simp [a, s, p]⟩
  · exact ⟨_, h.tail (.inr (.act _ true true (by simp [c]))), true, by simp [a, s, p]⟩
  · exact ⟨_, ((h.tail (.inl (.respond _ true true 1 (by simp [c, price])))).tail (.inr (.refund _ true true (by simp [s])))).tail
      (.inl (.respond _ true true 1 (by simp [c, price]))), true, by simp [a, s, p]⟩
  · exact ⟨_, (ReflTransGen.single (.inr (.ceiling _ true true 323))).tail (.inl (.respond _ true true 17 (by simp [price]))), true, by simp⟩
  · exact ⟨_, (((ReflTransGen.single (.inr (.commit _ true true))).tail (.inr (.commit _ true true))).tail (.inr (.commit _ true true))).tail
      (.inl (.respond _ true true 1 (by simp [price]))), true, by simp⟩
end RimeEarned.Wit
