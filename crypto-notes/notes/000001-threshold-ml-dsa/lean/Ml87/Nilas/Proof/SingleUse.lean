import Ml87.Nilas.Statement.Rows
-- A copy of `Nilas.Proof.SingleUse` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # A nonce serves once -/
noncomputable section
namespace Nilas.Once
open Common ShortLived Classical Function
variable {Q α β : Type} {R : Q → Type}

theorem leaves_bind {E : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves E (f a)) : Leaves E (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw p k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_map {E : β → Prop} {f : α → β} {p : Prog Q R α} (h : Leaves (fun a => E (f a)) p) : Leaves E (f <$> p) := by
  induction p with
  | ret a => exact h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem leaves_mono {E E' : α → Prop} {p : Prog Q R α} (h : Leaves E p) (i : ∀ a, E a → E' a) : Leaves E' p := by
  induction p with
  | ret a => exact i a h
  | draw p k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)

variable {IK : Type} {P : Params} {a : Rho × Mat}
/-- How a step may change the nonces: not at all, a new one at the next number, a held one replaced, or one removed. -/
def Moved (r r' : Run IK P.b) : Prop := (r'.made = r.made ∧ r'.nonces = r.nonces) ∨
  (r'.made = r.made + 1 ∧ ∃ e, r'.nonces = update r.nonces r.made e) ∨
  (r'.made = r.made ∧ ∃ k e, r.nonces k ≠ none ∧ r'.nonces = update r.nonces k e)
theorem Moved.tidy {r r' : Run IK P.b} (h : Moved r r') (t : r.Tidy) : r'.Tidy := fun k hk => by
  rcases h with ⟨m, e⟩ | ⟨m, x, e⟩ | ⟨m, j, x, hj, e⟩ <;> rw [m] at hk <;> rw [e]
  · exact t k hk
  · rw [update_of_ne (by omega)]; exact t k (by omega)
  · rw [update_of_ne fun c : k = j => hj (c ▸ t k hk)]; exact t k hk
theorem Moved.used {r r' : Run IK P.b} (h : Moved r r') {k : ℕ} (u : r.Used k) : r'.Used k := by
  obtain ⟨u1, u2⟩ := u
  rcases h with ⟨m, e⟩ | ⟨m, x, e⟩ | ⟨m, j, x, hj, e⟩ <;> refine ⟨by omega, ?_⟩ <;> rw [e]
  · exact u2
  · rw [update_of_ne (by omega)]; exact u2
  · rw [update_of_ne fun c : k = j => hj (c ▸ u2)]; exact u2
theorem same (r : Run IK P.b) : Moved r r := .inl ⟨rfl, rfl⟩

/-- Answer leaves the run as it was and refuses, or removes the nonce that it holds. -/
theorem answer_leaves (k : ℕ) (ops : List Seed) (r : Run IK P.b) : Leaves (fun x => (x.2 = r ∧ ¬ x.1.isOk) ∨
    (x.2.made = r.made ∧ r.nonces k ≠ none ∧ x.2.nonces = update r.nonces k none)) (answer P a k ops r) := by
  unfold answer
  split
  · rename_i h
    split_ifs
    any_goals exact Or.inl ⟨rfl, Bool.false_ne_true⟩
    refine leaves_bind _ fun got => ?_
    split_ifs
    · exact Or.inr ⟨rfl, by simp [h], rfl⟩
    · refine leaves_bind _ fun x => ?_
      split_ifs <;> exact Or.inr ⟨rfl, by simp [h], rfl⟩
  · exact Or.inl ⟨rfl, Bool.false_ne_true⟩

theorem next_moved {r : Run IK P.b} {c} (h : Next P a r c) : Leaves (Moved r) c := by
  cases h with
  | «open» S ds salt sum terms =>
    refine leaves_map ?_
    unfold «open»
    split_ifs
    any_goals exact same r
    exact fun _ _ => Or.inl ⟨rfl, rfl⟩
  | finish ops =>
    refine leaves_map ?_
    unfold finish
    split
    · split_ifs
      · exact same r
      · refine leaves_bind _ fun got => ?_
        split_ifs
        · exact same r
        · exact Or.inl ⟨rfl, rfl⟩
    · exact same r
  | commit y op =>
    refine leaves_map ?_
    unfold commit
    split
    · split_ifs
      · exact fun _ => Or.inr (.inl ⟨rfl, _, rfl⟩)
      · exact same r
    · exact same r
  | reveal k salt ds sum ctx M =>
    refine leaves_map ?_
    unfold reveal
    split
    · rename_i h
      split_ifs
      any_goals exact same r
      exact leaves_bind _ fun _ => leaves_bind _ fun _ => Or.inr (.inr ⟨rfl, k, _, by simp [h], rfl⟩)
    · exact same r
  | answer k ops =>
    exact leaves_map (leaves_mono (answer_leaves k ops r) fun x hx => hx.elim (fun e => e.1 ▸ same r)
      fun e => .inr (.inr ⟨e.1, k, _, e.2.1, e.2.2⟩))

theorem singleUse : SingleUse := fun IK P a => by
  refine ⟨fun p L i s op _ _ _ _ => rfl, fun r => ⟨fun c hc => ⟨fun t => leaves_mono (next_moved hc) fun _ m => m.tidy t,
    fun k u => leaves_mono (next_moved hc) fun _ m => m.used u⟩, fun k ops => ⟨fun t => ?_, fun u => ?_⟩⟩⟩
  · refine leaves_mono (answer_leaves k ops r) fun x hx ok => hx.elim (fun e => absurd ok e.2) fun e => ⟨?_, ?_⟩
    · rw [e.1]; exact lt_of_not_ge fun c => e.2.1 (t k c)
    · rw [e.2.2, update_self]
  · unfold answer
    rw [u.2]
    split
    · rename_i h; cases h
    · rfl
end Nilas.Once
