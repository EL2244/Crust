import Ml87.Nilas.Statement.Blame
import Ml87.Nilas.Proof.SingleUse
-- A copy of `Nilas.Proof.BlameKeeps` at the constants of ML-DSA-87, cut to what `Ml87.Main` uses.
/-! # What the steps of a run keep -/
noncomputable section
namespace Nilas
open Common ShortLived Classical Finset Function Once
variable {IK : Type} {P : Params} {a : Rho × Mat}

/-- The numbers of the bound nonces. -/
def boundSet {b : ℕ} (made : ℕ) (nonces : ℕ → Option (Nonce b)) : Finset ℕ :=
  {n ∈ range made | ∃ e ∈ nonces n, e.bound.isSome}
theorem boundSet_new {b : ℕ} (made : ℕ) (nonces : ℕ → Option (Nonce b)) (e : Nonce b) (he : e.bound = none) :
    boundSet (made + 1) (update nonces made (some e)) = boundSet made nonces := by
  ext n
  simp only [boundSet, mem_filter, mem_range]
  by_cases h : n = made
  · subst h; simp [he]
  · rw [update_of_ne h]; exact and_congr_left fun _ => by omega
theorem boundSet_set {b : ℕ} (made n : ℕ) (nonces : ℕ → Option (Nonce b)) (e : Option (Nonce b)) :
    #(boundSet made (update nonces n e)) ≤ #(boundSet made nonces) + 1 := by
  refine le_trans (card_le_card fun m hm => ?_) (card_insert_le n _)
  by_cases h : m = n
  · exact h ▸ mem_insert_self ..
  · simp only [boundSet, mem_filter, update_of_ne h] at hm
    exact mem_insert_of_mem (mem_filter.2 hm)
theorem boundSet_drop {b : ℕ} {made n : ℕ} {nonces : ℕ → Option (Nonce b)} (h : n ∈ boundSet made nonces) :
    #(boundSet made (update nonces n none)) + 1 ≤ #(boundSet made nonces) := by
  rw [← card_erase_add_one h]
  refine Nat.add_le_add_right (card_le_card fun m hm => ?_) 1
  by_cases h' : m = n
  · subst h'; simp [boundSet] at hm
  · simp only [boundSet, mem_filter, update_of_ne h'] at hm
    exact mem_erase.2 ⟨h', mem_filter.2 hm⟩
theorem mem_boundSet {r : Run IK P.b} (t : r.Tidy) {n : ℕ} {e : Nonce P.b} (he : r.nonces n = some e) (hb : e.bound.isSome) :
    n ∈ boundSet r.made r.nonces :=
  mem_filter.2 ⟨mem_range.2 (lt_of_not_ge fun c => by rw [t n c] at he; cases he), e, he, hb⟩

/-- What each step keeps beside tidiness. -/
def Kept (P : Params) (r r' : Run IK P.b) : Prop :=
  (r.Sound P → r'.answered + #(boundSet r'.made r'.nonces) ≤ r'.count ∧ ∀ ζ, r'.ledger ζ ≤ P.B * 2 ^ 32) ∧
  (∀ O k i s, Holds O k i s r → Holds O k i s r') ∧ ∀ ζ, r.ledger ζ ≤ r'.ledger ζ
theorem Kept.refl (r : Run IK P.b) : Kept P r r := ⟨fun h => h.2, fun _ _ _ _ h => h, fun _ => le_rfl⟩

theorem next_kept {r : Run IK P.b} {c} (h : Next P a r c) : Leaves (Kept P r) c := by
  cases h with
  | «open» S ds salt sum terms =>
    refine leaves_map ?_
    unfold «open»
    split_ifs with h
    any_goals exact Kept.refl r
    exact fun _ _ => ⟨fun s => s.2, fun _ _ _ _ ⟨_, _, _, o, ho, _⟩ => absurd (Option.isSome_of_mem ho) h, fun _ => le_rfl⟩
  | finish ops =>
    refine leaves_map ?_
    unfold finish
    split
    · rename_i hk
      split_ifs
      · exact Kept.refl r
      · refine leaves_bind _ fun got => ?_
        split_ifs
        · exact Kept.refl r
        · exact ⟨fun s => s.2, fun _ _ _ _ x => absurd (x.2.2.1.symm.trans hk) (Option.some_ne_none _), fun _ => le_rfl⟩
    · exact Kept.refl r
  | commit y op =>
    refine leaves_map ?_
    unfold commit
    split
    · split_ifs
      · exact fun _ => ⟨fun s => ⟨by dsimp only; rw [boundSet_new _ _ _ rfl]; exact s.2.1, s.2.2⟩, fun _ _ _ _ x => x,
          fun _ => le_rfl⟩
      · exact Kept.refl r
    · exact Kept.refl r
  | reveal k salt ds sum ctx M =>
    refine leaves_map ?_
    unfold reveal
    split
    · split_ifs
      any_goals exact Kept.refl r
      refine leaves_bind _ fun _ => leaves_bind _ fun _ => ⟨fun s => ⟨?_, s.2.2⟩, fun _ _ _ _ x => x, fun _ => le_rfl⟩
      exact (Nat.add_le_add_left (boundSet_set ..) _).trans (Nat.succ_le_succ s.2.1)
    · exact Kept.refl r
  | answer k ops =>
    refine leaves_map ?_
    unfold answer
    split
    · rename_i he
      have drop : r.Sound P → r.answered + 1 + #(boundSet r.made (update r.nonces k none)) ≤ r.count := fun s => by
        have h1 := boundSet_drop (mem_boundSet s.1 he rfl)
        have h2 : r.answered + #(boundSet r.made r.nonces) ≤ r.count := s.2.1
        omega
      have keep (l : List (Nonce P.b)) : Kept P r { r with nonces := update r.nonces k none, spent := l } :=
        ⟨fun s => ⟨le_trans (Nat.add_le_add_right (Nat.le_succ _) _) (drop s), s.2.2⟩, fun _ _ _ _ x => x, fun _ => le_rfl⟩
      split_ifs
      any_goals exact Kept.refl r
      refine leaves_bind _ fun got => ?_
      split_ifs
      · exact keep _
      · refine leaves_bind _ fun x => ?_
        split_ifs with hf
        · exact ⟨fun s => ⟨drop s, fun ζ => le_trans (Nat.add_le_add_right (Nat.le_add_right ..) _) (hf ζ)⟩,
            fun _ _ _ _ x => x, fun _ => Nat.le_add_right ..⟩
        · exact keep _
    · exact Kept.refl r

theorem leaves_and {Q α : Type} {R : Q → Type} {E E' : α → Prop} {p : Prog Q R α} (h : Leaves E p) (h' : Leaves E' p) :
    Leaves (fun x => E x ∧ E' x) p := by
  induction p with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun b => ih b (h b) (h' b)

theorem stepsKeep : StepsKeep := by
  intro IK P a
  refine ⟨fun p L i s op _ _ => ⟨fun _ _ => rfl, by simp, fun _ => Nat.zero_le _⟩, fun r => ?_⟩
  have same : r.SameKey r := ⟨rfl, rfl, rfl, rfl, rfl⟩
  refine ⟨fun c hc => ?_, fun s n e he hb => ?_, fun S ds salt sum terms => ?_, fun ops => ?_, fun y op => ?_,
    fun m salt ds sum ctx M => ?_, fun m ops => ?_⟩
  · exact leaves_mono (leaves_and (next_moved hc) (next_kept hc)) fun r' h =>
      ⟨fun s => ⟨h.1.tidy s.1, h.2.1 s⟩, h.2.2⟩
  · have h1 := card_pos.2 ⟨n, mem_boundSet s.1 he hb⟩
    have h2 : r.answered + #(boundSet r.made r.nonces) ≤ r.count := s.2.1
    omega
  · unfold «open»
    split_ifs with h
    any_goals exact And.intro (fun _ => rfl) (And.intro (fun _ => Bool.false_ne_true) rfl)
    exact fun _ _ => ⟨fun x => absurd rfl x, fun x => absurd x h, rfl⟩
  · unfold finish
    split
    · split_ifs
      · exact ⟨fun _ => rfl, rfl⟩
      · refine leaves_bind _ fun got => ?_
        split_ifs
        · exact ⟨fun _ => rfl, rfl⟩
        · exact ⟨fun x => absurd rfl x, rfl⟩
    · exact ⟨fun _ => rfl, rfl⟩
  · unfold commit
    split
    · split_ifs
      · exact fun _ => ⟨same, fun n hn => update_of_ne hn ..⟩
      · exact ⟨same, fun _ _ => rfl⟩
    · exact ⟨same, fun _ _ => rfl⟩
  · unfold reveal
    split
    · split_ifs
      any_goals exact And.intro same fun _ _ => rfl
      exact leaves_bind _ fun _ => leaves_bind _ fun _ => ⟨same, fun n hn => update_of_ne hn ..⟩
    · exact ⟨same, fun _ _ => rfl⟩
  · unfold answer
    split
    · split_ifs
      any_goals exact And.intro same fun _ _ => rfl
      refine leaves_bind _ fun got => ?_
      split_ifs
      · exact ⟨same, fun n hn => update_of_ne hn ..⟩
      · refine leaves_bind _ fun x => ?_
        split_ifs <;> exact ⟨same, fun n hn => update_of_ne hn ..⟩
    · exact ⟨same, fun _ _ => rfl⟩
end Nilas
