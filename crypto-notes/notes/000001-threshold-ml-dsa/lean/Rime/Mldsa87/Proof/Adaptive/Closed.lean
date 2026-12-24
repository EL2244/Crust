import Rime.Mldsa87.Proof.Adaptive.Top
import Rime.Mldsa87.Proof.Closed.All
import Rime.Mldsa87.Statement.AdaptiveClosed
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Model.Adaptive
open Classical Finset Shared.Games Shared.GamesRime Common Rime.Mldsa87.MaskedForm.Bound Rime.Mldsa87.Keygen Rime.Mldsa87.MaskedForm Rime.Mldsa87.MaskedForm.Model.Closed
variable {ρ : Row} {W : World ρ.n}

theorem own_le (hρ : ρ ∈ allowed) (w : Encoding.Wire (setting ρ W)) (N : ℕ) : (streams w).own N ≤ ownCalls ρ N := by
  have a := (Closed.room (entry ρ hρ).1 W N).1
  have b : calls (setting ρ W) (Share.work ρ) N ≤ calls (setting ρ W) (Share.work ρ) (2 * N) := Nat.mul_le_mul_left _ (by omega)
  show 56 * calls (setting ρ W) (Share.work ρ) N ≤ _
  unfold ownCalls moves at *
  split_ifs at a ⊢ <;> omega
theorem closed : Closed := by
  intro ρ hρ W cap x k least weak q N w whole A C' ld ok u hw f c n ε a K
  have whole_le (B : Player (both (code w) true) (Output ρ W)) (c : ∀ i, Law.Calls Sum.isLeft (B i) q) (n : Sends Sum.isLeft B N)
      (K : ∀ cs ∈ pairs W ρ.t least weak, Covers (C' cs) (ld cs) weak (guessedInner (whole := true) x cs B) ε (a cs)) :
      ∑ cs ∈ pairs W ρ.t least weak, (streams w).static x k False weak cs B ≤ ∑ cs ∈ pairs W ρ.t least weak, Closed.side ρ W weak ε (a cs) :=
    sum_le_sum fun cs m =>
      have z := costs_streams w x cs B N n
      (Closed.claims.1 ρ hρ (recast W cs) (C' cs) (ld cs) (f cs m) cap x k weak (q + ownCalls ρ N) N (Moves.wire cs w) true _ ok u
        (Moves.wired_mv cs w hw) (fun i => Law.calls_mono (z.2.1 q c i) (Nat.add_le_add_left (own_le hρ w N) q)) z.1).2 _ (K cs m)
  obtain ⟨p, p'⟩ := (parties ρ W).2 w hw
  cases whole
  · have s := Narrow.passes ρ W (code w) _ A
    exact (p' x ρ.t k least weak A fun _ => (row_sizes ρ hρ).2).trans (whole_le _ (s.2.2 q c) (s.2.1 N n) K)
  · exact (p x ρ.t k least weak A fun _ => (row_sizes ρ hρ).2).trans (whole_le A c n K)
theorem card_pairs (W : World ρ.n) (c : ℕ) (weak : Bool) : #(pairs W c True weak) = ∑ C ∈ guesses ρ.n c weak, (ρ.n - #C) := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := guesses ρ.n c weak) fun cs m => (mem_pairs.1 m).1]
  refine sum_congr rfl fun C m => ?_
  have e : {cs ∈ pairs W c True weak | cs.1 = C} = Cᶜ.map ⟨(C, ·), fun _ _ h => (Prod.mk.inj h).2⟩ := by
    ext ⟨D, j⟩
    rw [mem_filter, mem_pairs, mem_map]
    constructor
    · rintro ⟨⟨-, h, -⟩, rfl⟩; exact ⟨j, mem_compl.2 h, rfl⟩
    · rintro ⟨i, h, e⟩; cases e; exact ⟨⟨m, mem_compl.1 h, .inl trivial⟩, rfl⟩
  rw [e, card_map, card_compl, Fintype.card_fin]
theorem terms : Terms := fun ρ W c => by
  rw [card_pairs, card_pairs]
  constructor
  · rw [sum_congr rfl (g := fun _ => ρ.n - (c - 1)) fun C m => by rw [(mem_powersetCard.1 m).2], sum_const, card_weak, smul_eq_mul]
  · rw [← sum_fiberwise_of_maps_to (s := guesses ρ.n c false) (g := fun C : Finset (Fin ρ.n) => #C) (t := range c) fun C m => mem_range.2 (mem_filter.1 m).2]
    refine sum_congr rfl fun f hf => ?_
    have fib : {C ∈ guesses ρ.n c false | #C = f} = univ.powersetCard f := by
      ext C
      simp only [guesses, Bool.false_eq_true, if_false, mem_filter, mem_univ, true_and, mem_powersetCard, subset_univ]
      exact ⟨fun h => h.2, fun h => ⟨h ▸ mem_range.1 hf, h⟩⟩
    rw [fib, sum_congr rfl (g := fun _ => ρ.n - f) fun C m => by rw [(mem_powersetCard.1 m).2], sum_const, card_powersetCard,
      card_univ, Fintype.card_fin, smul_eq_mul]
theorem numbers : Closed ∧ Terms := ⟨closed, terms⟩
end Rime.Mldsa87.MaskedForm.Model.Adaptive
