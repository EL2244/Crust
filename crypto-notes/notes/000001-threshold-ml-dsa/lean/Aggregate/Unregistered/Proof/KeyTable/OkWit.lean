import Aggregate.Circuit.Proof.BallBase.RouteAcc
import Aggregate.Unregistered.Proof.Key.BlockAll
import Aggregate.Unregistered.Proof.Key.WideWit

open Finset Aggregate.Circuit Aggregate.Circuit.Compact Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Circ

namespace Aggregate.Circuit.Unregistered.KOkWit

open Aggregate.Circuit.Unregistered.Wide

theorem slot_with (pk : List Octet) (hpk : pk.length = 1952) (hk : KeyFits pk) (zs : ℕ → W) (hzs : sigCirc.check zs) :
    ∃ z, fullCirc.check z ∧ Holds (rowOf pk (muIn zs)) z ∧ z ∘ sigWord = zs := by
  set row := rowOf pk (muIn zs)
  obtain ⟨S, hS⟩ := solve block_all.2.2 pk (muIn zs) hpk hk (pubOnly row) fun a _ => pubOnly_at row a
  obtain ⟨S', hS'⟩ := solve block_all.2.2 pk (muIn zs) hpk hk (withCopies row S) (withCopies_pub row S)
  let T : ℕ → ℕ → W := fun b => if b % 8 < 6 then S' b else S b
  have hT : ∀ b < 30, (∀ j, ¬ Written j → T b j = withCopies row S (blockWord b j)) ∧ blockCirc.check (T b) := by
    intro b h30
    by_cases h6 : b % 8 < 6
    · simp only [T, if_pos h6]; exact hS' b h30
    · simp only [T, if_neg h6]
      exact ⟨fun j hj => by rw [(hS b h30).1 j hj, withCopies_high row S b j h30 h6], (hS b h30).2⟩
  have hz : ∀ b < 30, ∀ j, joined T zs (blockWord b j) = T b j := fun b h30 j => congrFun (joined_block T zs b h30) j
  obtain ⟨h1, h2, hkeep⟩ := joined_facts pk zs hzs _ (withCopies_pub row S) T hT
  refine ⟨joined T zs, h1, ⟨h2, fun p hp => ?_⟩, joined_sig T zs⟩
  obtain ⟨k, hk6, y, hy, e, he, rfl⟩ := (mem_copies p).1 hp
  have h30 : 6 + k % 2 + 8 * (k / 2) < 30 := by omega
  have h6 : ¬ (6 + k % 2 + 8 * (k / 2)) % 8 < 6 := by omega
  show joined T zs (wordAt (lane31 k y (96 + e))) = joined T zs (wordAt (lane31 (6 + k % 2) (k / 2) (y + 4 * e)))
  rw [← blockWord_31 (6 + k % 2) (k / 2) _ (by omega), hz _ h30, ← blockWord_31 k y _ (by omega),
    hkeep _ (by omega) _ (not_written_31 _ (by omega)), blockWord_31 k y _ (by omega),
    withCopies_copy row S k y e hk6 hy he]
  simp only [T, if_neg h6]

theorem mem_slice {α : Type} {l : List α} {a n : ℕ} {x : α} (h : x ∈ slice l a n) : x ∈ l :=
  List.mem_of_mem_drop (List.mem_of_mem_take h)

theorem number_zero : ∀ l : List Bool, (∀ b ∈ l, b = false) → bitsToInteger l = 0
  | [], _ => rfl
  | b :: l, h => by
    have := number_zero l fun x hx => h x (List.mem_cons_of_mem _ hx)
    unfold bitsToInteger at this ⊢
    rw [List.foldr_cons, this, h b List.mem_cons_self]; rfl

end Aggregate.Circuit.Unregistered.KOkWit
