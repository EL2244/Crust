import MoulinMajority.Witness.Runs.CorruptStart
import MoulinMajority.Witness.Runs.Pass
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

def quad : Setup := ⟨4, 64, 1, 1, 1, 32, {⟨0, by norm_num⟩}, fun _ => 0, fun j => j.val + 1, fun _ => 3, fun _ => .c32⟩

theorem quad_on0 : quad.members 0 = univ := by
  ext j; simp [Setup.members, quad]

theorem quad_onne {ρ : ℕ} (h : ρ ≠ 0) : quad.members ρ = ∅ := by
  apply Finset.eq_empty_of_forall_notMem; intro j hj
  rw [Setup.members, Finset.mem_filter] at hj
  exact h hj.2.symm

theorem quad_ok : quad.Ok := by
  refine ⟨fun j => ⟨by simp [quad], by simp only [quad]; omega⟩, fun ρ => ⟨?_, ?_, ?_⟩⟩
  · intro a _ b _ hab
    show a.val + 1 < b.val + 1
    have : a.val < b.val := hab
    omega
  · refine (card_le_card inter_subset_right).trans ?_
    simp [quad, Setup.f]
  · by_cases h : ρ = 0
    · subst h; right; rw [quad_on0]; refine ⟨le_rfl, ?_, by simp [quad, Up.most]⟩
      show 3 ≤ #(univ : Finset (Fin 4)); simp
    · left; exact quad_onne h

def keepC (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad) (N : ℕ) (κ : Party quad → PrepResult quad) (wd : Party quad → Vals)
    (j : Party quad) : OutputShares :=
  (entryAt (.keygen 0) T δ r [] (N - 1) j (κ j)).out + Pi.single .wideMask (wd j)

structure KeyEarlyC (T : Table quad) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast quad) (N : ℕ) (κ : Party quad → PrepResult quad) : Prop where
  dith : ∀ row : Row, δ row ∈ (Moulin.Engine.nth <$> each 64 fun _ => dither row).support
  long : 1 < N
  calm : CalmC (.keygen 0) T δ r N
  done : ∀ j ∈ hon (Task.keygen 0 : Task quad), after (.keygen 0) j (L (.keygen 0) T δ r N) = .done (κ j)
  nonce : ∀ j ∈ hon (Task.keygen 0 : Task quad), (r 0).nonces j = .inl (numberedC (.keygen 0) 0 j) ∧
    ∀ j' i, (r 0).nonces j' = .inl i → i < 3

end MoulinMajority.Witness
