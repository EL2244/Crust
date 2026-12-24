import Twins.FinderSetup
/-! delta_K has an instance: each call gives two halves, and fixed distinct words are added to each. -/
open Classical
namespace LazyTwins
variable {C K α : Type} [Fintype K] [AddGroup K] {r n : ℕ}
theorem keys_instance (cl : Fin r → Bool × K) (i : cl.Injective) (Z : List K) (P : Prog C (K × K) α) (l : ∀ a E, Ends P [] a E → E.length ≤ n) :
    let key := fun (_ : C) (v : K × K) j => (if (cl j).1 then v.1 else v.2) + (cl j).2
    pr P [] (fun E => (∃ x ∈ E, ∃ y ∈ E, ∃ i j, (x, i) ≠ (y, j) ∧ key x.1 x.2 i = key y.1 y.2 j) ∨ ∃ x ∈ E, ∃ i, key x.1 x.2 i ∈ Z) ≤
      (n * r + Z.length) ^ 2 / 2 * (1 / Fintype.card K) := by
  intro key
  have N : (0 : ℝ) < Fintype.card K := by exact_mod_cast Fintype.card_pos
  have g : ∀ (E : K × K → Prop) (f : K → K × K), (∀ v, E v → ∃ x, f x = v) → dens E ≤ 1 / Fintype.card K := fun E f h => by
    rw [dens, Fintype.card_prod, Nat.cast_mul, div_le_div_iff₀ (by positivity) N, one_mul]
    gcongr
    exact (Finset.card_le_card (t := Finset.univ.image f) fun v m => by simpa using h v (by simpa using m)).trans Finset.card_image_le
  refine keys_distinct key (by positivity) (fun c j x => ?_) (fun c j k ne => ?_) Z P l
  · cases e : (cl j).1
    · exact g _ (fun y => (y, x - (cl j).2)) fun v h => ⟨v.1, by simp [key, e] at h; simp [← h]⟩
    · exact g _ (fun y => (x - (cl j).2, y)) fun v h => ⟨v.2, by simp [key, e] at h; simp [← h]⟩
  · cases e : (cl j).1 <;> cases e' : (cl k).1
    · exact g _ (fun y => (y, y)) fun v h => (ne (i (Prod.ext (e.trans e'.symm) (by simpa [key, e, e'] using h)))).elim
    · exact g _ (fun y => (y, y + (cl k).2 - (cl j).2)) fun v h => ⟨v.1, by simp [key, e, e'] at h; simp [← h]⟩
    · exact g _ (fun y => (y + (cl k).2 - (cl j).2, y)) fun v h => ⟨v.2, by simp [key, e, e'] at h; simp [← h]⟩
    · exact g _ (fun y => (y, y)) fun v h => (ne (i (Prod.ext (e.trans e'.symm) (by simpa [key, e, e'] using h)))).elim
end LazyTwins
#print axioms LazyTwins.keys_instance
