import RobustTools.Proof.WordsSpan
import RobustTools.Proof.WordsFoul
/-! The distribution of hidden words, what the coordinator reads, later messages, and the count for a completion. -/
noncomputable section
namespace RobustTools.Proof
open Finset Function Classical Common Polynomial
open SeedEngine (Points Sets Slots)
open SeedEngine.Proof (Cover.through)
open SeedEngine.Proof.Cover (through_point degree_through decode_eq decode_add decode_sub)

namespace Word
variable {H R S : Type} [CommRing R] {π : Points H R} (T : Slots π S) {C P E : Finset H} {σ : Finset S}

theorem basis_slot {s t : S} (hs : s ∈ σ) (ht : t ∈ σ) : basis T σ s (T.a t) = if s = t then 1 else 0 :=
  SeedEngine.Interp.weight_node T.a σ (fun i _ j _ => T.apart i j) hs ht

theorem shares_basis {s : S} (hs : s ∈ σ) (a : R) (M : Set H) : π.Shares a M (#σ - 1) (fun j => basis T σ s (π.x j)) (basis T σ s a) :=
  ⟨SeedEngine.Interp.zeros T.a (T.a s) (σ.erase s), (SeedEngine.Interp.natDegree_zeros _ _ _).trans (card_erase_of_mem hs).le,
    SeedEngine.Interp.eval_zeros _ _ _ _, fun _ _ => SeedEngine.Interp.eval_zeros _ _ _ _⟩

/-- Sharings in the slots of `σ` join into one polynomial. -/
theorem shares_joined {M : Set H} {d : ℕ} {y : S → H → R} {τ : S → R} (h : ∀ s ∈ σ, π.Shares (T.a s) M d (y s) (τ s)) {t : S} (ht : t ∈ σ) :
    π.Shares (T.a t) M (#σ - 1 + d) (fun j => ∑ s ∈ σ, basis T σ s (π.x j) * y s j) (τ t) := by
  choose! g hg hτ hy using h
  refine (Points.Shares.sum σ (v := fun s => basis T σ s (T.a t) * (g s).eval (T.a t)) fun s hs =>
    (shares_basis T hs _ M).mul ⟨g s, hg s hs, rfl, hy s hs⟩).congr (fun _ _ => rfl) ?_
  rw [sum_eq_single_of_mem t ht fun s hs ne => by rw [basis_slot T hs ht, if_neg ne, zero_mul], basis_slot T ht ht, if_pos rfl, one_mul, hτ t ht]

/-- At an unpacked place the weighted words of the honest senders sum to zero. -/
theorem sum_honest {s : S} {w : H → R} (k : IsWord T P {s} C w) : ∑ l ∈ P \ C, π.weight (T.a s) P l * w l = 0 := by
  rw [← k.1 s (mem_singleton_self s)]
  exact sum_subset sdiff_subset fun l hl no => by rw [k.2 l (mem_inter.2 ⟨by simpa [hl] using no, hl⟩), mul_zero]

theorem room_single (s : S) : room P ({s} : Finset S) C = #(P \ C) - 1 := by
  have := card_sdiff_add_card_inter P C
  rw [inter_comm] at this
  rw [room, card_singleton]; omega
end Word

theorem wordLaw : WordLaw := fun H R _ _ _ _ _ T f C P σ F hF hP => by
  let φ : (Sets H f → Coeffs H R) →+ (H → R) :=
    { toFun := fun r j => if j ∈ P then word T P σ (only F r) j else 0
      map_zero' := funext fun j => by simp [Word.only_zero, Word.word_zero]
      map_add' := fun r r' => funext fun j => by
        simp only [Word.only_add, Word.word_add, Pi.add_apply]; split_ifs <;> simp }
  refine Table.unif_map_hom φ fun w => ⟨fun ⟨k, z⟩ => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Word.span T hF hP k
    refine ⟨r, funext fun j => ?_⟩
    by_cases a : j ∈ P
    · exact (if_pos a).trans (hr j a)
    · exact (if_neg a).trans (z j a).symm
  · rintro ⟨r, rfl⟩
    exact ⟨Word.isWord_congr T (fun j a => (if_pos a).symm) (Word.isWord_only T hF.2.1 r), fun j a => if_neg a⟩

theorem wordDecodes : WordDecodes := fun _ _ _ _ _ _ π T f P r y τ => ⟨fun σ hP hy s hs => by
    have := card_pos.2 ⟨s, hs⟩
    rw [decode_add, Pi.add_apply, (Word.isWord_word T r).1 s hs, add_zero]
    exact (Word.shares_joined T hy hs).interpolate subset_rfl (by omega),
  fun s₁ d hd hy => by
    rw [sum_add_distrib, sum_comm, show ∑ j ∈ P, π.weight (T.a s₁) P j * word T P {s₁} r j = 0 from
      (Word.isWord_word T r).1 s₁ (mem_singleton_self _), add_zero]
    exact sum_congr rfl fun s _ => (hy s).interpolate subset_rfl hd⟩

theorem wordLater : WordLater := fun _ _ _ _ _ π T C P E σ t m j hE hj => by
  refine ⟨fun h => ?_, fun e hC => ?_⟩
  · have own : extend T σ (T.decode P t) (C ∩ P ∪ E) t j = t j := by
      rw [Word.extend_eq T hE h (degree_through π P t) (fun s _ => decode_eq T P t s)
        fun l hl => (through_point π t (Word.mem_of_node hE hl)).symm, through_point π t hj]
    conv_lhs => rw [← own]
    rw [extend, extend, extend, SeedEngine.lagrange, SeedEngine.lagrange, SeedEngine.lagrange, ← sum_add_distrib]
    refine sum_congr rfl fun u _ => ?_
    rw [← add_mul]
    congr 1
    rcases u with s | l
    · exact add_zero _
    · simp only [Sum.elim_inr]; split_ifs <;> ring
  · have a := sum_sdiff (f := t) (inter_subset_right (s₁ := C) (s₂ := P))
    have b := add_sum_erase (P \ C) t (mem_sdiff.2 ⟨hj, hC⟩)
    rw [sdiff_inter_self_right] at a
    rw [← e] at b
    rw [sum_sub_distrib]
    linear_combination b + a

theorem wordCount : WordCount := fun _ _ f C P σ hC hP => by
  have a := card_le_card (inter_subset_left (s₁ := C) (s₂ := P))
  have b := card_sdiff_add_card_inter P C
  rw [inter_comm] at b
  unfold room
  omega

end RobustTools.Proof
