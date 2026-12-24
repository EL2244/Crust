import ExactSeeds.Proof.LinesRound
import ExactSeeds.Proof.LinesSlot
import Common.Tools.Ring
/-! # Leaders at the rounding and at a gate -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common ExactSeeds.Lines

theorem noDifference : NoDifference := by
  intro A f c ξ ξ₀ h u t V V₀ hy hV h0 e0 w T
  have hs : ∑ d, V d ≤ f * (2 ^ 23 - 1) := by
    simpa using sum_le_card_nsmul univ V (2 ^ 23 - 1) fun d _ => Nat.le_sub_one_of_lt (hV d).1
  have hT : T / 2 ^ 23 ≤ f := by show (∑ d, V d + V₀) / 2 ^ 23 ≤ f; omega
  have e : (modq fun i => nonceOf c (∑ d, ξ d i + ξ₀ i)) =
      ∑ d, ξ d + fun i => ξ₀ i + c - 2 ^ 20 * h i - 524288 + 1 := funext fun i => by
    have := ((hy i).2.2 (hy i).1).2.2.1
    simp only [modq, Pi.add_apply, Finset.sum_apply]
    linear_combination -this
  have hw : (T : Fq) = 4190208 - 16 * w := by
    show ((∑ d, V d + V₀ : ℕ) : Fq) = 4190208 - 16 * A.app _ t
    rw [e, app_add, app_sum, Pi.add_apply, Finset.sum_apply, Nat.cast_add, Nat.cast_sum, e0,
      sum_congr rfl fun d _ => (hV d).2, ← mul_sum]
    ring
  exact ⟨hT, hw, fun k k2 k6 hk => rounding.1 k T w k2 k6 (hT.trans_lt hk) hw⟩

theorem number_lt {b : ℕ} (x : Fin b → Bit) : number x < 2 ^ b := num_lt _ _
theorem number_injective {b : ℕ} : Function.Injective (number (b := b)) := fun y y' h => funext fun i => by
  have := congrFun (congrArg bit h) i
  simpa [number, bit_num, below] using this
/-- Bits and numbers on `b` digits. -/
def numberEquiv (b : ℕ) : (Fin b → Bit) ≃ Fin (2 ^ b) := .ofBijective (fun y => ⟨number y, number_lt y⟩)
  ((Fintype.bijective_iff_injective_and_card _).2 ⟨fun _ _ h => number_injective (congrArg Fin.val h), by simp⟩)

theorem gateHidden : GateHidden := by
  intro b f P γ _ L C family hL hC hF hcov
  have ex : ∀ g, ∃ o : Option P, (o = none → C = L g) ∧ ∀ d, o = some d → d ∈ L g ∧ d ∉ C ∧ C ∈ family g d := fun g => by
    by_cases c : C = L g
    · exact ⟨none, fun _ => c, by simp⟩
    · obtain ⟨d, hd, hd'⟩ := hcov g C hC c
      exact ⟨some d, by simp, by rintro _ ⟨⟩; exact ⟨hd, hF g d C hd', hd'⟩⟩
  choose o o1 o2 using ex
  refine ⟨o, o1, fun g d e => ⟨(o2 g d e).1, (o2 g d e).2.1⟩, fun known used => ?_⟩
  intro piece sent
  have one : ∀ g, ∃ (c : Fin b → Bit) (n : ℕ), n ≤ f * (2 ^ b - 1) ∧
      ∀ x, number (piece x g none (L g)) + sent x g = number (c + x g) + n := fun g => by
    have bound : ∀ (S : Finset P) (v : P → Fin b → Bit), ∑ d ∈ S, number (v d) ≤ #S * (2 ^ b - 1) := fun S v =>
      sum_le_card_nsmul S _ _ fun d _ => Nat.le_sub_one_of_lt (number_lt _)
    let v (d : P) := if d ∈ C then used g d else ∑ T ∈ family g d, known g (some d) T
    rcases ho : o g with _ | d
    · refine ⟨known g none (L g), ∑ d ∈ L g, number (v d), hL g ▸ bound _ v, fun x => ?_⟩
      simp [piece, sent, v, ho, o1 g ho]
    · obtain ⟨hd, hdC, hdF⟩ := o2 g d ho
      refine ⟨v d, number (known g none (L g)) + ∑ d ∈ (L g).erase d, number (v d), ?_, fun x => ?_⟩
      · have h1 := bound ((L g).erase d) v
        have h2 := Nat.le_sub_one_of_lt (number_lt (known g none (L g)))
        have h3 : f = #((L g).erase d) + 1 := by rw [card_erase_add_one hd, hL]
        rw [h3, add_mul, one_mul]; omega
      · have e1 : piece x g none (L g) = known g none (L g) := by simp [piece, ho]
        have e2 : ∑ T ∈ family g d, piece x g (some d) T = v d + x g := by
          simp [piece, v, ho, hdC, sum_add_distrib, hdF]
        have e3 : ∀ d' ∈ (L g).erase d, number (if d' ∈ C then used g d' else ∑ T ∈ family g d', piece x g (some d') T) =
            number (v d') := fun d' h' => by simp [piece, v, ho, ne_of_mem_erase h']
        simp only [sent]
        rw [e1, ← add_sum_erase _ _ hd, if_neg hdC, e2, sum_congr rfl e3]
        ring
  choose c n hn hx using one
  refine ⟨n, hn, ext_mean fun G => ?_⟩
  simp only [mean_bind', mean_pure', hx]
  rw [← mean_unif_congr ((Equiv.addLeft c).trans (Equiv.piCongrRight fun _ => numberEquiv b))]
  refine congrArg _ (funext fun x => ?_)
  exact mean_unif_equiv (Equiv.subLeft fun g => (sent x g : Fq)) fun D => G (fun g => number (c g + x g) + n g, D)
end ExactSeeds.Proof
