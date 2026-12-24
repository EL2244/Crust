import SeedEngine.Specified.Proof.CipherSparesAsked
import SeedEngine.Specified.Proof.CipherSparesCount
import SeedEngine.Specified.Proof.CipherSparesFigures
/-! One block for each refusal. -/
noncomputable section
namespace SeedEngine.Specified.Proof
open Finset Function Classical Common

theorem spareBlocks : SpareBlocks := by
  intro I Blk ι _ _ _ k m b n _ w p
  refine ⟨fun t t' h => ⟨fun j hj => h j (w.main_subset _ hj), fun i => ?_⟩, fun h cap hc => ?_⟩
  · have := w.agree (fun i => k i * m i) h i
    exact ⟨by rw [spared, spared, this.1], this.2⟩
  · have r := refusals ι (fun i => k i * m i) b (fun i => n i + 1) fun i => ⟨(h i).1, by exact_mod_cast (h i).2⟩
    have : Finite w.Rest := by
      have := Finite.of_equiv _ w.cut
      exact Finite.of_injective (fun y : w.Rest => ((fun _ _ => 0 : (i : ι) → Fin (n i + 1) → Fin (2 ^ b i)), y)) fun _ _ e => (Prod.mk.inj e).2
    have := Fintype.ofFinite w.Rest
    set bad : Finset ((i : ι) → Fin (n i + 1) → Fin (2 ^ b i)) :=
      {x | 2 * ∑ i, (1 - ((k i * m i : ℕ) : ℝ) / 2 ^ b i) + 256 < ∑ i, (lead (k i * m i) (x i) : ℝ)}
    have sub : #{t : I → Blk | cap < #(p.asked t)} ≤ #(bad ×ˢ (univ : Finset w.Rest)) :=
      card_le_card_of_injOn w.cut (fun t ht => mem_coe.2 (mem_product.2 ⟨mem_filter.2 ⟨mem_univ _, by
        have a : (cap : ℝ) < #w.main + ∑ i, (lead (k i * m i) ((w.cut t).1 i) : ℝ) := by
          exact_mod_cast (mem_filter.1 ht).2.trans_le (w.card_asked fun i => k i * m i)
        push_cast
        linarith⟩, mem_univ _⟩)) w.cut.injective.injOn
    rw [card_product, card_univ] at sub
    rw [Probe.Capped, Fintype.card_congr w.cut, Fintype.card_prod]
    push_cast
    rw [← mul_assoc]
    exact le_trans (by exact_mod_cast sub) (mul_le_mul_of_nonneg_right r (Nat.cast_nonneg _))

end SeedEngine.Specified.Proof
