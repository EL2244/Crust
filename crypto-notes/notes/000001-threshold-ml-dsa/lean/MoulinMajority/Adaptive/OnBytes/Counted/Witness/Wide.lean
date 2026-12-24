import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Met
/-! # The premises are met at 128 hosts with 2^16 places each -/
set_option exponentiation.threshold 1100
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Finset
open MoulinMajority.Counted.Witness (sampler samples)

theorem wide_lt (j : Party wide) : j.val < 2 ^ 23 := j.2
theorem mem_wide {ρ} {j : Party wide} : j ∈ wide.members ρ ↔ j.val / 128 = ρ := mem_filter.trans (and_iff_right (mem_univ _))
theorem card_wide {ρ} (h : ρ < 2 ^ 16) : #(wide.members ρ) = 128 := by
  rw [← card_range 128]
  refine card_bij (fun j _ => j.val % 128) (fun j _ => mem_range.2 (Nat.mod_lt _ (by decide))) (fun i mi j mj e => Fin.ext ?_) fun b hb => ?_
  · have := mem_wide.1 mi; have := mem_wide.1 mj; omega
  · have := mem_range.1 hb
    exact ⟨⟨128 * ρ + b, show _ < 2 ^ 23 by omega⟩, mem_wide.2 (by show (128 * ρ + b) / 128 = ρ; omega), by show (128 * ρ + b) % 128 = b; omega⟩
theorem wide_fit : wide.Fit := by
  refine ⟨fun j => ⟨Nat.le_add_left .., show j.val % 128 + 1 ≤ 128 by omega⟩, fun ρ => ⟨fun a ma b mb h => ?_, ?_, ?_⟩⟩
  · have := mem_wide.1 ma; have := mem_wide.1 mb; have : a.val < b.val := h
    show a.val % 128 + 1 < b.val % 128 + 1
    omega
  · rw [show @Setup.corrupt (Bad.of (G := wide) ∅) wide = ∅ by ext j; simp [Setup.corrupt, Bad.mem, Bad.of]]; simp
  · by_cases h : ρ < 2 ^ 16
    · exact .inr ⟨show 3 ≤ 128 by decide, (card_wide h).ge, rfl⟩
    · exact .inl (eq_empty_of_forall_notMem fun j m => by have := mem_wide.1 m; have := wide_lt j; omega)
theorem wide_ok : wideKit.Ok := ⟨wide_fit, fun j => by
    rw [card_wide (ρ := wide.committee j) (show j.val / 128 < _ by have := wide_lt j; omega)]; show j.val % 128 + 1 ≤ 128; omega,
  fun _ => Fin.ext (Nat.mod_mod ..), OnBytes.Witness.twice_ok.2.2.2⟩
theorem wide_width : width wideKit = 2 ^ 16 := by
  refine le_antisymm (Finset.sup_le fun h _ => ?_) (le_trans ?_ (le_sup (f := fun h => #(wideKit.places h)) (mem_univ ⟨0, by decide⟩))) <;> rw [← card_range (2 ^ 16)]
  · refine card_le_card_of_injOn (fun j => j.val / 128) (fun j _ => by have := wide_lt j; simp; omega) fun i mi j mj (e : i.val / 128 = j.val / 128) => Fin.ext ?_
    have a : i.val % 128 = h.val := congrArg Fin.val (mem_filter.1 (mem_coe.1 mi)).2
    have b : j.val % 128 = h.val := congrArg Fin.val (mem_filter.1 (mem_coe.1 mj)).2
    omega
  · refine card_le_card_of_injOn (fun c => (⟨128 * (c % 2 ^ 16), show _ < 2 ^ 23 by omega⟩ : Party wide))
      (fun c _ => mem_coe.2 (mem_filter.2 ⟨mem_univ _, Fin.ext (by show 128 * (c % 2 ^ 16) % 128 = 0; omega)⟩)) fun i mi j mj e => ?_
    have := mem_range.1 (mem_coe.1 mi); have := mem_range.1 (mem_coe.1 mj)
    have : 128 * (i % 2 ^ 16) = 128 * (j % 2 ^ 16) := congrArg Fin.val e
    omega
theorem met_wide : MetWide := by
  refine ⟨wide_width, ⟨sampler, given_plain ⟨wide_fit, le_rfl, samples, by simp only [wide]; omega, fun j => by have := wide_lt j; simp only [wide]; omega,
    fun _ => show 128 < _ by norm_num, Nat.zero_le _⟩ wide_ok rfl (show 2 ^ 73 < _ by norm_num) wide_width.le⟩, ⟨wide_fit, le_rfl, le_rfl, le_rfl, ?_⟩, fun h => ?_⟩
  · rw [moves_eq, wide_width]; omega
  · have := h.2.2.2.2; rw [moves_eq, wide_width] at this; omega
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
