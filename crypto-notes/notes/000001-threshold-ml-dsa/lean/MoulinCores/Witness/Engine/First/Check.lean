import MoulinCores.Witness.Wire.FirstOpens
import MoulinCores.Statement.Engine.First.Translator

/-! # Check on own points, under any tag keys -/
noncomputable section
namespace MoulinCores.Run.First.Tags
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire.First
open Wire (Rings)
/-- **Check accepts true values,** for all tag keys and masks. The terms of all signers toward `v` and the true private replies meet the test, where
`x = ξ' + mv`, the low part is `x - 16 c s₂`, and the test takes `mv` off. -/
theorem check_true {p : Profile} {R : Rings p} (panel : p.Crew → Finset p.Party) (C' : Finset p.Party) {ε : ℝ} (hR : Ok R panel ε) (c : p.Crew)
    (hS : #C' < #(p.signers c)) (m : Named R) (s : Hidden R) (s₂ ξ' mv : Vec 6 Fq) (W) (ζ : Tag R) (y₁ y₂) (x : p.Party → R.Values) (y : p.Party → Vec 5 Fq) (hand : p.Party → Products R) (ξ : p.Party → Twin R) (a t) (w : View) (v : p.Party) :
    let K := tagKey C' m.tagKey s.tagKeys v
    ∑ j ∈ p.signers c, (ownTerm panel C' c m s (fun i => R.upLow (s₂ i)) (x j)
        (fun _ => (R.pointOf C' j .low (default, y₁) ζ.1, R.pointOf C' j .top (default, y₂) ζ.2)) (y j) (hand j) (ξ j) j (.stage a t w) (p.signers c)).2.2 v +
      (tagOf K W (fun i => R.upLow (ξ' i)) - ζ) =
    tagOf K W fun i => R.upLow ((ξ' + mv - 16 * scale (n := 6) w.chal s₂) i - mv i) := by
  intro K
  have one := Wire.Sums.sum_point (C' := C') hR.slots hS .low (default, y₁) ζ.1
  have two := Wire.Sums.sum_point (C' := C') hR.slots hS .top (default, y₂) ζ.2
  refine Prod.ext ?_ ?_
  · simp only [ownTerm, Prod.fst_add, Prod.fst_sum, Prod.fst_sub, sum_add_distrib]
    rw [one, sum_comm]
    simp only [← mul_sum, Wire.Sums.sum_point hR.slots hS, tagOf]
    have h := Wire.First.Witness.tag_shift (n := 6) (R.weighLow K) w.chal (fun i => R.upLow (ξ' i)) (fun i => R.upLow (s₂ i))
    have e : ∀ i, R.upLow ((ξ' + mv - 16 * scale (n := 6) w.chal s₂) i - mv i) =
        ((fun i => R.upLow (ξ' i)) - 16 * scale (n := 6) w.chal fun i => R.upLow (s₂ i)) i := fun i => by
      simp only [Pi.sub_apply, Pi.add_apply, Pi.mul_apply, Pi.ofNat_apply, map_sub, map_add, map_mul, map_scale, map_ofNat]; ring
    simp only [e]
    linear_combination h
  · simp only [ownTerm, Prod.snd_add, Prod.snd_sum, Prod.snd_sub]
    rw [two]; simp [tagOf]
/-- **Control.** If all elements of a tag key are zero, as in the honest run of this folder, the test of Check holds on all reported values. -/
theorem zero_keys_blind {p : Profile} {F : Frame p} (ok : F.Ok) (tg : F.tagged) (χ : F.Weights) (h : F.keyLow χ = 0 ∧ F.keyTop χ = 0) (W ψ) :
    (0 : Tag F.rings) + 0 + 0 = tagOf (R := F.rings) χ W ψ := by
  have a (i) : F.weighLow χ i = 0 := by rw [(ok.tags tg).1, h.1]; simp
  have b (e) : F.weighTop χ e = 0 := by rw [(ok.tags tg).2, h.2]; simp
  have a' : F.rings.weighLow χ = 0 := funext a
  have b' : F.rings.weighTop χ = 0 := funext b
  rw [add_zero, add_zero, tagOf, a', b']
  simp only [Pi.zero_apply, zero_mul, sum_const_zero]; rfl

end MoulinCores.Run.First.Tags
