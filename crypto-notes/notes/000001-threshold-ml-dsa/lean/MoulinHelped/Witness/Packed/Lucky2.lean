import Moulin.Proof.Majority.Alg.Field
import MoulinHelped.Proof.Packed.FindShift
import MoulinHelped.Witness.Packed.Lucky
import MoulinHelped.Witness.Packed.Plan
import MoulinHelped.Witness.Packed.True
open Common Moulin Moulin.Engine MoulinMajority.Check
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G}

def lift (t : Task G) (V₀ : Dealt) (y : Kp) (tgt : ℕ → ℕ → Fp := fun _ _ => 1) : Bool → MoulinMajority.Vals := fun b n =>
  if b then (if top t true + 8 ≤ n ∧ n < top t true + 16 then (nth ![1, 0, 0, 0, 0, 0, 0, 0] (n - (top t true + 8)) - V₀ true n, 0)
    else if top t true + 24 ≤ n ∧ n < top t true + 32 then (nth (MoulinMajority.Check.coords y) (n - (top t true + 24)) - V₀ true n, 0) else 0)
  else if t.slots * rest t false ≤ n ∧ n < t.slots * (rest t false + roots t) then
    (tgt (n / t.slots - rest t false) (n % t.slots) - V₀ false n, 0) else 0

theorem top_true (t : Task G) : top t true = rest t true + 2816 + 256 * t.attempts := if_pos rfl

theorem lift_untied (V₀ : Dealt) (y : Kp) (tgt : ℕ → ℕ → Fp) : Find.Untied t (lift t V₀ y tgt) := by
  refine ⟨fun n hn => ?_, fun n hn => ?_⟩
  · simp only [lift, Bool.false_eq_true, if_false]; rw [if_neg (by omega)]
  · have := top_true t
    simp only [lift, if_true]; rw [if_neg (by omega), if_neg (by omega)]

theorem exists_avoid (hs : Sized t) : ∃ y : Kp, ∀ e ∈ Icc 1 (plan t).k2, y ≠ (e : Kp) := by
  by_contra h
  simp only [not_exists, not_forall, not_not] at h
  have sub : (univ : Finset Kp) ⊆ (Icc 1 (plan t).k2).image (fun e : ℕ => (e : Kp)) := fun y _ => by
    obtain ⟨e, he, hy⟩ := h y; exact mem_image.2 ⟨e, he, hy.symm⟩
  have c := (card_le_card sub).trans card_image_le
  rw [card_univ, card_F4, Nat.card_Icc] at c
  have := hs.check.2.2.2
  have big : 3880 < Moulin.P ^ 8 := by norm_num [Moulin.P]
  omega

theorem elem4_nth (w : Fin 8 → Fp) : ofCoords (fun c : Fin 8 => nth w c.val) = ofCoords w := by
  congr 1; funext c; simp [nth, c.2]

theorem lucky_at (ht : Ok t) (hs : Sized t) (shifts : Shifts) (r : ℕ → Broadcast G) (δ : Party G → ℕ → Pair)
    (tgt : ℕ → ℕ → Fp) (htgt : ∀ g s, tgt g s ≠ 0) : ∃ T', ¬ Unlucky t (values t (pointsOf t (oOf t r T' δ))) ∧
    ∀ g < roots t, ∀ s < t.slots, values t (pointsOf t (oOf t r T' δ)) false (t.slots * (rest t false + g) + s) = tgt g s := by
  have hk := ht.packed
  obtain ⟨shift, hsh⟩ := Find.packed_shift shifts ht
  obtain ⟨y, hy⟩ := exists_avoid hs
  let S := crewOf t r 0 δ
  let V₀ := values t (pointsOf t (S.holds 0))
  obtain ⟨hblind, hmove⟩ := hsh (lift t V₀ y tgt) (lift_untied V₀ y tgt)
  have body : ∀ i ∈ t.parties, (Find.dealSent t i).body (own₀ 0 δ i) =
      (Find.dealSent t i).body (own₀ (0 + shift (lift t V₀ y tgt)) δ i) := by
    intro i hi
    by_cases hc : i ∈ G.corrupt
    · exact dealSent_keys (funext fun x => by simp [own₀, honestT, hc])
    · rw [dealSent_keys (keys_honest (r := r) (T := 0) hc 0), dealSent_keys (keys_honest (r := r) (T := 0) hc _),
        hblind S (crewOf_keyed 0) 0 i (mem_sdiff.2 ⟨hi, hc⟩)]
  have hsame : ∀ j ∈ t.parties \ G.corrupt, Find.SameDeal t (oOf t r (0 + shift (lift t V₀ y tgt)) δ j)
      (S.holds (0 + shift (lift t V₀ y tgt)) j) := fun j hj => ⟨by rw [oOf, build_keys, keys_honest (mem_sdiff.1 hj).2],
    reply2_of ht body j⟩
  have hV : ∀ b n, (if b then n else n / t.slots) < (count t b).1 →
      values t (pointsOf t (S.holds (0 + shift (lift t V₀ y tgt)))) b n = V₀ b n + (lift t V₀ y tgt b n).1 := fun b n hn => by
    have := hmove S (crewOf_keyed 0) 0 b n hn
    simpa [Find.totalsOf, hk] using this
  have htop := top_true t
  have hcount : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 + t.macCount.1 := rfl
  have hkp : 0 < t.slots := Nat.pos_of_ne_zero hk
  have hroots := Find.start_le t
  have hcf : (count t false).1 = rest t false + start t 11 + 24 := rfl
  have hat : ∀ g < roots t, ∀ s < t.slots, values t (pointsOf t (S.holds (0 + shift (lift t V₀ y tgt)))) false
      (t.slots * (rest t false + g) + s) = tgt g s := by
    intro g hg s hs'
    have e1 : t.slots * (rest t false + g) + s = t.slots * rest t false + t.slots * g + s := by rw [mul_add]
    have e2 : t.slots * (rest t false + roots t) = t.slots * rest t false + t.slots * roots t := mul_add _ _ _
    have e3 : t.slots * (g + 1) ≤ t.slots * roots t := Nat.mul_le_mul_left _ hg
    have e4 : t.slots * (g + 1) = t.slots * g + t.slots := by ring
    have hdiv : (t.slots * (rest t false + g) + s) / t.slots = rest t false + g := by
      rw [Nat.mul_add_div hkp, Nat.div_eq_of_lt hs', add_zero]
    have hmod : (t.slots * (rest t false + g) + s) % t.slots = s := by rw [Nat.mul_add_mod, Nat.mod_eq_of_lt hs']
    rw [hV false _ (by simp only [Bool.false_eq_true, if_false]; rw [hdiv, hcf]; omega)]
    simp only [lift, Bool.false_eq_true, if_false]
    rw [if_pos (by omega), hdiv, hmod, Nat.add_sub_cancel_left]
    simp
  refine ⟨0 + shift (lift t V₀ y tgt), fun hun => ?_, fun g hg s hs' => ?_⟩
  swap
  · have hn : (if false = true then t.slots * (rest t false + g) + s else (t.slots * (rest t false + g) + s) / t.slots) <
        (count t false).1 := by
      simp only [Bool.false_eq_true, if_false]
      rw [hcf, Nat.mul_add_div hkp, Nat.div_eq_of_lt hs', add_zero]; omega
    rw [← Find.values_congr hk hsame false hn]
    exact hat g hg s hs'
  have hS : Unlucky t (values t (pointsOf t (S.holds (0 + shift (lift t V₀ y tgt))))) := by
    have := Find.badOf_congr (Task.new_packed hk) (o := oOf t r (0 + shift (lift t V₀ y tgt)) δ)
      (o' := S.holds (0 + shift (lift t V₀ y tgt))) hsame (by simpa [Find.BadOf, Find.totalsOf, hk] using hun)
    simpa [Find.BadOf, Find.totalsOf, hk] using this
  rcases hS with ⟨g, hg, s, hs', h0⟩ | hσ | ⟨e, he, hr⟩
  · rw [hat g hg s hs'] at h0; exact htgt g s h0
  · have hc : ∀ c : Fin 8, values t (pointsOf t (S.holds (0 + shift (lift t V₀ y tgt)))) true (top t true + 8 + c) =
        nth ![1, 0, 0, 0, 0, 0, 0, 0] c.val := fun c => by
      have := c.2
      rw [hV true _ (by rw [if_pos rfl]; omega)]
      simp only [lift]
      rw [if_true, if_pos (by omega)]
      simp [show top t true + 8 + c.val - (top t true + 8) = c.val by omega]
    have : ofCoords ![1, 0, 0, 0, 0, 0, 0, 0] = 0 := by
      rw [← elem4_nth]; unfold ch at hσ; simpa only [hc] using hσ
    have h1 := congrArg (fun z => MoulinMajority.Check.coords z 0) this
    simp [show ∀ w, MoulinMajority.Check.coords (ofCoords w) = w from MoulinMajority.Check.coords.apply_symm_apply] at h1
  · have hc : ∀ c : Fin 8, values t (pointsOf t (S.holds (0 + shift (lift t V₀ y tgt)))) true (top t true + 24 + c) =
        nth (MoulinMajority.Check.coords y) c.val := fun c => by
      have := c.2
      rw [hV true _ (by rw [if_pos rfl]; omega)]
      simp only [lift]
      rw [if_true, if_neg (by omega), if_pos (by omega)]
      simp [show top t true + 24 + c.val - (top t true + 24) = c.val by omega]
    have : y = (e : Kp) := by
      rw [← hr]; unfold ch; simp only [hc]; rw [elem4_nth]; exact (MoulinMajority.Check.coords.symm_apply_apply y).symm
    exact hy e he this

theorem lucky (ht : Ok t) (hs : Sized t) (shifts : Shifts) (r : ℕ → Broadcast G) (δ : Party G → ℕ → Pair) :
    ∃ T', ¬ Unlucky t (values t (pointsOf t (oOf t r T' δ))) :=
  let ⟨T', h, _⟩ := lucky_at ht hs shifts r δ (fun _ _ => 1) (fun _ _ => one_ne_zero); ⟨T', h⟩

theorem trueExists (sizes : Sizes) (causal : Causal) (run : TrueRun) (shifts : Shifts) : TrueExists := fun G t ht => by
  obtain ⟨T', hT⟩ := lucky ht (sizes G t ht) shifts (rAud t) (fun _ _ => 0)
  exact ⟨_, _, true_all ht causal run (sizes G t ht) (rAud_ok t) hT, hT⟩
end MoulinHelped.Packed.Wit
