import MoulinCores.Proof.Wire.FirstBoard.Defs
import MoulinCores.Proof.Wire.Sums

/-! # The first kind: what the terms of all senders sum to -/
noncomputable section
namespace MoulinCores.Wire.First.Mid.Algebra
open Common Common.KeyOnly SeedEngine Finset Function Classical
variable {p : Profile} {R : Rings p} {panel : p.Crew → Finset p.Party} {C C' : Finset p.Party} {ε : ℝ}

/-- The places of a pool, a kit and a nonce. -/
abbrev Places (R : Rings p) := (Lot.pool 0).Msg R × (Lot.kit 0).Msg R × (Lot.nonce 0).Msg R
def Places.join (x : Places R) : Products R := joined x.1 x.2.1 x.2.2
def places (x : Products R) : Places R := (x.part (.pool 0), x.part (.kit 0), x.part (.nonce 0))
/-- What a view weighs, as an additive map on places. -/
def weighs (v : View) : Places R →+ Twin R := .mk' (fun x => x.join.weigh v) fun x y => by
  simp only [Places.join, joined, Products.weigh, Rings.Outputs.masked, Rings.Outputs.passes, Prod.fst_add, Prod.snd_add, Pi.add_apply, mul_add,
    sum_add_distrib, Prod.mk_add_mk, Prod.mk.injEq]
  constructor <;> ring
def screens (i : p.Party) : Places R →+ Twin R := .mk' (fun x => x.join.screened i) fun _ _ => rfl

variable (F : Fine (R := R) panel C C' ε)
include F
theorem signers_lt (c : p.Crew) : p.f < #(p.signers c) := by have := F.ok.sizes.1; have := F.ok.sizes.2.2 c; omega
theorem twin_mem {j : p.Party} (hj : j ∈ C') (a : R.Slot) (y : p.Party → Twin R) (x : Twin R) : twinPoint C' j a y x = y j :=
  Prod.ext (Sums.point_mem F.rings.slots hj ..) (Sums.point_mem F.rings.slots hj ..)
theorem sum_twin {O : Finset p.Party} (hO : p.f < #O) (a : R.Slot) (y : p.Party → Twin R) (x : Twin R) :
    ∑ j ∈ O, twinWeight O j a * twinPoint C' j a y x = x :=
  Prod.ext (Prod.fst_sum.trans (Sums.sum_point F.rings.slots (F.card ▸ hO) .mask (a, fun l => (y l).1) x.1))
    (Prod.snd_sum.trans (Sums.sum_point F.rings.slots (F.card ▸ hO) .pass (a, fun l => (y l).2) x.2))
theorem sum_twins {O : Finset p.Party} (hO : 2 * p.f < #O) (a : R.Slot) (y y' : p.Party → Twin R) (x x' : Twin R) :
    ∑ j ∈ O, twinWeight O j a * twinPoint C' j a y x * twinPoint C' j a y' x' = x * x' :=
  Prod.ext (Prod.fst_sum.trans (Sums.sum_product F.rings.slots (F.card ▸ hO) .mask (a, fun l => (y' l).1) _ x.1 x'.1))
    (Prod.snd_sum.trans (Sums.sum_product F.rings.slots (F.card ▸ hO) .pass (a, fun l => (y' l).2) _ x.2 x'.2))
theorem products_mem {j : p.Party} (hj : j ∈ C') (O : Finset p.Party) (m : Named R) (s s' : Hidden R) (o o' : R.Values) :
    products C' O m s o j = products C' O m s' o' j := by
  simp only [products, twin_mem F hj, Rings.Outputs.zip, Sums.point_mem F.rings.slots hj]
/-- The term of a holder in `C⁺` reads no value and no hidden value. -/
theorem term_mem {j : p.Party} (hj : j ∈ C') (c : p.Crew) (m : Named R) (s s' : Hidden R) (o o' : R.Values) (y hand ξ) (l : Label R) (O) :
    term panel C' c m s o y hand ξ j l O = term panel C' c m s' o' y hand ξ j l O := by
  cases l <;> simp only [term, Sums.weighted_mem F.rings.slots hj O m.holds o o', products_mem F hj _ m s s' o o', twin_mem F hj,
    Sums.point_mem F.rings.slots hj]
theorem split_panel {A : Type} [AddCommMonoid A] (c : p.Crew) (f : p.Party → A) :
    ∑ j ∈ p.signers c, f j + ∑ j ∈ panel c \ p.signers c, f j = ∑ j ∈ panel c, f j := by
  rw [add_comm, sum_sdiff (F.rings.panels c).1]
theorem sum_weigh (J : Job R) (s : Hidden R) (v : View) :
    ∑ j ∈ panel J.crew, (products C' (panel J.crew) J.named s J.base.values j).weigh v = s.blind * gaps J v := by
  have hO : 2 * #C' < #(panel J.crew) := by have := (F.rings.panels J.crew).2; have := F.card; omega
  have a : Sums.Adds (panel J.crew) (fun j => (products C' (panel J.crew) J.named s J.base.values j).outputs)
      (fun | .mask => s.blind.1 | .pass => s.blind.2 | _ => 0) J.base.values := by
    have z {t : Tested} (x : R.Λ t) : ∑ _j ∈ panel J.crew, (0 : R.Λ t) = 0 * x := by simp
    have m (a : R.Held .mask) (x) := Sums.sum_product F.rings.slots hO .mask a (fun l => (J.named.blind a.1 l).1) s.blind.1 x
    exact ⟨fun _ => z _, fun _ => z _, fun _ => z _, fun _ => z _, fun _ => m .., fun _ => m .., m ..,
      fun _ => Sums.sum_product F.rings.slots hO .pass _ (fun l => (J.named.blind _ l).2) s.blind.2 _⟩
  have one := sum_twin F (O := panel J.crew) (by have := F.card; omega) default (J.named.blind default) s.blind
  refine Prod.ext ?_ ?_
  · have := congrArg Prod.fst one
    rw [Prod.fst_sum] at this
    simp only [Products.weigh, Prod.fst_sum, sum_sub_distrib, ← mul_sum, a.masked]
    rw [show ∑ j ∈ panel J.crew, (products C' (panel J.crew) J.named s J.base.values j).one.1 = s.blind.1 from this, Sums.values_masked]
    change _ = s.blind.1 * R.upMask (_ - _); rw [map_sub]; ring
  · have := congrArg Prod.snd one
    rw [Prod.snd_sum] at this
    simp only [Products.weigh, Prod.snd_sum, sum_sub_distrib, a.passes]
    rw [show ∑ j ∈ panel J.crew, (products C' (panel J.crew) J.named s J.base.values j).one.2 = s.blind.2 from this]
    change _ = s.blind.2 * (1 - J.base.values.passes v.mask); ring
omit F in
theorem scale_basis {S : Type} [CommRing S] {n : ℕ} (c : Chal) (s : Vec n S) (i) : ∑ k, (c k : S) * scale (Pi.single k 1) s i = scale c s i := by
  simp only [scale, ringMul, mul_sum]
  rw [sum_comm]
  refine sum_congr rfl fun e _ => ?_
  simp only [← mul_assoc, ← sum_mul]
  congr 1
  split_ifs <;> simp [Pi.single_apply]
omit F in
theorem tag_shift {S : Type} [CommRing S] {n : ℕ} (w : Vec n S) (c : Chal) (x s : Vec n S) :
    ∑ i, w i * x i + ∑ k, (c k : S) * (-16 * ∑ i, w i * scale (Pi.single k 1) s i) = ∑ i, w i * (x - 16 * scale c s) i := by
  simp only [Pi.sub_apply, Pi.mul_apply, Pi.ofNat_apply, mul_sub, sum_sub_distrib, ← scale_basis c, mul_sum]
  rw [sum_comm, sub_eq_add_neg, ← sum_neg_distrib, add_right_inj]
  refine sum_congr rfl fun i _ => ?_
  rw [← sum_neg_distrib]
  exact sum_congr rfl fun k _ => by ring

/-! ## All terms under a label -/
variable (J : Job R) (s : Hidden R) (h : p.Party → Places R) (ξ : p.Party → Twin R)
variable (panel C C') in
/-- The terms of the honest senders, with the sums `h` of their hand pads and their keys `ξ`. -/
def honest (l : Label R) (O : Finset p.Party) : l.Msg :=
  ∑ i ∈ O \ C, term panel C' J.crew J.named s J.base.values (J.noise i) (h i).join (ξ i) i l O
theorem all_terms (l : Label R) (O : Finset p.Party) : honest panel C C' J s h ξ l O + known panel C C' J.crew J.named l O =
    ∑ i ∈ O, term panel C' J.crew J.named s J.base.values (if i ∈ C then 0 else J.noise i) (if i ∈ C then 0 else h i).join
      (if i ∈ C then 0 else ξ i) i l O := by
  rw [← sum_inter_add_sum_sdiff O C, add_comm]
  refine congrArg₂ _ (sum_congr rfl fun i hi => ?_) (sum_congr rfl fun i hi => ?_)
  · simp only [if_pos (mem_inter.1 hi).2]
    exact term_mem F (F.sub (mem_inter.1 hi).2) ..
  · simp only [if_neg (mem_sdiff.1 hi).2]
omit F in
theorem sum_honest {A : Type} [AddCommMonoid A] (O : Finset p.Party) (f : p.Party → A) :
    ∑ i ∈ O, (if i ∈ C then 0 else f i) = ∑ i ∈ O \ C, f i := by
  rw [← sum_inter_add_sum_sdiff O C, sum_eq_zero fun i hi => if_pos (mem_inter.1 hi).2, zero_add]
  exact sum_congr rfl fun i hi => if_neg (mem_sdiff.1 hi).2
theorem sum_top {O : Finset p.Party} (hO : p.f < #O) (a : Name) (msg : Bytes) :
    honest panel C C' J s h ξ (.top a msg) O + known panel C C' J.crew J.named (.top a msg) O = R.digitsOf J.fixed.lead J.fixed.arc := by
  have b := Sums.adds_weighted (C' := C') F.rings.slots (O := O) (F.card ▸ hO) J.named.holds J.base.values
  rw [all_terms F]
  funext e
  simp only [term, Finset.sum_apply, ← map_sum, b.top, Pi.one_apply, one_mul]
  exact F.rings.back.1 _
theorem sum_stage {O : Finset p.Party} (hO : p.f < #O) (a : Name) (n : ℕ) (v : View) :
    honest panel C C' J s h ξ (.stage a n v) O + known panel C C' J.crew J.named (.stage a n v) O =
      (J.base.low v.chal, J.base.masked v.chal, fun i => trueTag J v.chal (tagKey C' J.named.tagKey s.tagKeys i)) := by
  have hS : #C' < #O := F.card ▸ hO
  have b := Sums.adds_weighted (C' := C') F.rings.slots (O := O) hS J.named.holds J.base.values
  rw [all_terms F]
  refine Prod.ext (funext fun i => ?_) (Prod.ext ?_ (funext fun i => Prod.ext ?_ ?_))
  · simp only [term, Prod.fst_sum, Finset.sum_apply, ← map_sum, b.low, Pi.one_apply, one_mul, Sums.values_low, F.rings.back.2.1]
  · simp only [term, Prod.fst_sum, Prod.snd_sum, ← map_sum, b.masked, Pi.one_apply, one_mul, Sums.values_masked, F.rings.back.2.2]
  · simp only [term, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply, sum_add_distrib]
    rw [Sums.sum_point F.rings.slots hS, sum_comm]
    simp only [← mul_sum, Sums.sum_point F.rings.slots hS, trueTag, tagOf, ← Sums.values_low, Rings.Outputs.low]
    exact tag_shift (n := 6) (R.weighLow _) v.chal J.base.values.point J.base.values.s₂
  · simp only [term, Prod.snd_sum, Finset.sum_apply]
    rw [Sums.sum_point F.rings.slots hS]; rfl
variable {J s h} {x : Places R}
  (hx : x = ∑ i ∈ panel J.crew \ p.signers J.crew, places (products C' (panel J.crew) J.named s J.base.values i) + ∑ i ∈ crowd C J, h i)
include hx
theorem sum_open (a : Name) (v : View) : honest panel C C' J s h ξ (.open a v) (p.signers J.crew) +
    known panel C C' J.crew J.named (.open a v) (p.signers J.crew) = s.blind * gaps J v - s.screen - x.join.weigh v := by
  have w := sum_weigh F J s v
  have t := sum_twin F (signers_lt F J.crew) default J.named.screen s.screen
  have e (y : Places R) : y.join.weigh v = weighs v y := rfl
  have e' (y : Products R) : weighs v (places y) = y.weigh v := rfl
  rw [← split_panel F] at w
  rw [all_terms F, hx]
  simp only [term, e, map_add, map_sum, e', sum_sub_distrib, t, ← w]
  rw [← map_sum, sum_honest, map_sum, crowd]
  abel
theorem sum_answer (a : Name) (v : View) (e : Twin R) :
    let m := honest panel C C' J s h ξ (.answer a v e) (p.signers J.crew) + known panel C C' J.crew J.named (.answer a v e) (p.signers J.crew)
    (∀ i ∈ p.signers J.crew, (m.1 i, m.2.1 i) = s.factor i * (e + s.screen) + bare C x.join ξ i) ∧ m.2.2 = response C J v := by
  intro m
  have hm : m = _ := all_terms F J s h ξ (.answer a v e) (p.signers J.crew)
  refine ⟨fun i hi => ?_, ?_⟩
  · let π : (Label.answer a v e).Msg →+ Twin R := .mk' (fun y => (y.1 i, y.2.1 i)) fun _ _ => rfl
    have s₁ := sum_twin F (signers_lt F J.crew) default (J.named.factor i) (s.factor i)
    have s₂ := sum_twins F (O := panel J.crew) (F.rings.panels J.crew).2 default (J.named.factor i) J.named.screen (s.factor i) s.screen
    rw [← split_panel F] at s₂
    have key : ∑ j ∈ p.signers J.crew, (if i = j then (if j ∈ C then 0 else ξ j) else 0) = if i ∈ C then 0 else ξ i := by
      rw [sum_ite_eq, if_pos hi]
    have e₁ (y : Places R) : y.join.screened i = screens i y := rfl
    have e₂ (y : Products R) : screens i (places y) = y.screened i := rfl
    have one (j) : π (term panel C' J.crew J.named s J.base.values (if j ∈ C then 0 else J.noise j) (if j ∈ C then 0 else h j).join
        (if j ∈ C then 0 else ξ j) j (.answer a v e) (p.signers J.crew)) =
        e * (twinWeight (p.signers J.crew) j default * twinPoint C' j default (J.named.factor i) (s.factor i)) +
          (products C' (panel J.crew) J.named s J.base.values j).screened i - screens i (if j ∈ C then 0 else h j) +
          if i = j then (if j ∈ C then 0 else ξ j) else 0 := by rw [← mul_assoc]; rfl
    change π m = _
    rw [hm, map_sum, sum_congr rfl fun j _ => one j, bare, e₁, hx]
    simp only [sum_add_distrib, sum_sub_distrib, ← mul_sum, key, s₁, map_add]
    rw [← map_sum, sum_honest, map_sum (screens i) _ (panel J.crew \ p.signers J.crew), crowd]
    simp only [e₂, products]
    linear_combination s₂
  · have a' := (Sums.adds_weighted (C' := C') F.rings.slots (O := p.signers J.crew) (F.card ▸ signers_lt F J.crew) J.named.holds
      J.base.values).shift v.chal
    have sh : J.base.values.shift v.chal = scale v.chal (modq J.fixed.key.1) := funext fun i => by
      have := map_scale R.upLow v.chal (modq J.fixed.key.1) i
      simp only [modq] at this
      simp only [Rings.Outputs.shift, Wire.Job.values, Job.base, ← this, F.rings.back.2.1]
    rw [hm]
    simp only [term, Prod.snd_sum, sum_add_distrib, a', sh, sum_honest, response, crowd]

end MoulinCores.Wire.First.Mid.Algebra
