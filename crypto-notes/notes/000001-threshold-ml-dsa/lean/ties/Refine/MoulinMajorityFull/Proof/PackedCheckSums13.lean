import Refine.MoulinMajorityFull.Proof.PackedCheckStepsGlue
import Refine.MoulinMajorityFull.Proof.PackedCheckSums13First
import Refine.MoulinMajorityFull.Proof.PackedCheckSums13H
import Refine.MoulinMajorityFull.Proof.PackedCheckSums15Plan
import Refine.MoulinMajorityFull.Proof.PackedCheckSums15Weighed
import Refine.MoulinMajorityFull.Proof.PackedDealFits
import Refine.MoulinMajorityFull.Proof.PackedProgCheckFits
import Refine.MoulinMajorityFull.Proof.PackedSumsList
import MoulinMajority.Proof.Packed.SizeAll
open Common MoulinMajority MoulinMajority.Packed moulin_majority_full.field
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_majority_full Shared.Games Moulin.Proof MoulinMajority Finset

variable [X : MoulinMajority.Rust.Ext] {G : Setup} {Self S : Type} {I : prep.Running Self} {line : Self → Line} {p : Role G S}
  {At : ℕ → Self → S → Prop} {t : MoulinMajority.Task G} {i : Party G} {member : Bool}

theorem sums13' (ht : Ok t) (laws : ring.HeldLaws X) (hL : CheckLaws I line p At t i member) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Common.Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq}
    {packed2 : packed.program.Packed}
    (hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2)
    {x : Self} {s : S} (hx : At 13 x s) (hv : member = true → v = vals t i (p.own s))
    (hq : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s) true m).2)
    {o : Option link.Link} (eo : I.link x = ok o) {k1 k2 ck : Usize} (hk1 : k1.val = (plan t).k1)
    (hk2 : k2.val = (plan t).k2) (hck : ck.val = t.slots) {y : Course} (hyl : y.l = l) (hyl' : y.l' = l')
    {a b : Kp} (ha : Check.Is4 a y.r₀.1) (hb : Check.Is4 b y.σ) (hσ : y.σ ≠ 0) :
    packed.check.first_step o packed2 (alloc.vec.Vec.deref own) (Array.make 2#usize [a, b] (by simp)) ck k1 k2 ⦃ r =>
      SumData member r.1.2 [(false, 16 * (plan t).k1 - 16)] (cut (16 * (plan t).k1 - 16, 0)
        (ofP (flatten (field2 t y (vals t i (p.own s)) i)) + padOver i t.parties (p.own s).streams (.opening (.ofNat 32 13)))) ⦄ := by
  obtain ⟨o', eo', hiso⟩ := hL.link 13 x s hx
  rw [eo] at eo'
  obtain rfl : o' = o := (Result.ok_injective eo').symm
  cases o' with
  | none =>
    have hm : member = false := by simpa using hiso.symm
    rw [first_step_none]
    simp [SumData, hm, alloc.vec.Vec.new]
  | some L =>
    have hm : member = true := by simpa using hiso.symm
    subst hm
    have hS := (sizes G t ht).sizes
    have hsub : ∀ j ∈ t.dealers, j ∈ t.signers := fun j hj => hS.2.2.2.2.2.2.2.1 (List.mem_toFinset.2 hj)
    have hb0 := bounds ht
    have hsz : Check.Sized (plan t) := ⟨by simp only [plan]; apply lt_max_of_lt_right; omega,
      by have := products_le ht; omega⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := hsz.bounds
    let D : Check.Dim := ⟨(plan t).k1, (plan t).k2, (plan t).k1_pow, b3, b4, b5⟩
    have hD : D.second = (plan t).second := rfl
    have hk0 : 0 < t.slots := by omega
    have hck2 : polysPerUnit t ≤ (plan t).k2 := c_le_k2 ht
    have hvv := hv rfl
    subst hvv
    unfold packed.check.first_step
    have hmul : (k1 * k2) ⦃ nn => nn.val = k1.val * k2.val ⦄ := by
      clear * - hk1 hk2 b1 b2 b3 b4 b5
      step as ⟨nn, enn⟩
      exact enn
    refine spec_bind hmul fun nn enn => ?_
    have hwg := weighed_game ht hL hc hl hT hx eo ha hb hck (len := nn) (by rw [enn, hk1, hk2])
    obtain ⟨⟨lists, pk'⟩, ewg, hwr⟩ := spec_imp_exists hwg
    obtain ⟨V, W, hR, hLi, hlenR, hxy, hW, -⟩ := hwr
    simp only [ewg, bind_tc_ok]
    have hnn : nn.val = D.k1 * D.k2 := by rw [enn, hk1, hk2]
    rw [hnn] at hLi hlenR
    have hkeep' : (true && decide (i ∈ t.signers)) = decide (i ∈ t.signers) := by simp
    have hown : decide (i ∈ t.signers) = true → Check.Tab Check.IsP (alloc.vec.Vec.deref own).val
        (32 + 16 * D.k1 + 16 * D.k2) (fun j => keptAt t (vals t i (p.own s)) (2816 + 256 * t.attempts + j)) := by
      intro hk
      have hw := hT.own.2
      rw [hkeep', hk, if_pos rfl] at hw
      exact Check.tab_of_map (by simpa [Check.deref_val, OkP] using hT.own.1) (by simpa [Check.deref_val, wordsP, ownCount] using hw)
    step with first_sums_spec' laws D hLi hck2 hlenR hxy hown k1 hk1 as ⟨sv, hsv⟩
    have hct : (count t true).1 = rest t true + 2856 + 256 * t.attempts + 16 * (plan t).k1 + 16 * (plan t).k2 := by
      simp [count]
    have hM : i ∈ t.signers → ∀ e < 2 * D.k1 - 2,
        quad4 (fun j => keptAt t (vals t i (p.own s)) (2816 + 256 * t.attempts + (32 + j))) e = mask2 t (vals t i (p.own s)) e := by
      intro _ e he
      unfold quad4 mask2 ch
      congr 1
      funext c
      have hc4 := c.isLt
      have hed : e < 2 * (plan t).k1 - 2 := he
      have hlt : 2816 + 256 * t.attempts + (32 + (8 * e + (c : ℕ))) < (count t true).1 - rest t true := by
        rw [hct]; omega
      simp only [keptAt, if_pos hlt, Packed.top, if_true]
      congr 1; omega
    have hsv' : Check.Tab Check.IsP (show alloc.vec.Vec field.Fp from sv).val (16 * (plan t).k1 - 16)
        (flatten (field2 t y (vals t i (p.own s)) i)) := by
      have hl4 : 8 * (2 * (plan t).k1 - 2) = 16 * (plan t).k1 - 16 := by omega
      rw [← hl4]
      refine hsv.congr fun n hn => ?_
      unfold flatten
      have hDk : D.k1 = (plan t).k1 := rfl
      rcases field2_code_eq hk0 hR hl.sizes.2.2 D hD y hyl hyl' i rfl hsub (W := W)
        (fun h => ⟨(hW h).1, (hW h).2.1⟩) (M := fun j => keptAt t (vals t i (p.own s)) (2816 + 256 * t.attempts + j))
        hM (n / 8) with h | h
      · simp only []
        rw [h]
      · have : n / 8 < 2 * (plan t).k1 - 2 := by omega
        exact absurd h (by omega)
    have h256 : 16 * (plan t).k1 - 16 ≤ 51200 := by
      obtain ⟨hp0, hp1⟩ := ht.facts.products
      obtain ⟨-, hk1l, -, -⟩ := Plan.k_le (plan t) hp0 hp1
      omega
    step with hL.pads 13 x s L sv (16 * (plan t).k1 - 16) _ hx eo hsv' h256 as ⟨d, hd⟩
    step as ⟨yy, eyy⟩
    simp only [SumData, if_true]
    exact ⟨d, by rw [eyy]; rfl, hd⟩

theorem first_left (ht : Ok t) (laws : ring.HeldLaws X) (hL : CheckLaws I line p At t i member) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Common.Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq}
    {packed2 : packed.program.Packed}
    (hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2)
    {x : Self} {s : S} (hx : At 13 x s) (hv : member = true → v = vals t i (p.own s))
    (hq : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s) true m).2)
    {o : Option link.Link} (eo : I.link x = ok o) {k1 k2 ck : Usize} (hk1 : k1.val = (plan t).k1)
    (hk2 : k2.val = (plan t).k2) (hck : ck.val = t.slots) {y : Course} (hyl : y.l = l) (hyl' : y.l' = l')
    {a b : Kp} (ha : Check.Is4 a y.r₀.1) (hb : Check.Is4 b y.σ) (hσ : y.σ ≠ 0) :
    packed.check.first_step o packed2 (alloc.vec.Vec.deref own) (Array.make 2#usize [a, b] (by simp)) ck k1 k2 ⦃ r =>
      (member = true → BeforeFits r.2 c t v (decide (i ∈ t.signers))) ∧ r.1.1.isSome = member ⦄ := by
  obtain ⟨o', eo', hiso⟩ := hL.link 13 x s hx
  rw [eo] at eo'
  obtain rfl : o' = o := (Result.ok_injective eo').symm
  cases o' with
  | none =>
    have hm : member = false := by simpa using hiso.symm
    rw [first_step_none, hm]
    simp
  | some L =>
    have hm : member = true := by simpa using hiso.symm
    subst hm
    have hb0 := bounds ht
    have hsz : Check.Sized (plan t) := ⟨by simp only [plan]; apply lt_max_of_lt_right; omega,
      by have := products_le ht; omega⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := hsz.bounds
    let D : Check.Dim := ⟨(plan t).k1, (plan t).k2, (plan t).k1_pow, b3, b4, b5⟩
    have hck2 : polysPerUnit t ≤ (plan t).k2 := c_le_k2 ht
    have hvv := hv rfl
    subst hvv
    unfold packed.check.first_step
    have hmul : (k1 * k2) ⦃ nn => nn.val = k1.val * k2.val ⦄ := by
      clear * - hk1 hk2 b1 b2 b3 b4 b5
      step as ⟨nn, enn⟩
      exact enn
    refine spec_bind hmul fun nn enn => ?_
    have hwg := weighed_game ht hL hc hl hT hx eo ha hb hck (len := nn) (by rw [enn, hk1, hk2])
    obtain ⟨⟨lists, pk'⟩, ewg, hwr⟩ := spec_imp_exists hwg
    obtain ⟨V, W, hR, hLi, hlenR, hxy, hW, hnk, hkk⟩ := hwr
    simp only [ewg, bind_tc_ok]
    have hnn : nn.val = D.k1 * D.k2 := by rw [enn, hk1, hk2]
    rw [hnn] at hLi hlenR
    have hkeep' : (true && decide (i ∈ t.signers)) = decide (i ∈ t.signers) := by simp
    have hown : decide (i ∈ t.signers) = true → Check.Tab Check.IsP (alloc.vec.Vec.deref own).val
        (32 + 16 * D.k1 + 16 * D.k2) (fun j => keptAt t (vals t i (p.own s)) (2816 + 256 * t.attempts + j)) := by
      intro hk
      have hw := hT.own.2
      rw [hkeep', hk, if_pos rfl] at hw
      exact Check.tab_of_map (by simpa [Check.deref_val, OkP] using hT.own.1) (by simpa [Check.deref_val, wordsP, ownCount] using hw)
    step with first_sums_spec' laws D hLi hck2 hlenR hxy hown k1 hk1 as ⟨sv, hsv⟩
    have h256 : 8 * (2 * (plan t).k1 - 2) ≤ 51200 := by
      obtain ⟨hp0, hp1⟩ := ht.facts.products
      obtain ⟨-, hk1l, -, -⟩ := Plan.k_le (plan t) hp0 hp1
      omega
    step with hL.pads 13 x s L sv _ _ hx eo hsv h256 as ⟨d, hd⟩
    step as ⟨yy, eyy⟩
    refine ⟨⟨packed2, hT.closed, ?_⟩, rfl⟩
    by_cases hki : i ∈ t.signers
    · obtain ⟨e1, e2, e3⟩ := hkk hki
      exact .inr ⟨by simp [hki], e1, e2, e3⟩
    · exact .inl ⟨by simp [hki], hnk hki⟩
theorem first_lists (ht : Ok t) (laws : ring.HeldLaws X) (hL : CheckLaws I line p At t i member) {c : packed.program.Packed}
    {v : Dealt} {vq : ℕ → Common.Fq} {l : List SlotRelation} {l' : List OpenedRelation}
    (hc : ReadyCheck c t v vq l l' (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)))
    (hl : Packed.Lists t ⟨l, l', 0, 0, 0, 0, 0, 0⟩) {own pair : alloc.vec.Vec field.Fp} {rq : alloc.vec.Vec field.Fq}
    {packed2 : packed.program.Packed}
    (hT : Taken t c v vq (member && decide (i ∈ t.parties)) (member && decide (i ∈ t.signers)) own pair rq packed2)
    {x : Self} {s : S} (hx : At 13 x s) (hv : member = true → v = vals t i (p.own s))
    (hq : member = true → ∀ m < (count t true).2, vq m = (Packed.points t i (p.own s) true m).2)
    {o : Option link.Link} (eo : I.link x = ok o) {k1 k2 ck : Usize} (hk1 : k1.val = (plan t).k1)
    (hk2 : k2.val = (plan t).k2) (hck : ck.val = t.slots) {y : Course} (hyl : y.l = l) (hyl' : y.l' = l')
    {a b : Kp} (ha : Check.Is4 a y.r₀.1) (hb : Check.Is4 b y.σ) (hσ : y.σ ≠ 0) :
    packed.check.first_step o packed2 (alloc.vec.Vec.deref own) (Array.make 2#usize [a, b] (by simp)) ck k1 k2 ⦃ r =>
      if member then ∃ ls V W, r.1.1 = some ls ∧ Reads V t v l (decide (i ∈ t.signers)) ∧
        ListsIs ls t ((plan t).k1 * (plan t).k2) (Run.of t.slots (polysPerUnit t) y.r₀.1 y.σ V) y.r₀.1 y.σ (G.point i)
          (mu t i y.σ) (weightIn t.dealers.toFinset i).1 (decide (i ∈ t.signers)) W ∧
        (i ∈ t.signers → W.1 = (combined (MoulinMajority.read v) y.r₀.1 l').x ∧
          (∀ e, algebraMap Moulin.Fp Check.Kp (W.2.1 e) = (combined (MoulinMajority.read v) y.r₀.1 l').y e) ∧
          W.2.2 = (combined (MoulinMajority.read v) y.r₀.1 l').z)
      else r.1.1 = none ⦄ := by
  obtain ⟨o', eo', hiso⟩ := hL.link 13 x s hx
  rw [eo] at eo'
  obtain rfl : o' = o := (Result.ok_injective eo').symm
  cases o' with
  | none =>
    have hm : member = false := by simpa using hiso.symm
    rw [first_step_none, hm]
    simp
  | some L =>
    have hm : member = true := by simpa using hiso.symm
    subst hm
    have hS := (sizes G t ht).sizes
    have hb0 := bounds ht
    have hsz : Check.Sized (plan t) := ⟨by simp only [plan]; apply lt_max_of_lt_right; omega,
      by have := products_le ht; omega⟩
    obtain ⟨b1, b2, b3, b4, b5⟩ := hsz.bounds
    let D : Check.Dim := ⟨(plan t).k1, (plan t).k2, (plan t).k1_pow, b3, b4, b5⟩
    have hck2 : polysPerUnit t ≤ (plan t).k2 := c_le_k2 ht
    have hvv := hv rfl
    subst hvv
    unfold packed.check.first_step
    have hmul : (k1 * k2) ⦃ nn => nn.val = k1.val * k2.val ⦄ := by
      clear * - hk1 hk2 b1 b2 b3 b4 b5
      step as ⟨nn, enn⟩
      exact enn
    refine spec_bind hmul fun nn enn => ?_
    have hwg := weighed_game ht hL hc hl hT hx eo ha hb hck (len := nn) (by rw [enn, hk1, hk2])
    obtain ⟨⟨lists, pk'⟩, ewg, hwr⟩ := spec_imp_exists hwg
    obtain ⟨V, W, hR, hLi, hlenR, hxy, hW, -⟩ := hwr
    simp only [ewg, bind_tc_ok]
    have hnn : nn.val = D.k1 * D.k2 := by rw [enn, hk1, hk2]
    have hLi' := hLi
    rw [hnn] at hLi hlenR
    have hkeep' : (true && decide (i ∈ t.signers)) = decide (i ∈ t.signers) := by simp
    have hown : decide (i ∈ t.signers) = true → Check.Tab Check.IsP (alloc.vec.Vec.deref own).val
        (32 + 16 * D.k1 + 16 * D.k2) (fun j => keptAt t (vals t i (p.own s)) (2816 + 256 * t.attempts + j)) := by
      intro hk
      have hw := hT.own.2
      rw [hkeep', hk, if_pos rfl] at hw
      exact Check.tab_of_map (by simpa [Check.deref_val, OkP] using hT.own.1) (by simpa [Check.deref_val, wordsP, ownCount] using hw)
    step with first_sums_spec' laws D hLi hck2 hlenR hxy hown k1 hk1 as ⟨sv, hsv⟩
    have h256 : 8 * (2 * (plan t).k1 - 2) ≤ 51200 := by
      obtain ⟨hp0, hp1⟩ := ht.facts.products
      obtain ⟨-, hk1l, -, -⟩ := Plan.k_le (plan t) hp0 hp1
      omega
    step with hL.pads 13 x s L sv _ _ hx eo hsv h256 as ⟨d, hd⟩
    step as ⟨yy, eyy⟩
    simp only [if_true]
    have hnn' : nn.val = (plan t).k1 * (plan t).k2 := hnn
    rw [hnn'] at hLi'
    exact ⟨lists, V, W, rfl, hR, hLi', hW⟩
end Refine.MoulinMajorityFull.Packed
