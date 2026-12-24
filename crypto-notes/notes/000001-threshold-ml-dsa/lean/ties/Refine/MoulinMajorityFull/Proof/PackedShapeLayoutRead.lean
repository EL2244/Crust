import Refine.MoulinMajorityFull.Proof.CodeLoop
import Refine.MoulinMajorityFull.Proof.PackedShapeLayout
import Refine.MoulinMajorityFull.Proof.PointsSpecBase
open MoulinMajority.Check
open moulin_majority_full.hadamard
noncomputable section
namespace Refine.MoulinMajorityFull.Packed
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full MoulinMajority
open Refine.MoulinMajorityFull.Turns (span_loop nextOf)
variable {F : Type} {I : field.Scalar F} {m : ℕ}

def coefPlace (k g : ℕ) : ℕ := k * (ceilDiv 256 k * (g / 256) + g % 256 % ceilDiv 256 k) + g % 256 / ceilDiv 256 k

theorem unitPlace_coef {k : ℕ} (hk : 2 ≤ k) (U p : ℕ) (hp : p < 256) :
    unitPlace k (ceilDiv 256 k * k * U + p) = coefPlace k (256 * U + p) ∧ coefPlace k (256 * U + p) < ceilDiv 256 k * k * (U + 1) := by
  have hc := per_pos k (by omega)
  have hck := le_per_mul k (by omega)
  have hs : p / ceilDiv 256 k < k := by rw [Nat.div_lt_iff_lt_mul hc]; nlinarith
  have hi : p % ceilDiv 256 k < ceilDiv 256 k := Nat.mod_lt _ hc
  have e := unitPlace_eq (k := k) (by omega) (u := U) hs hi
  rw [Nat.div_add_mod] at e
  have h1 : (256 * U + p) / 256 = U := by omega
  have h2 : (256 * U + p) % 256 = p := by omega
  refine ⟨by rw [e, coefPlace, h1, h2], ?_⟩
  rw [coefPlace, h1, h2]
  have : k * (ceilDiv 256 k * U + p % ceilDiv 256 k) + p / ceilDiv 256 k < k * (ceilDiv 256 k * U + p % ceilDiv 256 k + 1) := by nlinarith
  have h3 : ceilDiv 256 k * U + p % ceilDiv 256 k + 1 ≤ ceilDiv 256 k * (U + 1) := by nlinarith
  nlinarith

theorem coef_inner_spec {β : Type} (R : F → β → Prop) (f : ℕ → β) (k size u : Usize) (x : Slice F) (units : ℕ)
    (hk : 2 ≤ k.val) (hk' : k.val ≤ 256) (hs : size.val = ceilDiv 256 k.val * k.val) (hu : u.val < units)
    (hx : x.val.length = units * size.val) (hb : x.val.length + 512 ≤ Usize.max)
    (hR : ∀ i (h : i < x.val.length), R x.val[i] (f i)) (out : alloc.vec.Vec F) (ho : out.val.length = 256 * u.val)
    (hR0 : ∀ g (h : g < out.val.length), R out.val[g] (f (coefPlace k.val g))) :
    packed.layout.by_coefficient_loop0_loop0 ⟨0#usize, SYLVESTER⟩ k x size out u ⦃ r =>
      r.val.length = 256 * (u.val + 1) ∧ ∀ g (h : g < r.val.length), R r.val[g] (f (coefPlace k.val g)) ⦄ := by
  have hsy : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  unfold packed.layout.by_coefficient_loop0_loop0
  refine span_loop _ (fun p (v : alloc.vec.Vec F) => v.val.length = 256 * u.val + p ∧
    ∀ g (h : g < v.val.length), R v.val[g] (f (coefPlace k.val g))) _ _ _ _ (by simp) ⟨by simpa using ho, hR0⟩ ?_ ?_
  · intro p it it' v hp e ⟨h1, h2⟩
    have hp' : p.val < 256 := by rw [← hsy]; exact hp
    simp only [packed.layout.by_coefficient_loop0_loop0.body, e, bind_tc_ok]
    have hU : size.val * (u.val + 1) ≤ x.val.length := by rw [hx, Nat.mul_comm units]; exact Nat.mul_le_mul_left _ hu
    have hsz : 256 ≤ size.val := by rw [hs]; exact le_per_mul _ (by omega)
    obtain ⟨e1, e2⟩ := unitPlace_coef hk u.val p.val hp'
    rw [← hs] at e1 e2
    step as ⟨i0, hi0⟩
    step as ⟨i1, hi1⟩
    step with unit_place_spec k i1 hk hk' (by rw [hi1, hi0]; nlinarith) as ⟨y, hy⟩
    rw [hi1, hi0, e1] at hy
    have hyl : y.val < x.val.length := by rw [hy]; nlinarith
    step as ⟨z, hz⟩
    have hlen : v.val.length < Usize.max := by rw [h1]; nlinarith
    step as ⟨v', hv'⟩
    refine ⟨_, rfl, by simp [hv', h1]; omega, ?_⟩
    intro g hg
    simp only [hv'] at hg ⊢
    rw [List.getElem_append]
    split
    · exact h2 g ‹_›
    · have hg' : g = 256 * u.val + p.val := by simp at hg; omega
      simp only [List.getElem_singleton]
      rw [hz, hg', ← hy]
      exact hR y.val hyl
  · intro it it' v e ⟨h1, h2⟩
    simp only [packed.layout.by_coefficient_loop0_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by rw [h1, hsy]; ring, h2⟩

theorem idxOf_nodup {l : List ℕ} (hl : l.Nodup) {p : ℕ} (hp : p < l.length) : l.idxOf l[p] = p := by
  have h1 : l.idxOf l[p] < l.length := List.idxOf_lt_length_iff.2 (List.getElem_mem hp)
  have h2 : l[l.idxOf l[p]] = l[p] := List.getElem_idxOf h1
  exact (hl.getElem_inj_iff).1 h2

@[step] theorem layout_by_coefficient_spec {β : Type} (R : F → β → Prop) (f : ℕ → β) (k : Usize) (x : Slice F) (u : ℕ)
    (hk : 2 ≤ k.val) (hk' : k.val ≤ 256) (hx : x.val.length = u * (ceilDiv 256 k.val * k.val))
    (hb : x.val.length + 512 ≤ Usize.max) (hR : ∀ i (h : i < x.val.length), R x.val[i] (f i)) :
    packed.layout.by_coefficient I k x ⦃ r => r.val.length = 256 * u ∧
      ∀ g (h : g < r.val.length), R r.val[g] (f (coefPlace k.val g)) ⦄ := by
  have hsy : SYLVESTER.val = 256 := by unfold SYLVESTER; rfl
  have hck := per_mul_le k.val (by omega)
  have hck' := le_per_mul k.val (by omega)
  unfold packed.layout.by_coefficient packed.layout.by_coefficient_loop0
  step with pk_div_ceil_spec SYLVESTER k (by omega) as ⟨c, hc⟩
  rw [hsy] at hc
  have hcs : c.val * k.val ≤ 512 := by rw [hc]; omega
  step as ⟨size, hsz⟩
  have hsz' : size.val = ceilDiv 256 k.val * k.val := by rw [hsz, hc]
  have hpos : 0 < size.val := by omega
  step as ⟨lv, hlv⟩
  have hmod : x.val.length % size.val = 0 := by rw [hx, hsz']; simp
  have hdiv : x.val.length / size.val = u := by rw [hx, hsz']; exact Nat.mul_div_cancel _ (by omega)
  split
  · step as ⟨i3, hi3⟩
    have hm : i3.val * SYLVESTER.val ≤ x.val.length := by
      rw [hi3, hsy, Slice.len_val, hdiv, hx]; exact Nat.mul_le_mul_left _ hck'
    step as ⟨i4, hi4⟩
    step as ⟨i6, hi6⟩
    have hi6' : i6.val = u := by rw [hi6, Slice.len_val, hdiv]
    refine span_loop _ (fun U (v : alloc.vec.Vec F) => v.val.length = 256 * U ∧
      ∀ g (h : g < v.val.length), R v.val[g] (f (coefPlace k.val g))) _ _ _ _ (by simp)
      ⟨by simp [Code.with_capacity_val], by simp [Code.with_capacity_val]⟩ ?_ ?_
    · intro U it it' v hU e ⟨h1, h2⟩
      simp only [packed.layout.by_coefficient_loop0.body, e, bind_tc_ok]
      step with coef_inner_spec R f k size U x u hk hk' hsz' (by omega) (by rw [hx, hsz']) hb hR v h1 h2 as ⟨w, hw1, hw2⟩
      exact ⟨_, rfl, hw1, hw2⟩
    · intro it it' v e ⟨h1, h2⟩
      simp only [packed.layout.by_coefficient_loop0.body, e, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, by rw [h1, hi6'], h2⟩
  · rename_i hne
    exact absurd ((UScalar.eq_equiv _ _).2 (by rw [hlv]; simpa using hmod)) hne

@[step] theorem layout_filled_spec (L : Laws I m) (count : Usize) (places : Slice Usize) (x : Slice F)
    (hl : places.val.length = x.val.length) (hd : (places.val.map (·.val)).Nodup) (hc : ∀ p ∈ places.val, p.val < count.val)
    (gx : Goods L x.val) :
    packed.layout.filled I count places x ⦃ r => Goods L r.val ∧ r.val.map L.val = (List.range count.val).map fun n =>
      if n ∈ places.val.map (·.val) then (x.val.map L.val).getD ((places.val.map (·.val)).idxOf n) 0 else 0 ⦄ := by
  set P := places.val.map (·.val) with hP
  have hPl : P.length = x.val.length := by simp [hP, hl]
  obtain ⟨z, ez0, gz, ez⟩ := spec_imp_exists L.zero
  unfold packed.layout.filled packed.layout.filled_loop
  have e1 : Slice.len places = Slice.len x := (UScalar.eq_equiv _ _).2 (by simp [hl])
  simp only [e1, if_true, ez0, bind_tc_ok]
  step with alloc.vec.from_elem_spec _ z count (L.clone z) as ⟨o, ho1, ho2⟩
  refine span_loop _ (fun p (v : alloc.vec.Vec F) => v.val.length = count.val ∧ Goods L v.val ∧
    v.val.map L.val = (List.range count.val).map fun n =>
      if n ∈ P.take p then (x.val.map L.val).getD (P.idxOf n) 0 else 0) _ _ _ _ (by simp)
    ⟨by simp [ho1], by intro y hy; rw [ho1] at hy; rw [(List.eq_of_mem_replicate hy)]; exact gz,
      by simp [ho1, ez]⟩ ?_ ?_
  · intro p it it' v hp e ⟨h1, h2, h3⟩
    have hp' : p.val < x.val.length := by simpa using hp
    have hpp : p.val < places.val.length := by omega
    simp only [packed.layout.filled_loop.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨q, hq⟩
    have hqc : q.val < count.val := by rw [hq]; exact hc _ (List.getElem_mem _)
    have hPp : P[p.val]'(by omega) = q.val := by simp [hP, hq]
    step as ⟨y, back, hy, hback⟩
    subst hback
    refine ⟨_, rfl, by simp [h1], ?_, ?_⟩
    · intro w hw
      simp only [alloc.vec.Vec.set_val_eq] at hw
      rcases List.mem_or_eq_of_mem_set hw with hw | hw
      · exact h2 w hw
      · rw [hw, ha]; exact gx _ (List.getElem_mem _)
    · rw [alloc.vec.Vec.set_val_eq, List.map_set, h3]
      have hPp' : p.val < P.length := by omega
      have ht : P.take (p.val + 1) = P.take p.val ++ [P[p.val]] := by
        rw [List.take_add_one, List.getElem?_eq_getElem hPp', Option.toList_some]
      apply List.ext_getElem (by simp)
      intro n hn1 hn2
      simp only [List.getElem_set, List.getElem_map, List.getElem_range]
      by_cases hn : q.val = n
      · subst hn
        have hm : q.val ∈ P.take (p.val + 1) := by rw [ht, hPp]; simp
        rw [if_pos rfl, if_pos hm, ← hPp, idxOf_nodup hd hPp']
        simp [List.getD_eq_getElem?_getD, List.getElem?_eq_getElem hp', ha]
      · rw [if_neg hn]
        have : n ∈ P.take (p.val + 1) ↔ n ∈ P.take p.val := by
          rw [ht, List.mem_append, List.mem_singleton, hPp]; constructor
          · rintro (h | h); exact h; exact absurd h.symm hn
          · exact Or.inl
        simp only [this]
  · intro it it' v e ⟨h1, h2, h3⟩
    simp only [packed.layout.filled_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h2, ?_⟩
    rw [h3, List.take_of_length_le (by simp [hPl])]
end Refine.MoulinMajorityFull.Packed
