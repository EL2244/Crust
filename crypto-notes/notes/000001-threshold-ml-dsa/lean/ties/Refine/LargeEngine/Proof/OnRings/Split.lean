import Refine.LargeEngine.Proof.OnRings.Simple
/-! # The coordinates of an element over the points -/
noncomputable section
namespace Refine.LargeEngine.Calls
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust large_engine Finset Classical Refine.SeedEngine
open large_engine.base (Ring Planes)
open Proof
open Proof.OnRings Polynomial

section
variable {R : Type} [CommRing R]
theorem coeff_short (d : ℕ) (P : ℕ → R) (i : ℕ) : (∑ t ∈ range d, C (P t) * X ^ t).coeff i = if i < d then P i else 0 := by
  simp [coeff_X_pow]
theorem degree_short (d : ℕ) (P : ℕ → R) : (∑ t ∈ range d, C (P t) * X ^ t).degree < (d : WithBot ℕ) :=
  (degree_lt_iff_coeff_zero _ _).2 fun i hi => by rw [coeff_short, if_neg (by omega)]
theorem coeff_rest {d : ℕ} (m P : ℕ → R) {p : R[X]} (h : X ^ d - ∑ i ∈ range d, C (m i) * X ^ i ∣ p - ∑ t ∈ range d, C (P t) * X ^ t)
    {i : ℕ} (hi : i < d) : (p %ₘ (X ^ d - ∑ i ∈ range d, C (m i) * X ^ i)).coeff i = P i := by
  nontriviality R
  have monic := monic_X_pow_sub (degree_short d m)
  rw [modByMonic_eq_of_dvd_sub monic h, (modByMonic_eq_self_iff monic).2, coeff_short, if_pos hi]
  rw [degree_sub_eq_left_of_degree_lt (by rw [degree_X_pow]; exact degree_short d m), degree_X_pow]
  exact degree_short d P
/-- The top coefficient moves down. -/
theorem top_down (d a : ℕ) (m P : ℕ → R) : X ^ d - ∑ i ∈ range d, C (m i) * X ^ i ∣ ∑ t ∈ range (a + d + 1), C (P t) * X ^ t -
    ∑ t ∈ range (a + d), C (P t + if a ≤ t ∧ t < a + d then P (a + d) * m (t - a) else 0) * X ^ t := by
  refine ⟨C (P (a + d)) * X ^ a, ?_⟩
  simp only [sum_range_succ, map_add, add_mul, sum_add_distrib]
  rw [add_sub_add_left_eq_sub, sum_range_add, sum_eq_zero fun t ht => by rw [if_neg (by have := mem_range.1 ht; omega), map_zero, zero_mul],
    zero_add, sub_mul, sum_mul]
  congr 1
  · ring
  · refine sum_congr rfl fun t ht => ?_
    rw [if_pos ⟨by omega, by have := mem_range.1 ht; omega⟩, Nat.add_sub_cancel_left, map_mul]
    ring
end

variable {ρ : Ring}
/-- Coefficient i of what x^32 is over the points. -/
def tail (ρ : Ring) (i : ℕ) : Pt ρ := match ρ with | .Q => 0 | ρ => elem ρ fun c => ((nats (poly.MINIMAL.val[i]!).val).getD c 0 : ℕ)
theorem tail_eq (q : ρ ≠ .Q) (i : ℕ) : tail ρ i = elem ρ fun c => ((nats (poly.MINIMAL.val[i]!).val).getD c 0 : ℕ) := by
  cases ρ <;> first | exact absurd rfl q | rfl
theorem minimal_eq (ρ : Ring) :
    minimal ρ = X ^ (degreeOf ρ / coords ρ) - ∑ i ∈ range (degreeOf ρ / coords ρ), C (tail ρ i) * X ^ i := by
  by_cases q : ρ = .Q
  · subst q
    rw [sum_eq_zero fun i _ => by rw [show tail .Q i = 0 from rfl, map_zero, zero_mul], sub_zero]
    rfl
  · have : degreeOf ρ / coords ρ = 32 := by rw [degree_eq q, coords_eq q]
    simp only [this, tail_eq q]
    unfold minimal
    split
    · exact absurd rfl q
    · rfl

variable {Self : Type} {ty : UScalarTy} (B : base.Base Self (UScalar ty)) [L : Laws B ρ] (h : ρ ≠ .Huge) (q : ρ ≠ .Q)
include L h

theorem add_times_spec (all : Planes Self (UScalar ty)) (g : Grid) (hg : Holds ρ all g) (p8 : g.planes = 8) (a : Usize) (ha : a.val < g.count)
    (x : U64) (s : ℤ) (hx : IsScalar ρ x s) (p : Element) (f : ℕ → ℤ) (hp : IsRow ρ p.val f) :
    check.ring.add_times B all a x p ⦃ r => Holds ρ r { g with val := fun d t => g.val d t + if t = a.val then s * f d else 0 } ⦄ := by
  unfold check.ring.add_times check.ring.add_times_loop
  refine index_loop _ (fun k r => Holds ρ r { g with val := fun d t => g.val d t + if d < k ∧ t = a.val then s * f d else 0 })
    _ _ _ _ (by simp) (holds_congr hg rfl rfl fun _ _ _ _ => by simp) ?_ ?_
  · rintro d it it' o hd e ho
    have hd : d.val < 8 := hd
    simp only [check.ring.add_times_loop.body, e, bind_tc_ok]
    step with Planes.plane_mut_spec B o _ ho d (p8 ▸ hd) as ⟨l, back, hl, hback⟩
    step with Turns.array_at p d hd as ⟨i, hi⟩
    step with Base.mul_spec B x i s (f d.val) h hx (hi ▸ row_eight.1 hp _ hd) as ⟨v, hv⟩
    step with Base.put_spec B l a v (ha.trans_le (room hl)) as ⟨l', _, hl'⟩
    have val := value_of_scalar h hv
    refine ⟨_, rfl, holds_congr (hback l' (fun t => g.val d.val t + if t = a.val then s * f d.val else 0)
      (plane_add hl (hl' hl.reduced val.1) (fun t _ => ?_) fun t ht => if_neg (by omega))) rfl rfl fun c _ t _ => ?_⟩
    · rw [val.2]; simp
    · simp only [Grid.setPlane, Function.update_apply]
      by_cases c' : c = d.val
      · simp [c']
      · simp only [c', if_false, show c < d.val + 1 ↔ c < d.val by omega]
  · rintro it it' o e ho
    simp only [check.ring.add_times_loop.body, e, bind_tc_ok]
    exact ⟨_, rfl, holds_congr ho rfl rfl fun c hc _ _ => by simp [show c < 8 from p8 ▸ hc]⟩

include q
theorem column_spec (i : Usize) (hi : i.val < 32) (col : Element) :
    check.ring.add_minimal_loop0 B ⟨0#usize, 8#usize⟩ i col ⦃ r => IsElem ρ r (tail ρ i.val) ⦄ := by
  unfold check.ring.add_minimal_loop0
  refine spec_mono (fill_loop _ (fun c v => IsScalar ρ v ((nats (poly.MINIMAL.val[i.val]!).val).getD c 0 : ℕ)) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r hr => ?_
  · rintro c it it' x - hc e - -
    simp only [check.ring.add_minimal_loop0.body, e, bind_tc_ok]
    step with Turns.array_at poly.MINIMAL i hi as ⟨a, ha⟩
    step with Turns.array_at a c hc as ⟨v, hv⟩
    step with Base.of_spec B v (fun e => absurd e q) as ⟨u, hu⟩
    step as ⟨y, hy⟩
    exact ⟨u, by rwa [Turns.nats_getD, ← ha, ← hv, ← scalar_eq h], by rw [hy]⟩
  · rintro it it' x e
    simp [check.ring.add_minimal_loop0.body, e]
  · rw [tail_eq q]
    exact elem_of_full q (row_eight.2 fun c hc => hr.1 c (by simp) hc)

theorem add_minimal_spec (all : Planes Self (UScalar ty)) (n : ℕ) (P : ℕ → Pt ρ) (hg : Holds ρ all (.ofPoints ρ n P)) (top a i : Usize)
    (ht : top.val < n) (ha : a.val < top.val) (hi : i.val < 32) : check.ring.add_minimal B all top a i ⦃ r =>
      Holds ρ r (.ofPoints ρ n fun t => P t + if t = a.val then P top.val * tail ρ i.val else 0) ⦄ := by
  have w := coords_eq q
  unfold check.ring.add_minimal check.ring.add_minimal_loop1
  step with column_spec B h q i hi as ⟨col, hcol⟩
  refine index_loop _ (fun k (s : Planes Self (UScalar ty) × Element) => Holds ρ s.1 ⟨coords ρ, n, fun d t => coord ρ (P t) d +
      if t = a.val then ∑ c ∈ range k, coord ρ (tail ρ i.val * zed ρ ^ c) d * coord ρ (P top.val) c else 0⟩ ∧
    IsElem ρ s.2 (tail ρ i.val * zed ρ ^ k)) _ _ _ _ (by simp)
    ⟨holds_congr hg rfl rfl fun _ _ _ _ => by simp [Grid.ofPoints], by simpa using hcol⟩ ?_ ?_
  · rintro c it it' ⟨o, col⟩ hc e ⟨ho, el⟩
    have hc : c.val < 8 := hc
    simp only [check.ring.add_minimal_loop1.body, e, bind_tc_ok]
    step with Planes.plane_spec B o _ ho c (w ▸ hc) as ⟨l, hl⟩
    step with Base.get_spec B l top (ht.trans_le (room hl)) as ⟨x, hx⟩
    have val := value_of_lane h hl.reduced hx (hl.inside _ ht)
    have sc : IsScalar ρ x x.val := by
      refine ⟨?_, by rw [scalar_eq h]⟩
      have := got_lane h hl.reduced hx ▸ hl.reduced top.val
      cases ρ <;> first | trivial | exact absurd rfl q | exact Nat.lt_succ_iff.1 this
    step with add_times_spec B h o _ ho w a (ha.trans ht) x _ sc col _ el as ⟨o', ho'⟩
    step with points.double_spec B h col (row_good el) as ⟨col', _, hd⟩
    refine ⟨_, rfl, holds_congr ho' rfl rfl fun d _ t _ => ?_, by rw [pow_succ', mul_left_comm]; exact hd _ q el⟩
    have := val.2
    simp only [if_neg ha.ne', add_zero] at this
    dsimp only
    split
    · rw [sum_range_succ]; push_cast; rw [this]; ring
    · rw [add_zero]
  · rintro it it' ⟨o, col⟩ e ⟨ho, -⟩
    simp only [check.ring.add_minimal_loop1.body, e, bind_tc_ok]
    refine ⟨_, rfl, holds_congr ho rfl rfl fun d _ t _ => ?_⟩
    simp only [Grid.ofPoints]
    rw [coord_add]
    split
    · rw [mul_comm (P _), coord_mul, w]; push_cast; rfl
    · rw [coord_zero]; simp

theorem lower_inner (all : Planes Self (UScalar ty)) (n : ℕ) (P : ℕ → Pt ρ) (hg : Holds ρ all (.ofPoints ρ n P)) (low top : Usize)
    (hl : low.val = 32) (ht : top.val < n) (a : ℕ) (ha : top.val = a + 32) : check.ring.lower_loop0_loop0 B ⟨0#usize, low⟩ all low top ⦃ r =>
      Holds ρ r (.ofPoints ρ n fun t => P t + if a ≤ t ∧ t < a + 32 then P (a + 32) * tail ρ (t - a) else 0) ⦄ := by
  unfold check.ring.lower_loop0_loop0
  refine index_loop _ (fun k r => Holds ρ r (.ofPoints ρ n fun t => P t + if a ≤ t ∧ t < a + k then P (a + 32) * tail ρ (t - a) else 0))
    _ _ _ _ (by simp) (by convert hg using 3; rw [if_neg (by simp), add_zero]) ?_ ?_
  · rintro i it it' o hi e ho
    simp only [check.ring.lower_loop0_loop0.body, e, bind_tc_ok]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with add_minimal_spec B h q o n _ ho top i2 i ht (by omega) (by omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, ?_⟩
    convert ho' using 3 with t
    rw [if_neg (show ¬ (a ≤ top.val ∧ top.val < a + i.val) by omega), add_zero, ha]
    by_cases c : t = i2.val
    · rw [if_pos c, if_pos (by omega), if_neg (by omega), add_zero, show t - a = i.val by omega]
    · rw [if_neg c, add_zero]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' o e ho
    simp only [check.ring.lower_loop0_loop0.body, e, bind_tc_ok]
    exact ⟨_, rfl, hl ▸ ho⟩

omit q in
theorem lower_spec (all : Planes Self (UScalar ty)) (P : ℕ → Pt ρ) (hg : Holds ρ all (.ofPoints ρ (degreeOf ρ) P)) (low : Usize)
    (hl : low.val = degreeOf ρ / coords ρ) : check.ring.lower B all low ⦃ r => ∃ P', Holds ρ r (.ofPoints ρ (degreeOf ρ) P') ∧
      ∀ i < low.val, P' i = ((∑ t ∈ range (degreeOf ρ), C (P t) * X ^ t) %ₘ minimal ρ).coeff i ⦄ := by
  have hn : all.count.val = degreeOf ρ := hg.count
  have le : low.val ≤ degreeOf ρ := hl ▸ Nat.div_le_self _ _
  unfold check.ring.lower check.ring.lower_loop0
  step as ⟨m, hm⟩
  refine index_loop _ (fun k r => ∃ P', Holds ρ r (.ofPoints ρ (degreeOf ρ) P') ∧
    minimal ρ ∣ ∑ t ∈ range (degreeOf ρ), C (P t) * X ^ t - ∑ t ∈ range (degreeOf ρ - k), C (P' t) * X ^ t) _ _ _ _ (by simp)
    ⟨P, hg, by simp⟩ ?_ ?_
  · rintro k it it' o hk e ⟨P', ho, dvd⟩
    have q : ρ ≠ .Q := fun q => by subst q; simp only [degreeOf, coords] at hn hl; omega
    have d := degree_eq q
    have w := coords_eq q
    have hl' : low.val = 32 := by rw [hl, d, w]
    simp only [check.ring.lower_loop0.body, e, bind_tc_ok]
    step as ⟨i, hi⟩
    step as ⟨top, htop⟩
    step with lower_inner B h q o _ P' ho low top hl' (by omega) (top.val - 32) (by omega) as ⟨o', ho'⟩
    refine ⟨_, rfl, _, ho', ?_⟩
    have := top_down 32 (top.val - 32) (tail ρ) P'
    rw [show 32 = degreeOf ρ / coords ρ from hl'.symm.trans hl, ← minimal_eq, ← hl, hl'] at this
    rw [show degreeOf ρ - k.val = top.val - 32 + 32 + 1 by omega] at dvd
    rw [show degreeOf ρ - (k.val + 1) = top.val - 32 + 32 by omega]
    simpa using dvd.add this
  · rintro it it' o e ⟨P', ho, dvd⟩
    simp only [check.ring.lower_loop0.body, e, bind_tc_ok]
    refine ⟨_, rfl, P', ho, fun i hi => ?_⟩
    rw [show degreeOf ρ - m.val = degreeOf ρ / coords ρ by omega, minimal_eq] at dvd
    rw [minimal_eq, coeff_rest _ _ dvd (hl ▸ hi)]

omit L h q in
@[step] theorem split_spec {Self L T S G U R : Type} (C : check.ring.Check Self L T S G U R (UScalar ty)) {I : Sight ρ L T S G U R}
    [K : CheckLaws C ρ I] (a : L) (x : Chk ρ) (ha : I.one a x) : check.ring.split C a ⦃ r => Holds ρ r (splitOf ρ x) ⦄ := by
  have W := words64 C.baseHeldInst.BaseInst
  have := degree_le ρ
  have := coords_le ρ
  have := coords_pos ρ
  unfold check.ring.split
  rw [K.ring]
  simp only [bind_tc_ok]
  step as ⟨w, hw⟩
  step as ⟨n, hn⟩
  step with Planes.new_spec C.baseHeldInst.BaseInst w n (by omega) (by omega) as ⟨p, hp⟩
  step as ⟨low, hlow⟩
  rw [hw, hn] at hp hlow
  step with Planes.plane_mut_spec C.baseHeldInst.BaseInst p _ hp 0#usize this as ⟨l, back, hl, hback⟩
  step with Check.write_spec C l 0#usize a x ha (by simpa [Grid.zero] using room hl) (by simp) hl.reduced as ⟨s, hs⟩
  have pl : Plane ρ (degreeOf ρ) s.val (coef ρ x) :=
    plane_add hl hs (fun i hi => by simp [Grid.zero, show i < degreeOf ρ from hi]) fun i hi => by simp [show ¬ i < degreeOf ρ from hi.not_gt]
  have all : Holds ρ (back s) (.ofPoints ρ (degreeOf ρ) fun t => (coef ρ x t : Pt ρ)) := holds_congr (hback s _ pl) rfl rfl fun c _ t _ => by
    simp only [Grid.ofPoints, Grid.setPlane, Grid.zero, Function.update_apply]
    rw [coord_int]
    by_cases e : c = 0 <;> simp [e]
  step with lower_spec C.baseHeldInst.BaseInst K.computes _ _ all low hlow as ⟨P, o, ho, hP⟩
  refine spec_mono (Planes.part_spec C.baseHeldInst.BaseInst o _ ho 0#usize low (by simpa [hlow, Grid.ofPoints] using Nat.div_le_self _ _)) fun r hr => ?_
  refine holds_congr hr rfl hlow fun c _ t ht => ?_
  simp only [Grid.part, Grid.ofPoints, splitOf]
  rw [← hP t ht]; simp

end Refine.LargeEngine.Calls
