import Refine.SeedEngine.Proof.Lam.Times
import Refine.SeedEngine.Proof.K
/-! # Inverses and the image of z, by Newton's rule -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

variable {w : ℕ} {val : W → ℕ}
/-- An array of words as an element of the check ring. -/
abbrev inL (n : ℕ) (val : W → ℕ) {N : Usize} (a : Array W N) : Lam n := ev (num (Lam n) val) (genL n) a

theorem cast_two (v : ℕ) : (v : K) = (v.testBit 0).toNat := by
  rw [← cast_mod_pow (n := 1) (by simpa using (CharTwo.two_eq_zero : (2 : K) = 0)) v, Nat.toNat_testBit]; simp
theorem red_inL {n : ℕ} (h : 1 ≤ n) {N : Usize} (a : Array W N) : redL h (inL n val a) = ev (num K val) gen a := by
  rw [inL, ev_map, num_map, redL_gen]
theorem elK_sm (a : k.K) : elK a = sm gen 256 fun i => ((bit a.val i).toNat : K) := by
  rw [elK_bits]; exact sum_congr rfl fun i _ => by simp only [bit_eq]
theorem ev_set_zero (a : Array W 256#usize) {v : W} {c : R} (h : φ v = rd φ a.val 0 + c) : ev φ x (a.set 0#usize v) = ev φ x a + c := by
  have := sm_one (x := x) (d := 256) (a := 0) c (by norm_num)
  rw [pow_zero, mul_one] at this
  rw [← this]
  refine (sm_congr fun i _ => ?_).trans (sm_add _ _ _)
  rw [Array.set_val_eq, rd_set, len_array]
  by_cases e : i = 0 <;> simp [e, h]
theorem taylor (m : ℕ) (z y : R) : y ^ 2 ∣ modulusE m (z + y) - modulusE m z - slopeE m z * y := by
  obtain ⟨c, e⟩ := ((modulusE m (Polynomial.X : Polynomial ℤ)).map (algebraMap ℤ R)).binomExpansion z y
  rw [Polynomial.derivative_map] at e
  simp only [Polynomial.eval_map_algebraMap, aeval_modulusE] at e
  exact ⟨c, by rw [e, slopeE]; ring⟩
theorem slope_dvd (m : ℕ) (z y : R) : y ∣ slopeE m (z + y) - slopeE m z := by
  have := Polynomial.sub_dvd_eval_sub (z + y) z ((Polynomial.derivative (modulusE m (Polynomial.X : Polynomial ℤ))).map (algebraMap ℤ R))
  simpa only [Polynomial.eval_map_algebraMap, add_sub_cancel_left, slopeE] using this
/-- One step of Newton's rule on a root and on the inverse of the slope doubles the precision. -/
theorem hensel {m : ℕ} {t z h : R} (a : t ∣ modulusE m z) (b : t ∣ (slopeE m z * h - 1) ^ 2) :
    let h' := h * (2 - slopeE m z * h)
    let z' := z - modulusE m z * h'
    t ^ 2 ∣ modulusE m z' ∧ t ^ 2 ∣ (slopeE m z' * h' - 1) ^ 2 := by
  intro h' z'
  have ez : z' = z + -(modulusE m z * h') := sub_eq_add_neg ..
  have y : t ∣ -(modulusE m z * h') := (a.mul_right _).neg_right
  refine ⟨?_, pow_dvd_pow_of_dvd ?_ 2⟩
  · have := (pow_dvd_pow_of_dvd y 2).trans (taylor m z _)
    rw [← ez] at this
    have e : modulusE m z' = (modulusE m z' - modulusE m z - slopeE m z * -(modulusE m z * h')) + modulusE m z * (slopeE m z * h - 1) ^ 2 := by
      simp only [h']; ring
    rw [e]
    exact this.add (by rw [pow_two t]; exact mul_dvd_mul a b)
  · have := y.trans (slope_dvd m z _)
    rw [← ez] at this
    have e : slopeE m z' * h' - 1 = (slopeE m z' - slopeE m z) * h' - (slopeE m z * h - 1) ^ 2 := by simp only [h']; ring
    rw [e]
    exact (this.mul_right _).sub b
/-- Horner's rule on the top i + 1 coefficients of the modulus of E, with the slope. -/
def horner (m : ℕ) (z : R) : ℕ → R × R
  | 0 => (1, 0)
  | i + 1 => ((horner m z i).1 * z + ((lowTerms m >>> (m - 1 - i) &&& 1 : ℕ) : R), (horner m z i).2 * z + (horner m z i).1)
theorem horner_end {m : ℕ} (hm : Degree m) (z : R) : horner m z m = (modulusE m z, slopeE m z) := by
  rw [modulusE_eq hm, slopeE_eq hm]
  rcases hm with rfl | rfl | rfl <;> simp [horner, lowTerms, Nat.shiftRight_eq_div_pow] <;> constructor <;> ring
theorem steps_spec (W64 : Words64) (n : Usize) (hn : n.val ≤ 64) : lam.steps n ⦃ r => n.val ≤ 2 ^ r.val ⦄ := by
  have key : ∀ v < 65, (if v ≤ 1 then 1 else 2 ^ ((v - 1).log2 + 1)) ≤ 64 ∧
      v ≤ 2 ^ (List.range 64).findIdx (if v ≤ 1 then 1 else 2 ^ ((v - 1).log2 + 1)).testBit := by decide +kernel
  obtain ⟨k1, k2⟩ := key n.val (by omega)
  have := @usize_big
  unfold lam.steps
  step as ⟨p, hp⟩
  have h : (List.range 64).findIdx p.val.testBit ≤ 64 := List.findIdx_le_length.trans (by simp)
  rw [core.num.Usize.trailing_zeros, W64]
  simp only [bind_tc_ok, spec_ok]
  rw [U32.cast_Usize_val_eq, u32_mk_val _ (by omega), hp]
  exact k2

section
variable (L : Laws I φ)
include L
theorem lift_spec (a : k.K) : lam.lift I a ⦃ r => ∀ i < 256, rd φ r.val i = ((bit a.val i).toNat : R) ⦄ := by
  unfold lam.lift lam.lift_loop
  step with zero_spec L as ⟨z, hz⟩
  refine spec_mono (put_loop' φ (fun s : k.K × Array W 256#usize => s.2.val) (·.val) (·.1 = a) _ 0 (fun i => ((bit a.val i).toNat : R))
    _ _ _ (by simp) (by simp) rfl ?_ ?_) fun r h i hi => ?_
  · rintro i it it' ⟨_, t⟩ _ hi e rfl _ _
    have : i.val < 256 := hi
    simp only [lam.lift_loop.body, e, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨u, hu⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4, _⟩
    step as ⟨i5, e5, _⟩
    step with Laws.of L as ⟨v, hv⟩
    step as ⟨y, hy⟩
    refine ⟨_, v, rfl, by simp [hy], ?_, rfl⟩
    rw [hv, bit_eq, ← e1, ← e3, getElem!_pos _ _ (by scalar_tac), ← hu, Nat.toNat_testBit, e5, UScalar.val_and, e4, Nat.shiftRight_eq_div_pow]
    simp
  · rintro it it' ⟨_, t⟩ e
    simp [lam.lift_loop.body, e]
  · rw [h.2]; simp [hi]
variable (root : modulusK x = 0)
include root
theorem sharpen_spec (a h : Array W 256#usize) : lam.sharpen I a h ⦃ r => ev φ x r = ev φ x h * (2 - ev φ x a * ev φ x h) ⦄ := by
  unfold lam.sharpen
  step with zero_spec L as ⟨z, hz⟩
  step with times_spec L root as ⟨p, hp⟩
  step with minus_spec L as ⟨q, hq⟩
  step with get_array φ as ⟨t, ht⟩
  step with Laws.of L as ⟨t1, h1⟩
  step with Laws.add L as ⟨t2, h2⟩
  step as ⟨y, hy⟩
  refine spec_mono (times_spec L root _ _) fun r hr => ?_
  rw [hr, hy, ev_set_zero (c := 2) q (by rw [h2, ht, h1]; simp), ev_minus hq, ev_zero hz, hp]; ring
theorem modulus_spec {m : ℕ} (e : small.Small) (he : IsSmall e m) (z : Array W 256#usize) :
    lam.modulus I e z ⦃ v s => ev φ x v = modulusE m (ev φ x z) ∧ ev φ x s = slopeE m (ev φ x z) ⦄ := by
  obtain ⟨hm, em, el⟩ := he
  have m2 : 2 ≤ m ∧ m ≤ 8 := by rcases hm with rfl | rfl | rfl <;> omega
  unfold lam.modulus lam.modulus_loop
  step with zero_spec L as ⟨s, hs⟩
  step with get_array φ as ⟨t, ht⟩
  step as ⟨i, ei⟩
  step as ⟨i1, e1⟩
  step as ⟨i2, e2, _⟩
  step as ⟨i3, e3, _⟩
  step with Laws.of L as ⟨t1, h1⟩
  step with Laws.add L as ⟨t2, h2⟩
  step as ⟨a, ha⟩
  step with Laws.of L as ⟨t3, h3⟩
  step as ⟨a1, ha1⟩
  refine index_loop _ (fun k (r : Array W 256#usize × Array W 256#usize) => (ev φ x r.1, ev φ x r.2) = horner m (ev φ x z) k) _ _ _ _
    (by scalar_tac) ?_ ?_ ?_
  · show (ev φ x a, ev φ x a1) = horner m (ev φ x z) 1
    rw [ha, ha1, ev_set_zero (c := φ t1) z (by rw [h2, ht]), ev_set_zero (c := 1) s (by rw [h3, hs]; simp), ev_zero hs, h1, e3,
      UScalar.val_and, e2, ei, U8.cast_U64_val_eq, el, e1, em]
    simp [horner]
  · rintro k it it' ⟨v, s⟩ hk e hI
    simp only [lam.modulus_loop.body, e, bind_tc_ok]
    step with times_spec L root as ⟨p, hp⟩
    step with plus_spec L as ⟨s', hs'⟩
    step with times_spec L root as ⟨v', hv'⟩
    step with get_array φ as ⟨t, ht⟩
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨j, ej⟩
    step as ⟨i2, e2, _⟩
    step as ⟨i3, e3, _⟩
    step with Laws.of L as ⟨t1, h1⟩
    step with Laws.add L as ⟨t2, h2⟩
    step as ⟨a, ha⟩
    refine ⟨_, rfl, ?_⟩
    show (ev φ x a, ev φ x s') = _
    rw [ha, ev_set_zero (c := φ t1) v' (by rw [h2, ht]), ev_plus hs', hp, hv', h1, e3, UScalar.val_and, e2, ei, U8.cast_U64_val_eq, el, ej, e1, em,
      horner, ← hI]
    rfl
  · rintro it it' ⟨v, s⟩ e hI
    simp only [lam.modulus_loop.body, e, bind_tc_ok]
    rw [em, horner_end hm] at hI
    exact (spec_ok _).2 ⟨_, rfl, Prod.ext_iff.1 hI⟩
end

section
variable (P : Plain I w val)
include P
theorem Plain.onL {n : ℕ} (h : n ≤ w) : Laws I (num (Lam n) val) := P.laws _ (two_pow_L h)
theorem Plain.onG (m : ℕ) {n : ℕ} (h : n ≤ w) : Laws I (num (GR m n) val) := P.laws _ (two_pow_G m h)
theorem Plain.onK : Laws I (num K val) := P.laws _ (pow_zero_of_le (n := 1) (by simpa using (CharTwo.two_eq_zero : (2 : K) = 0)) P.pos)
theorem low_spec (a : Array W 256#usize) : lam.low I a ⦃ r => ∀ n (h : 1 ≤ n), elK r = redL h (inL n val a) ⦄ := by
  unfold lam.low lam.low_loop
  refine spec_bind (index_loop _ (fun k (r : Array U64 4#usize) => ∀ j < 256, bit r.val j = (decide (j < k) && ((a.val.map val)[j]!).testBit 0))
    (fun r => ∀ j < 256, bit r.val j = ((a.val.map val)[j]!).testBit 0) _ _ _ (by simp) ?_ ?_ ?_) fun r hr => (spec_ok _).2 fun n h => ?_
  · intro j hj
    rw [bit, show wide (Array.repeat 4#usize 0#u64).val = 0 by simp [wide, nats, Nat.ofDigits]]
    simp
  · intro i it it' t hi e hI
    have : i.val < 256 := hi
    simp only [lam.low_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step with Plain.wide P as ⟨v, hv⟩
    step as ⟨i2, e2, _⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4, _⟩
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7, _⟩
    step as ⟨y, hy⟩
    refine ⟨_, rfl, fun j hj => ?_⟩
    have old := hI j hj
    have l4 : i5.val < t.val.length := by scalar_tac
    have ev' : (a.val.map val)[i.val]! = v.val := by rw [getElem!_pos _ _ (by simpa), List.getElem_map, hv, hu]
    have b2 : i2.val = (v.val.testBit 0).toNat := by rw [e2, UScalar.val_and, Nat.toNat_testBit]; simp
    have b4 : i4.val = (v.val.testBit 0).toNat * 2 ^ i3.val := by
      rw [e4, b2, Nat.shiftLeft_eq]
      refine Nat.mod_eq_of_lt ?_
      have : 2 ^ i3.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) (by omega)
      have := Bool.toNat_le (v.val.testBit 0)
      rw [show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]; nlinarith
    rw [bit_eq] at old ⊢
    rw [hy, Array.set_val_eq]
    by_cases c : j / 64 = i5.val
    · rw [c] at old ⊢
      rw [getElem!_pos t.val _ l4, ← e6] at old
      rw [getElem!_pos (t.val.set i5.val i7) _ (by simpa using l4), List.getElem_set_self, e7, UScalar.val_or, Nat.testBit_or, old, b4, Nat.testBit_mul_two_pow]
      by_cases d : j = i.val
      · subst d
        rw [ev', e3]; cases v.val.testBit 0 <;> simp
      · have : j % 64 ≠ i3.val := by omega
        have z : (decide (i3.val ≤ j % 64) && (v.val.testBit 0).toNat.testBit (j % 64 - i3.val)) = false := by
          by_cases g : i3.val ≤ j % 64
          · obtain ⟨s, hs⟩ : ∃ s, j % 64 - i3.val = s + 1 := ⟨j % 64 - i3.val - 1, by omega⟩
            rw [hs]; cases v.val.testBit 0 <;> simp [Nat.testBit_succ]
          · simp [g]
        rw [z, Bool.or_false]; congr 1; simp; omega
    · rw [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm c), ← List.getElem!_eq_getElem?_getD, old]
      congr 1; simp; omega
  · intro it it' t e hI
    simp only [lam.low_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, fun j hj => by simpa [hj] using hI j hj⟩
  · rw [red_inL, elK_sm]
    exact sm_congr fun i hi => by rw [hr i hi, rd_num]; exact (cast_two _).symm
theorem lift_red (a : k.K) : lam.lift I a ⦃ r => ∀ n (h : 1 ≤ n), redL h (inL n val r) = elK a ⦄ :=
  spec_mono (lift_spec P.onK a) fun _ hr n h => by rw [red_inL, elK_sm]; exact sm_congr hr
/-- The first inverse is right modulo 2. -/
theorem first_inverse (a : Array W 256#usize) {n : ℕ} (h1 : 1 ≤ n) (u : redL h1 (inL n val a) ≠ 0) {β : Type} (f : Array W 256#usize → Result β)
    {Q : β → Prop} (h : ∀ r, 2 ∣ inL n val a * inL n val r - 1 → f r ⦃ Q ⦄) :
    (do let k1 ← lam.low I a; let k2 ← k.K.inverse k1; let r ← lam.lift I k2; f r) ⦃ Q ⦄ :=
  spec_bind (low_spec P a) fun _ e1 => spec_bind (inverseK_spec _) fun _ e2 => spec_bind (lift_red P _) fun r e3 => h r (ker_L h1 (by
    rw [map_sub, map_mul, map_one, e3, e2, e1 n h1, Ring.mul_inverse_cancel _ (unit_K.2 u), sub_self]))
theorem inverse_spec (W64 : Words64) (a : Array W 256#usize) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val ≤ w) (hw : w ≤ 64) (u : IsUnit (inL n.val val a)) :
    lam.inverse I a n ⦃ r => inL n.val val r = Ring.inverse (inL n.val val a) ⦄ := by
  unfold lam.inverse lam.inverse_loop
  refine first_inverse P a h1 ((unit_L h1 _).1 u) _ fun r hr => ?_
  step with steps_spec W64 as ⟨s, hs⟩
  refine index_loop _ (fun k (r : Array W 256#usize) => (2 : Lam n.val) ^ 2 ^ k ∣ inL n.val val a * inL n.val val r - 1) _ _ _ _ (by simp)
    (by simpa using hr) ?_ ?_
  · intro k it it' t _ e hI
    simp only [lam.inverse_loop.body, e, bind_tc_ok]
    step with sharpen_spec (P.onL hn) (root_L _) as ⟨t', ht⟩
    refine ⟨_, rfl, ?_⟩
    rw [pow_succ' 2 k.val, inL, inL, ht]
    exact newton_step hI
  · intro it it' t e hI
    simp only [lam.inverse_loop.body, e, bind_tc_ok]
    rw [two_pow_L hs, zero_dvd_iff, sub_eq_zero] at hI
    exact (spec_ok _).2 ⟨_, rfl, (inverse_eq hI).symm⟩
theorem powers_spec (W64 : Words64) {m : ℕ} (e : small.Small) (he : IsSmall e m) (n : Usize) (h1 : 1 ≤ n.val) (hn : n.val ≤ w) (hw : w ≤ 64) :
    lam.powers I e n ⦃ r => r.val.length = m ∧ ∀ c < m, rd (inL n.val val) r.val c = zetaL m n.val ^ c ⦄ := by
  have L := P.onL hn
  have root := root_L n.val
  have hm := he.1
  have em := he.2.1
  have m2 : 2 ≤ m ∧ m ≤ 8 := by rcases hm with rfl | rfl | rfl <;> omega
  unfold lam.powers lam.powers_loop0 lam.powers_loop1
  refine spec_bind (Proof.powers_spec e he) fun p hp => ?_
  step as ⟨k1, e1⟩
  have z1 : elK k1 = zeta m := by
    have := power_at hp (c := 1) (by norm_num)
    rwa [if_pos (by omega), pow_one, getElem!_pos _ _ (by simp), ← e1] at this
  refine spec_bind (lift_red P k1) fun z hz => ?_
  have rz := (hz _ h1).trans z1
  refine spec_bind (modulus_spec L root e he z) ?_
  rintro ⟨_, s⟩ ⟨-, hs⟩
  have ne : redL h1 (inL n.val val s) ≠ 0 := by rw [inL, hs, slopeE_map, rz]; exact slope_zeta hm
  refine first_inverse P s h1 ne _ fun h hh => ?_
  rw [inL, hs] at hh
  have s1 : 2 ∣ modulusE m (inL n.val val z) := ker_L h1 (by rw [modulusE_map, rz, root_E hm])
  have s2 := dvd_pow hh two_ne_zero
  refine spec_bind (steps_spec W64 n (by omega)) fun k hk => ?_
  refine spec_bind (index_loop _ (fun j (r : Array W 256#usize × Array W 256#usize) => (2 : Lam n.val) ^ 2 ^ j ∣ modulusE m (inL n.val val r.1) ∧
    (2 : Lam n.val) ^ 2 ^ j ∣ (slopeE m (inL n.val val r.1) * inL n.val val r.2 - 1) ^ 2 ∧ redL h1 (inL n.val val r.1) = zeta m)
    (fun r => inL n.val val r = zetaL m n.val) _ _ _ (by simp) ⟨by simpa using s1, by simpa using s2, rz⟩ ?_ ?_) fun z hz => ?_
  · rintro j it it' ⟨z, h⟩ _ e' ⟨a, b, c⟩
    dsimp only at a b c
    simp only [lam.powers_loop0.body, e', bind_tc_ok]
    step with modulus_spec L root e he as ⟨v, s, hv, hs⟩
    step with sharpen_spec L root as ⟨h', hh⟩
    step with times_spec L root as ⟨p, hp⟩
    step with minus_spec L as ⟨z', hz⟩
    have ez : inL n.val val z' = inL n.val val z - modulusE m (inL n.val val z) * inL n.val val h' := by rw [inL, ev_minus hz, hp, hv]
    rw [hs] at hh
    have := hensel a b
    rw [← pow_mul, ← pow_succ] at this
    refine ⟨_, rfl, ?_, ?_, ?_⟩ <;> dsimp only
    · rw [ez, inL, inL, hh]; exact this.1
    · rw [ez, inL, inL, hh]; exact this.2
    · rw [ez, map_sub, map_mul, modulusE_map, c, root_E hm, zero_mul, sub_zero]
  · rintro it it' ⟨z, h⟩ e' ⟨a, -, c⟩
    simp only [lam.powers_loop0.body, e', bind_tc_ok]
    rw [two_pow_L hk, zero_dvd_iff] at a
    exact (spec_ok _).2 ⟨_, rfl, eq_zetaL hm h1 a c⟩
  clear s1 s2 hh ne hs rz
  step with zero_spec L as ⟨o, ho⟩
  refine spec_bind (alloc.vec.from_elem_spec _ o e.m (clone_array L.clone o)) fun out ⟨eo, lo⟩ => ?_
  step with Laws.of L as ⟨t, ht⟩
  step as ⟨a3, back, e3, eb⟩
  step as ⟨a4, e4⟩
  have one : inL n.val val a4 = 1 := by
    have : a3 = o := by rw [e3]; simp [eo]
    rw [e4, this, inL, ev_set_zero (c := 1) o (by rw [ht, ho]; simp), ev_zero ho, zero_add]
  have first : ∀ c < 1, rd (inL n.val val) (back a4).val c = zetaL m n.val ^ c := fun c hc => by
    obtain rfl : c = 0 := by omega
    rw [eb, alloc.vec.Vec.set_val_eq, rd_set, if_pos ⟨rfl, by scalar_tac⟩, one, pow_zero]
  refine index_loop _ (fun j (r : alloc.vec.Vec (Array W 256#usize)) => 1 ≤ j ∧ r.val.length = m ∧
    ∀ c < j, rd (inL n.val val) r.val c = zetaL m n.val ^ c) _ _ _ _ (by scalar_tac) ⟨by simp, by simp [eb, eo, em], first⟩ ?_ ?_
  · rintro c it it' v hc e' ⟨c1, lv, hI⟩
    simp only [lam.powers_loop1.body, e', bind_tc_ok]
    step as ⟨i, ei⟩
    step as ⟨a, ea⟩
    step with times_spec L root as ⟨p, hp⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, by omega, by simp [eb, lv], fun d hd => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, rd_set]
    split
    · rename_i g
      have := hI i.val (by omega)
      rw [← rd_get (by scalar_tac), ← ea] at this
      rw [inL, hp, show ev _ _ a = _ from this, show ev _ _ z = _ from hz, ← pow_succ, g.1, ei]; congr 1; omega
    · exact hI d (by scalar_tac)
  · rintro it it' v e' ⟨-, lv, hI⟩
    simp only [lam.powers_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lv, em ▸ hI⟩
theorem lam_of_spec (a : Array W 256#usize) (n : Usize) (hn : n.val < 64) : lam.Lam.of I a n ⦃ r => IsL n.val r (inL n.val val a) ⦄ := by
  unfold lam.Lam.of lam.Lam.of_loop
  refine spec_bind (fill_loop _ (fun i (v : U64) => v.val = (a.val.map val)[i]! % 2 ^ n.val) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r ⟨hr, _⟩ => (spec_ok _).2 ⟨fun y hy => ?_, ?_⟩
  · intro i it it' t _ hi e _ _
    have : i.val < 256 := hi
    simp only [lam.Lam.of_loop.body, e, bind_tc_ok]
    step as ⟨u, hu⟩
    step with Plain.wide P as ⟨v, hv⟩
    step as ⟨i2, e2, _⟩
    have p : 2 ^ n.val < 2 ^ 64 := Nat.pow_lt_pow_right (by norm_num) hn
    have b2 : i2.val = 2 ^ n.val := by
      rw [e2, Nat.shiftLeft_eq, show U64.size = 2 ^ 64 by simp [U64.size, U64.numBits]]
      simpa using Nat.mod_eq_of_lt p
    have := Nat.two_pow_pos n.val
    step as ⟨i3, e3⟩
    step as ⟨i4, e4, _⟩
    step as ⟨y, hy⟩
    refine ⟨i4, ?_, by rw [hy]⟩
    rw [e4, UScalar.val_and, e3, b2, getElem!_pos (a.val.map val) _ (by simpa), List.getElem_map, ← hu, hv]
    exact Nat.and_two_pow_sub_one_eq_mod ..
  · intro it it' t e
    simp [lam.Lam.of_loop.body, e]
  · obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hy
    have := hr i (Nat.zero_le _) (by simpa using hi)
    rw [getElem!_pos r.val _ hi] at this
    rw [this]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
  · rw [elL_ev]
    refine sm_congr fun i hi => ?_
    have := hr i (Nat.zero_le _) hi
    rw [getElem!_pos _ _ (by simpa using hi)] at this
    rw [← rd_get (by simpa using hi), rd_num]
    exact (congrArg Nat.cast this).trans (cast_mod_pow (two_pow_L le_rfl) _)
end

end Refine.SeedEngine.Polys
