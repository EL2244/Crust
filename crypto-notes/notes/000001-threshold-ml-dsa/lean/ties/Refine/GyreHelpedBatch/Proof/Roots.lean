import Refine.GyreHelpedBatch.Statement.Pack
import Refine.GyreHelped.Proof.Field
import Refine.Gyre.Proof.Numbers
/-! # Inverses, characters and roots -/
noncomputable section
namespace Refine.GyreHelpedBatch
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open List (ofFn)

theorem half_pow {a x} (ha : Is a x) : field.chi a ⦃ r => Is r (x ^ ((q - 1) / 2)) ⦄ := by
  unfold field.chi mldsa.ring.Q
  step as ⟨i, hi, _⟩
  step as ⟨j, hj⟩
  refine WP.spec_mono (pow_is j ha) fun r hr => ?_
  rwa [show j.val = (q - 1) / 2 by rw [hj, hi]; try rfl] at hr
theorem chi_eq (x : Fq) : x ^ ((q - 1) / 2) = Circuit.chi x := by
  unfold Circuit.chi
  split_ifs with h0 h1
  · rw [h0, zero_pow (by decide)]
  · rw [show (q - 1) / 2 = q / 2 by decide]; exact (ZMod.euler_criterion q h0).1 h1
  · exact (Gyre.nonResidue_iff x).1 h1
theorem chi_spec {a x} (ha : Is a x) : field.chi a ⦃ r => Is r (Circuit.chi x) ⦄ := chi_eq x ▸ half_pow ha
theorem Is.eq_iff' {a b x y} (ha : Is a x) (hb : Is b y) : a = b ↔ x = y :=
  ⟨fun h => by rw [← ha.cast, h, hb.cast], fun h => UScalar.eq_of_val_eq (by rw [ha, hb, h])⟩
theorem non_residue_spec {a x} (ha : Is a x) : field.is_non_residue a ⦃ b => b = true ↔ ¬ IsSquare x ⦄ := by
  unfold field.is_non_residue mldsa.ring.Q
  step with half_pow ha as ⟨c, hc⟩
  step as ⟨i, hi, _⟩
  have : Is i (-1) := by rw [Is, hi]; decide
  rw [decide_eq_true_iff, Is.eq_iff' hc this, Gyre.nonResidue_iff]

theorem shanks_loop {r t : U32} {g : Fq} (hr : Is r (g ^ 512)) (ht : Is t (g ^ 1023)) :
    field.low_root_loop r t 1938117#u32 0#i32 ⦃ s => Is s (Gyre.shanks g) ⦄ := by
  unfold field.low_root_loop
  refine loop.spec_decr_nat (fun s : U32 × U32 × U32 × I32 => (12 - s.2.2.2.val).toNat)
    (fun s : U32 × U32 × U32 × I32 => ∃ k ≤ 12, s.2.2.2.val = (k : ℕ) ∧
      let x := (List.range k).foldl Gyre.shanksStep (1938117, g ^ 511 * g, g ^ 511 * (g ^ 511 * g))
      Is s.1 x.2.1 ∧ Is s.2.1 x.2.2 ∧ Is s.2.2.1 x.1) _ _ _ ?_
    ⟨0, by omega, rfl, by simpa [← pow_succ] using hr, by simpa [← pow_succ, ← pow_add] using ht, by
      show (1938117#u32).val = (1938117 : Fq).val
      decide⟩
  rintro ⟨r, t, c, i⟩ ⟨k, hk, hi, h1, h2, h3⟩
  dsimp only at hi h1 h2 h3 ⊢
  generalize hx : (List.range k).foldl Gyre.shanksStep (1938117, g ^ 511 * g, g ^ 511 * (g ^ 511 * g)) = x at h1 h2 h3
  unfold field.low_root_loop.body
  split
  · have hk' : k < 12 := by scalar_tac
    step with mul_is h3 h3 as ⟨c2, hc2⟩
    step as ⟨i1, e1, _⟩
    step as ⟨i2, e2⟩
    have e2' : i2.val = 2 ^ (11 - k) := by
      have : i1.val.toNat = 11 - k := by omega
      rw [e2]
      simp only [IScalar.toNat, this, Nat.one_shiftLeft]
      refine Nat.mod_eq_of_lt ?_
      have : 2 ^ (11 - k) ≤ 2 ^ 11 := Nat.pow_le_pow_right (by decide) (by omega)
      simp [U32.size, U32.numBits]; omega
    step with pow_is i2 h2 as ⟨p, hp⟩
    rw [e2'] at hp
    have one : Is 1#u32 1 := rfl
    have nxt : (List.range (k + 1)).foldl Gyre.shanksStep (1938117, g ^ 511 * g, g ^ 511 * (g ^ 511 * g)) = Gyre.shanksStep x k := by
      rw [List.range_succ, List.foldl_concat, hx]
    split
    · rename_i c'
      have c' : x.2.2 ^ 2 ^ (11 - k) ≠ 1 := fun h => by simp [(Is.eq_iff' hp one).2 h] at c'
      step with mul_is h2 hc2 as ⟨t2, ht2⟩
      step with mul_is h1 h3 as ⟨r2, hr2⟩
      step as ⟨i4, e4⟩
      refine ⟨⟨k + 1, hk', by simp [e4, hi], ?_⟩, by omega⟩
      simp only [nxt, Gyre.shanksStep, if_pos c']
      exact ⟨hr2, ht2, hc2⟩
    · rename_i c'
      have c' : ¬ x.2.2 ^ 2 ^ (11 - k) ≠ 1 := not_not.2 ((Is.eq_iff' hp one).1 (UScalar.eq_of_val_eq (by simpa using c')))
      simp only [bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨i4, e4⟩
      refine ⟨⟨k + 1, hk', by simp [e4, hi], ?_⟩, by omega⟩
      simp only [nxt, Gyre.shanksStep, if_neg c']
      exact ⟨h1, h2, hc2⟩
  · obtain rfl : k = 12 := by scalar_tac
    simp only [WP.spec_ok]
    rw [Gyre.shanks, hx]
    exact h1
theorem low_root_spec {a x} (ha : Is a x) :
    field.low_root a ⦃ r => r.map (·.val) = if IsSquare x then some (Gyre.Circuit.root x).val else none ⦄ := by
  have zero : Is 0#u32 0 := rfl
  have one : Is 1#u32 1 := rfl
  unfold field.low_root
  split
  · rename_i c
    obtain rfl := (Is.eq_iff' ha zero).1 c
    rw [WP.spec_ok, if_pos ⟨0, by simp⟩, Gyre.root_eq (s := 0) (by simp) (by simp)]
    rfl
  rename_i c
  have h0 : x ≠ 0 := fun h => c ((Is.eq_iff' ha zero).2 h)
  step with chi_spec ha as ⟨i, hi⟩
  rw [Circuit.chi, if_neg h0] at hi
  split
  · rename_i c
    rw [WP.spec_ok, if_neg]
    · rfl
    · intro h
      rw [if_pos h] at hi
      simp [(Is.eq_iff' hi one).2 rfl] at c
  rename_i c
  have hs : IsSquare x := by
    by_contra h
    rw [if_neg h] at hi
    exact Gyre.one_ne_neg_one ((Is.eq_iff' hi one).1 (UScalar.eq_of_val_eq (by simpa using c))).symm
  step with pow_is 512#u32 ha as ⟨r, hr⟩
  step with pow_is 1023#u32 ha as ⟨t, ht⟩
  step with shanks_loop hr ht as ⟨s, hs'⟩
  have sq := Gyre.shanks_sq hs
  have lt := hs'.lt
  unfold mldsa.ring.Q
  step as ⟨i1, e1, _⟩
  step as ⟨i2, e2⟩
  have e3 : i2.val = q / 2 := by rw [e2, e1]; rfl
  rw [if_pos hs]
  split
  · rename_i c
    have c : q / 2 < s.val := by rw [← e3]; scalar_tac
    step as ⟨i3, e4, _⟩
    have hv : (-Gyre.shanks x).val = q - s.val := by
      rw [ZMod.neg_val, if_neg, ← hs']
      intro h
      rw [Is, h] at hs'
      rw [hs'] at c
      simp at c
    rw [Gyre.root_eq (s := -Gyre.shanks x) (by rw [neg_mul_neg, sq]) (by rw [hv]; unfold q at *; omega), hv, Option.map_some, e4]
    try rfl
  · rename_i c
    have c : s.val ≤ q / 2 := by rw [← e3]; scalar_tac
    rw [WP.spec_ok, Gyre.root_eq sq (hs' ▸ c), Option.map_some, hs']
theorem cube_root_spec {a x} (ha : Is a x) :
    field.cube_root a ⦃ r => r.map (·.val) = if x ≠ 0 ∧ ∃ y : Fq, y ^ 3 = x then some (x ^ 1862315).val else none ⦄ := by
  have zero : Is 0#u32 0 := rfl
  unfold field.cube_root
  split
  · rename_i c
    rw [WP.spec_ok, if_neg fun h => h.1 ((Is.eq_iff' ha zero).1 c)]
    rfl
  rename_i c
  have h0 : x ≠ 0 := fun h => c ((Is.eq_iff' ha zero).2 h)
  unfold field.CUBE_ROOT
  step with pow_is 1862315#u32 ha as ⟨s, hs⟩
  replace hs : Is s (x ^ 1862315) := hs
  step with mul_is hs hs as ⟨i, hi⟩
  step with mul_is hi hs as ⟨j, hj⟩
  have e : x ^ 1862315 * x ^ 1862315 * x ^ 1862315 = (x ^ 1862315) ^ 3 := by
    generalize x ^ 1862315 = y; ring
  rw [e] at hj
  split
  · rename_i c
    rw [WP.spec_ok, if_pos ⟨h0, _, (Is.eq_iff' hj ha).1 c⟩, Option.map_some, hs]
  · rename_i c
    rw [WP.spec_ok, if_neg fun h => c ((Is.eq_iff' hj ha).2 ((Gyre.inverse_cube h0).2.2 h.2))]
    rfl

/-- The product of the nonzero values among the first `k`. -/
def running (v : List Fq) (k : ℕ) : Fq := ∏ i ∈ range k, if v.getD i 0 = 0 then 1 else v.getD i 0
theorem running_ne (v : List Fq) (k : ℕ) : running v k ≠ 0 := prod_ne_zero_iff.2 fun i _ => by split <;> simp_all
theorem inverses_spec [Wide] (s : Slice U32) {v} (hs : Holds s.val v) (hv : GyreHelped.Small v) :
    field.inverses s ⦃ r => Holds r.val (v.map (·⁻¹)) ⦄ := by
  have := Wide.max
  have hl := hs.length
  have zero : Is 0#u32 0 := rfl
  have hn : s.len.val = v.length := by simpa using hl
  unfold GyreHelped.Small at hv
  unfold field.inverses field.inverses_loop0
  refine WP.spec_bind (index_loop _ (fun k (x : alloc.vec.Vec U32 × U32) => x.1.val.length = k ∧
      (∀ i < k, Is x.1.val[i]! (running v i)) ∧ Is x.2 (running v k)) (fun x => x.1.val.length = v.length ∧
      (∀ i < v.length, Is x.1.val[i]! (running v i)) ∧ Is x.2 (running v v.length)) _ _ _ (by simp)
      ⟨rfl, by simp, rfl⟩ ?_ ?_) ?_
  · rintro i it it' ⟨out, r⟩ hi e ⟨h1, h2, h3⟩
    have hi : i.val < s.val.length := by simpa using hi
    dsimp only at h1 h2 h3
    simp only [field.inverses_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨w, hw⟩
    have k1 : w.val.length = i.val + 1 := by simp [hw, h1]
    have k2 : ∀ j < i.val + 1, Is w.val[j]! (running v j) := fun j hj => by
      rw [hw]
      by_cases c : j < i.val
      · rw [getElem!_pos _ j (by simp; omega), List.getElem_append_left (by omega), ← getElem!_pos _ j (by omega)]
        exact h2 j c
      · obtain rfl : j = out.val.length := by omega
        rw [getElem!_pos _ _ (by simp), List.getElem_concat_length rfl, h1]
        exact h3
    step with slice_get as ⟨a, ha⟩
    have ha' : Is a (v.getD i.val 0) := ha ▸ hs.getD hi
    split
    · rename_i c
      have c : v.getD i.val 0 ≠ 0 := fun h => by simp [(Is.eq_iff' ha' zero).2 h] at c
      step with slice_get as ⟨b, hb⟩
      step with mul_is h3 (hb ▸ hs.getD hi) as ⟨m, hm⟩
      exact ⟨_, rfl, k1, k2, by rwa [running, prod_range_succ, if_neg c]⟩
    · rename_i c
      have c : v.getD i.val 0 = 0 := (Is.eq_iff' ha' zero).1 (UScalar.eq_of_val_eq (by simpa using c))
      exact ⟨_, rfl, k1, k2, by rwa [running, prod_range_succ, if_pos c, mul_one]⟩
  · rintro it it' ⟨out, r⟩ e h
    simp only [field.inverses_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact ⟨_, rfl, hn ▸ h⟩
  rintro ⟨out, r⟩ ⟨h1, h2, h3⟩
  dsimp only at h1 h2 h3
  simp only [Std.uncurry_apply_pair]
  step with inverse_is h3 as ⟨back, hb⟩
  unfold field.inverses_loop1
  refine loop.spec_decr_nat (fun x : alloc.vec.Vec U32 × U32 × Usize => x.2.2.val)
    (fun x : alloc.vec.Vec U32 × U32 × Usize => x.2.2.val ≤ v.length ∧ x.1.val.length = v.length ∧ Is x.2.1 (running v x.2.2.val)⁻¹ ∧
      ∀ i < v.length, Is x.1.val[i]! (if i < x.2.2.val then running v i else (v.getD i 0)⁻¹)) _ _ _ ?_
    ⟨hn.le, h1, hn ▸ hb, fun i hi => by rw [if_pos (hn ▸ hi)]; exact h2 i hi⟩
  rintro ⟨out, back, j⟩ ⟨k1, k2, k3, k4⟩
  dsimp only at k1 k2 k3 k4 ⊢
  unfold field.inverses_loop1.body
  simp only [alloc.vec.Vec.index_slice_index, alloc.vec.Vec.index_mut_slice_index]
  split
  · step as ⟨j1, e1, _⟩
    have hj : j.val = j1.val + 1 := by scalar_tac
    step with slice_get as ⟨a, ha⟩
    have ha' : Is a (v.getD j1.val 0) := ha ▸ hs.getD (by omega)
    have keep (y : U32) (hy : Is y (v.getD j1.val 0)⁻¹) : ∀ i < v.length,
        Is (out.set j1 y).val[i]! (if i < j1.val then running v i else (v.getD i 0)⁻¹) := fun i hi => by
      rw [alloc.vec.Vec.set_val_eq, get_set (by omega)]
      split
      · rename_i c; rw [c, if_neg (lt_irrefl _)]; exact hy
      · have := k4 i hi
        by_cases c' : i < j1.val
        · rw [if_pos c']; rwa [if_pos (by omega)] at this
        · rw [if_neg c']; rwa [if_neg (by omega)] at this
    rw [hj, running, prod_range_succ, ← running] at k3
    split
    · rename_i c
      have c := (Is.eq_iff' ha' zero).1 c
      step as ⟨_, bk, _, hbk⟩
      refine ⟨by omega, by simp [hbk, k2], by rwa [if_pos c, mul_one] at k3, ?_, by omega⟩
      rw [hbk]; exact keep _ (by rw [c, inv_zero]; exact zero)
    · rename_i c
      have c : v.getD j1.val 0 ≠ 0 := fun h => c ((Is.eq_iff' ha' zero).2 h)
      rw [if_neg c] at k3
      step with vec_get as ⟨o, ho⟩
      have ho' : Is o (running v j1.val) := by have := k4 j1.val (by omega); rwa [if_pos (by omega), ← ho] at this
      step with mul_is ho' k3 as ⟨m, hm⟩
      step as ⟨_, bk, _, hbk⟩
      step with slice_get as ⟨b, hb⟩
      step with mul_is k3 (hb ▸ hs.getD (by omega) : Is b (v.getD j1.val 0)) as ⟨m', hm'⟩
      have ne := running_ne v j1.val
      refine ⟨by omega, by simp [hbk, k2], by convert hm' using 1; field_simp, ?_, by omega⟩
      rw [hbk]; exact keep _ (by convert hm using 1; field_simp)
  · have : j.val = 0 := by scalar_tac
    simp only [WP.spec_ok]
    refine holds_iff.2 ⟨by simpa using k2, fun i hi => ?_⟩
    have hi' : i < v.length := by simpa using hi
    have := k4 i hi'
    rw [if_neg (by omega), List.getD_eq_getElem _ _ hi'] at this
    simpa using this
theorem roots [Wide] : Roots :=
  ⟨fun s _ hs hv => inverses_spec s hs hv, fun _ _ h => ⟨chi_spec h, non_residue_spec h, low_root_spec h, cube_root_spec h⟩⟩
end Refine.GyreHelpedBatch
