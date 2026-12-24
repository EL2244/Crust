import Refine.GlazeJoined.Proof.Nonce.Wide
import Refine.GlazeJoined.Proof.Nonce.Ratio
/-! # The weighted sum w -/
noncomputable section
namespace Refine.GlazeJoined.Fast
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_joined Classical Finset
open Common (Bytes q)
open Fips204 (R Rq)
open Mldsa (Gives intProduct par shifted set_get read_spec read)
open Glaze (Flow Runs Words64 Ints Vec ip rounded roundedUp)
open Glaze.Fx Glaze.Nm Rust.Scalar
open Glaze (N_val ip_get!)
open Glaze.Nonce (Rest KeyIn Drawn Wide wideOf wide_val wide_ext restOf fraction adjoint part cut weighed map_ip ofFn_get get_fin)

variable {l k : ℕ} {t : Rest} {n : List R}
theorem rest_small (h : KeyIn l k t) (hs : t.scale ≤ 2520) {j : ℕ} (hj : j < l + k) (i : ℕ) (hi : i < 256) : |(t.x[j]!)[i]!| ≤ 2 ^ 23 := by
  have a := (h.rest j hj).2
  rw [Glaze.Nonce.sq_range] at a
  have b := single_le_sum (f := fun e => (t.x[j]!)[e]! ^ 2) (fun _ _ => sq_nonneg _) (mem_range.2 hi)
  have := h.scale.1
  exact (abs_le_of_sq_le_sq (b.trans a) (by positivity)).trans (by omega)
theorem draw_small (h : KeyIn l k t) (hn : Drawn l k t n) {j : ℕ} (hj : j < l + k) (i : ℕ) (hi : i < 256) : |(n[j]!)[i]!| ≤ 2 ^ 21 :=
  (hn.get hj i hi).trans (by exact_mod_cast (h.var j).2.2.2.2.2.le)
/-- The part in which polynomial j counts, and the sum of a part over the first u polynomials. -/
def partOf (l : ℕ) (t : Rest) (j : ℕ) : ℕ := if j < l then 0 else if t.v₀ ≠ t.v₂ ∧ j = l then 1 else 2
def upTo (l : ℕ) (t : Rest) (n : List R) (u p i : ℕ) : ℤ := ∑ j ∈ range u, if partOf l t j = p then (intProduct (adjoint t.x[j]!) n[j]!)[i]! else 0
theorem part_iff (j : ℕ) : (partOf l t j = 0 ↔ j < l) ∧ (partOf l t j = 1 ↔ t.v₀ ≠ t.v₂ ∧ j = l) ∧ (partOf l t j = 2 ↔ l ≤ j ∧ ¬ (t.v₀ ≠ t.v₂ ∧ j = l)) := by
  unfold partOf; split_ifs with a b
  · simp [a]; omega
  · simp [a, b]
  · simp only [a, b]; simp; omega
theorem upTo_le (h : KeyIn l k t) (hs : t.scale ≤ 2520) (hn : Drawn l k t n) (p i : ℕ) (hi : i < 256) : |upTo l t n (l + k) p i| < 2 ^ 63 := by
  have := h.sizes.2
  refine ((abs_sum_le_sum_abs _ _).trans (sum_le_card_nsmul _ _ (256 * (2 ^ 23 * 2 ^ 21)) fun j hj => ?_)).trans_lt (by simp; omega)
  have hj := mem_range.1 hj
  split_ifs
  · refine product_small (draw_small h hn hj) (fun e he => ?_) hi
    rw [adjoint_get _ _ he]; split_ifs
    · exact rest_small h hs hj _ (by omega)
    · rw [abs_neg]; exact rest_small h hs hj _ (by omega)
  · norm_num
theorem upTo_part (p a b : ℕ) (e : ∀ j, j < l + k ∧ partOf l t j = p ↔ a ≤ j ∧ j < b) (i : Fin 256) : upTo l t n (l + k) p i = part t n a b i := by
  rw [upTo, ← sum_filter, part]
  exact sum_congr (by ext j; simp [e]) fun j _ => (get_fin _ i).symm
def cutOf (l k : ℕ) (t : Rest) (n : List R) (p i : ℕ) : ℤ := let v := [t.v₁, t.v₀, t.v₂][p]!
  (upTo l t n (l + k) p i * (v.2 * 2 ^ 96 : ℕ)).tdiv (v.1 * t.scale.toNat : ℕ)
theorem cuts (h : KeyIn l k t) (hn : Drawn l k t n) (i : ℕ) (hi : i < 256) :
    (∀ p < 3, |cutOf l k t n p i| < 2 ^ 126) ∧ ∑ p ∈ range 3, cutOf l k t n p i = (weighed l k t n)[i]! := by
  have w := (h.weighs hn).cuts ⟨i, hi⟩
  have s : (t.scale.toNat : ℤ) = t.scale := Int.toNat_of_nonneg (by have := h.scale.1; omega)
  have c (p a b : ℕ) (e : ∀ j, j < l + k ∧ partOf l t j = p ↔ a ≤ j ∧ j < b) : cutOf l k t n p i = cut t n a b [t.v₁, t.v₀, t.v₂][p]! ⟨i, hi⟩ := by
    rw [cutOf, upTo_part p a b e ⟨i, hi⟩, cut]; push_cast; rw [s]
  rw [weighed, ofFn_get _ i hi]
  simp only [sum_range_succ, sum_range_zero, zero_add, Nat.forall_lt_succ_right, Nat.not_lt_zero, false_imp_iff, implies_true, true_and]
  rw [c 0 0 l fun j => by rw [(part_iff j).1]; omega]
  by_cases e : t.v₀ = t.v₂
  · rw [c 1 0 0 fun j => by simp [(part_iff j).2.1, e], c 2 l (l + k) fun j => by simp [(part_iff j).2.2, e, and_comm],
      if_pos e]
    have z : ∀ v, cut t n 0 0 v ⟨i, hi⟩ = 0 := fun v => by simp [cut, part]
    rw [z]
    exact ⟨⟨⟨w.1.trans_lt (by norm_num), by norm_num⟩, (w.2.1 e).trans_lt (by norm_num)⟩, by rw [add_zero]; rfl⟩
  · have := (h.wide.resolve_left e).2
    rw [c 1 l (l + 1) fun j => by simp only [(part_iff j).2.1, ne_eq, e, not_false_iff, true_and]; omega,
      c 2 (l + 1) (l + k) fun j => by simp only [(part_iff j).2.2, ne_eq, e, not_false_iff, true_and]; omega, if_neg e]
    exact ⟨⟨⟨w.1.trans_lt (by norm_num), (w.2.2 e).1.trans_lt (by norm_num)⟩, (w.2.2 e).2.trans_lt (by norm_num)⟩, add_assoc _ _ _⟩

theorem sums3_spec (r : glaze.key.Rest) (L : Usize) (y : Slice Ints) (apart : Bool) (hx : r.x.val.map ip = t.x) (hy : y.val.map ip = n) (hL : L.val = l)
    (ha : apart = true ↔ t.v₀ ≠ t.v₂) (h : KeyIn l k t) (hs : t.scale ≤ 2520) (hn : Drawn l k t n) :
    nonce.weigh_loop0 ⟨0#usize, y.len⟩ r L y (Array.repeat 3#usize (Array.repeat 256#usize 0#i64)) apart ⦃ r' s =>
      r' = r ∧ ∀ p < 3, ∀ i < 256, ((s.val[p]!).val[i]!).val = upTo l t n (l + k) p i ⦄ := by
  have lx : r.x.val.length = l + k := by rw [← h.length, ← hx, List.length_map]
  have ly : y.val.length = l + k := by rw [← hn.1, ← hy, List.length_map]
  unfold nonce.weigh_loop0
  refine index_loop _ (fun u (s : Std.Array Ints 3#usize × Bool) => s.2 = apart ∧ ∀ p < 3, ∀ i < 256, i64 (s.1.val[p]!).val[i]! = (upTo l t n u p i : ℤ))
    _ _ _ _ (by simp) ⟨rfl, fun p hp i hi => by rw [repeat_get _ _ _ hp, repeat_get _ _ _ hi]; rfl⟩ ?_ ?_
  · rintro j it it' ⟨s, b⟩ hj e ⟨rfl, a⟩
    have hj : j.val < l + k := by simpa [ly] using hj
    simp only [nonce.weigh_loop0.body, e, bind_tc_ok, lift]
    have pick : (if j < L then ok (b, it', 0#usize) else do
        let c ← if b = true then ok (decide (j = L)) else ok false
        let part1 ← 2#usize - UScalar.cast_fromBool .Usize c
        ok (b, it', part1)) ⦃ x => x.1 = b ∧ x.2.1 = it' ∧ x.2.2.val = partOf l t j.val ⦄ := by
      have two (c : Bool) : (2#usize - UScalar.cast_fromBool .Usize c) ⦃ p => p.val = if c = true then 1 else 2 ⦄ := by
        cases c <;> step as ⟨p, ep⟩ <;> simpa using ep
      by_cases c1 : j < L
      · rw [if_pos c1]; exact (spec_ok _).2 ⟨rfl, rfl, ((part_iff _).1.2 (by scalar_tac)).symm⟩
      have c1' : l ≤ j.val := by scalar_tac
      rw [if_neg c1, show (if b = true then ok (decide (j = L)) else ok false) = ok (b && decide (j = L)) by cases b <;> rfl, bind_tc_ok]
      step with two as ⟨p, ep⟩
      rw [ep, partOf, if_neg (show ¬ j.val < l by omega)]
      exact if_congr (by rw [Bool.and_eq_true, ha, decide_eq_true_eq, UScalar.eq_equiv, hL]) rfl rfl
    step with pick as ⟨b', it2, p, e1, e2, ep⟩
    subst e1 e2
    have p3 : p.val < 3 := by rw [ep, partOf]; split_ifs <;> omega
    step with slice_read y j (by omega) as ⟨a0, ea0⟩
    step as ⟨a1, ea1⟩
    have v1 : ip a1 = t.x[j.val]! := by rw [← hx, map_ip _ _ (by omega), ea1, getElem!_pos]
    have v0 : ip a0 = n[j.val]! := by rw [← hy, map_ip _ _ (by omega), ea0]
    step with adjoint_spec a1 (fun i hi => by rw [← ip_get! _ _ hi, v1]; exact (rest_small h hs hj i hi).trans_lt (by norm_num)) as ⟨a2, e2⟩
    step as ⟨a3, back, e3, eb⟩
    step with add_product_spec a0 (fun i hi => by rw [← ip_get! _ _ hi, v0]; exact (draw_small h hn hj i hi).trans_lt (by norm_num)) a2 _ e2 as ⟨a4, e4⟩
    refine ⟨_, rfl, rfl, fun u hu i hi => ?_⟩
    dsimp only at a ⊢
    rw [eb, set_get s p a4 u p3, upTo, sum_range_succ, ← upTo, Int.cast_add, ← a u hu i hi, ← ep]
    by_cases c : u = p.val
    · rw [if_pos c, if_pos c.symm, e4 i hi, v0, v1, e3, c, getElem!_pos s.val p.val (by simpa using p3)]
    · rw [if_neg c, if_neg (Ne.symm c), Int.cast_zero, add_zero]
  · rintro it it' ⟨s, b⟩ e ⟨-, a⟩
    simp only [nonce.weigh_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, rfl, fun p hp i hi => i64_eq ?_ (upTo_le h hs hn p i hi)⟩
    simpa [ly] using a p hp i hi

theorem weigh_spec (T : glaze.key.Tested) (y : Slice Ints) (hL : T.l.val = l) (h : KeyIn l k (restOf T)) (hs : (restOf T).scale ≤ 2520)
    (hn : Drawn l k (restOf T) (y.val.map ip)) : nonce.weigh T y ⦃ r => wideOf r = weighed l k (restOf T) (y.val.map ip) ⦄ := by
  have hN := N_val; have hW := WIDE96
  have vars := (h.weighs hn).vars
  have sc := h.scale.1
  unfold nonce.weigh
  step with read_spec T.variances 1#usize (by simp) as ⟨p, ep⟩
  simp only [Glaze.Start.pair_ne, bind_tc_ok]
  have same : (!decide (T.wide.1.val = p.1.val ∧ T.wide.2.val = p.2.val)) = true ↔ (restOf T).v₀ ≠ (restOf T).v₂ := by
    have a0 := vars (restOf T).v₀ (by simp); have a2 := vars (restOf T).v₂ (by simp)
    simp only [restOf, fraction, ← show p = T.variances.val[1]! from ep] at a0 a2 ⊢
    simp only [Bool.not_eq_true', decide_eq_false_iff_not, ne_eq, Prod.mk.injEq]; omega
  step with sums3_spec T.rest T.l y _ rfl rfl hL same h hs hn as ⟨r, s, er, es⟩
  subst er
  step with read_spec T.variances 0#usize (by simp) as ⟨p1, e1⟩
  step with read_spec T.variances 1#usize (by simp) as ⟨p2, e2⟩
  generalize hv : Array.make 3#usize [p1, T.wide, p2] = v
  have vv (u : ℕ) (hu : u < 3) : fraction v.val[u]! = [(restOf T).v₁, (restOf T).v₀, (restOf T).v₂][u]! := by
    rw [← hv, e1, e2]; interval_cases u <;> rfl
  unfold nonce.weigh_loop1
  refine index_loop _ (fun u (o : Wide) => ∀ i < 256, i128 o.val[i]! = ((∑ p ∈ range u, cutOf l k (restOf T) (y.val.map ip) p i : ℤ) : Z128))
    _ _ _ _ (by simp) (fun i hi => by rw [repeat_get _ _ _ hi]; rfl) ?_ ?_
  · intro u it it' o hu e a
    have hu : u.val < 3 := hu
    simp only [nonce.weigh_loop1.body, e, bind_tc_ok, lift]
    have b := vars _ (show fraction v.val[u.val]! ∈ _ by rw [vv _ hu]; interval_cases u.val <;> simp)
    step with read_spec v u hu as ⟨x1, x2, ex⟩
    rw [← ex, fraction] at b
    dsimp only at b
    have cast (x : I64) (hx : 0 < x.val.toNat) : (IScalar.hcast .U128 x).val = x.val.toNat := by
      have : x.val < 2 ^ 63 := x.hBounds.2
      rw [IScalar.hcast_val_eq, Int.emod_eq_of_lt (by omega) (by simp; omega)]
    step as ⟨c, ec⟩
    have ec : c.val = x2.val.toNat * 2 ^ 96 := by
      rw [ec, cast x2 b.2.2.1, hW, Nat.shiftLeft_eq]; simp only [U128.size, U128.numBits, UScalarTy.numBits]; omega
    step with read_spec v u hu as ⟨z1, z2, ez⟩
    rw [← ex] at ez; cases ez
    have s1 : 0 < T.rest.scale.val.toNat ∧ T.rest.scale.val.toNat ≤ 2520 := by simp only [restOf] at sc hs; omega
    have dl : x1.val.toNat * T.rest.scale.val.toNat ≤ 2 ^ 50 * 2520 := Nat.mul_le_mul b.2.1.le s1.2
    have hm := max128
    have c1 := cast x1 b.1; have c2 := cast _ s1.1
    step with (show _ ⦃ d => d.val = x1.val.toNat * T.rest.scale.val.toNat ⦄ from spec_mono
      (U128.mul_spec (x := IScalar.hcast .U128 x1) (y := IScalar.hcast .U128 T.rest.scale) (by rw [c1, c2]; omega)) fun d e => by rw [e, c1, c2]) as ⟨d, ed⟩
    have d0 : 0 < d.val := ed ▸ Nat.mul_pos b.1 s1.1
    step with ratio_new c d d0 as ⟨ρ, hρ⟩
    have inner : nonce.weigh_loop1_loop0 ⟨0#usize, glaze.ring.N⟩ s o u ρ ⦃ r => ∀ i < 256,
        i128 r.val[i]! = i128 o.val[i]! + (cutOf l k (restOf T) (y.val.map ip) u.val i : ℤ) ⦄ := by
      unfold nonce.weigh_loop1_loop0
      refine spec_mono (fill_loop _ (fun i v => i128 v = i128 o.val[i]! + (cutOf l k (restOf T) (y.val.map ip) u.val i : ℤ)) _ _ _ (by simp) (by simp [hN]) ?_ ?_)
        fun r h j hj => h.1 j (by simp) (by omega)
      · intro j it it' w _ hj e _ h2
        have hj : j.val < 256 := hN ▸ hj
        simp only [nonce.weigh_loop1_loop0.body, e, bind_tc_ok, lift]
        step with read_spec w j hj as ⟨a0, ea0⟩
        step with read_spec s u hu as ⟨a1, ea1⟩
        step with read_spec a1 j hj as ⟨a2, ea2⟩
        have ce : (a2.val * c.val).tdiv d.val = cutOf l k (restOf T) (y.val.map ip) u.val j.val := by
          rw [cutOf, ← vv _ hu, ← ex, ← es _ hu _ hj, ea2, ea1, ec, ed]; rfl
        step with ratio_of ρ _ _ hρ ⟨d0, by omega⟩ a2 (ce ▸ (cuts h hn _ hj).1 _ hu) as ⟨a3, ea3⟩
        step as ⟨w', ew⟩
        refine ⟨_, ?_, by rw [ew]⟩
        rw [i128_add, ea0, h2 _ (.inr le_rfl), ← ce, ← ea3]; rfl
      · intro it it' w e
        simp only [nonce.weigh_loop1_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 rfl
    step with inner as ⟨r, er⟩
    exact ⟨_, rfl, fun i hi => by rw [er i hi, a i hi, sum_range_succ, Int.cast_add]⟩
  · intro it it' o e a
    simp only [nonce.weigh_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, wide_ext fun i hi => i128_eq ?_ ((Glaze.Nonce.weighed_le h hn i hi).trans_lt (by norm_num))⟩
    rw [a i hi, ← (cuts h hn i hi).2]; rfl

end Refine.GlazeJoined.Fast
