import Refine.MoulinMajorityFull.Proof.CheckBase
import Refine.MoulinMajorityFull.Proof.FieldKp
import Rust.MoulinMajorityFull.Models.Ring
open Moulin MoulinMajority.Check
open moulin_majority_full.field.Fp.Insts moulin_majority_full.ring.integer
noncomputable section
namespace Refine.MoulinMajorityFull.Check
open Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_majority_full moulin_majority_full.engine Moulin.Proof Finset
variable {a b : U64} {u v : Fp} {x y : field.Kp} {s t : E4}

theorem isP_zero : IsP field.Fp.ZERO 0 := by unfold field.Fp.ZERO; exact ⟨by unfold FpOk; decide, by simp [fpOf]⟩
theorem isP_one : IsP field.Fp.ONE 1 := by unfold field.Fp.ONE; exact ⟨by unfold FpOk; decide, by simp [fpOf]⟩
@[step] theorem p_spec : field.P ⦃ r => r.val = P ⦄ :=
  by rw [P_eq, spec_ok]; rfl
@[step] theorem fp_add (ha : IsP a u) (hb : IsP b v) : field.Fp.Insts.CoreOpsArithAddFpFp.add a b ⦃ r => IsP r (u + v) ⦄ :=
  ha.2 ▸ hb.2 ▸ fp_add_spec a b ha.1 hb.1
@[step] theorem fp_sub (ha : IsP a u) (hb : IsP b v) : field.Fp.Insts.CoreOpsArithSubFpFp.sub a b ⦃ r => IsP r (u - v) ⦄ :=
  ha.2 ▸ hb.2 ▸ fp_sub_spec a b ha.1 hb.1
@[step] theorem fp_mul (ha : IsP a u) (hb : IsP b v) : field.Fp.Insts.CoreOpsArithMulFpFp.mul a b ⦃ r => IsP r (u * v) ⦄ :=
  ha.2 ▸ hb.2 ▸ fp_mul_spec a b ha.1 hb.1
@[step] theorem fp_neg (ha : IsP a u) : field.Fp.Insts.CoreOpsArithNegFp.neg a ⦃ r => IsP r (-u) ⦄ :=
  ha.2 ▸ fp_neg_spec a ha.1
@[step] theorem fp_from (i : I64) : field.Fp.from_i64 i ⦃ r => IsP r (i.val : Fp) ⦄ :=
  fp_from_i64_spec i
@[step] theorem fp_reduce (i : U64) : field.Fp.reduce i ⦃ r => IsP r (i.val : Fp) ⦄ :=
  fp_reduce_spec i
@[step] theorem fp_reduce_sum (i : U128) (h : i.val < 2 ^ 120) : field.Fp.reduce_sum i ⦃ r => IsP r (i.val : Fp) ⦄ :=
  fp_reduce_sum_spec i h
@[step] theorem fp_pow (ha : IsP a u) (e : U64) : field.Fp.pow a e ⦃ r => IsP r (u ^ e.val) ⦄ :=
  ha.2 ▸ fp_pow_spec a e ha.1
@[step] theorem fp_inv (ha : IsP a u) : field.Fp.inv a ⦃ r => IsP r u⁻¹ ⦄ :=
  ha.2 ▸ fp_inv_spec a ha.1
@[step] theorem fp_centred (ha : IsP a u) : field.Fp.centred a ⦃ r => 2 * |r.val| ≤ P ∧ (r.val : Fp) = u ⦄ := by
  refine spec_mono (fp_centred_spec a ha.1) fun r e => ?_
  rw [e, ha.2]
  refine ⟨?_, ZMod.coe_valMinAbs u⟩
  have := ZMod.natAbs_valMinAbs_le u
  rw [Int.abs_eq_natAbs]; omega
@[step] theorem fp_value (a : U64) : field.Fp.value a ⦃ r => r = a ⦄ := by simp [field.Fp.value]
@[step] theorem fp_times (ha : IsP a u) (hb : IsP b v) : field.Fp.times a b ⦃ r => r.val ≤ 2 ^ 88 ∧ (r.val : Fp) = u * v ⦄ := by
  refine spec_mono (fp_times_spec a b) fun r e => ?_
  have h1 : a.val ≤ 2 ^ 44 := ha.1.le.trans (by decide)
  have h2 : b.val ≤ 2 ^ 44 := hb.1.le.trans (by decide)
  exact ⟨e ▸ (Nat.mul_le_mul h1 h2).trans (by norm_num), by rw [e, Nat.cast_mul, ← ha.2, ← hb.2]; rfl⟩
theorem Tab.ok {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Tab IsP l n f) : ∀ x ∈ l, FpOk x := fun x hx => by
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx; exact (h.2 i hi).1
theorem Tab.getD_map {l : List U64} {n : ℕ} {f : ℕ → Fp} (h : Tab IsP l n f) {i : ℕ} (hi : i < n) :
    (l.map fpOf).getD i 0 = f i := by
  have hi' : i < l.length := h.1 ▸ hi
  simpa [List.getD_eq_getElem?_getD, hi'] using (h.2 i hi').2
theorem fp_dot {l m : Slice U64} {n : ℕ} {f g : ℕ → Fp} (hl : Tab IsP l.val n f) (hm : Tab IsP m.val n g) (hn : n < 2 ^ 32) :
    field.Fp.dot l m ⦃ r => IsP r (∑ i ∈ range n, f i * g i) ⦄ := by
  refine spec_mono (fp_dot_spec l m hl.ok hm.ok (by rw [hl.1, hm.1, min_self]; exact hn)) fun r e => ⟨e.1, ?_⟩
  rw [e.2, dotOf, hl.1, hm.1, min_self]
  exact sum_congr rfl fun i hi => by rw [hl.getD_map (mem_range.1 hi), hm.getD_map (mem_range.1 hi)]

@[step] theorem is4_zero : field.Ext.zero 8#usize 7#usize Moulin_majority_fullFieldScalar ⦃ r => Is4 r 0 ⦄ := kp_ZERO
@[step] theorem kp_of (ha : IsP a u) : field.Ext.of 8#usize 7#usize Moulin_majority_fullFieldScalar a ⦃ r => Is4 r (algebraMap Fp E4 u) ⦄ :=
  ha.2 ▸ kp_of_spec a ha.1
@[step] theorem kp_add (hx : Is4 x s) (hy : Is4 y t) : field.Ext.Insts.CoreOpsArithAddExtExt.add Moulin_majority_fullFieldScalar x y ⦃ r => Is4 r (s + t) ⦄ :=
  hx.2 ▸ hy.2 ▸ kp_add_spec x y hx.1 hy.1
@[step] theorem kp_sub (hx : Is4 x s) (hy : Is4 y t) : field.Ext.Insts.CoreOpsArithSubExtExt.sub Moulin_majority_fullFieldScalar x y ⦃ r => Is4 r (s - t) ⦄ :=
  hx.2 ▸ hy.2 ▸ kp_sub_spec x y hx.1 hy.1
@[step] theorem kp_mul (hx : Is4 x s) (hy : Is4 y t) : field.Ext.Insts.CoreOpsArithMulExtExt.mul Moulin_majority_fullFieldScalar x y ⦃ r => Is4 r (s * t) ⦄ :=
  hx.2 ▸ hy.2 ▸ kp_mul_spec x y hx.1 hy.1
@[step] theorem kp_scale (hx : Is4 x s) (ha : IsP a u) : field.Ext.scale Moulin_majority_fullFieldScalar x a ⦃ r => Is4 r (u • s) ⦄ :=
  hx.2 ▸ ha.2 ▸ kp_scale_spec x a hx.1 ha.1
theorem is4_inj (hx : Is4 x s) (hy : Is4 y t) : x = y ↔ s = t := by
  refine ⟨fun e => hx.2 ▸ hy.2 ▸ e ▸ rfl, fun e => Std.Array.ext _ _ (List.ext_getElem ((is4_iff.1 hx).1.trans (is4_iff.1 hy).1.symm) fun i h1 h2 => ?_)⟩
  have a := (is4_iff.1 hx).2 i h1; have b := (is4_iff.1 hy).2 i h2
  exact fpOf_inj a.1 b.1 (by rw [a.2, b.2, e])
open Classical in
@[step] theorem kp_ne (hx : Is4 x s) (hy : Is4 y t) :
    core.cmp.PartialEq.ne.trait_default (field.Ext.Insts.CoreCmpPartialEqExt 8#usize 7#usize field.Fp.Insts.CoreCmpPartialEqFp) x y ⦃ r => r = decide (s ≠ t) ⦄ := by
  obtain ⟨b, e, h⟩ := spec_imp_exists (kp_eq_spec x y)
  have e' : (field.Ext.Insts.CoreCmpPartialEqExt 8#usize 7#usize field.Fp.Insts.CoreCmpPartialEqFp).eq x y = ok b := e
  rw [is4_inj hx hy] at h
  simp only [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, e', bind_tc_ok, spec_ok]
  cases b <;> simp_all
open Classical in
@[step] theorem kp_eq (hx : Is4 x s) (hy : Is4 y t) :
    field.Ext.Insts.CoreCmpPartialEqExt.eq field.Fp.Insts.CoreCmpPartialEqFp x y ⦃ r => r = decide (s = t) ⦄ :=
  spec_mono (kp_eq_spec x y) fun b h => by rw [is4_inj hx hy] at h; cases b <;> simp_all
def quadAt (f : ℕ → Fp) (n : ℕ) : E4 := ofCoords fun c => f (n + c)
def IsMatrix (m : Array (Array U64 8#usize) 8#usize) (s : E4) : Prop := ∃ e : ℕ → ℕ → Fp,
  Tab (fun (row : Array U64 8#usize) (g : ℕ → Fp) => Tab IsP row.val 8 g) m.val 8 e ∧
    ∀ t, ∀ c < 8, part (s * t) c = ∑ d ∈ range 8, e c d * part t d
@[step] theorem kp_matrix (hx : Is4 x s) : field.Ext.matrix Moulin_majority_fullFieldScalar x ⦃ m => IsMatrix m s ⦄ := by
  refine spec_mono (kp_matrix_spec x hx.1) fun m h => ?_
  rw [hx.2] at h
  have fin {c : ℕ} (hc : c < 8) : Fin.ofNat 8 c = ⟨c, hc⟩ := Fin.ext (Nat.mod_eq_of_lt hc)
  refine ⟨fun c d => matrixOf (MoulinMajority.Check.coords s) (.ofNat 8 c) (.ofNat 8 d),
    ⟨by simp, fun c hc => ⟨by simp, fun d hd => ?_⟩⟩, fun t c hc => ?_⟩
  · have hc' : c < 8 := by simpa using hc
    have hd' : d < 8 := by simpa using hd
    beta_reduce
    rw [fin hc', fin hd']
    exact h ⟨c, hc'⟩ ⟨d, hd'⟩
  · rw [part_fin _ ⟨c, hc⟩, MoulinMajority.Run.vals4_mul', ← kp_matrix_sum, sum_range]
    exact sum_congr rfl fun d _ => by beta_reduce; rw [fin hc, fin d.2, part_fin]

variable [X : MoulinMajority.Rust.Ext] {g h : ring.integer.Held} {j k : ℕ}
omit X in
theorem cast_of_modEq {m n : ℤ} (e : m ≡ n [ZMOD ring.P]) : (m : Fp) = n := (ZMod.intCast_eq_intCast_iff m n P).2 e
omit X in
@[step] theorem held_zero : Held.ZERO ⦃ r => Near 0 r 0 ⦄ := by simp [Near, Held.ZERO]
omit X in
theorem held_of (i : I64) (hi : |i.val| ≤ k * 2 ^ 43) (hk : k ≤ 32) : Held.of i ⦃ r => Near k r (i.val : Fp) ⦄ := by
  have : (k : ℤ) ≤ 32 := by exact_mod_cast hk
  rw [Held.of, if_pos (by omega), spec_ok]; exact ⟨hi, rfl⟩
omit X in
@[step] theorem held_add (hg : Near j g u) (hh : Near k h v) (b : j + k ≤ 512) :
    Held.Insts.CoreOpsArithAddHeldHeld.add g h ⦃ r => Near (j + k) r (u + v) ⦄ := by
  have := abs_add_le g.v h.v; have := hg.1; have := hh.1; have : (j : ℤ) + k ≤ 512 := by exact_mod_cast b
  rw [Held.Insts.CoreOpsArithAddHeldHeld.add, if_pos (by omega), spec_ok]
  exact ⟨by push_cast; omega, by simp [← hg.2, ← hh.2]⟩
omit X in
@[step] theorem held_sub (hg : Near j g u) (hh : Near k h v) (b : j + k ≤ 512) :
    Held.Insts.CoreOpsArithSubHeldHeld.sub g h ⦃ r => Near (j + k) r (u - v) ⦄ := by
  have := abs_sub g.v h.v; have := hg.1; have := hh.1; have : (j : ℤ) + k ≤ 512 := by exact_mod_cast b
  rw [Held.Insts.CoreOpsArithSubHeldHeld.sub, if_pos (by omega), spec_ok]
  exact ⟨by push_cast; omega, by simp [← hg.2, ← hh.2]⟩
@[step] theorem held_times (L : ring.HeldLaws X) (hg : Near j g u) (hh : Near 1 h v) (b : j ≤ 32) :
    Held.times g h ⦃ r => Near 1 r (u * v) ⦄ := by
  have m : |g.v * h.v| ≤ 2 ^ 91 := by
    have : (j : ℤ) ≤ 32 := by exact_mod_cast b
    have h1 := hg.1; have h2 := hh.1
    rw [abs_mul, show (2 : ℤ) ^ 91 = 2 ^ 48 * 2 ^ 43 by norm_num]
    exact mul_le_mul (by omega) (by simpa using h2) (abs_nonneg _) (by norm_num)
  have c : |g.v * h.v| < 2 ^ 51 * ring.P := by unfold ring.P; omega
  have := L.times_size _ _ c
  rw [Held.times, if_pos c, spec_ok]
  exact ⟨by unfold ring.P at this; push_cast; omega, by rw [cast_of_modEq (L.times_mod _ _ c)]; simp [← hg.2, ← hh.2]⟩
@[step] theorem held_least (L : ring.HeldLaws X) (hg : Near j g u) (b : j ≤ 512) : Held.least g ⦃ r => Near 1 r u ⦄ := by
  have : (j : ℤ) ≤ 512 := by exact_mod_cast b
  have := hg.1
  have c : |g.v| < 2 ^ 53 := by omega
  have := L.least_size _ c
  rw [Held.least, if_pos c, spec_ok]
  exact ⟨by unfold ring.P at this; push_cast; omega, by rw [cast_of_modEq (L.least_mod _ c)]; exact hg.2⟩
omit X in
@[step] theorem held_integer (hg : Near 1 g u) : Held.integer g ⦃ r => |r.val| ≤ 2 ^ 43 ∧ (r.val : Fp) = u ⦄ := by
  have := hg.1
  rw [Held.integer, dif_pos (by push_cast at this; omega), spec_ok]
  exact ⟨by simpa using this, by simpa using hg.2⟩
end Refine.MoulinMajorityFull.Check
