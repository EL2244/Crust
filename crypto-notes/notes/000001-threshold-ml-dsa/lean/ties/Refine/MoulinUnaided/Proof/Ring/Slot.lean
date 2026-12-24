import Refine.MoulinUnaided.Proof.Ring.Ntt
import Refine.MoulinUnaided.Proof.CoreField
/-! # src/ring/slot.rs -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust moulin_unaided moulin_mpc Finset
open _root_.Moulin

/-- The inverse transform of values v, divided by the degree, takes the value v c at the power 2 c + 1. -/
theorem inverse_slots {K : Type} [Field K] {n : ℕ} {z : K} (ord : orderOf z = 2 * n) (hn : (n : K) ≠ 0) (v : Fin n → K) (c₀ : Fin n) :
    at' n (fun j => (n : K)⁻¹ * ∑ c, v c * z⁻¹ ^ ((2 * c.val + 1) * j)) (z ^ (2 * c₀.val + 1)) = v c₀ := by
  have pos := c₀.pos
  have one : z ^ (2 * n) = 1 := ord ▸ pow_orderOf_eq_one z
  have nz : z ≠ 0 := fun e => by simp [e, zero_pow (show 2 * n ≠ 0 by omega)] at one
  have inner (c : Fin n) : ∑ j ∈ range n, (z⁻¹ ^ (2 * c.val + 1) * z ^ (2 * c₀.val + 1)) ^ j = if c = c₀ then (n : K) else 0 := by
    split_ifs with e
    · simp [e, ← mul_pow, nz]
    · have ne : z⁻¹ ^ (2 * c.val + 1) * z ^ (2 * c₀.val + 1) - 1 ≠ 0 := fun h => e (Fin.ext (by
        rw [sub_eq_zero, inv_pow, inv_mul_eq_one₀ (pow_ne_zero _ nz)] at h
        have := c.isLt; have := c₀.isLt
        have := pow_injOn_Iio_orderOf (x := z) (by simp only [Set.mem_Iio]; omega) (by simp only [Set.mem_Iio]; omega) h
        omega))
      refine (mul_eq_zero.1 ?_).resolve_right ne
      have a (k : ℕ) : (z ^ (2 * k + 1)) ^ n = z ^ n := by
        rw [← pow_mul, show (2 * k + 1) * n = 2 * n * k + n by ring, pow_add, pow_mul, one, one_pow, one_mul]
      rw [geom_sum_mul, mul_pow, inv_pow, inv_pow, a, a, inv_mul_cancel₀ (pow_ne_zero _ nz), sub_self]
  simp only [at', mul_sum, sum_mul]
  rw [sum_comm]
  have (c : Fin n) : ∑ j ∈ range n, (n : K)⁻¹ * (v c * z⁻¹ ^ ((2 * c.val + 1) * j)) * (z ^ (2 * c₀.val + 1)) ^ j =
      (n : K)⁻¹ * v c * if c = c₀ then (n : K) else 0 := by
    rw [← inner, mul_sum]
    exact sum_congr rfl fun j _ => by rw [mul_pow, pow_mul]; ring
  simp only [this, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true]
  field_simp
theorem zeta_root : (15719429494184 : Fp) ^ 2 ^ 14 = -1 := by
  show (15719429494184 : ZMod 16476570255361) ^ 16384 = -1
  reduce_mod_char
theorem zeta_order : orderOf (15719429494184 : Fp) = 2 * 16384 :=
  orderOf_eq_prime_pow (p := 2) (n := 14) (by rw [zeta_root]; show (-1 : ZMod 16476570255361) ≠ 1; decide)
    (by rw [pow_succ, pow_mul, zeta_root]; simp)
theorem p_spec : moulin_core.field.P ⦃ r => r.val = 16476570255361 ⦄ := by
  have q : moulin_core.field.Q.val = 8380417 := by unfold moulin_core.field.Q; rfl
  unfold moulin_core.field.P
  step*
theorem slots_table : ring.slot.SLOTS ⦃ t => NttIs t Moulin.P 15719429494184 ⦄ := by
  obtain ⟨p, ep, hp⟩ := spec_imp_exists p_spec
  have cn : (UScalar.cast .U64 ring.N).val = 16384 := by rw [usize_cast_u64, n_val]
  unfold ring.slot.SLOTS ring.slot.ZETA
  simp only [ep, bind_tc_ok, Std.lift, LawfulMonad.bind_assoc]
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  refine spec_bind (power_spec 7#u64 c p (by omega)) fun z hz => ?_
  have ec : c.val = 502825020 := by rw [hc, ha, hb, cn, hp]
  have ez : z.val = 15719429494184 := by
    have e : (((7#u64 : U64).val : ℕ) : ZMod 16476570255361) ^ c.val = 15719429494184 := by
      rw [ec]; show (7 : ZMod 16476570255361) ^ 502825020 = _; reduce_mod_char
    rw [hz, hp, ← ZMod.val_natCast, Nat.cast_pow, e]; rfl
  have := ntt_new p z (by omega) (by omega)
  generalize p.val = m at *
  subst hp
  rw [ez] at this
  exact this zeta_root

theorem set_get {T : Type} [Inhabited T] (l : List T) (i : ℕ) (v : T) (h : i < l.length) (j : ℕ) :
    (l.set i v)[j]! = if j = i then v else l[j]! := by
  split_ifs with e
  · simp [e, List.getElem!_eq_getElem?_getD, h]
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set, Ne.symm e]
theorem vec_put {T β : Type} (v : alloc.vec.Vec T) (i : Usize) (h : i.val < v.val.length) {k : T × (T → alloc.vec.Vec T) → Result β}
    {post : β → Prop} (hk : ∀ x back, (∀ y, (back y).val = v.val.set i.val y) → k (x, back) ⦃ post ⦄) :
    (alloc.vec.Vec.index_mut (core.slice.index.SliceIndexUsizeSlice T) v i >>= k) ⦃ post ⦄ := by
  step as ⟨x, h1, h2⟩
  exact hk x.1 x.2 fun y => by simp [h2]
theorem vec_at (v : alloc.vec.Vec U64) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice U64) v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, getElem!_pos]
/-- A vector of 16,384 places, of which σ 0 to σ (i - 1) meet Q. -/
def Filled {T : Type} [Inhabited T] (σ : ℕ → ℕ) (Q : ℕ → T → Prop) (i : ℕ) (l : List T) : Prop :=
  l.length = 16384 ∧ ∀ n < i, Q n l[σ n]!
theorem Filled.set {T : Type} [Inhabited T] {σ Q i} {l : List T} (h : Filled σ Q i l) (lt : σ i < 16384)
    (ne : ∀ n < i, σ n ≠ σ i) {v : T} (hv : Q i v) : Filled σ Q (i + 1) (l.set (σ i) v) := by
  refine ⟨by simp [h.1], fun n hn => ?_⟩
  rw [set_get _ _ _ (h.1 ▸ lt)]
  by_cases e : n = i
  · rw [e, if_pos rfl]; exact hv
  · rw [if_neg (ne n (by omega))]; exact h.2 n (by omega)
theorem deref_mut_eq {T : Type} (i : moulin_core.secret.Wipe T) (v : T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut i v = ok (v, fun t => t) := rfl

variable [X : Ext]
theorem slots_spec (l : Slice I64) {x} (h : Ints l.val 16384 x) : ring.slot.slots l ⦃ r => Below P r.val
    fun c : Fin 16384 => ∑ e ∈ range 16384, (x e : Fp) * 15719429494184 ^ ((2 * c.val + 1) * e) ⦄ := by
  obtain ⟨f, ef, hf⟩ := spec_imp_exists field_spec
  have hn := n_val
  unfold ring.slot.slots ring.slot.slots_loop0 ring.slot.slots_loop1
  have len : l.len = ring.N := UScalar.eq_of_val_eq (by simp [h.1, hn])
  simp only [massert, len, if_true, bind_tc_ok, secret_new, deref_mut_eq]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v0 h0 => ?_
  refine spec_bind (range_loop _ 16384 (fun i (s : alloc.vec.Vec U64) => Filled id (fun n u => Near' P (4 * P) u (x n)) i s.val)
    (fun s => Filled id (fun n u => Near' P (4 * P) u (x n)) 16384 s.val) _ _ hn (by simp) ⟨h0.2.trans hn, by simp⟩ ?_ ?_) fun v1 h1 => ?_
  · intro i it it' s lt e d
    simp only [ring.slot.slots_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, ef, deref_mut_eq]
    refine spec_bind (Slice.index_usize_spec l i (lt.trans_eq h.1.symm)) fun a ha => ?_
    refine spec_bind (prime_of hf a) fun u hu => ?_
    refine vec_put s i (d.1 ▸ lt) fun _ back eb => spec.ret ⟨_, rfl, ?_⟩
    rw [eb]
    have ax : a.val = x i := by rw [← h.2 i lt, ha, getElem!_pos]
    refine d.set lt (fun n hn => hn.ne) ⟨by have := Int.emod_lt_of_pos a.val (show (0 : ℤ) < (P : ℕ) by decide); omega, ?_⟩
    rw [← Int.cast_natCast, hu, ax, ZMod.intCast_mod]
  · intro it s e d
    simp only [ring.slot.slots_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨s, rfl, d⟩
  refine spec_bind slots_table fun t ht => ?_
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (forward_spec ht (e := 14) (w := 1) (by omega) one_pos ring.N hn v1.slice (x := fun n => x n) h1) fun s1 g1 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v2 h2 => ?_
  refine range_loop _ 16384 (fun i (s : alloc.vec.Vec U64) => Filled (brv 14)
    (fun n u => Word u (at' (2 ^ 14) (fun i => (x i : Fp)) (pointOf 15719429494184 14 n))) i s.val) _ _ _ hn (by simp)
    ⟨h2.2.trans hn, by simp⟩ ?_ ?_
  · intro i it it' s lt e d
    simp only [ring.slot.slots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, deref_mut_eq]
    refine spec_bind (vec_at ⟨s1⟩ i (g1.1 ▸ lt)) ?_
    rintro _ rfl
    refine spec_bind (fp_reduce _) fun u hu => ?_
    refine spec_bind (reversed_spec i) fun r hr => ?_
    refine vec_put s r (by rw [d.1, hr]; exact brv_lt 14 _) fun _ back eb => spec.ret ⟨_, rfl, ?_⟩
    rw [eb, hr]
    refine d.set (brv_lt 14 _) (fun n hn => brv_ne (by omega) lt hn.ne) (hu.congr ((g1.2 i lt).2.trans ?_))
    simp only [Nat.mod_one, Nat.div_one, one_mul, add_zero]
  · intro it s e d
    simp only [ring.slot.slots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨s, rfl, Upto.below ⟨d.1, fun c _ => ?_⟩⟩
    have := d.2 _ (brv_lt 14 c.val)
    rw [brv_brv c.isLt, pointOf, brv_brv c.isLt] at this
    exact this.congr (sum_congr rfl fun e _ => by rw [pow_mul, Nat.sub_self, pow_zero, pow_one])
theorem from_slots_spec (l : Slice U64) {v : Fin 16384 → Fp} (h : Below P l.val v) : ring.slot.from_slots l ⦃ r =>
    Ints r.val 16384 fun j => (∑ c : Fin 16384, v c * 15719429494184⁻¹ ^ ((2 * c.val + 1) * j)).valMinAbs ⦄ := by
  obtain ⟨f, ef, hf⟩ := spec_imp_exists field_spec
  obtain ⟨p, ep, hp⟩ := spec_imp_exists p_spec
  have hn := n_val
  have hl := h.upto.1
  have eP : Moulin.P = 16476570255361 := rfl
  have nz : ((16384 : ℕ) : Fp) ≠ 0 := by show ((16384 : ℕ) : ZMod 16476570255361) ≠ 0; decide
  generalize hy : (fun j : ℕ => ∑ c : Fin 16384, v c * (15719429494184 : Fp)⁻¹ ^ ((2 * c.val + 1) * j)) = y
  have inv (n : ℕ) : at' (2 ^ 14) (fun j => ((16384 : ℕ) : Fp)⁻¹ * y j) (pointOf 15719429494184 14 n) = v ⟨brv 14 n, brv_lt 14 n⟩ := by
    rw [← hy, pointOf, Nat.sub_self, pow_zero, pow_one]
    exact inverse_slots zeta_order nz v ⟨brv 14 n, brv_lt 14 n⟩
  refine spec_mono (P₀ := fun r => Ints r.val 16384 fun j => (y j).valMinAbs) ?_ fun _ hr => by rw [← hy] at hr; exact hr
  unfold ring.slot.from_slots ring.slot.from_slots_loop0 ring.slot.from_slots_loop1
  have len : l.len = ring.N := UScalar.eq_of_val_eq (by simp [hl, hn])
  simp only [massert, len, if_true, bind_tc_ok, secret_new, deref_mut_eq]
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v0 h0 => ?_
  refine spec_bind (range_loop _ 16384 (fun i (s : alloc.vec.Vec U64) => Filled id (fun n u => Near' P (2 * P) u (v ⟨brv 14 n, brv_lt 14 n⟩)) i s.val)
    (fun s => Filled id (fun n u => Near' P (2 * P) u (v ⟨brv 14 n, brv_lt 14 n⟩)) 16384 s.val) _ _ hn (by simp)
    ⟨h0.2.trans hn, by simp⟩ ?_ ?_) fun v1 h1 => ?_
  · intro i it it' s lt e d
    simp only [ring.slot.from_slots_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, deref_mut_eq, fp_value]
    refine spec_bind (reversed_spec i) fun r hr => ?_
    refine spec_bind (h.upto.slice_index (i := r) (hr ▸ brv_lt 14 _)) fun u hu => ?_
    refine vec_put s i (d.1 ▸ lt) fun _ back eb => spec.ret ⟨_, rfl, ?_⟩
    rw [eb]
    exact d.set lt (fun n hn => hn.ne) ⟨by have := hu.lt; omega, hu.cast.trans (congrArg v (Fin.ext hr))⟩
  · intro it s e d
    simp only [ring.slot.from_slots_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨s, rfl, d⟩
  refine spec_bind slots_table fun t ht => ?_
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok, Std.uncurry_apply_pair]
  refine spec_bind (backward_spec ht (e := 14) (by omega) v1.slice (x := fun j => ((16384 : ℕ) : Fp)⁻¹ * y j)
    ⟨h1.1, fun i hi => by dsimp only; rw [inv]; exact h1.2 i hi⟩) fun s1 g1 => ?_
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ rfl) fun v2 h2 => ?_
  refine range_loop _ 16384 (fun i (s : alloc.vec.Vec I64) => Filled id (fun n (u : I64) => u.val = (y n).valMinAbs) i s.val) _ _ _ hn
    (by simp) ⟨h2.2.trans hn, by simp⟩ ?_ ?_
  · intro i it it' s lt e d
    simp only [ring.slot.from_slots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair, secret_deref, deref_mut_eq, ep, ef]
    refine spec_bind (vec_at ⟨s1⟩ i (g1.1 ▸ lt)) ?_
    rintro _ rfl
    refine spec_bind (less_near (p := P) hp (by decide) (c := 1) (g1.2 i lt) (by omega) (by omega) (by omega)) fun u hu => ?_
    refine spec_bind (prime_centre hf u (by have := hu.1; omega)) fun c hc => ?_
    refine vec_put s i (d.1 ▸ lt) fun _ back eb => spec.ret ⟨_, rfl, ?_⟩
    rw [eb]
    refine d.set lt (fun n hn => hn.ne) ?_
    have e1 : (u.val : Fp) = y i := by
      rw [hu.2]; dsimp only
      rw [← mul_assoc, show (2 : Fp) ^ 14 = ((16384 : ℕ) : Fp) by norm_num, mul_inv_cancel₀ nz, one_mul]
    have e2 : (y i).val = u.val := by rw [← e1, ZMod.val_cast_of_lt (by have := hu.1; omega)]
    have := hu.1
    rw [hc, ZMod.valMinAbs_def_pos, e2, Int.bmod, eP]
    split_ifs <;> omega
  · intro it s e d
    simp only [ring.slot.from_slots_loop1.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨s, rfl, d⟩
end Refine.MoulinUnaided.Ring
