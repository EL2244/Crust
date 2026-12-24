import Sylvanite.Spec.Code.Slot
import Sylvanite.Proof.Impl.FpPow
import Sylvanite.Proof.Impl.FpNew
import Sylvanite.Proof.Impl.SlotLift
import Sylvanite.Proof.Math.Primes.Cat3
/-! The tables of slot.rs, pi, centre and lift, against the maps of Sylvanite.Params. -/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.Impl
open _root_.Sylvanite.Neg
variable {L : Usize} {p : ℕ}

theorem val29_split' (f : ℕ → ℕ) (a b : ℕ) :
    val29 f (a + b) = val29 f a + 2 ^ (29 * a) * val29 (fun i => f (a + i)) b := by
  unfold val29
  rw [sum_range_add, mul_sum]
  congr 1; exact sum_congr rfl fun i _ => by ring

theorem low128_spec (v : Array U32 L) (hv : Norm v) (hL : 5 ≤ L.val) :
    slot.low128 v ⦃ r => r.val = lv v % 2 ^ 128 ⦄ := by
  unfold slot.low128
  have hl : v.val.length = L.val := by simp
  have e : ∀ i (h : i < v.val.length), v.val[i].val = g32 v i := fun i h => by
    unfold g32; rw [getElem!_pos]
  have b0 := hv 0 (by omega); have b1 := hv 1 (by omega); have b2 := hv 2 (by omega)
  have b3 := hv 3 (by omega); have b4 := hv 4 (by omega)
  have cs : ∀ x : U32, (UScalar.cast .U128 x).val = x.val := fun x =>
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)
  have mx : U128.max = 2 ^ 128 - 1 := by simp [U128.max, U128.numBits]
  have sz : U128.size = 2 ^ 128 := by simp [U128.size, U128.numBits]
  step as ⟨x0, h0⟩
  step as ⟨y0, k0⟩
  step as ⟨x1, h1⟩
  step as ⟨y1, k1⟩
  step as ⟨z1, l1⟩
  have g0 : y0.val = g32 v 0 := by rw [k0, cs, h0]; exact e _ _
  have g1 : z1.val = g32 v 1 * 2 ^ 29 := by
    rw [l1, k1, cs, h1, Nat.shiftLeft_eq, sz]; erw [e]; simp; omega
  step as ⟨s1, m1⟩
  step as ⟨x2, h2⟩
  step as ⟨y2, k2⟩
  step as ⟨z2, l2⟩
  have g2 : z2.val = g32 v 2 * 2 ^ 58 := by
    rw [l2, k2, cs, h2, Nat.shiftLeft_eq, sz]; erw [e]; simp; omega
  step as ⟨s2, m2⟩
  step as ⟨x3, h3⟩
  step as ⟨y3, k3⟩
  step as ⟨z3, l3⟩
  have g3 : z3.val = g32 v 3 * 2 ^ 87 := by
    rw [l3, k3, cs, h3, Nat.shiftLeft_eq, sz]; erw [e]; simp; omega
  step as ⟨s3, m3⟩
  step as ⟨x4, h4⟩
  step as ⟨w4, j4⟩
  step as ⟨y4, k4⟩
  step as ⟨z4, l4⟩
  have j4' : w4.val = g32 v 4 % 2 ^ 12 := by
    rw [j4, UScalar.val_and, h4]; erw [e]; exact Nat.and_two_pow_sub_one_eq_mod _ 12
  have g4 : z4.val = g32 v 4 % 2 ^ 12 * 2 ^ 116 := by
    rw [l4, k4, cs, j4', Nat.shiftLeft_eq, sz]; simp; omega
  step as ⟨r, hr⟩
  rw [lv, show L.val = 5 + (L.val - 5) by omega, val29_split']
  generalize val29 _ (L.val - 5) = X
  simp only [val29, sum_range_succ, sum_range_zero]
  omega

theorem neg_inv128_spec (x : U128) (hx : x.val % 2 = 1) :
    slot.neg_inv128 x ⦃ r => (r.val * x.val + 1) % 2 ^ 128 = 0 ⦄ := by
  unfold slot.neg_inv128
  have sz : UScalar.size .U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
  have : slot.neg_inv128_loop x 1#u128 0#i32 ⦃ y => (2 : ℤ) ^ 128 ∣ y.val * x.val - 1 ⦄ := by
    unfold slot.neg_inv128_loop
    apply loop.spec_decr_nat (fun (q : U128 × I32) => (7 - q.2.val).toNat)
      (fun q => ∃ n : ℕ, q.2.val = n ∧ n ≤ 7 ∧ (2 : ℤ) ^ 2 ^ n ∣ q.1.val * x.val - 1)
    · rintro ⟨y, i⟩ ⟨n, e0, e1, e2⟩
      dsimp only at e0 e2 ⊢
      unfold slot.neg_inv128_loop.body
      split
      · have hn : n < 7 := by scalar_tac
        step as ⟨u, hu⟩
        step as ⟨v, hv⟩
        step as ⟨w, hw⟩
        step as ⟨j, hj⟩
        refine ⟨⟨n + 1, by push_cast; omega, by omega, ?_⟩, by omega⟩
        have a1 : u.val = x.val * y.val % 2 ^ 128 := by rw [hu, ← sz]; simp
        have a2 : v.val = (2 + (2 ^ 128 - u.val)) % 2 ^ 128 := by rw [hv, ← sz]; simp
        have a3 : w.val = y.val * v.val % 2 ^ 128 := by rw [hw, ← sz]; simp
        have b1 : (2 : ℤ) ^ 128 ∣ v.val - (2 - (x.val * y.val : ℕ)) := by omega
        have b2 : (2 : ℤ) ^ 128 ∣ w.val - (y.val * v.val : ℕ) := by omega
        have d : (2 : ℤ) ^ 2 ^ (n + 1) ∣ 2 ^ 128 :=
          pow_dvd_pow _ (Nat.pow_le_pow_right (by omega) (by omega : n + 1 ≤ 7))
        have sq := mul_dvd_mul e2 e2
        rw [← pow_add, ← two_mul, ← pow_succ'] at sq
        have := ((((d.trans b2).mul_right x.val).add (((d.trans b1).mul_right x.val).mul_left y.val)).sub sq)
        push_cast at this
        rwa [show (w.val : ℤ) * x.val - 1 = (w.val - y.val * v.val) * x.val +
          y.val * ((v.val - (2 - x.val * y.val)) * x.val) - (y.val * x.val - 1) * (y.val * x.val - 1) by ring]
      · obtain rfl : n = 7 := by scalar_tac
        simpa using e2
    · exact ⟨0, rfl, by omega, by simp; omega⟩
  step with this as ⟨y, hy⟩
  have a : (core.num.U128.wrapping_sub 0#u128 y).val = (2 ^ 128 - y.val) % 2 ^ 128 := by rw [← sz]; simp
  have yb : y.val < 2 ^ 128 := y.hBounds
  have b : (2 : ℤ) ^ 128 ∣ (core.num.U128.wrapping_sub 0#u128 y).val + y.val := by omega
  have := (b.mul_right x.val).sub hy
  apply Nat.mod_eq_zero_of_dvd
  zify
  rwa [add_mul, add_sub_assoc, sub_sub_cancel] at this

theorem Fp.RepL.set {v : List (fp.Fp L)} {f : ℕ → ZMod p} {i : ℕ} {a : fp.Fp L} {n : ℕ}
    (h : ∀ j (hj : j < v.length), j < n → j ≠ i → Fp.Rep p v[j] (f j)) (ha : Fp.Rep p a (f i)) :
    ∀ j (hj : j < (v.set i a).length), j < n → Fp.Rep p (v.set i a)[j] (f j) := by
  intro j hj hn
  rw [List.getElem_set]
  split_ifs with e
  · exact e ▸ ha
  · exact h j _ hn (Ne.symm e)

variable {c : fp.FpCtx L}

theorem geometric_spec (hc : FpCtx.WF c p) {a b : fp.Fp L} {x y : ZMod p} (ha : Fp.Rep p a x)
    (hb : Fp.Rep p b y) (n : Usize) :
    slot.geometric c a b n ⦃ r => r.val.length = n.val ∧ Fp.RepL p r.val fun j => x * y ^ j ⦄ := by
  unfold slot.geometric
  have := alloc.vec.from_elem_spec (fp.Fp.Insts.CoreCloneClone L) a n rfl
  step with this as ⟨z, hz, hz'⟩
  unfold slot.geometric_loop
  apply loop.spec_decr_nat (fun (q : alloc.vec.Vec (fp.Fp L) × Usize) => n.val - q.2.val)
    (fun q => 1 ≤ q.2.val ∧ q.1.val.length = n.val ∧
      ∀ j (hj : j < q.1.val.length), j < q.2.val → Fp.Rep p q.1.val[j] (x * y ^ j))
  · rintro ⟨v, i⟩ ⟨e0, e1, e2⟩
    dsimp only at e0 e1 e2 ⊢
    unfold slot.geometric_loop.body
    split
    · have hi : i.val < n.val := by scalar_tac
      step as ⟨i1, h1⟩
      step as ⟨f, hf⟩
      have := fp_mul_spec hc (hf ▸ e2 i1.val (by omega) (by omega)) hb
      step with this as ⟨g, hg⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨j1, hj1⟩
      subst hb
      refine ⟨by omega, by simpa using e1, ?_, by omega⟩
      simp only [alloc.vec.Vec.set_val_eq]
      refine Fp.RepL.set (f := fun j => x * y ^ j) (fun j hj h1 h2 => e2 j hj (by omega)) ?_
      rw [show i.val = i1.val + 1 by omega, pow_succ, ← mul_assoc]; exact hg
    · simp only [WP.spec_ok]
      exact ⟨e1, fun j hj => e2 j hj (by scalar_tac)⟩
  · refine ⟨by simp, by simp [hz], fun j hj h => ?_⟩
    obtain rfl : j = 0 := by simpa using h
    simpa [hz] using ha

theorem sum_spec (hc : FpCtx.WF c p) (v : Slice (fp.Fp L)) {f : ℕ → ZMod p} (hv : Fp.RepL p v.val f) :
    slot.sum c v ⦃ r => Fp.Rep p r (∑ j ∈ range v.val.length, f j) ⦄ := by
  unfold slot.sum
  step with fp_zero_spec hc as ⟨z, hz⟩
  unfold slot.sum_loop
  apply loop.spec_decr_nat (fun (q : fp.Fp L × Usize) => v.val.length - q.2.val)
    (fun q => q.2.val ≤ v.val.length ∧ Fp.Rep p q.1 (∑ j ∈ range q.2.val, f j))
  · rintro ⟨r, i⟩ ⟨e1, e2⟩
    dsimp only at e1 e2 ⊢
    unfold slot.sum_loop.body
    dsimp only
    split
    · have hi : i.val < v.val.length := by scalar_tac
      step as ⟨g, hg⟩
      have := fp_add_spec hc e2 (hg ▸ hv i.val hi)
      step with this as ⟨s, hs⟩
      step as ⟨j1, hj1⟩
      exact ⟨by omega, by rwa [hj1, sum_range_succ], by omega⟩
    · simp only [WP.spec_ok]
      rwa [show v.val.length = i.val by scalar_tac]
  · exact ⟨by simp, by simpa using hz⟩

theorem two_pow_ne [Fact p.Prime] (hc : FpCtx.WF c p) (k : ℕ) : (2 : ZMod p) ^ k ≠ 0 := fun h =>
  zero_ne_one (hc.mont.ok.cancel k (a := 0) (b := 1) (by simp [h]))

theorem plain_all_spec [Fact p.Prime] (hc : FpCtx.WF c p) (v : alloc.vec.Vec (fp.Fp L)) {f : ℕ → ZMod p}
    (hv : Fp.RepL p v.val f) :
    slot.plain_all c v ⦃ r => r.val.length = v.val.length ∧
      Fp.RepL p r.val fun j => f j / 2 ^ (29 * L.val) ⦄ := by
  unfold slot.plain_all slot.plain_all_loop
  apply loop.spec_decr_nat (fun (q : alloc.vec.Vec (fp.Fp L) × Usize) => v.val.length - q.2.val)
    (fun q => q.1.val.length = v.val.length ∧ ∀ j (hj : j < q.1.val.length), j < v.val.length →
      Fp.Rep p q.1.val[j] (if j < q.2.val then f j / 2 ^ (29 * L.val) else f j))
  · rintro ⟨x, i⟩ ⟨e1, e2⟩
    dsimp only at e1 e2 ⊢
    unfold slot.plain_all_loop.body
    dsimp only
    split
    · have hi : i.val < v.val.length := by scalar_tac
      step as ⟨g, hg⟩
      have h0 := e2 i.val (by omega) hi
      rw [if_neg (by omega), ← hg] at h0
      step with fp_plain_spec hc h0 as ⟨a, n1, n2⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨j1, hj1⟩
      subst hb
      refine ⟨by simpa using e1, ?_, by omega⟩
      simp only [alloc.vec.Vec.set_val_eq]
      refine Fp.RepL.set (f := fun j => if j < j1.val then f j / 2 ^ (29 * L.val) else f j)
        (fun j hj h1 h2 => ?_) ?_
      · have := e2 j hj h1
        simpa only [show j < j1.val ↔ j < i.val by omega] using this
      · refine ⟨n1, n2 ▸ ZMod.val_lt _, ?_⟩
        simp only [if_pos (show i.val < j1.val by omega), n2, ZMod.natCast_val, ZMod.cast_id', id]
        rw [div_mul_cancel₀ _ (two_pow_ne hc _)]
    · simp only [WP.spec_ok]
      refine ⟨e1, fun j hj => ?_⟩
      have := e2 j hj (by omega)
      rwa [if_pos (by scalar_tac)] at this
  · exact ⟨rfl, fun j hj _ => by simpa using hv j hj⟩

theorem cols_spec (s : Array U64 L) (x y : U64) (a b : Array U32 L) (ha : Norm a) (hb : Norm b)
    (hx : x.val < 2 ^ 24) (hy : y.val < 2 ^ 24) (B : ℕ) (hB : B ≤ 2 ^ 63) (hs : ∀ k < L.val, g64 s k ≤ B) :
    slot.cols s x a y b ⦃ r => (∀ k < L.val, g64 r k ≤ B + (2 ^ 54 - 1)) ∧
      cv r = cv s + x.val * lv a + y.val * lv b ⦄ := by
  unfold slot.cols slot.cols_loop
  have pb : ∀ k < L.val, x.val * g32 a k < 2 ^ 53 ∧ y.val * g32 b k < 2 ^ 53 := fun k hk =>
    ⟨(Nat.mul_lt_mul'' hx (ha k hk)).trans_le (by norm_num), (Nat.mul_lt_mul'' hy (hb k hk)).trans_le (by norm_num)⟩
  have cs : ∀ x : U32, (UScalar.cast .U64 x).val = x.val := fun x =>
    UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)
  apply loop.spec_decr_nat (fun (q : Array U64 L × Usize) => L.val - q.2.val)
    (fun q => ∀ k < L.val, g64 q.1 k =
      if k < q.2.val then g64 s k + (x.val * g32 a k + y.val * g32 b k) else g64 s k)
  · rintro ⟨t, k⟩ e
    dsimp only at e ⊢
    unfold slot.cols_loop.body
    split
    · have hk : k.val < L.val := by scalar_tac
      obtain ⟨p1, p2⟩ := pb _ hk
      have := hs _ hk
      have := u64_max
      step as ⟨u, hu⟩
      step as ⟨u1, hu1⟩
      have g1 : u1.val = g32 a k.val := by rw [hu1, cs, hu, g32, getElem!_pos]
      rw [← g1] at p1
      step as ⟨m1, hm1⟩
      step as ⟨v, hv⟩
      step as ⟨v1, hv1⟩
      have g2 : v1.val = g32 b k.val := by rw [hv1, cs, hv, g32, getElem!_pos]
      rw [← g2] at p2
      step as ⟨m2, hm2⟩
      step as ⟨m, hm⟩
      step as ⟨w, hw⟩
      have g3 : w.val = g64 s k.val := by
        have := e _ hk
        rw [if_neg (by omega)] at this
        rw [← this, hw, g64, getElem!_pos]
      step as ⟨z, hz⟩
      step as ⟨t1, ht1⟩
      step as ⟨k1, hk1⟩
      subst ht1
      refine ⟨fun j hj => ?_, by omega⟩
      have := e j hj
      unfold g64 at this g3 ⊢
      rw [Array.set_val_eq, get_set' _ _ (by simpa using hk)]
      split_ifs at this ⊢ <;> first | omega | (subst_vars; rw [hz, hm, hm1, hm2, g1, g2, g3])
    · simp only [WP.spec_ok]
      have e' : ∀ j < L.val, g64 t j = g64 s j + (x.val * g32 a j + y.val * g32 b j) := fun j hj => by
        rw [e j hj, if_pos (by scalar_tac)]
      refine ⟨fun j hj => ?_, ?_⟩
      · have := pb j hj; have := hs j hj; have := e' j hj; omega
      · simp only [cv, lv, val29, mul_sum, ← sum_add_distrib]
        exact sum_congr rfl fun j hj => by rw [e' j (mem_range.1 hj)]; ring
  · simp

variable {P : Params} {s : slot.Slots L}

/-- pi is evaluation at y0 of the entries off, off + stride, .... -/
@[step]
theorem pi_spec (hc : FpCtx.WF c P.p) (hs : Slots.WF s P) (a : Slice I64) (off stride : Usize)
    (hi : ∀ j < P.d, off.val + stride.val * j < a.val.length)
    (ha : ∀ j < P.d, |gi a.val (off.val + stride.val * j)| < 2 ^ 47) :
    s.pi c a off stride ⦃ r => Fp.Rep P.p r
      (P.pi (ofCoeff fun k : Fin P.d => gi a.val (off.val + stride.val * k))) ⦄ := by
  unfold slot.Slots.pi
  have hd := hs.d_le
  have : slot.Slots.pi_loop s a off stride (Array.repeat L 0#u64) 0#usize ⦃ f t => f = s.off ∧
      (∀ k < L.val, g64 t k ≤ P.d * (2 ^ 54 - 1)) ∧ cv t ≤ P.d * (2 ^ 25 * P.p) ∧ (cv t : P.F) =
        (∑ j ∈ range P.d, ((gi a.val (off.val + stride.val * j) : P.F) + 2 ^ 47) * P.y0 ^ j) *
          2 ^ (29 * L.val) * 2 ^ 87 ⦄ := by
    unfold slot.Slots.pi_loop
    apply loop.spec_decr_nat (fun (q : Array U64 L × Usize) => P.d - q.2.val)
      (fun q => q.2.val ≤ P.d ∧ (∀ k < L.val, g64 q.1 k ≤ q.2.val * (2 ^ 54 - 1)) ∧
        cv q.1 ≤ q.2.val * (2 ^ 25 * P.p) ∧ (cv q.1 : P.F) =
        (∑ j ∈ range q.2.val, ((gi a.val (off.val + stride.val * j) : P.F) + 2 ^ 47) * P.y0 ^ j) *
          2 ^ (29 * L.val) * 2 ^ 87)
    · rintro ⟨t, j⟩ ⟨e0, e1, e2, e3⟩
      dsimp only at e0 e1 e2 e3 ⊢
      unfold slot.Slots.pi_loop.body
      have l1 := hs.lo_len; have l2 := hs.hi_len
      dsimp only
      split
      · have hj : j.val < P.d := by scalar_tac
        have i1 := hi _ hj
        have i2 := abs_lt.1 (ha _ hj)
        step as ⟨m, hm⟩
        step as ⟨o, ho⟩
        step as ⟨x, hx⟩
        have hx' : x.val = gi a.val (off.val + stride.val * j.val) := by rw [hx, gi_get, ho, hm]
        step as ⟨y, hy⟩
        step as ⟨u, hu⟩
        have hu' : (u.val : ℤ) = x.val + 2 ^ 47 := by
          rw [hu, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
        have m24 : slot.M24.val = 2 ^ 24 - 1 := by unfold slot.M24; rfl
        step as ⟨d0, h0⟩
        rw [UScalar.val_and, m24, Nat.and_two_pow_sub_one_eq_mod] at h0
        step as ⟨f, hf⟩
        step as ⟨v, hv⟩
        rw [Nat.shiftRight_eq_div_pow] at hv
        step as ⟨d1, h1⟩
        rw [UScalar.val_and, m24, Nat.and_two_pow_sub_one_eq_mod] at h1
        step as ⟨g, hg⟩
        have rf := hf ▸ hs.lo j.val (by omega)
        have rg := hg ▸ hs.hi j.val (by omega)
        have := cols_spec t d0 d1 f.v g.v rf.norm rg.norm (by omega) (by omega) _ (by omega) e1
        step with this as ⟨t1, c1, c2⟩
        step as ⟨j1, hj1⟩
        refine ⟨by omega, fun k hk => (c1 k hk).trans_eq (by rw [hj1, Nat.succ_mul]), ?_, ?_, by omega⟩
        · have := Nat.mul_le_mul (show d0.val ≤ 2 ^ 24 by omega) rf.lt.le
          have := Nat.mul_le_mul (show d1.val ≤ 2 ^ 24 by omega) rg.lt.le
          rw [hj1, add_mul]; omega
        · have z : (x.val : P.F) + 2 ^ 47 = d0.val + d1.val * 2 ^ 24 := by
            have : x.val + 2 ^ 47 = (d0.val : ℤ) + d1.val * 2 ^ 24 := by omega
            exact_mod_cast congrArg (Int.cast : ℤ → P.F) this
          rw [c2, hj1, sum_range_succ, ← hx', z]
          push_cast
          rw [e3, rf.eq, rg.eq]; ring
      · obtain e : j.val = P.d := by scalar_tac
        simp only [WP.spec_ok]
        rw [e] at e1 e2 e3
        exact ⟨rfl, e1, e2, e3⟩
    · have z : ∀ k, g64 (Array.repeat L 0#u64) k = 0 := fun k => by
        unfold g64
        by_cases h : k < L.val
        · rw [getElem!_pos _ _ (by simpa using h)]; simp
        · rw [getElem!_neg _ _ (by simpa using h)]; rfl
      simp [z, cv, val29]
  step with this as ⟨f, t, hf, b1, b2, b3⟩
  subst hf
  have pp := P.primep.1.pos
  have := reduce_cols_spec hc t (fun k hk => by have := b1 k hk; omega) (by nlinarith)
  step with this as ⟨r, r1, r2, r3⟩
  have hr : Fp.Rep P.p ⟨r⟩ _ := ⟨r1, r2, hc.mont.ok.cancel 87 (r3.trans b3)⟩
  apply WP.spec_mono (fp_add_spec hc hr hs.off)
  intro z hz
  convert hz using 1
  refine (evalAt_ofSeq P.y0 P.hy0 fun k => gi a.val (off.val + stride.val * k)).trans ?_
  simp [add_mul, sum_add_distrib]

/-- pi on slot i of a ring element stored at a[base ..]. -/
theorem pi_slot_spec (hc : FpCtx.WF c P.p) (hs : Slots.WF s P) (a : Slice I64) (base : ℕ) (i : Fin P.s)
    (off stride : Usize) (ho : off.val = base + i) (hst : stride.val = P.s) (hl : base + P.N ≤ a.val.length)
    (ha : ∀ j < P.N, |gi a.val (base + j)| < 2 ^ 47) :
    s.pi c a off stride ⦃ r => Fp.Rep P.p r
      (P.pi (Neg.slot P.hN (ofSeq P.N fun j => gi a.val (base + j)) i)) ⦄ := by
  have b : ∀ j < P.d, i.val + P.s * j < P.N := fun j hj => (pos P.hN i ⟨j, hj⟩).2
  apply WP.spec_mono (pi_spec hc hs a off stride
    (fun j hj => by have := b j hj; rw [ho, hst]; omega)
    (fun j hj => by rw [ho, hst, add_assoc]; exact ha _ (b j hj)))
  intro r hr
  simpa [Neg.slot, ofSeq, pos, ho, hst, add_assoc] using hr

@[step]
theorem slot_centre_spec (hc : FpCtx.WF c P.p) (hs : Slots.WF s P) {mu : fp.Fp L} {μ : P.F}
    (hm : Fp.Rep P.p mu μ) : s.centre c mu ⦃ r => IsCentre P r.val μ ⦄ := by
  unfold slot.Slots.centre
  step as ⟨z, hz, hz'⟩
  step with fp_is_zero_spec hc hm as ⟨b, hb⟩
  step with fp_select_spec (c := c) (a := c.one) (b := mu) b (by rw [hb]; split <;> omega) as ⟨u, hu⟩
  step as ⟨b1, hb1⟩
  step as ⟨b2, hb2⟩
  step as ⟨m, hm'⟩
  step as ⟨ν, hν⟩
  have sz : UScalar.size .U128 = 2 ^ 128 := by simp [U128.size, U128.numBits]
  have hu : Fp.Rep P.p u (if μ = 0 then 1 else μ) := by
    by_cases h : μ = 0 <;> simp only [hu, hb, h, ite_true, ite_false, zero_ne_one]
    exacts [hc.one, hm]
  have hν : ν.val = if μ = 0 then 0 else s.ninv.val := by
    have : b2.val = b.val := by
      rw [hb2, hb1]; exact UScalar.cast_val_mod_pow_greater_numBits_eq _ _ (by decide)
    have : m.val = (b.val + (2 ^ 128 - 1)) % 2 ^ 128 := by rw [hm', ← this, ← sz]; simp
    rw [hν, UScalar.val_and, this, hb]
    split_ifs
    · simp
    · exact (Nat.and_two_pow_sub_one_eq_mod _ 128).trans (Nat.mod_eq_of_lt s.ninv.hBounds)
  unfold slot.Slots.centre_loop
  have l := hs.tq_len
  have hd : (alloc.vec.Vec.len s.tq).val = P.d := by simp [l]
  generalize alloc.vec.Vec.len s.tq = n at *
  apply loop.spec_decr_nat (fun (q : alloc.vec.Vec U128 × Usize) => n.val - q.2.val)
    (fun q => q.1.val.length = P.d ∧ ∀ j : Fin P.d, j < q.2.val → (q.1.val[j.val]!.val : ℤ) = P.centre μ j)
  · rintro ⟨x, i⟩ ⟨e1, e2⟩
    dsimp only at e1 e2 ⊢
    unfold slot.Slots.centre_loop.body
    split
    · have hi : i.val < P.d := by scalar_tac
      step as ⟨f, hf⟩
      have := fp_mul_spec hc hu (hf ▸ hs.tq i.val (by omega))
      step with this as ⟨g, hg⟩
      have := low128_spec g.v hg.norm (by have := hc.mont.ok.lo; omega)
      step with this as ⟨w, hw⟩
      step as ⟨y, hy⟩
      step as ⟨_, back, _, hb⟩
      step as ⟨j1, hj1⟩
      subst hb
      refine ⟨by simpa using e1, fun j hj => ?_, by omega⟩
      rw [alloc.vec.Vec.set_val_eq, get_set' _ _ (by omega)]
      split_ifs with e
      · have : y.val = w.val * ν.val % 2 ^ 128 := by rw [hy, ← sz]; simp
        rw [this, hw, hν]
        split_ifs with h0
        · simp [h0, Params.centre, Params.resid]
        refine P.centre_eq μ j hg.lt ?_ hs.ninv
        rw [hg.eq, ite_eq_right h0, ← e, seq_coeff, mul_assoc, div_mul_cancel₀ _ (two_pow_ne hc _), mul_assoc]
      · exact e2 j (by omega)
    · simp only [WP.spec_ok]
      exact ⟨e1, fun j => e2 j (by have := j.2; scalar_tac)⟩
  · exact ⟨by simp [hz, hd], by simp⟩

/-- lift is t k + short μ, with coefficients at most |t|_1 (K + 1/2); pi sends it to μ. -/
@[step]
theorem lift_spec (hs : Slots.WF s P) {μ : P.F} (cen : Slice U128) (k : Slice I64) (K : ℤ)
    (hc : IsCentre P cen.val μ) (hk : k.val.length = P.d) (hK : K ≤ 2 ^ 16)
    (hb : ∀ j < P.d, |gi k.val j| ≤ K) :
    s.lift_with cen k ⦃ r => r.val.length = P.d ∧
      zpoly P.d r.val = P.t * zpoly P.d k.val + P.short μ ∧ P.pi (zpoly P.d r.val) = μ ∧
      ∀ j < P.d, 2 * |gi r.val j| ≤ l1 P.t * (2 * K + 1) ⦄ := by
  apply WP.spec_mono (lift_spec' P s hs.t_len hs.t_eq hs.l1_le cen k hc hk fun j hj => (hb j hj).trans hK)
  rintro r ⟨h1, h2⟩
  refine ⟨h1, h2, by simp [h2, P.pi_t, P.pi_short'], fun j hj => ?_⟩
  have := P.abs_lift_le μ (zpoly P.d k.val) (K := K) (fun j => by rw [coeff_zpoly]; exact hb j j.2) ⟨j, hj⟩
  rwa [← h2, coeff_zpoly] at this

@[step]
theorem round_lift_spec (hc : FpCtx.WF c P.p) (hs : Slots.WF s P) {mu : fp.Fp L} {μ : P.F}
    (hm : Fp.Rep P.p mu μ) :
    s.round_lift c mu ⦃ r => r.val.length = P.d ∧ zpoly P.d r.val = P.short μ ∧
      ∀ j < P.d, 2 * |gi r.val j| ≤ l1 P.t ⦄ := by
  unfold slot.Slots.round_lift
  step with slot_centre_spec hc hs hm as ⟨v, hv⟩
  step as ⟨z, hz, hz'⟩
  apply WP.spec_mono (lift_spec hs (μ := μ) v.deref z.deref 0 (by rwa [deref_val])
    (by simp [deref_val, hz, hs.tq_len]) (by norm_num) (fun j _ => by simp [deref_val, hz, gi_replicate]))
  rintro r ⟨h1, h2, -, h3⟩
  have : zpoly P.d z.deref.val = 0 := by
    apply coeff.injective; funext j; simp [coeff_zpoly, deref_val, hz, gi_replicate]
  exact ⟨h1, by simpa [this] using h2, by simpa using h3⟩

theorem slots_new_spec (hc : FpCtx.WF c P.p) (t : Slice I64) (hd : P.d ≤ 512) (h1 : l1 P.t ≤ 2 ^ 14)
    (hl : t.val.length = P.d) (ht : zpoly P.d t.val = P.t) {y0 tp0 : fp.Fp L}
    (hy : Fp.Rep P.p y0 P.y0) (hp : Fp.Rep P.p tp0 (seq P.t' 0 : ℤ)) :
    slot.Slots.new c t y0 tp0 ⦃ s => Slots.WF s P ⦄ := by
  unfold slot.Slots.new
  have hn : (Slice.len t).val = P.d := by simp [hl]
  have d0 : 0 < P.d := Nat.pos_of_ne_zero P.ned.out
  generalize Slice.len t = n at *
  have sz : U64.size = 2 ^ 64 := by simp [U64.size, U64.numBits]
  step as ⟨i, hi⟩
  have hi' : i.val = 2 ^ 23 := by rw [hi, sz]; rfl
  step as ⟨s0, hs0⟩
  step with from_wide_spec hc as ⟨f0, hf0⟩
  have w0 : ((wordsVal s0.val : ℕ) : P.F) = 2 ^ 87 := by simp [hs0, wordsVal, hi', Nat.ofDigits]; norm_num
  step with geometric_spec hc (w0 ▸ hf0) hy as ⟨lo, l1, r1⟩
  step as ⟨i1, hi1⟩
  have hi1' : i1.val = 2 ^ 47 := by rw [hi1, sz]; rfl
  step as ⟨s1, hs1⟩
  step with from_wide_spec hc as ⟨f1, hf1⟩
  have w1 : ((wordsVal s1.val : ℕ) : P.F) = 2 ^ 111 := by simp [hs1, wordsVal, hi1', Nat.ofDigits]; norm_num
  step with geometric_spec hc (w1 ▸ hf1) hy as ⟨hi, l2, r2⟩
  step as ⟨s2, hs2⟩
  step with from_wide_spec hc as ⟨f2, hf2⟩
  have w2 : ((wordsVal s2.val : ℕ) : P.F) = 2 ^ 47 := by simp [hs2, wordsVal, hi1']; norm_num
  step with geometric_spec hc (w2 ▸ hf2) hy as ⟨v, l3, r3⟩
  have := sum_spec hc v.deref (by rwa [deref_val])
  step with this as ⟨f3, hf3⟩
  rw [deref_val, l3, hn] at hf3
  step with fp_neg_spec hc hf3 as ⟨off, hoff⟩
  step as ⟨i2, hi2⟩
  have hi2' : i2.val = P.d := by
    rw [hi2, ← hn]; exact UScalar.cast_val_mod_pow_of_inBounds_eq _ _ (by simp; omega)
  step as ⟨i3, hi3⟩
  step as ⟨s4, hs4⟩
  step with pow_pub_spec hc hy as ⟨f4, hf4⟩
  have w4 : wordsVal s4.val = P.d - 1 := by simp [hs4, wordsVal, hi3, hi2']
  step with fp_neg_spec hc (w4 ▸ hf4) as ⟨yi, hyi⟩
  step as ⟨s5, hs5⟩
  step with from_wide_spec hc as ⟨f5, hf5⟩
  have w5 : ((wordsVal s5.val : ℕ) : P.F) = 2 ^ 128 := by simp [hs5, wordsVal, Nat.ofDigits]; norm_num
  step with fp_mul_spec hc hp (w5 ▸ hf5) as ⟨f6, hf6⟩
  step with geometric_spec hc hf6 hyi as ⟨tq, l4, r4⟩
  step with plain_all_spec hc tq r4 as ⟨tq1, l5, r5⟩
  step as ⟨t1, ht1⟩
  have et : t1.val = t.val := by rw [ht1]; rfl
  have := low128_spec c.p hc.mont.norm (by have := hc.mont.ok.lo; omega)
  step with this as ⟨pl, hpl⟩
  rw [hc.mont.eq] at hpl
  have := neg_inv128_spec pl (by have := hc.mont.ok.odd; omega)
  step with this as ⟨ni, hni⟩
  refine ⟨hd, h1, by rwa [et], by rwa [et], l1.trans hn, r1, l2.trans hn, r2, hoff,
    l5.trans (l4.trans hn), fun j hj => ?_, ?_⟩
  · convert r5 j hj using 1
    dsimp only
    congr 1
    have inv : -P.y0 ^ (P.d - 1) * P.y0 = 1 := by
      rw [neg_mul, ← pow_succ, Nat.sub_add_cancel d0, P.hy0, neg_neg]
    rw [← P.t'_rec j (by dsimp only at hj; omega)]
    linear_combination (-((seq P.t' j : ℤ) : P.F) * 2 ^ 128) * ((mul_pow _ _ j).symm.trans
      ((congrArg (· ^ j) inv).trans (one_pow j)))
  · rw [hpl] at hni
    rwa [Nat.add_mod, Nat.mul_mod_mod, ← Nat.add_mod] at hni

end Sylvanite.Impl
