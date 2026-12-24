import Refine.PingoHelped.Statement.DealtProofs
import Refine.Pingo.Proof.Entries.Parts
import Refine.Pingo.Proof.Steps.Prove.Small
/-! # The loops of entries -/
noncomputable section
namespace Refine.PingoHelped.Dealt
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Classical glaze_helped Refine.Pingo
open pingo (Abort)
open Common (Bytes Dig Fq)
open _root_.Pingo
open Refine.Mldsa (Gives read)
open Refine.Glaze (Flow label cshake stream digest two)
open Glaze (Runs)
open dealt
open Rust.Scalar Finset ControlFlow
open _root_.Pingo.Relation (spin whole)
open Refine.Pingo.En (c128 b128 mul_abs)
namespace Pr

/-- l has 309 places, and under C it holds G at the places that D marks. -/
def Ag (C : Prop) (G : ℕ → ℤ) (l : List I128) (D : ℕ → Prop) : Prop := l.length = 309 ∧ (C → ∀ j, D j → (l[j]!).val = G j)
variable {C : Prop} {G : ℕ → ℤ} {l : List I128} {D D' : ℕ → Prop}
theorem Ag.mono (h : Ag C G l D) (e : ∀ j, D' j → D j) : Ag C G l D' := ⟨h.1, fun c j hj => h.2 c j (e j hj)⟩
theorem Ag.set (h : Ag C G l D) (i : ℕ) (x : I128) (hi : i < 309) (hx : C → x.val = G i) : Ag C G (l.set i x) fun j => D j ∨ j = i := by
  refine ⟨by simp [h.1], fun c j hj => ?_⟩
  by_cases e : j = i
  · subst e; rw [getElem!_pos _ _ (by simp [h.1, hi]), List.getElem_set_self]; exact hx c
  · rw [← h.2 c j (hj.resolve_right e)]
    simp only [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm e)]
theorem Ag.splice (h : Ag C G l D) (p : ℕ) (y : List I128) (hp : p + y.length ≤ 309) (hy : C → ∀ k < y.length, (y[k]!).val = G (p + k)) :
    Ag C G (l.take p ++ y ++ l.drop (p + y.length)) fun j => D j ∨ (p ≤ j ∧ j < p + y.length) := by
  have hl := h.1
  refine ⟨by simp; omega, fun c j hj => ?_⟩
  have lt : (l.take p).length = p := by simp; omega
  have h2 := h.2 c j
  simp only [List.getElem!_eq_getElem?_getD] at *
  by_cases a : j < p
  · rw [List.append_assoc, List.getElem?_append_left (by omega), List.getElem?_take_of_lt a]
    exact h2 (hj.resolve_right (by omega))
  · by_cases b : j < p + y.length
    · rw [List.getElem?_append_left (by simp; omega), List.getElem?_append_right (by omega), lt, hy c _ (by omega)]
      congr 1; omega
    · rw [List.getElem?_append_right (by simp; omega), List.length_append, lt, List.getElem?_drop, show p + y.length + (j - (p + y.length)) = j by omega]
      exact h2 (hj.resolve_right (by omega))
theorem Ag.write {v : alloc.vec.Vec I128} (h : Ag C G v.val D) (i : Usize) (hi : i.val < 309) :
    v.index_mut_usize i ⦃ _ back => ∀ x, (C → x.val = G i.val) → Ag C G (back x).val fun j => D j ∨ j = i.val ⦄ := by
  have := h.1
  step as ⟨r, back, _, hb⟩
  rename_i x hx
  subst hb
  simpa using h.set i.val x hi hx
theorem Ag.update {s : Slice I128} (h : Ag C G s.val D) (i : Usize) (x : I128) (hi : i.val < 309) (hx : C → x.val = G i.val) :
    s.update i x ⦃ r => Ag C G r.val fun j => D j ∨ j = i.val ⦄ := by
  have := h.1
  step as ⟨r, hr⟩
  subst hr
  simpa using h.set i.val x hi hx

/-- A mask of the k low bits keeps the remainder mod 2^k. -/
theorem low128 (x m : I128) {k : ℕ} (hk : k < 128) (h : m.val = 2 ^ k - 1) : (x &&& m).val = x.val % 2 ^ k := by
  have p0 : 0 < 2 ^ k := by positivity
  have p1 : 2 ^ k ≤ 2 ^ 127 := Nat.pow_le_pow_right (by norm_num) (by omega)
  have hm : m.bv.toNat = 2 ^ k - 1 := by
    have h' : m.bv.toInt = ((2 ^ k : ℕ) : ℤ) - 1 := by rw [IScalar.bv_toInt_eq, h]; norm_cast
    have : m.bv.toNat < 2 ^ 128 := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ k := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  have hl := Nat.mod_lt x.bv.toNat p0
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ k
  have hd : (2 : ℤ) ^ k ∣ ((2 ^ 128 : ℕ) : ℤ) := by
    rw [Nat.cast_pow]; exact pow_dvd_pow (2 : ℤ) hk.le
  have e : x.bv.toInt % ((2 ^ 128 : ℕ) : ℤ) = (x.bv.toNat : ℤ) % ((2 ^ 128 : ℕ) : ℤ) := by
    rw [BitVec.toInt_eq_toNat_bmod]; exact Int.bmod_emod
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, ← Int.emod_emod_of_dvd _ hd, e, Int.emod_emod_of_dvd _ hd]
  push_cast; rfl
theorem one128 (k : U32) (hk : k.val < 100) : (1#i128 <<< k) ⦃ r => r.val = 2 ^ k.val ⦄ := by
  step as ⟨r, hr, _⟩
  have : (2 : ℤ) ^ k.val ≤ 2 ^ 100 := pow_le_pow_right₀ (by norm_num) hk.le
  have : (0 : ℤ) < 2 ^ k.val := by positivity
  rw [hr, Int.shiftLeft_eq, size128i]; show Int.bmod (1 * _) _ = _
  rw [one_mul]; exact b128 (by omega) (by omega)
theorem add128 (x y : I128) (h : |x.val + y.val| < 2 ^ 127) : (core.num.I128.wrapping_add x y).val = x.val + y.val := by
  rw [abs_lt] at h; rw [core.num.I128.wrapping_add_val_eq]; exact b128 (by omega) (by omega)
theorem sub128 (x y : I128) (h : |x.val - y.val| < 2 ^ 127) : (core.num.I128.wrapping_sub x y).val = x.val - y.val := by
  rw [abs_lt] at h; rw [core.num.I128.wrapping_sub_val_eq]; exact b128 (by omega) (by omega)
theorem mul128 (x y : I128) (h : |x.val * y.val| < 2 ^ 127) : (core.num.I128.wrapping_mul x y).val = x.val * y.val := by
  rw [abs_lt] at h; rw [core.num.I128.wrapping_mul_val_eq]; exact b128 (by omega) (by omega)
theorem add64 (x y : I64) (h : |x.val + y.val| < 2 ^ 63) : (core.num.I64.wrapping_add x y).val = x.val + y.val := by
  rw [abs_lt] at h; rw [core.num.I64.wrapping_add_val_eq]; exact Sq.b64 (by omega) (by omega)
theorem sub64 (x y : I64) (h : |x.val - y.val| < 2 ^ 63) : (core.num.I64.wrapping_sub x y).val = x.val - y.val := by
  rw [abs_lt] at h; rw [core.num.I64.wrapping_sub_val_eq]; exact Sq.b64 (by omega) (by omega)
theorem mul64 (x y : I64) (h : |x.val * y.val| < 2 ^ 63) : (core.num.I64.wrapping_mul x y).val = x.val * y.val := by
  rw [abs_lt] at h; rw [core.num.I64.wrapping_mul_val_eq]; exact Sq.b64 (by omega) (by omega)

/-- x is in its range, and the scan gives the roots of 4 x + 1. -/
def Fine (x : ℤ) (b J : ℕ) : Prop := 0 ≤ x ∧ x < 2 ^ (b - 2) ∧ ∑ i, Squares.scan (4 * x + 1) b J i ^ 2 = 4 * x + 1
theorem roots_spec (hw : Words64) (s : Slice I128) (h : Ag C G s.val D) (g : Usize) (x : I128) (sc : pingo.squares.Scan) (bad : U128) {b J : ℕ}
    (e : (sc.bits.val, sc.tries.val) = (b, J)) (he : Even b) (h2 : 2 ≤ b) (hb : b ≤ 34) (hJ : J ≤ 98) (hg : g.val < 9) (v : ℤ) (hv : C → x.val = v)
    (hG : C → Fine v b J ∧ ∀ t : Fin 3, Squares.scan (4 * v + 1) b J t = G (264 + 3 * g.val + t)) :
    relation.roots s g x sc bad ⦃ r bad' => Ag C G r.val (fun j => D j ∨ (264 + 3 * g.val ≤ j ∧ j < 264 + 3 * g.val + 3)) ∧
      (bad'.val = 0 ↔ bad.val = 0 ∧ Fine x.val b J) ⦄ := by
  unfold relation.roots
  have eb : sc.bits.val = b := (Prod.mk.inj e).1
  have aR : relation.at.ROOTS.val = 264 := by simp [relation.at.ROOTS]
  have := @usize_big
  have hl := h.1
  step as ⟨i, hi⟩
  step with within_spec x i bad (by omega) as ⟨j, c, ej, hc⟩
  rw [show i.val = b - 2 by omega] at ej hc
  obtain ⟨l1, m1⟩ := En.kept ej rfl
  have pw : 2 ^ b = 4 * 2 ^ (b - 2) := by rw [show b = b - 2 + 2 by omega, pow_add]; simp; ring
  have pb : 2 ^ b ≤ 2 ^ 34 := Nat.pow_le_pow_right (by norm_num) hb
  step with En.odd_spec j (by omega) as ⟨t, ho⟩
  step as ⟨n, en, _⟩
  obtain ⟨o, o'⟩ := ho n en
  step as ⟨k, hk⟩
  step as ⟨q, hq⟩
  step as ⟨u, eu⟩
  rw [← eu] at o'
  step with En.three_at hw u _ e he hb hJ (by omega) as ⟨y, hy⟩
  rw [o'] at hy
  step as ⟨z, ez⟩
  subst ez
  have la : y.val.length = 3 := y.property
  have get : ∀ t (ht : t < 3), (y.val[t]!).val = Squares.scan (4 * j.val + 1 : ℕ) b J ⟨t, ht⟩ := fun t ht => by
    rw [getElem!_pos y.val t (by omega)]; exact intsAre_get hy t ht _
  have e1 : y.to_slice.val = y.val := by simp
  have e2 : y.to_slice.length = y.val.length := by simp
  refine spec_mono (put_spec s q y.to_slice n c (by simp; scalar_tac) (fun w hw => ?_) (by simp)) ?_
  · obtain ⟨t, ht, rfl⟩ := List.mem_iff_getElem.1 (show w ∈ y.val by simpa using hw)
    rw [← getElem!_pos y.val t ht, get t (by omega)]
    exact (Pv.scan_small _ b J (B := 2 ^ 17) (by norm_num) (by push_cast; omega) _).trans_lt (by norm_num)
  · rintro ⟨r, bad'⟩ ⟨h1, h3⟩
    have vq : q.val = 264 + 3 * g.val := by omega
    refine ⟨?_, h3.trans ?_⟩
    · rw [h1, e1, e2]
      refine (h.splice q.val y.val (by omega) fun c t ht => ?_).mono fun j hj => by rwa [la, vq]
      obtain ⟨f, f'⟩ := hG c
      have := m1 (hv c ▸ f.1) (hv c ▸ f.2.1)
      rw [get t (by omega), vq, ← f' ⟨t, by omega⟩]; push_cast; rw [this, hv c]
    · rw [e1, hy, List.map_ofFn, List.sum_ofFn, hc, o, Fine, and_assoc, and_assoc]
      refine and_congr_right fun _ => and_congr_right fun a => and_congr_right fun a' => ?_
      push_cast; rw [m1 a a']; rfl

theorem kc_spec (c full : Glaze.Ints) {y κ : Fin 256 → ℤ} (hc : IntsAre c.val y) (by1 : ∀ k, |y k| ≤ 1) (hf : IntsAre full.val κ)
    (bκ : ∀ k, |κ k| < 2 ^ 20) : glaze.ring.mul_sparse c full ⦃ r => ∀ j (hj : j < 256),
      (r.val[j]!).val = spin y κ ⟨j, hj⟩ ∧ |(r.val[j]!).val| ≤ 2 ^ 29 ⦄ := by
  have gc : ∀ j (hj : j < 256), (Glaze.ip c)[j] = y ⟨j, hj⟩ := fun j hj => by
    rw [Glaze.ip_get c j hj, getElem!_pos c.val j (by simpa using hj)]; exact intsAre_get hc j hj _
  have gf : ∀ j (hj : j < 256), (Glaze.ip full)[j] = κ ⟨j, hj⟩ := fun j hj => by
    rw [Glaze.ip_get full j hj, getElem!_pos full.val j (by simpa using hj)]; exact intsAre_get hf j hj _
  refine spec_mono (Glaze.mul_sparse_small c full 20 (by norm_num) (Glaze.small_iff.2 fun j hj => by rw [gc j hj]; have := by1 ⟨j, hj⟩; omega)
    (Glaze.small_iff.2 fun j hj => by rw [gf j hj]; exact bκ ⟨j, hj⟩)) fun r hr j hj => ⟨?_, (hr.2.get j hj).le⟩
  rw [← Glaze.ip_get r j hj, hr.1, Mldsa.intProduct, Vector.getElem_ofFn, Relation.spin]
  generalize (⟨j, hj⟩ : Fin 256) = k
  rw [← (Equiv.subLeft k).sum_comp]
  refine sum_congr rfl fun e _ => ?_
  have iff : (k - e ≤ k) ↔ e ≤ k := by
    have := k.isLt; have := e.isLt
    rw [Fin.le_def, Fin.le_def, Fin.val_sub]; omega
  simp only [Equiv.subLeft_apply, sub_sub_cancel, iff, Fin.getElem_fin, gc, gf, Fin.eta, Int.cast_id]
  split_ifs <;> ring

theorem turned_spec (c : Glaze.Ints) (k : Std.Array I64 128#usize) {y κ} (hc : IntsAre c.val y) (by1 : ∀ k, |y k| ≤ 1) (hk : IntsAre k.val κ)
    (hb : ∀ t, |κ t| < 2 ^ 20) : relation.turned c k ⦃ kc long => (∀ j (hj : j < 256), (kc.val.val[j]!).val = spin y (whole κ) ⟨j, hj⟩ ∧
      |(kc.val.val[j]!).val| ≤ 2 ^ 29) ∧ long.val = ∑ j, spin y (whole κ) j ^ 2 ∧ long.val ≤ 2 ^ 66 ⦄ := by
  unfold relation.turned relation.turned_loop0 relation.turned_loop1
  have n : pingo.params.KAPPA.val = 128 := by simp [pingo.params.KAPPA]
  have ka : ∀ t (ht : t < 128), (k.val[t]!).val = κ ⟨t, ht⟩ := fun t ht => by
    rw [getElem!_pos k.val t (by simpa using ht)]; exact intsAre_get hk t ht _
  step as ⟨z, hz⟩
  step with Sq.get_spec k 0#usize (by simp) as ⟨x, hx⟩
  simp only [zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, bind_tc_ok, uncurry_apply_pair, hz]
  step with Sq.upd_spec (Array.repeat 256#usize 0#i64) 0#usize x (by simp) as ⟨o, ho⟩
  refine spec_bind (index_loop _ (fun n (o : zeroize.Zeroizing Glaze.Ints) => 1 ≤ n ∧ ∀ m : Fin 256,
      (o.val.val[m.val]!).val = if m.val < n ∨ 256 - n < m.val then whole κ m else 0)
    (fun o : zeroize.Zeroizing Glaze.Ints => IntsAre o.val.val (whole κ)) _ _ _ (by simp [n]) ⟨by simp, fun m => ?_⟩ ?_ ?_) fun full hfull => ?_
  · show ((o.val)[m.val]!).val = _
    rw [ho, Sq.set_get _ _ _ _ (by simp)]
    have := m.2
    split_ifs with c1 c2 c2
    · obtain rfl : m = 0 := Fin.ext c1
      rw [hx]; exact ka 0 (by omega)
    · simp at c1 c2; omega
    · simp at c1 c2; omega
    · rw [Sq.rep_get _ _ (by simp)]; rfl
  · rintro t it it' o ht e ⟨t1, q⟩
    rw [n] at ht
    simp only [relation.turned_loop0.body, e, bind_tc_ok, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDerefMut.deref_mut]
    step with Sq.get_spec k t (by simpa using ht) as ⟨u, hu⟩
    step with Sq.upd_spec o.val t u (by simp; omega) as ⟨o1, h1⟩
    step with Sq.get_spec k t (by simpa using ht) as ⟨u', hu'⟩
    have vu := ka _ ht
    have := abs_lt.1 (hb ⟨_, ht⟩)
    have ng : core.num.I64.wrapping_neg u' ⦃ r => r.val = -κ ⟨_, ht⟩ ⦄ := by
      simp only [core.num.I64.wrapping_neg, spec_ok]
      show (-u'.bv).toInt = _
      rw [BitVec.toInt_neg, ← vu, ← hu']; exact Sq.b64 (by show _ ≤ -u'.val; rw [hu', vu]; omega) (by show -u'.val < _; rw [hu', vu]; omega)
    step with ng as ⟨y', hy'⟩
    step as ⟨i, hi⟩
    step with Sq.upd_spec o1 i y' (by simp; omega) as ⟨o2, h2⟩
    refine ⟨_, rfl, by omega, fun m => ?_⟩
    show (o2.val[m.val]!).val = _
    have := m.2
    rw [h2, Sq.set_get _ _ _ _ (by simp; omega), h1, Sq.set_get _ _ _ _ (by simp; omega)]
    split_ifs with c1 c2 c2 c3 c3
    · rw [hy', Relation.whole, dif_neg (by omega), dif_pos (by omega)]; congr 2; exact Fin.ext (by simp; omega)
    · omega
    · rw [hu, vu, Relation.whole, dif_pos (by omega)]; congr 1; exact Fin.ext (by simp; omega)
    · omega
    · rw [q m, if_pos (by omega)]
    · rw [q m, if_neg (by omega)]
  · rintro it it' o e ⟨-, q⟩
    simp only [relation.turned_loop0.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    refine ⟨_, rfl, intsAre_of (by simp) fun m => ?_⟩
    rw [q m, n]
    split
    · rfl
    · rw [Relation.whole, dif_neg (by omega), dif_neg (by omega)]
  have bw : ∀ m, |whole κ m| < 2 ^ 20 := fun m => by
    unfold Relation.whole
    split_ifs
    · exact hb _
    · rw [abs_neg]; exact hb _
    · simp
  step with kc_spec c full.val hc by1 hfull bw as ⟨a, ha⟩
  step as ⟨kc, hkc⟩
  refine spec_bind (index_loop _ (fun k (y : I128) => y.val = ∑ j ∈ range k, (a.val[j]!).val ^ 2 ∧ |y.val| ≤ k * 2 ^ 58)
    (fun y : I128 => y.val = ∑ j ∈ range 256, (a.val[j]!).val ^ 2 ∧ |y.val| ≤ 2 ^ 66) _ _ _ (by simp) (by simp) ?_ ?_) fun long ⟨l1, l2⟩ => ?_
  · rintro i it it' w hi e ⟨h1, h2⟩
    have hi : i.val < 256 := by simpa using hi
    simp only [relation.turned_loop1.body, e, bind_tc_ok, lift, uncurry_apply_pair, zeroize.Zeroizing.Insts.CoreOpsDerefDeref.deref, hkc]
    step with Sq.get_spec a i (by simpa using hi) as ⟨u, hu⟩
    step with Sq.get_spec a i (by simpa using hi) as ⟨v, hv⟩
    have b1 := mul_abs (ha _ hi).2 (ha _ hi).2
    have m := mul128 (IScalar.cast .I128 u) (IScalar.cast .I128 v) (by rw [c128, c128, hu, hv]; omega)
    rw [c128, c128, hu, hv] at m
    rw [abs_le] at b1 h2
    have s := add128 w (core.num.I128.wrapping_mul (IScalar.cast .I128 u) (IScalar.cast .I128 v)) (by rw [hu, hv, m, abs_lt]; omega)
    rw [hu, hv, m] at s
    subst hu hv
    exact ⟨_, rfl, by rw [sum_range_succ, s, h1, pow_two], by rw [s, abs_le]; push_cast; omega⟩
  · rintro it it' w e ⟨h1, h2⟩
    simp only [relation.turned_loop1.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    exact ⟨_, rfl, by simpa using h1, by simpa using h2⟩
  · refine (spec_ok _).2 ⟨by rw [hkc]; exact ha, ?_, (le_abs_self _).trans l2⟩
    rw [l1, ← Fin.sum_univ_eq_sum_range (fun j => (a.val[j]!).val ^ 2)]
    exact sum_congr rfl fun k _ => by rw [(ha k k.2).1]

theorem direction_spec (s : Slice I128) (h : Ag C G s.val D) (a : Std.Array I64 257#usize) (ha : ∀ j < 257, |(a.val[j]!).val| < 2 ^ 20)
    (hG : C → ∀ j < 257, (a.val[j]!).val = G j) : relation.direction s a ⦃ norm r => Ag C G r.val (fun j => D j ∨ j < 257) ∧
      norm.val = ∑ j ∈ range 257, (a.val[j]!).val ^ 2 ∧ |norm.val| ≤ 2 ^ 49 ⦄ := by
  unfold relation.direction relation.direction_loop
  have n : pingo.params.DIM.val = 257 := by simp [pingo.params.DIM]
  refine index_loop _ (fun k (y : Slice I128 × I64) => Ag C G y.1.val (fun j => D j ∨ j < k) ∧
    y.2.val = ∑ j ∈ range k, (a.val[j]!).val ^ 2 ∧ |y.2.val| ≤ k * 2 ^ 40) _ _ _ _ (by simp) ⟨h.mono fun j hj => hj.resolve_right (by simp), by simp⟩ ?_ ?_
  · rintro i it it' ⟨o, nm⟩ hi e ⟨h0, h1, h2⟩
    rw [n] at hi
    dsimp only at h0 h1 h2
    simp only [relation.direction_loop.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    step with Sq.get_spec a i (by simpa using hi) as ⟨u, hu⟩
    step with h0.update i (IScalar.cast .I128 u) (by omega) (fun c => by rw [c128, hu, hG c _ hi]) as ⟨o1, h3⟩
    step with Sq.get_spec a i (by simpa using hi) as ⟨v, hv⟩
    step with Sq.get_spec a i (by simpa using hi) as ⟨w, hw⟩
    subst hv hw
    have b1 := mul_abs (ha _ hi).le (ha _ hi).le
    have m := mul64 a.val[i.val]! a.val[i.val]! (by omega)
    rw [abs_le] at b1 h2
    have s := add64 nm (core.num.I64.wrapping_mul a.val[i.val]! a.val[i.val]!) (by rw [m, abs_lt]; omega)
    rw [m] at s
    refine ⟨_, rfl, h3.mono fun j hj => by by_cases d : D j <;> simp only [d, true_or, false_or] at hj ⊢; omega, ?_, ?_⟩ <;> dsimp only
    · rw [sum_range_succ, s, h1, pow_two]
    · rw [s, abs_le]; push_cast; omega
  · rintro it it' ⟨o, nm⟩ e ⟨h0, h1, h2⟩
    simp only [relation.direction_loop.body, e, bind_tc_ok, uncurry_apply_pair, spec_ok]
    rw [n] at h0 h1 h2
    exact ⟨_, rfl, h0, h1, by dsimp only at h2 ⊢; omega⟩

theorem row_spec (a : Std.Array I64 257#usize) (row : Slice I32) (lr : row.length = 257) (ha : ∀ j < 257, |(a.val[j]!).val| < 2 ^ 20)
    (hr : ∀ j < 257, |(row.val[j]!).val| < 2 ^ 25) : relation.product_loop0_loop0 ⟨0#usize, pingo.params.DIM⟩ a row 0#i64 ⦃ r =>
      r.val = ∑ j ∈ range 257, (row.val[j]!).val * (a.val[j]!).val ∧ |r.val| ≤ 2 ^ 54 ⦄ := by
  unfold relation.product_loop0_loop0
  have n : pingo.params.DIM.val = 257 := by simp [pingo.params.DIM]
  refine index_loop _ (fun k (y : I64) => y.val = ∑ j ∈ range k, (row.val[j]!).val * (a.val[j]!).val ∧ |y.val| ≤ k * 2 ^ 45) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' y hi e ⟨h1, h2⟩
    rw [n] at hi
    simp only [relation.product_loop0_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨u, hu⟩
    rw [← getElem!_pos row.val] at hu
    step with Sq.get_spec a i (by simpa using hi) as ⟨b, hb⟩
    have b1 := mul_abs (hr _ hi).le (ha _ hi).le
    have m := mul64 (IScalar.cast .I64 u) b (by rw [Sq.cast64, hu, hb]; omega)
    rw [Sq.cast64] at m
    rw [abs_le, ← hu, ← hb] at b1
    rw [abs_le] at h2
    have s := add64 y (core.num.I64.wrapping_mul (IScalar.cast .I64 u) b) (by rw [m, abs_lt]; omega)
    rw [m] at s
    exact ⟨_, rfl, by rw [sum_range_succ, s, h1, hu, hb], by rw [s, abs_le]; push_cast; omega⟩
  · rintro it it' y e ⟨h1, h2⟩
    simp only [relation.product_loop0_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [n] at h1 h2
    exact (spec_ok _).2 ⟨_, rfl, h1, by omega⟩

theorem product_spec (m : Slice I32) (kc : Std.Array I64 256#usize) (pad : I64) (a : Std.Array I64 257#usize) (K : ℕ → ℤ)
    (lm : m.length = 257 * 257) (hm : ∀ i < 257, ∀ j < 257, |(m.val[i * 257 + j]!).val| < 2 ^ 25) (ha : ∀ j < 257, |(a.val[j]!).val| < 2 ^ 20)
    (hk : ∀ j < 256, (kc.val[j]!).val = K j) (hp : pad.val = K 256) (bk : ∀ j < 257, |K j| ≤ 2 ^ 29) : relation.product m kc pad a ⦃ r =>
      r.val = ∑ i ∈ range 257, K i * ∑ j ∈ range 257, (m.val[i * 257 + j]!).val * (a.val[j]!).val ∧ |r.val| ≤ 2 ^ 92 ⦄ := by
  unfold relation.product relation.product_loop0
  have n : pingo.params.DIM.val = 257 := by simp [pingo.params.DIM]
  have := @usize_big
  refine index_loop _ (fun k (y : I128) => y.val = ∑ i ∈ range k, K i * ∑ j ∈ range 257, (m.val[i * 257 + j]!).val * (a.val[j]!).val ∧
    |y.val| ≤ k * 2 ^ 83) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' pr hi e ⟨h3, h4⟩
    rw [n] at hi
    simp only [relation.product_loop0.body, e, bind_tc_ok, lift, uncurry_apply_pair]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    step as ⟨i3, e3⟩
    rw [n] at e1 e3
    step as ⟨row, hr, lr⟩
    have er : ∀ p < 257, (row.val[p]!).val = (m.val[i.val * 257 + p]!).val := fun p hp => by
      rw [hr, List.getElem!_slice _ _ _ _ (by scalar_tac), e1]
    step with row_spec a row (by omega) ha (fun j hj => er j hj ▸ hm _ hi j hj) as ⟨t, ht, bt⟩
    have key : (if i < 256#usize then Array.index_usize kc i else ok pad) ⦃ r => r.val = K i.val ⦄ := by
      split
      · have : i.val < 256 := by scalar_tac
        exact spec_mono (Sq.get_spec kc i (by simpa using this)) fun r hr => hr ▸ hk _ this
      · have : i.val = 256 := by scalar_tac
        rw [spec_ok, hp, this]
    step with key as ⟨k, ek⟩
    have b1 := mul_abs bt (bk _ hi)
    have mm := mul128 (IScalar.cast .I128 t) (IScalar.cast .I128 k) (by rw [c128, c128, ek]; omega)
    rw [c128, c128, ek] at mm
    rw [abs_le] at b1 h4
    have s := add128 pr (core.num.I128.wrapping_mul (IScalar.cast .I128 t) (IScalar.cast .I128 k)) (by rw [mm, abs_lt]; omega)
    rw [mm] at s
    refine ⟨_, rfl, ?_, by rw [s, abs_le]; push_cast; omega⟩
    rw [sum_range_succ, s, h3, ht, mul_comm _ (K _)]
    congr 2; exact sum_congr rfl fun j hj => by rw [er j (mem_range.1 hj)]
  · rintro it it' pr e ⟨h3, h4⟩
    simp only [relation.product_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
    rw [n] at h3 h4
    exact (spec_ok _).2 ⟨_, rfl, h3, by omega⟩

end Pr
end Refine.PingoHelped.Dealt
