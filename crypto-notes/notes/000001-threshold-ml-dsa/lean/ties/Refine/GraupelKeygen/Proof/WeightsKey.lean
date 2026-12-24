import Refine.GraupelKeygen.Proof.WeightsRows
/-! # src/claims.rs: the columns of A and the claims on t -/
noncomputable section
namespace Refine.GraupelKeygen
open Classical Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Common _root_.Moulin Rust graupel_keygen Refine.MoulinUnaided Refine.MoulinUnaided.Wire
open _root_.Graupel (ZQ RQ chainPrimes)
open _root_.Graupel.Keygen.Checks (prime primeQ digit)
open Refine.GraupelFhe (Limbs IsRing)
variable [X : graupel_keygen.Ext] {U : Outside}
namespace Weigh
omit X
set_option maxRecDepth 20000

theorem app_single (A : Mat) (a : Fin (5 * 256)) (r : Fin (6 * 256)) : A.app (Pi.single a 1) r =
    if a.modNat ≤ r.modNat then A r.divNat a.divNat (r.modNat - a.modNat) else -A r.divNat a.divNat (r.modNat - a.modNat) := by
  have e : ∀ j k, (Pi.single a 1 : Vec 5 Fq) (finProdFinEquiv (j, k)) = if j = a.divNat ∧ k = a.modNat then 1 else 0 := fun j k => by
    rw [Pi.single_apply]
    exact if_congr (by rw [← Equiv.eq_symm_apply, finProdFinEquiv_symm_apply, Prod.mk.injEq]) rfl rfl
  unfold Mat.app ringMul
  simp only [e]
  rw [Finset.sum_eq_single a.divNat (fun j _ hj => Finset.sum_eq_zero fun k _ => mul_eq_zero_of_right _ (if_neg fun h => hj h.1)) (by simp),
    Finset.sum_eq_single a.modNat (fun k _ hk => mul_eq_zero_of_right _ (if_neg fun h => hk h.2)) (by simp), if_pos (And.intro rfl rfl), mul_one]
theorem times_app (m : mldsa.ring.Matrix) (A : Mat) (h : Refine.Graupel.IsMat m A) (x out : Slice Mldsa.Poly) (hx : Mldsa.AllRed x.val 5)
    (ho : out.val.length = 6) : mldsa.ring.Matrix.times m x out ⦃ s => s.val.length = 6 ∧ ∀ n : Fin (6 * 256),
      (s.val[n.val / 256]!).val[n.val % 256]!.val = (A.app (Fips204.flat (Mldsa.vq x.val 5)) n).val ⦄ := by
  obtain ⟨B, hB, hA⟩ := h
  refine spec_mono (Mldsa.times_spec m B x out hB hx ho.ge) fun s ⟨hr, hv, hsame⟩ => ⟨hsame.1.trans ho, fun n => ?_⟩
  have e := congrFun (congrArg Fips204.flat hv) n
  rw [Fips204.matrixVectorNTT_intt, Fips204.flat_matrixVector] at e
  have e2 : A.app (Fips204.flat (Mldsa.vq x.val 5)) n = ((s.val[n.val / 256]!).val[n.val % 256]!.val : Fq) := by
    rw [← hA]
    refine Eq.trans ?_ (e.symm.trans ?_)
    · simp only [Common.Mat.app]
      refine Finset.sum_congr rfl fun j _ => congrArg (fun a => Common.ringMul a _ j _) (funext fun k => ?_)
      simp only [Fips204.toMat, Fips204.untransform, Fin.getElem_fin, Vector.getElem_map, Vector.get_eq_getElem]
    · simp only [Fips204.flat, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn, Fin.coe_divNat, Fin.coe_modNat]
  have := n.isLt
  rw [e2, ZMod.val_natCast, Nat.mod_eq_of_lt (hr.2 _ (by omega) _ (by omega))]
theorem row_val : claims.ROW.val = 256 := by unfold claims.ROW; rfl
/-- The first n columns of A. -/
def ColumnsAre (l : List (Array (Array U32 256#usize) 6#usize)) (A : Mat) (n : ℕ) : Prop :=
  l.length = n ∧ ∀ (c : Fin 5) (r : Fin 6), c.val < n → Below q (l[c.val]!.val[r.val]!).val (A r c)
theorem columns_loop_spec (m : mldsa.ring.Matrix) (A : Mat) (h : Refine.Graupel.IsMat m A) (n : Usize) (hn : n.val = 5) :
    claims.columns_loop ⟨0#usize, n⟩ m (alloc.vec.Vec.new _) ⦃ v => ColumnsAre v.val A 5 ⦄ := by
  unfold claims.columns_loop
  refine index_loop _ (fun k v => ColumnsAre v.val A k) _ _ _ _ (by simp) ⟨by simp, by simp⟩ ?_ ?_
  · rintro c it it' s hc e hs
    rw [hn] at hc
    unfold claims.columns_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair, Std.lift]
    step as ⟨a3, back, h3, hback⟩
    step as ⟨a4, h4⟩
    have unit : ∀ i < 5, ∀ j < 256, ((back a4).val[i]!.val[j]!).val = if i = c.val ∧ j = 0 then 1 else 0 := fun i hi j hj => by
      rw [hback]
      simp only [Array.set_val_eq]
      by_cases c1 : i = c.val
      · rw [c1, Refine.Graupel.get_set_eq _ _ _ (by simpa using hc), h4, h3]
        simp only [Array.set_val_eq, Array.repeat_val, List.getElem_replicate, true_and]
        by_cases c2 : j = 0
        · rw [c2, if_pos rfl]; exact congrArg UScalar.val (Refine.Graupel.get_set_eq _ _ _ (by simp))
        · rw [if_neg c2, Refine.Graupel.get_set_ne _ _ (by simpa using c2), getElem!_pos _ j (by simpa using hj), List.getElem_replicate]; rfl
      · rw [Refine.Graupel.get_set_ne _ _ c1, if_neg (fun h => c1 h.1), Array.repeat_val, getElem!_pos _ i (by simpa using hi),
          List.getElem_replicate, Array.repeat_val, getElem!_pos _ j (by simpa using hj), List.getElem_replicate]; rfl
    have red : Mldsa.AllRed (back a4).to_slice.val 5 := ⟨by simp, fun i hi j hj => by
      rw [to_slice_val, unit i hi j hj]; split <;> norm_num⟩
    have flat : Fips204.flat (Mldsa.vq (back a4).to_slice.val 5) = Pi.single ⟨256 * c.val, by omega⟩ 1 := by
      funext a
      simp only [Fips204.flat, Mldsa.vq, Mldsa.rq, Fin.getElem_fin, Vector.getElem_ofFn]
      rw [to_slice_val, unit _ a.divNat.isLt _ a.modNat.isLt, Pi.single_apply, Nat.cast_ite, Nat.cast_one, Nat.cast_zero]
      exact if_congr (by simp only [Fin.coe_divNat, Fin.coe_modNat, Fin.ext_iff]; omega) rfl rfl
    simp only [Array.to_slice_mut, Std.uncurry_apply_pair]
    step with times_app m A h _ (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)).to_slice red (by simp) as ⟨s2, l2, h2⟩
    have := hs.1
    step as ⟨o, ho⟩
    refine ⟨_, rfl, by simp [ho, hs.1], fun c' r hc' => ?_⟩
    rw [ho]
    by_cases e' : c'.val < c.val
    · rw [Refine.Graupel.get_push_lt _ _ (by omega)]; exact hs.2 c' r e'
    · rw [Refine.Graupel.get_push_eq _ _ (by omega), Array.from_slice_val _ _ (by simpa using l2)]
      refine Refine.Graupel.nats_of_get (by simp) fun k hk => ?_
      have := r.isLt
      have h3 := h2 ⟨256 * r.val + k, by omega⟩
      rw [flat, app_single, if_pos (by simp [Fin.le_def])] at h3
      simp only [show (256 * r.val + k) / 256 = r.val by omega, show (256 * r.val + k) % 256 = k by omega] at h3
      rw [h3]
      congr 2
      · exact Fin.ext (by simp only [Fin.coe_divNat]; omega)
      · exact Fin.ext (by simp only [Fin.coe_divNat]; omega)
      · exact Fin.ext (by simp only [Fin.sub_def, Fin.coe_modNat]; omega)
  · rintro it it' s e hs
    unfold claims.columns_loop.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    exact (spec_ok _).2 ⟨_, rfl, hn ▸ hs⟩
theorem shifted_spec (entry : Array U32 256#usize) (i j : Usize) (a : Fin 256 → Fq) (h : Below q entry.val a) (k e : Fin 256)
    (hi : i.val = k.val) (hj : j.val = e.val) : claims.shifted entry i j ⦃ r => r.val ≤ 8380417 ∧
      (r.val : Fq) = if e ≤ k then a (k - e) else -a (k - e) ⦄ := by
  have rv := row_val
  have := k.isLt; have := e.isLt
  have lt := ZMod.val_lt (a (k - e))
  simp only [q] at lt
  have get : ∀ (n : Usize) (hn : n.val < entry.val.length), n.val = (256 - e.val + k.val) % 256 → entry.val[n.val].val = (a (k - e)).val :=
    fun n hn en => by
      rw [Refine.Graupel.get_bang, Refine.Graupel.nats_get h n.val (by omega)]
      exact congrArg (fun x => (a x).val) (Fin.ext (by simp only [Fin.sub_def]; omega))
  unfold claims.shifted
  split
  · step as ⟨i1, h1⟩
    step as ⟨x, hx⟩
    have ex : (UScalar.cast .U64 x).val = (a (k - e)).val := by rw [← get i1 (by simp; omega) (by scalar_tac), ← hx]; simp
    rw [ex, if_pos (by rw [Fin.le_def]; scalar_tac)]
    exact ⟨by omega, by simp⟩
  · step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step as ⟨x, hx⟩
    simp only [Std.lift, bind_tc_ok]
    have ex : (UScalar.cast .U64 x).val = (a (k - e)).val := by rw [← get i2 (by simp; scalar_tac) (by scalar_tac), ← hx]; simp
    step as ⟨Q, hQ⟩
    step as ⟨r, hr⟩
    rw [if_neg (by rw [Fin.le_def]; scalar_tac), hr, hQ, ex]
    refine ⟨by omega, ?_⟩
    rw [Nat.cast_sub lt.le, ZMod.natCast_zmod_val, show ((8380417 : ℕ) : Fq) = 0 from ZMod.natCast_self q, zero_sub]
theorem on_t_inner (columns : Slice _) (beta : zeroize.Zeroizing (alloc.vec.Vec U64)) (at' n : Usize) (A : Mat) (β : ℕ → Fq) (a : Fin (5 * 256))
    (hc : ColumnsAre columns.val A 5) (hb : WordsAre beta.val.val 1536 fun i => (β i).val) (ha : at'.val = a.val) (hn : n.val = 1536) :
    claims.on_t_loop0_loop0 ⟨0#usize, n⟩ columns beta at' 0#u64 ⦃ s =>
      (s.val : Fq) = ∑ r : Fin (6 * 256), β r * A.app (Pi.single a 1) r ⦄ := by
  have rv := row_val
  have := a.isLt
  let g (r : ℕ) : Fq := if h : r < 6 * 256 then β r * A.app (Pi.single a 1) ⟨r, h⟩ else 0
  have gv : ∀ r (h : r < 6 * 256), g r = β r * A.app (Pi.single a 1) ⟨r, h⟩ := fun r h => dif_pos h
  clear_value g
  unfold claims.on_t_loop0_loop0
  refine index_loop _ (fun k s => (s.val : Fq) = ∑ r ∈ Finset.range k, g r ∧ s.val ≤ k * 2 ^ 46) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro r it it' s hr e ⟨h1, h2⟩
    rw [hn] at hr
    have := hb.1; have := hc.1
    unfold claims.on_t_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨v, hv⟩
    subst hv
    step as ⟨x, hx⟩
    have ex : x.val = (β r).val := by rw [hx, hb.get]
    step as ⟨i1, e1⟩
    step as ⟨i2, e2⟩
    rw [rv] at e1 e2
    step as ⟨c, ec⟩
    step as ⟨en, een⟩
    step as ⟨i3, e3⟩
    step as ⟨i4, e4⟩
    rw [rv] at e3 e4
    let r' : Fin (6 * 256) := ⟨r.val, by omega⟩
    have hen : Below q en.val (A r'.divNat a.divNat) := by
      have := hc.2 a.divNat r'.divNat a.divNat.isLt
      rwa [een, ec, Refine.Graupel.get_bang, Refine.Graupel.get_bang, e1, e2, ha]
    step with shifted_spec en i3 i4 _ hen r'.modNat a.modNat e3 (e4.trans (by rw [ha]; rfl)) as ⟨y, ly, ey⟩
    rw [← app_single] at ey
    have lx := ZMod.val_lt (β r)
    simp only [q] at lx
    have : x.val * y.val ≤ 2 ^ 46 := (Nat.mul_le_mul (show x.val ≤ 2 ^ 23 by omega) (show y.val ≤ 2 ^ 23 by omega)).trans (by norm_num)
    step as ⟨z, hz⟩
    step as ⟨s', hs'⟩
    refine ⟨_, rfl, ?_, by omega⟩
    rw [Finset.sum_range_succ, hs', hz, Nat.cast_add, Nat.cast_mul, h1, ey, ex, ZMod.natCast_zmod_val, gv _ r'.isLt]
  · rintro it it' s e ⟨h1, -⟩
    unfold claims.on_t_loop0_loop0.body
    simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [h1, hn, ← Fin.sum_univ_eq_sum_range g (6 * 256)]
    exact Finset.sum_congr rfl fun r _ => gv _ r.isLt
theorem tPart_single (ρ : Rho) (i : ℕ) (r : Fin (6 * 256)) (h1 : At.s ≤ i) (h2 : i < At.a) : tPart U (Pi.single i 1) ρ r =
    if h : i - At.s < 5 * 256 then (U.matrix ρ).app (Pi.single ⟨i - At.s, h⟩ 1) r else if r.val = i - (At.s + 1280) then 1 else 0 := by
  have := r.isLt
  simp only [At.s, At.a] at *
  unfold tPart image
  simp only [At.s, Pi.add_apply]
  split
  · rename_i h
    have e1 : modq (fun k : Fin (5 * 256) => (Pi.single i 1 : ℕ → ℤ) (219840 + k)) = Pi.single ⟨i - 219840, h⟩ 1 := funext fun k => by
      simp only [modq, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
      exact if_congr (by rw [Fin.ext_iff]; dsimp only; omega) rfl rfl
    rw [e1, modq, Pi.single_apply, if_neg (by omega), Int.cast_zero, add_zero]
  · have e1 : modq (fun k : Fin (5 * 256) => (Pi.single i 1 : ℕ → ℤ) (219840 + k)) = 0 := funext fun k => by
      have := k.isLt
      simp only [modq, Pi.single_apply]
      rw [if_neg (by omega)]; simp
    rw [e1, modq, Pi.single_apply, Int.cast_ite, Int.cast_one, Int.cast_zero]
    simp only [Mat.app, ringMul, Pi.zero_apply, mul_zero, Finset.sum_const_zero, zero_add]
    exact if_congr (by omega) rfl rfl

theorem sum_single (β : ℕ → Fq) (j : ℕ) (hj : j < 1536) : ∑ r : Fin 1536, β r * (if r.val = j then 1 else 0) = β j := by
  rw [Finset.sum_eq_single ⟨j, hj⟩ (fun r _ hr => mul_eq_zero_of_right _ (if_neg fun h => hr (Fin.ext h))) (by simp), if_pos rfl, mul_one]
include X in
theorem on_t_spec (h : Hashes U) {p : claims.Public} {v : Public} (hp : PublicIs p v) (columns : Slice _) (hc : ColumnsAre columns.val (U.matrix v.rho) 5)
    (c : Usize) (hc' : c.val < 248) : claims.on_t p columns c ⦃ r => (WordsAre r.1.val At.long fun i => ((v.weigh U c.val .key).1 i).val) ∧
      r.2.val = (v.weigh U c.val .key).2.val ⦄ := by
  unfold claims.on_t
  step with coin_spec p v 2#usize hp.omega (by simpa using hp.three) as ⟨s, hs, ls⟩
  step as ⟨n, hn⟩
  step as ⟨Q, hQ⟩
  step with h.claim p.sid s _ c n Q hs ls hc' (by omega) (by simp [hQ, q]) as ⟨beta, hb⟩
  have hb : WordsAre beta.val.val 1536 fun i => (v.drawn U c.val q i).val := by
    rw [wordsAre_iff, hn, hp.sid, show Q.val = q from hQ] at hb; exact hb
  step with zeros_spec as ⟨w0, e0⟩
  step as ⟨n2, hn2⟩
  let g (a : ℕ) : Fq := if h : a < 5 * 256 then ∑ r : Fin (6 * 256), v.drawn U c.val q r * (U.matrix v.rho).app (Pi.single ⟨a, h⟩ 1) r else 0
  have gv : ∀ a (h : a < 5 * 256), g a = ∑ r : Fin (6 * 256), v.drawn U c.val q r * (U.matrix v.rho).app (Pi.single ⟨a, h⟩ 1) r :=
    fun a h => dif_pos h
  clear_value g
  refine spec_bind (Pₘ := fun w : alloc.vec.Vec U64 => WordsAre w.val At.long fun i =>
    if 219840 ≤ i ∧ i < 219840 + 1280 then (g (i - 219840)).val else 0) ?_ fun w1 e1 => ?_
  · unfold claims.on_t_loop0
    refine index_loop _ (fun k (w : alloc.vec.Vec U64) => WordsAre w.val At.long fun i =>
      if 219840 ≤ i ∧ i < 219840 + k then (g (i - 219840)).val else 0) _ _ _ _ (by simp) (e0.congr fun i _ => (if_neg (by simp)).symm) ?_ ?_
    · rintro a it it' w ha e hw
      rw [hn2] at ha
      have := hw.1
      simp only [At.long] at this
      unfold claims.on_t_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      step as ⟨k, hk⟩
      step with on_t_inner columns beta a k _ _ ⟨a.val, by omega⟩ hc hb rfl hk as ⟨sum, hsum⟩
      step as ⟨Q', hQ'⟩
      step as ⟨x, hx⟩
      have ex : x.val = (g a).val := by
        rw [hx, hQ']; exact val_of_cast (p := q) (hsum.trans (gv _ _).symm)
      step as ⟨r, r1, r2⟩
      step as ⟨j, hj⟩
      step as ⟨_, back, _, hback⟩
      refine ⟨_, rfl, ?_⟩
      rw [hback]
      simp only [alloc.vec.Vec.set_val_eq]
      refine (hw.set _ _).congr fun i _ => ?_
      by_cases c1 : i = j.val
      · rw [c1, Function.update_self, if_pos (by omega), ex, show j.val - 219840 = a.val by omega]
      · rw [Function.update_of_ne c1]; exact if_congr (by omega) rfl rfl
    · rintro it it' w e hw
      unfold claims.on_t_loop0.body
      simp only [e, bind_tc_ok, Std.uncurry_apply_pair]
      exact (spec_ok _).2 ⟨_, rfl, by rwa [hn2] at hw⟩
  step as ⟨r, r1, r2⟩
  step as ⟨n3, hn3⟩
  step as ⟨i4, hi4⟩
  step as ⟨r', r1', r2'⟩
  step with copy_spec w1 { r' with start := i4 } _ 221120 1536 _ e1 (by dsimp only; omega) (by dsimp only; omega) (by simp only [At.long]; omega)
    as ⟨s1, back, l1, hback⟩
  step as ⟨b1, eb1⟩
  subst eb1
  step with core.slice.Slice.copy_from_slice.step_spec _ s1 _ (l1.trans hb.deref.1.symm) as ⟨s3, es⟩
  have e2 := hback _ _ hb.deref
  step as ⟨b2, eb2⟩
  subst eb2
  step as ⟨t, ht⟩
  step as ⟨Q2, hQ2⟩
  let τ (i : ℕ) : Fq := if h : i < 6 * 256 then v.t ⟨i, h⟩ else 0
  have τv : ∀ i (h : i < 6 * 256), τ i = v.t ⟨i, h⟩ := fun i h => dif_pos h
  clear_value τ
  have et : WordsAre t.deref.val 1536 fun i => (τ i).val := by
    have := Below.words hp.t
    rw [← wordsAre_iff] at this ⊢
    rw [deref_val, ht, deref_val, this]
    exact upTo_congr fun i hi => by rw [τv i hi, dif_pos hi]
  step with dot_spec _ _ Q2 q hQ2 (by norm_num) 1536 _ τ hb.deref et as ⟨tot, htot⟩
  refine ⟨es ▸ e2.congr fun i _ => ?_, ?_⟩
  · show _ = (if At.s ≤ i ∧ i < At.a then ∑ r : Fin 1536, v.drawn U c.val q r * tPart U (Pi.single i 1) v.rho r else 0 : Fq).val
    by_cases c1 : At.s ≤ i ∧ i < At.a
    · rw [if_pos c1]
      simp only [tPart_single v.rho i _ c1.1 c1.2]
      simp only [At.s, At.a] at c1 ⊢
      by_cases c2 : i - 219840 < 5 * 256
      · rw [if_neg (by omega), if_pos (by omega)]
        simp only [gv _ c2, dif_pos c2]
      · rw [if_pos (by omega)]
        simp only [dif_neg c2]
        rw [sum_single _ _ (by omega)]
    · simp only [At.s, At.a] at c1 ⊢
      rw [if_neg (by omega), if_neg (by omega), if_neg c1]; rfl
  · show _ = (∑ r : Fin 1536, v.drawn U c.val q r * v.t r : Fq).val
    rw [htot, ← Fin.sum_univ_eq_sum_range (fun i => v.drawn U c.val q i * τ i) 1536]
    exact congrArg ZMod.val (Finset.sum_congr rfl fun r _ => by rw [τv _ r.isLt])
end Weigh
end Refine.GraupelKeygen
