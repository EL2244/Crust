import Refine.Glaze.Statement.Combine
import Refine.Glaze.Proof.Answer.Respond
import Refine.Mldsa.Proof.VerifyBase
import Refine.Mldsa.Proof.Encode
import Refine.Mldsa.Proof.Exact
/-! # From a response to a signature -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow
open Common (Bytes Fq q modpm)
open Fips204 (R Rq R2 real pkDecode toRq modq ringProduct hintFor useHint highBits)
open Mldsa (par ri rq r2 vi vq v2 used Red AllRed IsMatrix assembleOn ballLoop centre1 Poly Hint intProduct)
open Ans (q_eq get_set cast_mod lt_q small_get)
namespace Comb

theorem fips_reduce_spec (x : Ints) (h : Small 49 (ip x)) : fips.reduce x ⦃ r => Red r ∧ rq r = toRq (ip x) ⦄ := by
  unfold fips.reduce fips.reduce_loop
  refine spec_mono (fill_loop _ (fun j (v : U32) => (v.val : ℤ) = (x.val[j]!).val % q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' y _ hi e _ _
    have hi : i.val < 256 := hi
    simp only [fips.reduce_loop.body, e, bind_tc_ok]
    step with Mldsa.read_spec x i hi as ⟨u, hu⟩
    have b := small_get h _ hi
    rw [← hu, abs_lt] at b
    have : u.val.natAbs < 2 ^ 50 := by omega
    step with Mldsa.reduce_signed_spec as ⟨v, hv⟩
    step as ⟨w, hw⟩
    exact ⟨v, by rw [hv, hu], by rw [hw]⟩
  · intro it it' y e; simp [fips.reduce_loop.body, e]
  · rintro r ⟨h1, -⟩
    have e : ∀ j < 256, ((r.val[j]!).val : ℤ) = (x.val[j]!).val % q := fun j hj => h1 j (by simp) hj
    refine ⟨fun j hj => lt_q (e j hj), Vector.ext fun j hj => ?_⟩
    simp only [rq, toRq, ip, Vector.getElem_ofFn, Vector.getElem_map]
    exact cast_mod (e j hj)

theorem short_spec (z : Slice Ints) (l : Usize) (bound : I64) (hl : l.val ≤ z.length) (hb : 0 ≤ bound.val) :
    fips.short z l bound ⦃ r => r = true ↔ ∀ i < l.val, ∀ j < 256, |((z.val[i]!).val[j]!).val| < bound.val ⦄ := by
  unfold fips.short fips.short_loop0
  refine spec_mono (all_loop _ (fun i => ∀ j < 256, |((z.val[i]!).val[j]!).val| < bound.val) 0#usize l true (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e
    simp only [fips.short_loop0.body, e, bind_tc_ok]
    have hi' : i.val < z.val.length := lt_of_lt_of_le hi hl
    have row : fips.short_loop0_loop0 ⟨0#usize, 256#usize⟩ z bound x i ⦃ r =>
        r = true ↔ x = true ∧ ∀ j < 256, |((z.val[i.val]!).val[j]!).val| < bound.val ⦄ := by
      unfold fips.short_loop0_loop0
      refine spec_mono (all_loop _ (fun j => |((z.val[i.val]!).val[j]!).val| < bound.val) 0#usize 256#usize x (by simp) ?_ ?_) ?_
      · intro j it it' y _ hj e
        have hj : j.val < 256 := hj
        simp only [fips.short_loop0_loop0.body, e, bind_tc_ok]
        step as ⟨n, hn⟩
        step with Mldsa.Verifier.slice_read z i hi' as ⟨a, ha⟩
        step with Mldsa.read_spec a j hj as ⟨u, hu⟩
        rw [ha] at hu
        rw [← hu, abs_lt]
        split
        · rename_i c
          have c' : n.val < u.val := c
          step with Mldsa.Verifier.slice_read z i hi' as ⟨a1, ha1⟩
          step with Mldsa.read_spec a1 j hj as ⟨u1, hu1⟩
          rw [ha1, ← hu] at hu1
          subst hu1
          refine ⟨_, rfl, ?_⟩
          simp only [Bool.and_eq_true, decide_eq_true_eq]
          refine and_congr_right fun _ => ⟨fun c2 => ⟨by omega, c2⟩, fun c2 => c2.2⟩
        · rename_i c
          have c' : ¬ n.val < u.val := c
          simp only [bind_tc_ok, spec_ok]
          exact ⟨_, rfl, by simp; omega⟩
      · intro it it' y e; simp [fips.short_loop0_loop0.body, e]
      · intro r hr; rw [hr]; simp
    step with row as ⟨y, hy⟩
    exact ⟨y, rfl, hy⟩
  · intro it it' x e; simp [fips.short_loop0.body, e]
  · intro r hr; rw [hr]; simp

theorem reduce_rows (hw : Words64) (z : Slice Ints) (l : Usize) (zq : Vec Poly) (h0 : zq.val = []) (hl : l.val ≤ z.length)
    (h8 : l.val ≤ 8) (hz : ∀ i < l.val, Small 49 (ip z.val[i]!)) :
    fips.Public.finish_loop0 ⟨0#usize, l⟩ z zq ⦃ r => AllRed r.val l.val ∧ ∀ i < l.val, rq r.val[i]! = toRq (ip z.val[i]!) ⦄ := by
  have big := hw.max
  unfold fips.Public.finish_loop0
  refine index_loop _ (fun k (r : Vec Poly) => r.val.length = k ∧ ∀ i < k, Red r.val[i]! ∧ rq r.val[i]! = toRq (ip z.val[i]!))
    _ _ _ _ (Nat.zero_le _) ⟨by rw [h0]; rfl, fun i hi => absurd hi (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' r hi e ⟨n, a⟩
    simp only [fips.Public.finish_loop0.body, e, bind_tc_ok]
    step with Mldsa.Verifier.slice_read z i (lt_of_lt_of_le hi hl) as ⟨u, hu⟩
    step with fips_reduce_spec u (hu ▸ hz _ hi) as ⟨v, v1, v2⟩
    step as ⟨r', er⟩
    refine ⟨_, rfl, by rw [er]; simp [n], fun j hj => ?_⟩
    rw [er]
    by_cases c : j = i.val
    · rw [c, getElem!_pos _ _ (by simp [n]), List.getElem_append_right (by omega)]
      simp only [n, Nat.sub_self, List.getElem_cons_zero]
      exact ⟨v1, by rw [v2, hu]⟩
    · rw [getElem!_pos _ _ (by simp [n]; omega), List.getElem_append_left (by omega), ← getElem!_pos r.val j (by omega)]
      exact a j (by omega)
  · rintro it it' r e ⟨n, a⟩
    simp only [fips.Public.finish_loop0.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, ⟨n.ge, fun i hi => (a i hi).1⟩, fun i hi => (a i hi).2⟩

theorem poly_eq (a b : Poly) : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b ⦃ r => r = true ↔ ri a = ri b ⦄ := by
  obtain ⟨r, e, h⟩ := spec_imp_exists (core.slice.cmp.PartialEqSlice.eq_homo_spec core.cmp.PartialEqU32 a.to_slice b.to_slice
    fun x y => by simp)
  have e' : core.array.equality.PartialEqArray.eq core.cmp.PartialEqU32 a b = ok r := by
    rw [← e]; simp [core.array.equality.PartialEqArray.eq, core.slice.cmp.PartialEqSlice.eq]
  rw [e', spec_ok, h, Slice.eq_iff]
  simp only [Array.val_to_slice]
  refine ⟨fun c => by rw [Aeneas.Std.Array.ext a b c], fun c => ?_⟩
  have la : a.val.length = 256 := a.property
  have lb : b.val.length = 256 := b.property
  refine List.ext_getElem (la.trans lb.symm) fun j h1 h2 => ?_
  have hj : j < 256 := la ▸ h1
  have : (ri a)[j] = (ri b)[j] := by rw [c]
  rw [Mldsa.ri_getElem, Mldsa.ri_getElem, Nat.cast_inj, getElem!_pos _ j h1, getElem!_pos _ j h2] at this
  exact UScalar.eq_of_val_eq this

theorem scaled_product (c t : Rq) (u : R) (h : t = toRq u) :
    (ringProduct c t).map (((8192 : ℕ) : Fq) * ·) = ringProduct c (toRq (u.map (· * 2 ^ Fips204.d))) := by
  subst h
  refine Vector.ext fun j hj => ?_
  simp only [ringProduct, toRq, Vector.getElem_map, Vector.getElem_ofFn, Finset.mul_sum, Fin.getElem_fin, Fips204.d]
  refine Finset.sum_congr rfl fun e _ => ?_
  push_cast; ring

theorem vec_read {T : Type} [Inhabited T] (v : Vec T) (i : Usize) (h : i.val < v.val.length) :
    alloc.vec.Vec.index_usize v i ⦃ x => x = v.val[i.val]! ⦄ := by
  step as ⟨x, ex⟩
  rw [ex, getElem!_pos]

/-- The hint of one row. -/
def hintRow (P : Fips204.Params) (w : R) (v : Rq) : R2 := Vector.zipWith (fun a r => decide (highBits P r ≠ a)) w v

theorem hint_rows (hw : Words64) (set : mldsa.params.Set) (t1 : Vec Poly) (w1 : Slice Poly) (c : Poly) (v : Vec Poly) (h : Vec Hint)
    (k : Usize) (V : ℕ → Rq) (h8 : k.val ≤ 8) (ht : AllRed t1.val k.val) (hw1 : k.val ≤ w1.val.length) (hc : Red c)
    (hv : AllRed v.val k.val) (h0 : h.val = [])
    (hV : ∀ r < k.val, V r = Vector.zipWith (· - ·) (rq v.val[r]!) ((ringProduct (rq c) (rq t1.val[r]!)).map (((8192 : ℕ) : Fq) * ·))) :
    fips.Public.finish_loop1 ⟨0#usize, k⟩ t1 w1 set c v h 0#usize true ⦃ h' ones gives =>
      let row := fun r => hintRow (par set) (ri w1.val[r]!) (V r)
      h'.val.length = k.val ∧ (∀ r < k.val, r2 h'.val[r]! = row r) ∧
      ones.val = ((List.range k.val).map fun r => (row r).count true).sum ∧
      (gives = true ↔ ∀ r < k.val, Vector.zipWith (useHint (par set)) (row r) (V r) = ri w1.val[r]!) ⦄ := by
  have big := hw.max
  generalize er : (fun r => hintRow (par set) (ri w1.val[r]!) (V r)) = row
  have er' : ∀ r, hintRow (par set) (ri w1.val[r]!) (V r) = row r := fun r => congrFun er r
  unfold fips.Public.finish_loop1
  refine index_loop _ (fun i (s : Vec Poly × Vec Hint × Usize × Bool) => s.1.val.length = v.val.length ∧
    (∀ r, i ≤ r → s.1.val[r]! = v.val[r]!) ∧ s.2.1.val.length = i ∧ (∀ r < i, r2 s.2.1.val[r]! = row r) ∧
    s.2.2.1.val = ((List.range i).map fun r => (row r).count true).sum ∧ s.2.2.1.val ≤ 256 * i ∧
    (s.2.2.2 = true ↔ ∀ r < i, Vector.zipWith (useHint (par set)) (row r) (V r) = ri w1.val[r]!)) _ _ _ _ (Nat.zero_le _)
    ⟨rfl, fun _ _ => rfl, by rw [h0]; rfl, fun _ h => absurd h (Nat.not_lt_zero _), rfl, by simp,
      by simp only [true_iff]; exact fun _ h => absurd h (Nat.not_lt_zero _)⟩ ?_ ?_
  · rintro i it it' ⟨x, y, n, g⟩ hi e ⟨a1, a2, a3, a4, a5, a6, a7⟩
    dsimp only at a1 a2 a3 a4 a5 a6 a7
    have ix : i.val < x.val.length := by have := hv.1; omega
    simp only [fips.Public.finish_loop1.body, e, bind_tc_ok]
    step with vec_read t1 i (by have := ht.1; omega) as ⟨t, et⟩
    step with Mldsa.multiply_spec c t hc (et ▸ ht.2 _ hi) as ⟨p, p1, p2⟩
    step as ⟨s, es⟩
    have es' : s.val = 8192 := by rw [es]; simp [U32.size, U32.numBits]
    step with Mldsa.scale_spec p s p1 (by rw [es']; decide) as ⟨p', p3, p4⟩
    step as ⟨u, back, eu, eb⟩
    have eu' : u = v.val[i.val]! := by rw [← a2 _ le_rfl, eu, getElem!_pos]
    step with Mldsa.sub_assign_spec u p' (eu' ▸ hv.2 _ hi) p3 as ⟨d, d1, d2⟩
    have dv : rq d = V i.val := by rw [d2, p4, p2, es', eu', et, hV _ hi]
    have xs : ∀ r, (back d).val[r]! = if r = i.val then d else x.val[r]! := fun r => by
      rw [eb, alloc.vec.Vec.set_val_eq, get_set _ _ _ _ ix]
    have xl : (back d).val.length = x.val.length := by rw [eb]; simp
    step with vec_read (back d) i (xl ▸ ix) as ⟨d', ed⟩
    rw [xs, if_pos rfl] at ed
    subst ed
    step with Mldsa.high_bits_spec set d' d1 as ⟨hb, _, ehb⟩
    step with Mldsa.Verifier.slice_read w1 i (by omega) as ⟨w, ew⟩
    step as ⟨ro, ero⟩
    have ero' : r2 ro = row i.val := by
      rw [ero, ehb, ew, dv, ← er']
      exact Vector.ext fun j hj => by simp only [hintRow, Vector.getElem_zipWith, Vector.getElem_map]
    step with vec_read (back d') i (xl ▸ ix) as ⟨d2', ed2⟩
    rw [xs, if_pos rfl] at ed2
    subst ed2
    step with Mldsa.use_hints_spec set ro d2' d1 as ⟨uh, _, euh⟩
    step with Mldsa.Verifier.slice_read w1 i (by omega) as ⟨w', ew'⟩
    step with poly_eq uh w' as ⟨b, eb'⟩
    step as ⟨m, em⟩
    have m256 : m.val ≤ 256 := by rw [em]; exact Vector.count_le_size
    step as ⟨m', em'⟩
    have em2 : m'.val = m.val := by rw [em']; simp
    step as ⟨n', en⟩
    step as ⟨y', ey⟩
    refine ⟨_, rfl, xl.trans a1, fun r hr => ?_, by rw [ey]; simp [a3], fun r hr => ?_, ?_, by dsimp only; omega, ?_⟩
    · dsimp only; rw [xs, if_neg (by omega), a2 r (by omega)]
    · dsimp only
      rw [ey]
      by_cases c : r = i.val
      · rw [c, getElem!_pos _ _ (by simp [a3]), List.getElem_append_right (by omega)]
        simp only [a3, Nat.sub_self, List.getElem_cons_zero]
        exact ero'
      · rw [getElem!_pos _ _ (by simp [a3]; omega), List.getElem_append_left (by omega), ← getElem!_pos y.val r (by omega)]
        exact a4 r (by omega)
    · dsimp only; rw [en, em2, em, ero', a5, List.range_succ, List.map_append, List.sum_append]; simp
    · dsimp only
      rw [Bool.and_eq_true, a7, eb', euh, ero', dv, ew', Nat.forall_lt_succ_right]
  · rintro it it' ⟨x, y, n, g⟩ e ⟨-, -, a3, a4, a5, -, a7⟩
    simp only [fips.Public.finish_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, a3, a4, a5, a7⟩

theorem format_set (f : params.Format) : params.Format.set f = ok (setOf f) := by cases f <;> rfl
theorem format_sizes (f : params.Format) : (par (setOf f)).gamma1 = 2 ^ 19 ∧ (par (setOf f)).beta ≤ 196 ∧ 2 ≤ (par (setOf f)).l := by
  cases f <;> decide

/-- finish is the assembly of a signature, on a response z that holds the centred values of Z. -/
theorem finish_spec (hw : Words64) (p : fips.Public) (f : params.Format) (hf : p.format = f)
    (A : Vector (Vector Rq (par (setOf f)).l) (par (setOf f)).k)
    (pk : Bytes) (ct : Slice U8) (z : Slice Ints) (w1 : Slice Poly) (Z : Vector Rq (par (setOf f)).l)
    (hA : IsMatrix p.a A) (ht : AllRed p.t1.val (par (setOf f)).k)
    (et : vi p.t1.val _ = (pkDecode (par (setOf f)) pk).2) (hct : ct.val.length = 64)
    (hz : (par (setOf f)).l ≤ z.val.length)
    (ez : ∀ i (hi : i < (par (setOf f)).l), ip z.val[i]! = centre1 Z[i])
    (hw1 : (par (setOf f)).k ≤ w1.val.length) :
    fips.Public.finish p ct z w1 ⦃ r =>
      let P := par (setOf f)
      let c := (bytes ct.val).take (P.lambda / 4)
      r.map text = assembleOn P A (centre1 (toRq (ballLoop real used P.tau c).1)) pk c Z (vi w1.val _) ⦄ := by
  subst hf
  obtain ⟨k8, l7, h64, -, -, hbg⟩ := Mldsa.Verifier.sizes (setOf p.format)
  obtain ⟨g1, b196, -⟩ := format_sizes p.format
  have big := hw.max
  unfold fips.Public.finish
  rw [format_set, bind_tc_ok]
  step as ⟨k, hk⟩
  step as ⟨l, hl⟩
  unfold params.Format.beta params.Format.omega
  simp only [format_set, bind_tc_ok]
  step as ⟨pp, hp⟩
  have eb := hp.beta
  unfold fips.GAMMA1
  step as ⟨g, eg⟩
  have eg' : g.val = 2 ^ 19 := by rw [eg]; simp only [I64.size, I64.numBits, IScalarTy.numBits]; decide
  have eb' : (UScalar.hcast IScalarTy.I64 pp.beta).val = (par (setOf p.format)).beta := by
    rw [UScalar.hcast_val_eq, eb]
    exact Int.bmod_eq_of_le (by simp [IScalarTy.numBits]) (by simp only [IScalarTy.numBits]; omega)
  step as ⟨bd, ebd⟩
  rw [eg', eb'] at ebd
  step with short_spec z l bd (by rw [hl]; exact hz) (by omega) as ⟨b, hb⟩
  have zc : ∀ i (hi : i < (par (setOf p.format)).l) j (hj : j < 256), ((z.val[i]!).val[j]!).val = (Fips204.centre Z)[i][j] :=
    fun i hi j hj => by
      rw [← ip_get! _ _ hj, ez i hi, getElem!_pos _ j hj]; simp only [centre1, Fips204.centre, Vector.getElem_map]
  have short : b = true ↔ Fips204.norm (Fips204.centre Z) < (par (setOf p.format)).gamma1 - (par (setOf p.format)).beta := by
    rw [hb, hl, Fips204.norm_lt _ (by omega)]
    refine ⟨fun h i j => ?_, fun h i hi j hj => ?_⟩
    · have := h i i.isLt j j.isLt
      rw [zc i i.isLt j j.isLt, abs_lt] at this
      show (Fips204.centre Z)[i.val][j.val].natAbs < _
      omega
    · have : (Fips204.centre Z)[i][j].natAbs < _ := h ⟨i, hi⟩ ⟨j, hj⟩
      rw [zc i hi j hj, abs_lt]
      omega
  split <;> rename_i gb
  swap
  · simp only [spec_ok, assembleOn]
    rw [if_neg fun h => gb (short.2 h.2.1)]; rfl
  have lt := short.1 gb
  step with Mldsa.challenge_exact (setOf p.format) ct (by omega) as ⟨c, c1, c2⟩
  step with reduce_rows hw z l (alloc.vec.Vec.with_capacity _ l) rfl (by rw [hl]; exact hz) (by omega) (fun i hi v hv => by
    obtain ⟨j, hj, rfl⟩ := Vector.getElem_of_mem hv
    have := hb.1 gb i hi j hj
    rw [← ip_get! _ _ hj, getElem!_pos _ j hj] at this
    omega) as ⟨zq, z1, z2⟩
  rw [hl] at z1 z2
  have zq' : vq zq.val _ = Z := Mldsa.vq_ext fun i hi => by rw [z2 i hi, ez i hi, Mldsa.Verifier.toRq_centre1]
  have cl : (core.clone.CloneArray 256#usize core.clone.CloneU32).clone (Array.repeat 256#usize 0#u32) =
      ok (Array.repeat 256#usize 0#u32) := by
    obtain ⟨a', e, rfl⟩ := spec_imp_exists (core.array.CloneArray.clone_spec core.clone.CloneU32
      (Array.repeat 256#usize 0#u32) fun x _ => rfl)
    exact e
  refine spec_bind (alloc.vec.from_elem_spec _ _ k cl) fun v ⟨_, lv⟩ => ?_
  simp only [lift, bind_tc_ok, alloc.vec.Vec.deref_mut]
  step with Mldsa.times_spec p.a A zq.deref v.slice hA (by rw [deref_val]; exact z1) (by rw [← hk, ← lv]; exact le_rfl)
    as ⟨s2, s1, es, _⟩
  rw [deref_val, zq', Fips204.matrixVectorNTT_intt] at es
  generalize eV : Fips204.approximation (par (setOf p.format)) A (Fips204.centre Z) (centre1 (rq c))
    (pkDecode (par (setOf p.format)) pk).2 = V
  step with hint_rows hw (setOf p.format) p.t1 w1 c ⟨s2⟩ (alloc.vec.Vec.with_capacity _ k) k (fun r => V[r]!) (by omega) (hk ▸ ht) (by omega) c1 (hk ▸ s1) rfl
    (fun r hr => by
      have hr : r < (par (setOf p.format)).k := hk ▸ hr
      have e1 : rq s2.val[r]! = (Fips204.matrixVector (Fips204.untransform A) Z)[r] := by rw [← es, Mldsa.vq_getElem]
      have e2 : rq p.t1.val[r]! = toRq (vi p.t1.val (par (setOf p.format)).k)[r] := by
        refine Vector.ext fun j hj => ?_
        simp only [rq, vi, ri, toRq, Vector.getElem_ofFn, Vector.getElem_map, Int.cast_natCast]
      show V[r]! = _
      rw [vec_mk_val, e1, scaled_product _ _ _ e2, getElem!_pos V r hr, ← eV, ← et]
      rw [Fips204.approximation, Fips204.modq_centre]
      simp only [Fips204.sub, Mldsa.Verifier.toRq_centre1, modq, Vector.getElem_zipWith, Vector.getElem_map]) as ⟨h, ones, gives, h1, h2, h3, h4⟩
  rw [hk] at h1 h2 h3 h4
  have rows (r : ℕ) (hr : r < (par (setOf p.format)).k) : (hintFor (par (setOf p.format)) (vi w1.val _) V)[r] =
      hintRow (par (setOf p.format)) (ri w1.val[r]!) V[r]! := by
    simp only [hintFor, hintRow, vi, Vector.getElem_zipWith, Vector.getElem_ofFn, getElem!_pos V r hr]
  have eh : v2 h.val _ = hintFor (par (setOf p.format)) (vi w1.val _) V :=
    Vector.ext fun r hr => by rw [rows r hr, ← h2 r hr, v2, Vector.getElem_ofFn]
  have eo : ones.val = Fips204.weight (hintFor (par (setOf p.format)) (vi w1.val _) V) := by
    rw [h3, Fips204.weight]
    congr 1
    refine List.ext_getElem (by simp) fun r r1 r2 => ?_
    have hr : r < (par (setOf p.format)).k := by simpa using r1
    simp only [List.getElem_map, List.getElem_range, Vector.getElem_toList, rows r hr]
  have eg2 : gives = true ↔ Vector.zipWith (Vector.zipWith (useHint (par (setOf p.format))))
      (hintFor (par (setOf p.format)) (vi w1.val _) V) V = vi w1.val _ := by
    rw [h4, Vector.ext_iff]
    refine forall_congr' fun r => forall_congr' fun hr => ?_
    rw [Vector.getElem_zipWith, rows r hr, getElem!_pos V r hr, vi, Vector.getElem_ofFn]
  simp only [assembleOn, ← c2, eV, ← eg2, ← eo]
  split <;> rename_i gg
  swap
  · simp [gg]
  step as ⟨pq, hq⟩
  have om := hq.omega
  split <;> rename_i go
  · have : ¬ ones.val ≤ (par (setOf p.format)).omega := by scalar_tac
    simp [this]
  have go' : ones.val ≤ (par (setOf p.format)).omega := by scalar_tac
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun sig ⟨_, ls⟩ => ?_
  step with Mldsa.sig_encode_spec (setOf p.format) ct zq.deref h.deref sig.slice (by rw [deref_val]; exact z1)
    (by rw [deref_val, zq']; exact Fips204.centre_within (Mldsa.par_stock _) lt) (by rw [deref_val, h1]) as ⟨b1, s6, r1, _, r3⟩
  rw [deref_val, eh, ← eo] at r1
  rw [deref_val, deref_val, eh, zq'] at r3
  have b1' : b1 = true := r1.2 ⟨by rw [← en, ← ls]; rfl, by omega, go'⟩
  rw [if_pos b1', if_pos ⟨gg, lt, go'⟩, ← r3 b1']
  simp [text]

end Comb
end Refine.Glaze
