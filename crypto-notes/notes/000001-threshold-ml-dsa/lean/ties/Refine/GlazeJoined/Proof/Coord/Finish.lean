import Refine.Glaze.Proof.Combine.Finish
/-! # The assembly of a signature from a commitment hash of its own length -/
noncomputable section
namespace Refine.Glaze
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze Classical ControlFlow
open Common (Bytes Fq q modpm)
open Fips204 (R Rq R2 real pkDecode toRq modq ringProduct hintFor useHint highBits)
open Mldsa (par ri rq r2 vi vq v2 used Red AllRed IsMatrix assembleOn ballLoop centre1 Poly Hint intProduct)
open Ans (q_eq get_set cast_mod lt_q small_get)
open Comb
namespace Joined

/-- finish is the assembly of a signature, on a response z that holds the centred values of Z. -/
theorem finish_spec (hw : Words64) (p : fips.Public) (f : params.Format) (hf : p.format = f)
    (A : Vector (Vector Rq (par (setOf f)).l) (par (setOf f)).k)
    (pk : Bytes) (ct : Slice U8) (z : Slice Ints) (w1 : Slice Poly) (Z : Vector Rq (par (setOf f)).l)
    (hA : IsMatrix p.a A) (ht : AllRed p.t1.val (par (setOf f)).k)
    (et : vi p.t1.val _ = (pkDecode (par (setOf f)) pk).2) (hct : (par (setOf f)).lambda / 4 ≤ ct.val.length)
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

end Joined
end Refine.Glaze
