import Refine.GlazeDealer.Statement.Deal
import Refine.Glaze.Proof.Listed.Load
import Refine.Glaze.Proof.Nonce.Build
import Fips204.Proof.Transform
/-! # Sums, differences and images of vectors -/
noncomputable section
namespace Refine.Glaze.Dealer
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Common (Bytes Fq q)
open Fips204 (R Rq real toRq modq ntt)
open Mldsa (par read_spec set_get Poly Red AllRed rq vq ri vi IsMatrix)
open Listed (slice_read)
open List (range Forall₂)


theorem ids_spec (M : Slice dealer.Member) : dealer.ids M ⦃ s => nats s.val = ids M.val ⦄ := by
  unfold dealer.ids dealer.ids_loop
  refine index_loop _ (fun k (v : Vec Usize) => nats v.val = ids (M.val.take k)) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e h
    have hi : i.val < M.val.length := by simpa using hi
    have lv : v.val.length = i.val := by simpa [ids, hi.le] using congrArg List.length h
    have := M.property
    simp only [dealer.ids_loop.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step as ⟨w, ew⟩
    exact ⟨_, rfl, by rw [ew, nats_append, h, List.take_succ_eq_append_getElem hi, em, ids, ids, List.map_append]; rfl⟩
  · intro it it' v e h
    simp only [dealer.ids_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using h⟩

theorem slice_set {T : Type} [Inhabited T] (s : Slice T) (j : Usize) (x : T) (i : ℕ) (h : j.val < s.val.length) :
    (s.set j x).val[i]! = if i = j.val then x else s.val[i]! := by
  rw [Slice.set_val_eq]
  split_ifs with d
  · rw [d, getElem!_pos _ _ (by simpa using h)]; simp
  · simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm d)]

theorem wrapped (a c x : I64) (h : |a.val + c.val * x.val| < 2 ^ 62) :
    (core.num.I64.wrapping_add a (core.num.I64.wrapping_mul c x)).val = a.val + c.val * x.val := by
  rw [core.num.I64.wrapping_add_val_eq, core.num.I64.wrapping_mul_val_eq, Int.add_bmod_bmod]
  rw [abs_lt] at h
  exact Int.bmod_eq_of_le (by simp [IScalar.size, IScalarTy.numBits]; omega) (by simp [IScalar.size, IScalarTy.numBits]; omega)

/-- The sum wraps, so it is exact where it fits. -/
theorem add_times_spec (s x : Slice Ints) (c : I64) (hl : s.length ≤ x.length)
    (h : ∀ j < s.length, ∀ i : Fin 256, |(ip s.val[j]!)[i] + c.val * (ip x.val[j]!)[i]| < 2 ^ 62) :
    dealer.add_times s c x ⦃ y => y.length = s.length ∧
      ∀ j < s.length, ∀ i : Fin 256, (ip y.val[j]!)[i] = (ip s.val[j]!)[i] + c.val * (ip x.val[j]!)[i] ⦄ := by
  have hN := N_val
  let g (y : Slice Ints) (j i : ℕ) : ℤ := ((y.val[j]!).val[i]!).val
  have h (j) (hj : j < s.val.length) (i) (hi : i < 256) : |g s j i + c.val * g x j i| < 2 ^ 62 := by
    have := h j hj ⟨i, hi⟩
    rwa [Fin.getElem_fin, Fin.getElem_fin, ip_get, ip_get] at this
  unfold dealer.add_times dealer.add_times_loop0
  refine index_loop _ (fun k (y : Slice Ints) => y.val.length = s.val.length ∧ ∀ j < s.val.length, ∀ i < 256,
    g y j i = if j < k then g s j i + c.val * g x j i else g s j i) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' y hj e ⟨n, a⟩
    have hj : j.val < s.val.length := by simpa using hj
    simp only [dealer.add_times_loop0.body, e, bind_tc_ok]
    have inner : dealer.add_times_loop0_loop0 ⟨0#usize, ring.N⟩ y c x j ⦃ z => z.val.length = s.val.length ∧ ∀ j' < s.val.length, ∀ i < 256,
        g z j' i = if j' = j.val then g s j' i + c.val * g x j' i else g y j' i ⦄ := by
      unfold dealer.add_times_loop0_loop0
      refine index_loop _ (fun k (z : Slice Ints) => z.val.length = s.val.length ∧ ∀ j' < s.val.length, ∀ i < 256,
        g z j' i = if j' = j.val ∧ i < k then g s j' i + c.val * g x j' i else g y j' i) _ _ _ _ (by simp) ⟨n, by simp⟩ ?_ ?_
      · rintro i it it' z hi e ⟨n', b⟩
        have hi : i.val < 256 := hN ▸ hi
        simp only [dealer.add_times_loop0_loop0.body, e, bind_tc_ok, lift]
        step with slice_read z j (by omega) as ⟨p, ep⟩
        step with read_spec p i hi as ⟨u, eu⟩
        step with slice_read x j (by simp at hl; omega) as ⟨p', ep'⟩
        step with read_spec p' i hi as ⟨v, ev⟩
        step as ⟨p'', back, e1, e2⟩
        step as ⟨p3, e3⟩
        have old : u.val = g s j.val i.val := by
          have := b _ hj _ hi
          rw [if_neg (by omega), a _ hj _ hi, if_neg (by omega)] at this
          rw [eu, ep]; exact this
        have new : v.val = g x j.val i.val := by rw [ev, ep']
        refine ⟨_, rfl, by simp [e2, n'], fun j' hj' i' hi' => ?_⟩
        simp only [g, e2]
        rw [slice_set _ _ _ _ (by omega)]
        by_cases d : j' = j.val
        · subst d
          rw [if_pos rfl, e3, set_get _ _ _ _ hi]
          by_cases d' : i' = i.val
          · subst d'
            rw [if_pos rfl, if_pos ⟨rfl, by omega⟩, wrapped _ _ _ (by rw [old, new]; exact h _ hj _ hi), old, new]
          · have := b _ hj _ hi'
            rw [if_neg d', e1, ← getElem!_pos z.val j.val (by omega)]
            exact this.trans (if_congr (by omega) rfl rfl)
        · rw [if_neg d, if_neg (by omega)]
          exact (b _ hj' _ hi').trans (if_neg (by omega))
      · rintro it it' z e ⟨n', b⟩
        simp only [dealer.add_times_loop0_loop0.body, e, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, n', fun j' hj' i hi => (b _ hj' _ hi).trans (if_congr (by omega) rfl rfl)⟩
    step with inner as ⟨z, n', b⟩
    refine ⟨_, rfl, n', fun j' hj' i hi => ?_⟩
    refine (b _ hj' _ hi).trans ?_
    change (if j' = j.val then g s j' i + c.val * g x j' i else g y j' i) = _
    rw [a _ hj' _ hi]
    split_ifs <;> first | rfl | omega
  · rintro it it' y e ⟨n, a⟩
    simp only [dealer.add_times_loop0.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, n, fun j hj i => ?_⟩
    rw [Fin.getElem_fin, Fin.getElem_fin, Fin.getElem_fin, ip_get, ip_get, ip_get]
    exact (a j hj i i.isLt).trans (if_pos (by simpa using hj))

theorem or_zero (a b : I64) : a ||| b = 0#i64 ↔ a = 0#i64 ∧ b = 0#i64 := by
  simp only [IScalar.eq_equiv_bv_eq, IScalar.bv_or]
  exact BitVec.or_eq_zero_iff
theorem parties_spec (r : params.Row) : dealer.parties r ⦃ s => nats s.val = range r.n.val ⦄ := by
  unfold dealer.parties dealer.parties_loop
  refine index_loop _ (fun k (v : Vec Usize) => nats v.val = range k) _ _ _ _ (by simp) rfl ?_ ?_
  · intro i it it' v hi e h
    have lv : v.val.length = i.val := by simpa using congrArg List.length h
    have : i.val < Usize.max := by have : i.val < r.n.val := hi; scalar_tac
    simp only [dealer.parties_loop.body, e, bind_tc_ok]
    step as ⟨w, ew⟩
    exact ⟨_, rfl, by rw [ew, nats_append, h, List.range_succ]; rfl⟩
  · intro it it' v e h
    simp only [dealer.parties_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

/-- The image, on entries below 2^49. -/
theorem image_spec {k l : ℕ} (hw : Words64) (p : fips.Public) (A : Vector (Vector Rq l) k) (hl : (par (setOf p.format)).l = l)
    (hk : (par (setOf p.format)).k = k) (hA : IsMatrix p.a A) (y : Slice Ints) (x : ℕ → R) (ly : y.val.length = l + k)
    (hy : ∀ j < l + k, ip y.val[j]! = x j ∧ Small 49 (x j)) :
    fips.Public.image p y ⦃ w => w.val.length = k ∧ AllRed w.val k ∧ vq w.val k = image A x ⦄ := by
  have big := hw.max
  have k8 := hA.2.2.1
  have l7 := hA.2.2.2.1
  have small (j : ℕ) (hj : j < l + k) : Small 49 (ip y.val[j]!) := (hy j hj).1 ▸ (hy j hj).2
  unfold fips.Public.image
  step as ⟨K, eK⟩
  step as ⟨L, eL⟩
  rw [hk] at eK; rw [hl] at eL
  have first : fips.Public.image_loop0 ⟨0#usize, L⟩ y (alloc.vec.Vec.with_capacity _ L) ⦃ r =>
      AllRed r.val L.val ∧ ∀ i < L.val, rq r.val[i]! = toRq (ip y.val[i]!) ⦄ :=
    Comb.reduce_rows hw y L _ rfl (by simp; omega) (by omega) fun i hi => small i (by omega)
  step with first as ⟨y1, r1, e1⟩
  rw [eL] at r1 e1
  step with Nonce.rows_spec core.clone.CloneU32 (fun _ => rfl) as ⟨w, lw⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have d1 : (alloc.vec.Vec.deref y1).val = y1.val := by simp
  step with Mldsa.times_spec p.a A (alloc.vec.Vec.deref y1) w.slice hA (d1 ▸ r1) (by rw [← eK]; exact lw.ge) as ⟨s, rs, es, ls⟩
  rw [Nonce.wipe_rows _ 0#u32 rfl]
  simp only [bind_tc_ok]
  have ls : s.val.length = k := ls.1.trans (lw.trans eK)
  have ev : vq y1.val l = modq (Vector.ofFn fun j : Fin l => x j) := Vector.ext fun j hj => by
    rw [vq, modq, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn, e1 j hj, (hy j (by omega)).1]
  rw [d1, ev, Fips204.matrixVectorNTT_intt] at es
  unfold fips.Public.image_loop1
  refine index_loop _ (fun u (r : Vec Poly) => r.val.length = k ∧ ∀ j < k, Red r.val[j]! ∧ rq r.val[j]! =
    if j < u then Vector.zipWith (· + ·) (rq s.val[j]!) (toRq (ip y.val[l + j]!)) else rq s.val[j]!) _ _ _ _ (by simp)
    ⟨ls, fun j hj => ⟨rs.2 j hj, by simp⟩⟩ ?_ ?_
  · rintro j it it' r hj e ⟨n, a⟩
    have hj : j.val < k := eK ▸ hj
    simp only [fips.Public.image_loop1.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step with slice_read y m (by omega) as ⟨u, eu⟩
    step with Comb.fips_reduce_spec u (eu ▸ small _ (by omega)) as ⟨v, v1, v2⟩
    step as ⟨b, back, eb, ebk⟩
    have eb : b = r.val[j.val]! := by rw [eb, getElem!_pos]
    step with Mldsa.add_assign_spec b v (eb ▸ (a _ hj).1) v1 as ⟨c, c1, c2⟩
    refine ⟨_, rfl, by simp [ebk, n], fun i hi => ?_⟩
    have get : (back c).val[i]! = if i = j.val then c else r.val[i]! := by
      rw [ebk, alloc.vec.Vec.set_val_eq]
      split_ifs with d
      · rw [d, getElem!_pos _ _ (by simp; omega)]; simp
      · rw [getElem!_pos _ _ (by simp; omega), List.getElem_set_ne (by omega), getElem!_pos]
    rw [get]
    split_ifs with d1 d2 d3
    · exact ⟨c1, by rw [c2, eb, (a _ hj).2, if_neg (by omega), v2, eu, em, eL, d1]⟩
    · omega
    · exact ⟨(a i hi).1, by rw [(a i hi).2, if_pos (by omega)]⟩
    · exact ⟨(a i hi).1, by rw [(a i hi).2, if_neg (by omega)]⟩
  · rintro it it' r e ⟨n, a⟩
    simp only [fips.Public.image_loop1.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨r, rfl, n, ⟨n.ge, fun j hj => (a j hj).1⟩, ?_⟩
    unfold image Fips204.add
    rw [← es]
    unfold vq modq
    refine Vector.ext fun j hj => ?_
    rw [Vector.getElem_zipWith, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn, Vector.getElem_ofFn, (a j hj).2,
      if_pos (by omega), (hy _ (by omega)).1]

end Refine.Glaze.Dealer
