import Refine.Glaze.Statement.Parts.KeyCheck
import Refine.Glaze.Proof.Steer
import Refine.Glaze.Proof.Nonce
/-! # of_key -/
noncomputable section
namespace Refine.Glaze.KeyCheck
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze Classical
open Fips204 (R Rq real toRq modq ntt intt matrixVectorNTT power2Round)
open Mldsa (par used Poly Red AllRed AllUnder Under rq ri si vq vi matrixOf)
open Mldsa.Verifier (slice_read)
open Comb (format_set vec_read)

theorem push_get {α : Type} [Inhabited α] (v : List α) (x : α) (i : ℕ) (h : i ≤ v.length) :
    (v ++ [x])[i]! = if i = v.length then x else v[i]! := by
  rw [getElem!_pos _ i (by simp; omega)]
  split_ifs with c
  · subst c; simp
  · rw [List.getElem_append_left (by omega), getElem!_pos v i (by omega)]
theorem sum_spec {l k : ℕ} (y : Slice Ints) (L K : Usize) (eL : L.val = l) (eK : K.val = k) (ly : l + k ≤ y.val.length)
    (hy : ∀ x ∈ y.val, Small 49 (ip x)) (s : Vec Poly) (ls : s.val.length = k) (rs : AllRed s.val k) :
    fips.Public.of_key_loop1 ⟨0#usize, K⟩ y L s ⦃ r => r.val.length = k ∧ ∀ j < k, Red r.val[j]! ∧
      rq r.val[j]! = Vector.zipWith (· + ·) (rq s.val[j]!) (toRq (ip y.val[l + j]!)) ⦄ := by
  unfold fips.Public.of_key_loop1
  refine index_loop _ (fun u (r : Vec Poly) => r.val.length = k ∧ ∀ j < k, Red r.val[j]! ∧ rq r.val[j]! =
    if j < u then Vector.zipWith (· + ·) (rq s.val[j]!) (toRq (ip y.val[l + j]!)) else rq s.val[j]!) _ _ _ _ (by simp)
    ⟨ls, fun j hj => ⟨rs.2 j hj, by simp⟩⟩ ?_ ?_
  · rintro j it it' r hj e ⟨n, a⟩
    have hj : j.val < k := eK ▸ hj
    simp only [fips.Public.of_key_loop1.body, e, bind_tc_ok]
    step as ⟨m, em⟩
    step with slice_read y m (by omega) as ⟨u, eu⟩
    step with Comb.fips_reduce_spec u (hy _ (by rw [eu, getElem!_pos y.val _ (by omega)]; exact List.getElem_mem _)) as ⟨v, v1, v2⟩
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
    simp only [fips.Public.of_key_loop1.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨r, rfl, n, fun j hj => ⟨(a j hj).1, by rw [(a j hj).2, if_pos (eK ▸ hj)]⟩⟩
theorem split_spec {k : ℕ} (K : Usize) (eK : K.val = k) (_k8 : k ≤ 8) (t : Vec Poly) (lt : t.val.length = k) (rt : ∀ j < k, Red t.val[j]!)
    (a : Vec Poly) (b : Vec Ints) (ha : a.val = []) (hb : b.val = []) :
    fips.Public.of_key_loop2 ⟨0#usize, K⟩ t a b ⦃ x y => x.val.length = k ∧ y.val.length = k ∧ ∀ j < k, Under 1024 x.val[j]! ∧
      ri x.val[j]! = (rq t.val[j]!).map (fun r => (power2Round r).1) ∧ Small 13 (ip y.val[j]!) ∧
      ip y.val[j]! = (rq t.val[j]!).map fun r => (power2Round r).2 ⦄ := by
  unfold fips.Public.of_key_loop2
  refine index_loop _ (fun u (s : Vec Poly × Vec Ints) => s.1.val.length = u ∧ s.2.val.length = u ∧ ∀ j < u, Under 1024 s.1.val[j]! ∧
      ri s.1.val[j]! = (rq t.val[j]!).map (fun r => (power2Round r).1) ∧ Small 13 (ip s.2.val[j]!) ∧
      ip s.2.val[j]! = (rq t.val[j]!).map fun r => (power2Round r).2) _ _ _ _ (by simp) ⟨by simp [ha], by simp [hb], nofun⟩ ?_ ?_
  · rintro j it it' ⟨x, y⟩ hj e ⟨n1, n2, h⟩
    have hj : j.val < k := eK ▸ hj
    dsimp only at n1 n2 h
    simp only [fips.Public.of_key_loop2.body, e, bind_tc_ok, alloc.vec.Vec.index_slice_index]
    step with vec_read t j (by omega) as ⟨u, eu⟩
    step with Mldsa.power2rounds_spec u (eu ▸ rt _ hj) as ⟨hi, lo, p1, p2, p3, p4⟩
    step as ⟨x', ex⟩
    unfold fips.Public.of_key_loop2_loop0
    refine spec_bind (fill_loop _ (fun i (z : I64) => z.val = (lo.val[i]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
    · intro i it it' z _ hi e _ _
      have hi : i.val < 256 := hi
      simp only [fips.Public.of_key_loop2_loop0.body, e, bind_tc_ok, lift]
      step with Mldsa.read_spec lo i hi as ⟨w, ew⟩
      step as ⟨z', ez⟩
      exact ⟨IScalar.cast .I64 w, by rw [← ew]; scalar_tac, by rw [ez]⟩
    · intro it it' z e; simp [fips.Public.of_key_loop2_loop0.body, e]
    · rintro p ⟨hp, -⟩
      step as ⟨y', ey⟩
      have ep : ip p = si lo := ip_ext fun i hi => by rw [hp i (Nat.zero_le _) hi, si, Vector.getElem_ofFn]
      refine ⟨_, rfl, by simp [ex, n1], by simp [ey, n2], fun i hi => ?_⟩
      dsimp only
      rw [ex, ey, push_get _ _ _ (by omega), push_get _ _ _ (by omega), n1, n2]
      split_ifs with c
      · rw [c, ← eu, ep]
        refine ⟨p1, p2, small_iff.2 fun e he => ?_, p4⟩
        have := (Mldsa.le_norm1 (si lo) ⟨e, he⟩).trans p3
        rw [Fin.getElem_fin] at this
        rw [abs_lt]; dsimp only at this; omega
      · exact h i (by omega)
  · rintro it it' ⟨x, y⟩ e h
    simp only [fips.Public.of_key_loop2.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, eK ▸ h⟩

theorem ofKey : OfKey := by
  intro hw f rho y P ly hy A s₁ s₂ t
  have k8 : P.k ≤ 8 := (Steer.k_le f).2
  have l7 : P.l ≤ 7 := by cases f <;> decide
  have len : P.pkLen = 32 + 320 * P.k := by cases f <;> decide
  have big := hw.max
  unfold fips.Public.of_key
  simp only [format_set, bind_tc_ok]
  step as ⟨K, eK⟩
  step as ⟨L, eL⟩
  step with Mldsa.expand_a_exact (setOf f) rho as ⟨a, hA, _⟩
  have ly : P.l + P.k ≤ y.val.length := ly
  have eK : K.val = P.k := eK
  have eL : L.val = P.l := eL
  have first : fips.Public.of_key_loop0 ⟨0#usize, L⟩ y (alloc.vec.Vec.with_capacity _ L) ⦃ r =>
      AllRed r.val L.val ∧ ∀ i < L.val, rq r.val[i]! = toRq (ip y.val[i]!) ⦄ :=
    Comb.reduce_rows hw y L _ rfl (by simp; omega) (by omega) fun i hi =>
      hy _ (by rw [getElem!_pos y.val _ (by omega)]; exact List.getElem_mem _)
  step with first as ⟨y1, r1, e1⟩
  rw [eL] at r1 e1
  step with Steer.rows_spec core.clone.CloneU32 (fun _ => rfl) 0#u32 K as ⟨w, lw, _⟩
  simp only [lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have d1 : (alloc.vec.Vec.deref y1).val = y1.val := by simp
  step with Mldsa.times_spec a _ (alloc.vec.Vec.deref y1) w.slice hA (d1 ▸ r1) (by rw [← eK]; exact lw.ge) as ⟨s, rs, es, ls⟩
  rw [Nonce.wipe_rows _ 0#u32 rfl]
  simp only [bind_tc_ok]
  have ev : vq y1.val P.l = modq s₁ := Vector.ext fun j hj => by
    rw [vq, modq, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn, e1 j hj]
  rw [d1, ev] at es
  step with sum_spec y L K eL eK ly hy ⟨s⟩ (ls.1.trans (lw.trans eK)) rs as ⟨u, lu, eu⟩
  have et (j : ℕ) (hj : j < P.k) : rq u.val[j]! = t[j] := by
    have e : t = Vector.ofFn fun r : Fin P.k => Vector.zipWith (· + ·) (rq s.val[r.val]!) (toRq (ip y.val[P.l + r.val]!)) := by
      show Fips204.add _ _ = _
      rw [← es]
      exact Vector.ext fun r hr => by
        rw [Fips204.add, Vector.getElem_zipWith, vq, modq, Vector.getElem_map, Vector.getElem_ofFn, Vector.getElem_ofFn,
          Vector.getElem_ofFn]
    rw [(eu j hj).2, congrArg (fun v : Vector Rq P.k => v[j]) e, Vector.getElem_ofFn]; rfl
  simp only [ct.open_slice, bind_tc_ok]
  step with split_spec K eK k8 u lu (fun j hj => (eu j hj).1) (alloc.vec.Vec.with_capacity _ K)
    (alloc.vec.Vec.with_capacity _ K) rfl rfl as ⟨t1, t0, l1, l0, ht⟩
  have under (m : ℕ) (hm : 1024 ≤ m) : AllUnder m t1.val P.k := ⟨l1.ge, fun r hr i hi => ((ht r hr).1 i hi).trans_le hm⟩
  have eV : vi t1.val P.k = t.map (·.map fun x => (power2Round x).1) := Vector.ext fun r hr => by
    rw [vi, Vector.getElem_ofFn, Vector.getElem_map, (ht r hr).2.1, et r hr]
  obtain ⟨back, pl⟩ := Steer.pk_back P (bytes rho.val) (by simp) (vi t1.val P.k) fun r i => by
    have := (ht _ r.2).1 _ i.2
    simp only [vi, ri, Fin.getElem_fin, Vector.getElem_ofFn]; omega
  step as ⟨n, en⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ n rfl) fun pk ⟨_, lp⟩ => ?_
  have lp' : pk.slice.val.length = P.pkLen := by rw [← en, ← lp]; rfl
  step with Mldsa.pk_encode_spec (setOf f) rho (alloc.vec.Vec.deref t1) pk.slice (by rw [deref_val]; exact under _ le_rfl) lp'.ge as ⟨s5, w5⟩
  rw [deref_val] at w5
  have e5 := w5.whole (by rw [pl, lp', len])
  step as ⟨tr, etr⟩
  have tx : text (⟨s5⟩ : Vec U8) = Fips204.pkEncode P (bytes rho.val) (vi t1.val P.k) := e5
  refine ⟨eV ▸ tx, ?_, fun x hx => ?_, by rw [tx, back], fun g eg ef hu => ?_⟩
  · refine List.ext_getElem (by rw [List.length_map, Vector.length_toList, l0]) fun j h1 h2 => ?_
    have hj : j < P.k := by simpa [l0] using h1
    rw [List.getElem_map, Vector.getElem_toList, Vector.getElem_map, ← et j hj, ← (ht j hj).2.2.2, getElem!_pos]
  · obtain ⟨j, hj, rfl⟩ := List.getElem_of_mem hx
    rw [← getElem!_pos t0.val j hj]; exact (ht j (l0 ▸ hj)).2.2.1
  subst ef
  have pkv : (setting g).pk = Fips204.pkEncode P (bytes rho.val) (vi t1.val P.k) := by rw [← tx, setting, eg]; rfl
  refine ⟨by rw [eg], ?_, by rw [eg]; exact hA, ⟨by rw [eg]; exact under _ (by decide), by rw [pkv, back, eg]⟩, ?_, hu,
    by rw [pkv, back, eg]⟩
  · rw [len, ← pl, ← pkv]; simp [setting]
  · rw [deref_val] at etr
    rw [pkv, ← tx, setting, eg]; exact etr

end Refine.Glaze.KeyCheck
