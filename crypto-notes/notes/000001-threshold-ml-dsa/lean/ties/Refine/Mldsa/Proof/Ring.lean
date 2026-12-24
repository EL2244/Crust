import Refine.Mldsa.Proof.RingShift
import Refine.Mldsa.Proof.Wipe
import Fips204.Proof.Transform
/-! # Polynomials, norms and matrices -/
namespace Refine.Mldsa
open Aeneas Aeneas.Std Aeneas.Std.WP Result mldsa Fips204 Fips204.Keccak Rust

/-- A read of a place that a filling loop has not yet written. -/
theorem read_first {T : Type} [Inhabited T] {N : Usize} {x s : Array T N} {j : Usize} {u : T} {h : j.val < x.val.length}
    (eu : u = x.val[j.val]) (hx : ∀ k, k < 0 ∨ j.val ≤ k → x.val[k]! = s.val[k]!) : u = s.val[j.val]! := by
  rw [eu, ← hx j.val (Or.inr le_rfl), getElem!_pos]
theorem read_other {T : Type} [Inhabited T] {N : Usize} {s : Array T N} {j : Usize} {u : T} {h : j.val < s.val.length}
    (eu : u = s.val[j.val]) : u = s.val[j.val]! := by
  rw [eu, getElem!_pos]
theorem repeat_get {T : Type} [Inhabited T] (n : Usize) (x : T) (j : ℕ) (hj : j < n.val) : (Array.repeat n x).val[j]! = x := by
  rw [Array.repeat_val, getElem!_pos (List.replicate n.val x) j (by rw [List.length_replicate]; exact hj), List.getElem_replicate]
/-- A polynomial from its places. -/
theorem rq_of {r : Poly} {f : ℕ → Fq} (h : ∀ j, 0 ≤ j → j < 256 → (r.val[j]!).val < q ∧ ((r.val[j]!).val : Fq) = f j) :
    Red r ∧ rq r = Vector.ofFn fun j => f j.val :=
  ⟨fun j hj => (h j (Nat.zero_le _) hj).1, Vector.ext fun k hk => by
    rw [rq, Vector.getElem_ofFn, Vector.getElem_ofFn]; exact (h k (Nat.zero_le _) hk).2⟩

@[step] theorem add_assign_spec (a b : Poly) (ha : Red a) (hb : Red b) :
    ring.add_assign a b ⦃ r => Red r ∧ rq r = Vector.zipWith (· + ·) (rq a) (rq b) ⦄ := by
  unfold ring.add_assign ring.add_assign_loop
  refine spec_mono (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) = (a.val[j]!).val + (b.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.add_assign_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    have eu' := read_first eu hx
    have ew' := read_other ew
    step with add_spec u w (eu' ▸ ha _ hj') (ew' ▸ hb _ hj') as ⟨z, z1, z2⟩
    step as ⟨y, ey⟩
    exact ⟨z, z1, by rw [z2, eu', ew'], by rw [ey]⟩
  · intro it it' x e
    simp [ring.add_assign_loop.body, e]
  · rintro r ⟨h, -⟩
    refine (rq_of fun j _ hj => h j (Nat.zero_le _) (by simpa using hj)).imp_right fun e => e.trans (Vector.ext fun k hk => ?_)
    simp only [Vector.getElem_ofFn, Vector.getElem_zipWith, rq]
@[step] theorem sub_assign_spec (a b : Poly) (ha : Red a) (hb : Red b) :
    ring.sub_assign a b ⦃ r => Red r ∧ rq r = Vector.zipWith (· - ·) (rq a) (rq b) ⦄ := by
  unfold ring.sub_assign ring.sub_assign_loop
  refine spec_mono (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) = (a.val[j]!).val - (b.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.sub_assign_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    have eu' := read_first eu hx
    have ew' := read_other ew
    step with sub_spec u w (eu' ▸ ha _ hj') (ew' ▸ hb _ hj') as ⟨z, z1, z2⟩
    step as ⟨y, ey⟩
    exact ⟨z, z1, by rw [z2, eu', ew'], by rw [ey]⟩
  · intro it it' x e
    simp [ring.sub_assign_loop.body, e]
  · rintro r ⟨h, -⟩
    refine (rq_of fun j _ hj => h j (Nat.zero_le _) (by simpa using hj)).imp_right fun e => e.trans (Vector.ext fun k hk => ?_)
    simp only [Vector.getElem_ofFn, Vector.getElem_zipWith, rq]
@[step] theorem scale_spec (a : Poly) (s : U32) (ha : Red a) (hs : s.val < q) :
    ring.scale a s ⦃ r => Red r ∧ rq r = (rq a).map ((s.val : Fq) * ·) ⦄ := by
  unfold ring.scale ring.scale_loop
  refine spec_mono (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) = s.val * (a.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.scale_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨u, eu⟩
    have eu' := read_first eu hx
    step with mul_spec s u hs (eu' ▸ ha _ hj') as ⟨z, z1, z2⟩
    step as ⟨y, ey⟩
    exact ⟨z, z1, by rw [z2, eu'], by rw [ey]⟩
  · intro it it' x e
    simp [ring.scale_loop.body, e]
  · rintro r ⟨h, -⟩
    refine (rq_of fun j _ hj => h j (Nat.zero_le _) (by simpa using hj)).imp_right fun e => e.trans (Vector.ext fun k hk => ?_)
    simp only [Vector.getElem_ofFn, Vector.getElem_map, rq]
@[step] theorem product_spec (a b : Poly) (ha : Red a) (hb : Red b) :
    ring.product a b ⦃ r => Red r ∧ rq r = multiplyNTT (rq a) (rq b) ⦄ := by
  unfold ring.product ring.product_loop
  refine spec_mono (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) = (a.val[j]!).val * (b.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.product_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    have eu' := read_other eu
    have ew' := read_other ew
    step with mul_spec u w (eu' ▸ ha _ hj') (ew' ▸ hb _ hj') as ⟨z, z1, z2⟩
    step as ⟨y, ey⟩
    exact ⟨z, z1, by rw [z2, eu', ew'], by rw [ey]⟩
  · intro it it' x e
    simp [ring.product_loop.body, e]
  · rintro r ⟨h, -⟩
    refine (rq_of fun j _ hj => h j (Nat.zero_le _) (by simpa using hj)).imp_right fun e => e.trans (Vector.ext fun k hk => ?_)
    simp only [Vector.getElem_ofFn, multiplyNTT, Vector.getElem_zipWith, rq]
@[step] theorem add_product_spec (s a b : Poly) (hs : Red s) (ha : Red a) (hb : Red b) :
    ring.add_product s a b ⦃ r => Red r ∧ rq r = addNTT (rq s) (multiplyNTT (rq a) (rq b)) ⦄ := by
  unfold ring.add_product ring.add_product_loop
  refine spec_mono (fill_loop _ (fun j v => v.val < q ∧
    (v.val : Fq) = (s.val[j]!).val + (a.val[j]!).val * (b.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.add_product_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨t, et⟩
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    have et' := read_first et hx
    have eu' := read_other eu
    have ew' := read_other ew
    step with mul_spec u w (eu' ▸ ha _ hj') (ew' ▸ hb _ hj') as ⟨z, z1, z2⟩
    step with add_spec t z (et' ▸ hs _ hj') z1 as ⟨y, y1, y2⟩
    step as ⟨o, eo⟩
    exact ⟨y, y1, by rw [y2, z2, et', eu', ew'], by rw [eo]⟩
  · intro it it' x e
    simp [ring.add_product_loop.body, e]
  · rintro r ⟨h, -⟩
    refine (rq_of fun j _ hj => h j (Nat.zero_le _) (by simpa using hj)).imp_right fun e => e.trans (Vector.ext fun k hk => ?_)
    simp only [Vector.getElem_ofFn, addNTT, multiplyNTT, Vector.getElem_zipWith, rq]

@[step] theorem sub_product_spec (s a b : Poly) (hs : Red s) (ha : Red a) (hb : Red b) :
    ring.sub_product s a b ⦃ r => Red r ∧ rq r = Vector.zipWith (· - ·) (rq s) (multiplyNTT (rq a) (rq b)) ⦄ := by
  unfold ring.sub_product ring.sub_product_loop
  refine spec_mono (fill_loop _ (fun j v => v.val < q ∧
    (v.val : Fq) = (s.val[j]!).val - (a.val[j]!).val * (b.val[j]!).val) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.sub_product_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨t, et⟩
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    have et' := read_first et hx
    have eu' := read_other eu
    have ew' := read_other ew
    step with mul_spec u w (eu' ▸ ha _ hj') (ew' ▸ hb _ hj') as ⟨z, z1, z2⟩
    step with sub_spec t z (et' ▸ hs _ hj') z1 as ⟨y, y1, y2⟩
    step as ⟨o, eo⟩
    exact ⟨y, y1, by rw [y2, z2, et', eu', ew'], by rw [eo]⟩
  · intro it it' x e
    simp [ring.sub_product_loop.body, e]
  · rintro r ⟨h, -⟩
    refine (rq_of fun j _ hj => h j (Nat.zero_le _) (by simpa using hj)).imp_right fun e => e.trans (Vector.ext fun k hk => ?_)
    simp only [Vector.getElem_ofFn, multiplyNTT, Vector.getElem_zipWith, rq]

/-! ## Centred values and norms -/

theorem centre1_get (a : Poly) (ha : Red a) (j : ℕ) (hj : j < 256) : (centre1 (rq a))[j] = modpm (a.val[j]!).val q := by
  rw [centre1, Vector.getElem_map, rq, Vector.getElem_ofFn, ZMod.val_natCast, Nat.mod_eq_of_lt (ha j hj)]
theorem modpm_small (x : ℕ) (hx : x < q) : (modpm x q).natAbs ≤ q / 2 := by
  have h := hx; simp only [modpm, Common.q] at h ⊢; split_ifs <;> omega
theorem centre1_small (a : Poly) (ha : Red a) : norm1 (centre1 (rq a)) ≤ q / 2 :=
  (norm1_le _ _).2 fun j => by rw [Fin.getElem_fin, centre1_get a ha j j.isLt]; exact modpm_small _ (ha j j.isLt)

@[step] theorem centred_spec (a : Poly) (ha : Red a) : ring.centred a ⦃ r => si r = centre1 (rq a) ⦄ := by
  unfold ring.centred ring.centred_loop
  refine spec_mono (fill_loop _ (fun j v => v.val = modpm (a.val[j]!).val q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.centred_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨u, eu⟩
    have eu' := read_other eu
    step with centre_spec u (eu' ▸ ha _ hj') as ⟨z, z1⟩
    step as ⟨y, ey⟩
    exact ⟨z, by rw [z1, eu'], by rw [ey]⟩
  · intro it it' x e
    simp [ring.centred_loop.body, e]
  · rintro r ⟨h, -⟩
    exact si_ext fun j hj => by rw [centre1_get a ha j hj]; exact h j (Nat.zero_le _) (by simpa using hj)
@[step] theorem lifted_spec (a : SignedPoly) (ha : norm1 (si a) < q) : ring.lifted a ⦃ r => Red r ∧ rq r = toRq (si a) ⦄ := by
  have ha' : ∀ j < 256, (a.val[j]!).val.natAbs < q := fun j hj => by
    have := le_norm1 (si a) ⟨j, hj⟩
    rw [Fin.getElem_fin, si_getElem a j hj] at this; omega
  unfold ring.lifted ring.lifted_loop
  refine spec_mono (fill_loop _ (fun j v => v.val < q ∧ (v.val : Fq) = (((a.val[j]!).val : ℤ) : Fq)) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.lifted_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨u, eu⟩
    have eu' := read_other eu
    step with from_signed_spec u (eu' ▸ ha' _ hj') as ⟨z, z1⟩
    step as ⟨y, ey⟩
    have h1 : (z.val : ℤ) < q := by rw [z1]; exact Int.emod_lt_of_pos _ (by decide)
    refine ⟨z, by exact_mod_cast h1, ?_, by rw [ey]⟩
    rw [← eu', ← Int.cast_natCast, z1, ZMod.intCast_mod]
  · intro it it' x e
    simp [ring.lifted_loop.body, e]
  · rintro r ⟨h, -⟩
    refine (rq_of fun j _ hj => h j (Nat.zero_le _) (by simpa using hj)).imp_right fun e => e.trans (Vector.ext fun k hk => ?_)
    simp only [Vector.getElem_ofFn, toRq, Vector.getElem_map, si]
@[step] theorem norm_spec (a : Poly) (ha : Red a) : ring.norm a ⦃ r => r.val = norm1 (centre1 (rq a)) ⦄ := by
  unfold ring.norm ring.norm_loop
  refine spec_mono (fold_loop _ (fun m : U32 => m.val) (fun m j => max m ((centre1 (rq a))[j]!).natAbs)
    (fun _ m => m.val < 2 ^ 31) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e hx
    simp only [ring.norm_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨u, eu⟩
    have eu' := read_other eu
    step with centre_spec u (eu' ▸ ha _ hj') as ⟨z, z1⟩
    step with size_spec z as ⟨y, y1⟩
    have hy : y.val = ((centre1 (rq a))[j.val]!).natAbs := by
      rw [y1, z1, getElem!_pos (centre1 (rq a)) j.val hj', centre1_get a ha _ hj', eu']
    have hy2 : y.val < 2 ^ 31 := by
      have := modpm_small _ (eu' ▸ ha _ hj'); rw [y1, z1]; simp only [Common.q] at this ⊢; omega
    step with larger_spec x y hx hy2 as ⟨m, m1⟩
    exact ⟨m, rfl, by rw [m1, hy], by rw [m1]; omega⟩
  · intro it it' x e
    simp [ring.norm_loop.body, e]
  · rintro r ⟨h, -⟩
    simpa [norm1_eq, List.range_eq_range'] using h
@[step] theorem signed_norm_spec (a : SignedPoly) (ha : norm1 (si a) < 2 ^ 31) :
    ring.signed_norm a ⦃ r => r.val = norm1 (si a) ⦄ := by
  unfold ring.signed_norm ring.signed_norm_loop
  refine spec_mono (fold_loop _ (fun m : U32 => m.val) (fun m j => max m ((si a)[j]!).natAbs)
    (fun _ m => m.val < 2 ^ 31) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e hx
    simp only [ring.signed_norm_loop.body, e, bind_tc_ok]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨u, eu⟩
    have eu' := read_other eu
    step with size_spec u as ⟨y, y1⟩
    have hy : y.val = ((si a)[j.val]!).natAbs := by rw [y1, getElem!_pos (si a) j.val hj', si_getElem a _ hj', eu']
    have hy2 : y.val < 2 ^ 31 := by
      have := le_norm1 (si a) ⟨j.val, hj'⟩
      rw [Fin.getElem_fin, ← getElem!_pos (si a) j.val hj', ← hy] at this; omega
    step with larger_spec x y hx hy2 as ⟨m, m1⟩
    exact ⟨m, rfl, by rw [m1, hy], by rw [m1]; omega⟩
  · intro it it' x e
    simp [ring.signed_norm_loop.body, e]
  · rintro r ⟨h, -⟩
    simpa [norm1_eq, List.range_eq_range'] using h
@[step] theorem vector_norm_spec (v : Slice Poly) (n : Usize) (hv : AllRed v.val n.val) :
    ring.vector_norm v n ⦃ r => r.val = Fips204.norm (Fips204.centre (vq v.val n.val)) ⦄ := by
  unfold ring.vector_norm ring.vector_norm_loop
  refine spec_mono (fold_loop _ (fun m : U32 => m.val) (fun m i => max m (norm1 (Fips204.centre (vq v.val n.val))[i]!))
    (fun _ m => m.val < 2 ^ 31) _ _ _ (by simp) (by simp) ?_ ?_) ?_
  · intro i it it' x _ hi e hx
    simp only [ring.vector_norm_loop.body, e, bind_tc_ok]
    have hl : i.val < v.val.length := by have := hv.1; omega
    step as ⟨p, ep⟩
    have ep' : p = v.val[i.val]! := by rw [ep, getElem!_pos]
    have hp : Red p := ep' ▸ hv.2 _ hi
    step with norm_spec p hp as ⟨y, y1⟩
    have hy : y.val = norm1 (Fips204.centre (vq v.val n.val))[i.val]! := by
      rw [y1, getElem!_pos (Fips204.centre (vq v.val n.val)) i.val hi, Fips204.centre, Vector.getElem_map, vq_getElem _ _ _ hi, ep']; rfl
    have hy2 : y.val < 2 ^ 31 := by rw [y1]; exact lt_of_le_of_lt (centre1_small p hp) (by decide)
    step with larger_spec x y hx hy2 as ⟨m, m1⟩
    exact ⟨m, rfl, by rw [m1, hy], by rw [m1]; omega⟩
  · intro it it' x e
    simp [ring.vector_norm_loop.body, e]
  · rintro r ⟨h, -⟩
    simpa [norm_eq, List.range_eq_range'] using h

/-! ## The product with a challenge -/

@[step] theorem challenge_times_spec (c : Poly) (s : SignedPoly) (hc : Red c) (hc1 : norm1 (centre1 (rq c)) ≤ 1)
    (hs : (∑ j : Fin 256, (centre1 (rq c))[j].natAbs) * norm1 (si s) < 2 ^ 31) :
    ring.challenge_times c s ⦃ r => si r = intProduct (centre1 (rq c)) (si s) ⦄ := by
  unfold ring.challenge_times ring.challenge_times_loop
  refine index_loop _ (fun t x => ∀ k < 256, (x.val[k]!).val =
    ∑ i ∈ Finset.range t, (centre1 (rq c))[i]! * shifted (si s) i k) _ _ _ _ (by simp)
    (fun k hk => by rw [repeat_get _ _ _ (by simpa using hk)]; simp) ?_ ?_
  · intro i it it' x hi e hx
    simp only [ring.challenge_times_loop.body, e, bind_tc_ok]
    have hi' : i.val < 256 := by simpa using hi
    -- The next partial sum fits a signed word.
    have fit : ∀ k < 256, |(x.val[k]!).val + (centre1 (rq c))[i.val]! * shifted (si s) i.val k| < 2 ^ 31 := fun k hk => by
      rw [hx k hk, ← Finset.sum_range_succ (fun i => (centre1 (rq c))[i]! * shifted (si s) i k)]
      exact (partial_small _ _ _ k (by omega) hk).trans_lt (by exact_mod_cast hs)
    have one := le_norm1 (centre1 (rq c)) ⟨i.val, hi'⟩
    have val : (centre1 (rq c))[i.val]! = modpm (c.val[i.val]!).val q := by
      rw [getElem!_pos (centre1 (rq c)) i.val hi', centre1_get c hc _ hi']
    rw [Fin.getElem_fin, centre1_get c hc _ hi'] at one
    have red := hc _ hi'
    step as ⟨u, eu⟩
    have eu' := read_other eu
    rw [← eu'] at one val red
    split
    · rename_i h1
      have val1 : (centre1 (rq c))[i.val]! = 1 := by rw [val, h1]; decide
      simp only [val1, one_mul, abs_lt] at fit
      step with add_shifted_spec x s i hi' (fun k hk => ⟨(fit k hk).1.le, (fit k hk).2⟩) as ⟨y, hy⟩
      exact ⟨y, rfl, fun k hk => by rw [hy k hk, hx k hk, Finset.sum_range_succ, val1, one_mul]⟩
    · rename_i h1
      step as ⟨w, ew⟩
      have ew' : w = u := by rw [ew, eu]
      have hQ := Q_val
      step as ⟨z, ez⟩
      have n1 : u.val ≠ 1 := fun h => h1 (UScalar.eq_of_val_eq h)
      split
      · rename_i h2
        have val1 : (centre1 (rq c))[i.val]! = -1 := by rw [val, ← ew', h2, ez, hQ]; decide
        simp only [val1, neg_one_mul, abs_lt, ← sub_eq_add_neg] at fit
        step with sub_shifted_spec x s i hi' (fun k hk => ⟨(fit k hk).1.le, (fit k hk).2⟩) as ⟨y, hy⟩
        exact ⟨y, rfl, fun k hk => by rw [hy k hk, hx k hk, Finset.sum_range_succ, val1, neg_one_mul, sub_eq_add_neg]⟩
      · rename_i h2
        have n2 : u.val ≠ 8380416 := fun h => h2 (UScalar.eq_of_val_eq (by rw [ew', ez, hQ, h]))
        have val0 : (centre1 (rq c))[i.val]! = 0 := by
          have := one.trans hc1
          rw [val]
          simp only [modpm, Common.q] at this red ⊢
          split_ifs at this ⊢ <;> omega
        simp only [spec_ok]
        exact ⟨x, rfl, fun k hk => by rw [hx k hk, Finset.sum_range_succ, val0, zero_mul, add_zero]⟩
  · intro it it' x e hx
    have post : si x = intProduct (centre1 (rq c)) (si s) :=
      si_ext fun k hk => by rw [intProduct_shifted _ _ k hk]; simpa only [show (256#usize).val = 256 by simp] using hx k hk
    simpa [ring.challenge_times_loop.body, e] using post

/-! ## Rows of a matrix times a vector -/

theorem prod_small {x y : ℕ} (hx : x < q) (hy : y < q) : x * y < 2 ^ 46 :=
  calc x * y < 2 ^ 23 * 2 ^ 23 := Nat.mul_lt_mul'' (by simp only [Common.q] at hx; omega) (by simp only [Common.q] at hy; omega)
    _ = 2 ^ 46 := by norm_num
/-- One row entry times one polynomial is added to the sums, place by place, with no overflow. -/
theorem inner_row_spec (sum : Array U64 256#usize) (a b : Poly) (ha : Red a) (hb : Red b)
    (hs : ∀ j < 256, (sum.val[j]!).val < 2 ^ 63) :
    ring.inner_loop0_loop0 ⟨0#usize, 256#usize⟩ sum a b ⦃ r =>
      ∀ j < 256, (r.val[j]!).val = (sum.val[j]!).val + (a.val[j]!).val * (b.val[j]!).val ⦄ := by
  unfold ring.inner_loop0_loop0
  refine spec_mono (fill_loop _ (fun j v => v.val = (sum.val[j]!).val + (a.val[j]!).val * (b.val[j]!).val) _ _ _
    (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' x _ hj e _ hx
    simp only [ring.inner_loop0_loop0.body, e, bind_tc_ok, lift]
    have hj' : j.val < 256 := by simpa using hj
    step as ⟨t, et⟩
    step as ⟨u, eu⟩
    step as ⟨w, ew⟩
    step as ⟨y, ey⟩
    have et' := read_first et hx
    have eu' := read_other eu
    have ew' := read_other ew
    refine ⟨_, ?_, by rw [ey]⟩
    have h1 := ha _ hj'
    have h2 := hb _ hj'
    have h3 := hs _ hj'
    rw [← eu', ← ew', ← et'] at *
    have hm := prod_small h1 h2
    simp only [core.num.U64.wrapping_add, core.num.U64.wrapping_mul, UScalar.wrapping_add_val_eq, UScalar.wrapping_mul_val_eq,
      UScalar.cast_val_eq, UScalar.size, UScalarTy.numBits]
    have hu : u.val < 2 ^ 64 := by simp only [Common.q] at h1; omega
    have hw : w.val < 2 ^ 64 := by simp only [Common.q] at h2; omega
    rw [Nat.mod_eq_of_lt hu, Nat.mod_eq_of_lt hw, Nat.mod_eq_of_lt (by omega : u.val * w.val < 2 ^ 64), Nat.mod_eq_of_lt (by omega)]
  · intro it it' x e
    simp [ring.inner_loop0_loop0.body, e]
  · rintro r ⟨h, -⟩ j hj
    exact h j (Nat.zero_le _) (by simpa using hj)

theorem sum_small (row : Array Poly 7#usize) (v : List Poly) (l : ℕ) (hr : AllRed row.val l) (hv : AllRed v l)
    {s j : ℕ} (hs : s ≤ l) (hj : j < 256) :
    ∑ t ∈ Finset.range s, ((row.val[t]!).val[j]!).val * ((v[t]!).val[j]!).val ≤ s * 2 ^ 46 := by
  refine (Finset.sum_le_sum fun t ht => (prod_small (hr.2 t ?_ _ hj) (hv.2 t ?_ _ hj)).le).trans (by simp)
  all_goals have := Finset.mem_range.1 ht; omega
/-- The sums of products before the reduction. -/
theorem inner_sums_spec (row : Array Poly 7#usize) (v : Slice Poly) (l : Usize) (hl : l.val ≤ 7)
    (hr : AllRed row.val l.val) (hv : AllRed v.val l.val) :
    ring.inner_loop0 ⟨0#usize, l⟩ row v (Array.repeat 256#usize 0#u64) ⦃ r =>
      ∀ j < 256, (r.val[j]!).val = ∑ t ∈ Finset.range l.val, ((row.val[t]!).val[j]!).val * ((v.val[t]!).val[j]!).val ⦄ := by
  unfold ring.inner_loop0
  refine index_loop _ (fun s x => ∀ j < 256, (x.val[j]!).val =
    ∑ t ∈ Finset.range s, ((row.val[t]!).val[j]!).val * ((v.val[t]!).val[j]!).val) _ _ _ _ (by simp)
    (fun j hj => by rw [repeat_get _ _ _ (by simpa using hj)]; simp) ?_ ?_
  · intro s it it' x hs e hx
    simp only [ring.inner_loop0.body, e, bind_tc_ok]
    have hs7 : s.val < 7 := by omega
    have hsv : s.val < v.val.length := by have := hv.1; omega
    step as ⟨p, ep⟩
    step as ⟨w, ew⟩
    have ep' : p = row.val[s.val]! := by rw [ep, getElem!_pos]
    have ew' : w = v.val[s.val]! := by rw [ew, getElem!_pos]
    have hb : ∀ j < 256, (x.val[j]!).val < 2 ^ 63 := fun j hj => by
      rw [hx j hj]; have := sum_small row v.val l.val hr hv (s := s.val) (by omega) hj; omega
    step with inner_row_spec x p w (ep' ▸ hr.2 _ hs) (ew' ▸ hv.2 _ hs) hb as ⟨y, hy⟩
    refine ⟨y, rfl, fun j hj => ?_⟩
    rw [hy j hj, hx j hj, Finset.sum_range_succ, ep', ew']
  · intro it it' x e hx
    simpa [ring.inner_loop0.body, e] using hx
@[step] theorem inner_spec (row : Array Poly 7#usize) (v : Slice Poly) (l : Usize) (hl : l.val ≤ 7)
    (hr : AllRed row.val l.val) (hv : AllRed v.val l.val) :
    ring.inner row v l ⦃ r => Red r ∧ ∀ j < 256, fv r j =
      ∑ t : Fin l.val, fv (row.val[t.val]!) j * fv (v.val[t.val]!) j ⦄ := by
  unfold ring.inner
  step with inner_sums_spec row v l hl hr hv as ⟨sum, hsum⟩
  have L : ring.inner_loop1 { start := 0#usize, «end» := 256#usize } sum (Array.repeat 256#usize 0#u32) ⦃ r =>
      Red r ∧ ∀ j < 256, fv r j =
      ∑ t : Fin l.val, fv (row.val[t.val]!) j * fv (v.val[t.val]!) j ⦄ := by
    unfold ring.inner_loop1
    refine spec_mono (fill_loop _ (fun j x => x.val = (sum.val[j]!).val % q) _ _ _ (by simp) (by simp) ?_ ?_) ?_
    · intro j it it' x _ hj e _ _
      simp only [ring.inner_loop1.body, e, bind_tc_ok]
      have hj' : j.val < 256 := by simpa using hj
      step as ⟨t, et⟩
      have et' := read_other et
      have hb : t.val < 2 ^ 52 := by
        rw [et', hsum _ hj']; have := sum_small row v.val l.val hr hv (s := l.val) le_rfl hj'; omega
      step with reduce_spec t hb as ⟨z, hz⟩
      step as ⟨y, ey⟩
      exact ⟨z, by rw [hz, et'], by rw [ey]⟩
    · intro it it' x e
      simp [ring.inner_loop1.body, e]
    · rintro r ⟨h, -⟩
      refine ⟨fun j hj => ?_, fun j hj => ?_⟩
      · rw [h j (Nat.zero_le _) (by simpa using hj)]; exact Nat.mod_lt _ (by decide)
      · rw [fv, h j (Nat.zero_le _) (by simpa using hj), ZMod.natCast_mod, hsum j hj,
          ← Fin.sum_univ_eq_sum_range (fun t => ((row.val[t]!).val[j]!).val * ((v.val[t]!).val[j]!).val)]
        push_cast; rfl
  step with L as ⟨r, hr1, hr2⟩
  step with zeroize_u64_spec
  exact ⟨hr1, hr2⟩

@[step] theorem times_ntt_spec {k l : ℕ} (m : ring.Matrix) (A : Vector (Vector Rq l) k) (v out : Slice Poly)
    (hm : IsMatrix m A) (hv : AllRed v.val l) (ho : k ≤ out.val.length) :
    ring.Matrix.times_ntt m v out ⦃ r => AllRed r.val k ∧ vq r.val k = matrixVectorNTT A (vq v.val l) ∧
      SameFrom k r.val out.val ⦄ := by
  obtain ⟨hk, hl, hk8, hl7, hrow⟩ := hm
  subst hk hl
  unfold ring.Matrix.times_ntt ring.Matrix.times_ntt_loop
  refine index_loop _ (fun r x => x.val.length = out.val.length ∧
    (∀ t (ht : t < m.k.val), t < r → Red x.val[t]! ∧ rq x.val[t]! = (matrixVectorNTT A (vq v.val m.l.val))[t]) ∧
    ∀ t, r ≤ t → x.val[t]! = out.val[t]!) _ _ _ _ (by simp) ⟨rfl, fun t _ ht => by simp at ht, fun _ _ => rfl⟩ ?_ ?_
  · intro r it it' x hr e ⟨hlen, hdone, hrest⟩
    simp only [ring.Matrix.times_ntt_loop.body, e, bind_tc_ok]
    have hr8 : r.val < 8 := by omega
    have hrx : r.val < x.val.length := by omega
    step as ⟨row, erow⟩
    have erow' : row = m.rows.val[r.val]! := by rw [erow, getElem!_pos]
    obtain ⟨h1, h2⟩ := hrow ⟨r.val, hr⟩
    step with inner_spec row v m.l hl7 (erow' ▸ h1) hv as ⟨p, hp1, hp2⟩
    step as ⟨y, ey⟩
    have hy : ∀ t, y.val[t]! = if t = r.val then p else x.val[t]! := fun t => by
      rw [ey, Slice.set_val_eq]
      split_ifs with c
      · subst c; simp_lists
      · simp_lists
    refine ⟨y, rfl, by rw [ey, Slice.set_val_eq, List.length_set, hlen], fun t ht ht' => ?_, fun t ht => ?_⟩
    · rw [hy t]
      split_ifs with c
      · subst c
        refine ⟨hp1, rq_ext fun j => ?_⟩
        have e1 := congrFun (matrixVectorNTT_get A (vq v.val m.l.val) ⟨r.val, hr⟩) j
        rw [Fin.getElem_fin] at e1
        rw [e1, Finset.sum_apply, hp2 j j.isLt]
        refine Finset.sum_congr rfl fun t _ => ?_
        rw [Pi.mul_apply, ← h2, erow']
        simp only [Fin.getElem_fin, vq_getElem _ _ _ t.isLt, rq_get]
      · exact hdone t ht (by omega)
    · rw [hy t, if_neg (by omega)]; exact hrest t (by omega)
  · intro it it' x e ⟨hlen, hdone, hrest⟩
    have post : AllRed x.val m.k.val ∧ vq x.val m.k.val = matrixVectorNTT A (vq v.val m.l.val) ∧ SameFrom m.k.val x.val out.val :=
      ⟨⟨by omega, fun t ht => (hdone t ht ht).1⟩, vq_ext fun t ht => (hdone t ht ht).2,
        sameFrom_of hlen fun j hj _ => hrest j hj⟩
    simpa [ring.Matrix.times_ntt_loop.body, e] using post

end Refine.Mldsa
