import Refine.GyreHelped.Proof.Tests
/-! # The signature from opened values -/
noncomputable section
namespace Refine.GyreHelped
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Classical Finset Common _root_.GyreHelped
open gyre_helped
open gyre_helped.wire (Abort)
open List (ofFn)
open Refine.Mldsa (Poly SignedPoly Red AllRed AllUnder Under rq ri si r2 vq vi v2 centre1 norm1 IsMatrix)
open Fips204.Ntt (ntt intt elt)

theorem from_signed_total (x : I32) : mldsa.ring.from_signed x ⦃ r => x.val.natAbs < q → Is r (x.val : Fq) ⦄ := by
  by_cases c : x.val.natAbs < q
  · refine spec_mono (Mldsa.from_signed_spec x c) fun r h _ => is_cast (by simp only [q, Nat.cast_ofNat] at h ⊢; omega) ?_
    rw [← Int.cast_natCast, h, ZMod.intCast_mod]
  · unfold mldsa.ring.from_signed
    simp only [Std.lift, bind_tc_ok]
    step as ⟨m, _⟩
    exact fun h => absurd h c

theorem response_rows (z : Slice I32) (hz : z.val.length = 1280) (s) :
    public_test.signature_loop0 ⟨0#usize, public_test.N1⟩ z s true ⦃ r =>
      (r.2 = true ↔ ∀ k < 1280, z.val[k]!.val.natAbs < 524092) ∧ ∀ (i : Fin 5) (j : Fin 256), z.val[256 * i.val + j.val]!.val.natAbs < q →
        Is (r.1.val[i.val]!).val[j.val]! (z.val[256 * i.val + j.val]!.val : Fq) ⦄ := by
  have n1 : public_test.N1.val = 1280 := by simp [public_test.N1]
  have g1 : public_test.GAMMA1.val = 524288 := by simp [public_test.GAMMA1]
  have be : public_test.BETA.val = 196 := by simp [public_test.BETA]
  unfold public_test.signature_loop0
  refine index_loop _ (fun n (r : Array Poly 7#usize × Bool) => (r.2 = true ↔ ∀ k < n, z.val[k]!.val.natAbs < 524092) ∧
    ∀ (i : Fin 5) (j : Fin 256), 256 * i.val + j.val < n → z.val[256 * i.val + j.val]!.val.natAbs < q →
      Is (r.1.val[i.val]!).val[j.val]! (z.val[256 * i.val + j.val]!.val : Fq)) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro c it it' ⟨x, b⟩ hc en ⟨i1, i2⟩
    dsimp only at i1 i2
    simp only [public_test.signature_loop0.body, en, bind_tc_ok, Nat.forall_lt_succ_right, ← i1]
    step with read_slice z c (by omega) as ⟨a, ha⟩
    step with wide_i as ⟨v, hv⟩
    refine spec_bind (Pₘ := fun r => r.1 = it' ∧ (r.2 = true ↔ b = true ∧ a.val.natAbs < 524092)) ?_ ?_
    · refine ite_spec (fun cb => ?_) fun cb => (spec_ok _).2 ⟨rfl, nofun, fun h => absurd h.1 cb⟩
      step as ⟨u2, h2⟩
      step as ⟨u3, h3⟩
      split
      · step as ⟨u4, h4⟩
        exact ⟨fun h => ⟨cb, by scalar_tac⟩, fun h => by scalar_tac⟩
      · simp only [bind_tc_ok, spec_ok, true_and]
        exact ⟨nofun, fun h => by scalar_tac⟩
    rintro ⟨_, b'⟩ ⟨rfl, hb⟩
    step with read_slice z c (by omega) as ⟨a', ha'⟩
    step with from_signed_total as ⟨u, hu⟩
    step as ⟨j1, h1⟩
    step as ⟨j2, h2⟩
    step as ⟨y, back, e1, e2⟩
    step as ⟨y1, e3⟩
    refine ⟨_, rfl, ha ▸ hb, fun i j hij => ?_⟩
    simp only [e2]
    rw [Mldsa.set_get _ _ _ _ (by simp; omega)]
    split_ifs with c1
    · rw [e3, Mldsa.set_get _ _ _ _ (by simp; omega)]
      split_ifs with c2
      · rw [show 256 * i.val + j.val = c.val by omega, ← ha']; exact hu
      · have := i2 i j (by omega)
        rwa [show x.val[i.val]! = y by rw [e1, c1, getElem!_pos x.val]] at this
    · exact i2 i j (by omega)
  · rintro it it' ⟨x, b⟩ en h
    simp only [public_test.signature_loop0.body, en, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, n1 ▸ h.1, fun i j => h.2 i j (by omega)⟩

theorem times_rows {A : Vector (Vector Fips204.Rq 5) 6} {v : Vec 5 Fq} (m : mldsa.ring.Matrix) (s out : Slice Poly)
    (hm : IsMatrix m A) (hl : 5 ≤ s.val.length) (hs : ∀ i : Fin 5, Row s.val[i.val]! (elt v i)) (ho : 6 ≤ out.val.length) :
    mldsa.ring.Matrix.times m s out ⦃ r => r.val.length = out.val.length ∧
      ∀ i : Fin 6, Row r.val[i.val]! (elt ((Fips204.toMat A).app v) i) ⦄ := by
  refine spec_mono (Mldsa.times_spec m A s out hm ⟨hl, fun i hi => (hs ⟨i, hi⟩).red⟩ ho) fun r ⟨h1, h2, h3⟩ => ⟨h3.1, fun i => ?_⟩
  have := row_of_red (h1.2 i i.isLt)
  rw [← Mldsa.vq_getElem _ 6 i i.isLt, h2, Vector.getElem_map, Fips204.intt_get, Fips204.matrix_get] at this
  have e (j : Fin 5) : ntt (Fips204.toMat A i j) * ntt (elt v j) = A[i.val][j.val].get * ((vq s.val 5).map Fips204.ntt)[j.val].get := by
    have : Fips204.toMat A i j = (Fips204.intt A[i.val][j.val]).get := rfl
    rw [Vector.getElem_map, Fips204.ntt_get, Mldsa.vq_getElem _ 5 j j.isLt, (hs j).get, this, Fips204.intt_get, Fips204.Ntt.ntt_intt]
  rwa [← Finset.sum_congr rfl fun j _ => e j, ← Fips204.Ntt.ntt_app, Fips204.Ntt.intt_ntt] at this

theorem hint_val (h : Bool) (r : Fq) : Fips204.useHint (Mldsa.par .MlDsa65) h r = (useHint h r).val := Fips204.useHint_eq rfl h r
theorem high_hint (r : Fq) : Fips204.highBits (Mldsa.par .MlDsa65) r = (useHint false r).val := by
  rw [← Fips204.useHint_false, hint_val]

theorem get_ofFn {n : ℕ} {α : Type} (f : Fin n → α) : (Vector.ofFn f).get = f := funext fun _ => Vector.getElem_ofFn ..

section Hints
variable {x : Fin 256 → ℤ} {y : Vec 6 Fq} (t1 : Slice Poly) (c : Poly) (w1 : Slice U32) (ht : 6 ≤ t1.val.length)
  (hc : Row c fun k => (x k : Fq)) (hw : w1.val.length = 1536)
include ht in
theorem shifted_row (i : Usize) (hi : i.val < 6) (s) : public_test.signature_loop1_loop0 ⟨0#usize, 256#usize⟩ t1 i s ⦃ r =>
    Row r (elt (scaleUp fun i => .ofNat 1024 (t1.val[i.val / 256]!).val[i.val % 256]!.val) ⟨i.val, hi⟩) ⦄ := by
  unfold public_test.signature_loop1_loop0
  refine spec_mono (fill_loop _ (fun j w => w.val = (t1.val[i.val]!).val[j]!.val % 1024 * 2 ^ 13) _ _ s (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' z _ hj e _ _
    simp only [public_test.signature_loop1_loop0.body, e, bind_tc_ok]
    step with read_slice t1 i (by omega) as ⟨a, ha⟩
    step with Mldsa.read_spec a j hj as ⟨u, hu⟩
    step as ⟨u1, h1⟩
    step as ⟨u2, h2⟩
    step as ⟨u3, h3⟩
    refine ⟨u2, ?_, by rw [h3]⟩
    rw [h2, h1, hu, ha, Nat.shiftLeft_eq, Nat.mod_eq_of_lt (by simp [U32.size, U32.numBits]; omega)]
  · intro it it' x e
    simp [public_test.signature_loop1_loop0.body, e]
  · refine fun r h => row_of fun j => is_cast (by rw [h.1 j (by simp) j.isLt, q]; omega) ?_
    have := j.isLt
    rw [h.1 j (by simp) j.isLt, elt, scaleUp, Fin.val_ofNat, pair_val, show (256 * i.val + j.val) / 256 = i.val by omega,
      show (256 * i.val + j.val) % 256 = j.val by omega, Nat.cast_mul, Nat.cast_pow]
    rfl
include hw in
theorem target_row (i : Usize) (hi : i.val < 6) (s) : public_test.signature_loop1_loop1 ⟨0#usize, 256#usize⟩ w1 i s ⦃ r =>
    ∀ j < 256, r.val[j]! = w1.val[256 * i.val + j]! ⦄ := by
  have := usize_big
  unfold public_test.signature_loop1_loop1
  refine spec_mono (fill_loop _ (fun j w => w = w1.val[256 * i.val + j]!) _ _ s (by simp) (by simp) ?_ ?_) fun r h j hj =>
    h.1 j (by simp) hj
  · intro j it it' z _ hj e _ _
    have hj : j.val < 256 := hj
    simp only [public_test.signature_loop1_loop1.body, e, bind_tc_ok]
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step with read_slice w1 b (by omega) as ⟨u, hu⟩
    step as ⟨d, hd⟩
    rw [hd, hu, hb, ha]
  · intro it it' x e
    simp [public_test.signature_loop1_loop1.body, e]
theorem same_row (b : Bool) (u v : Poly) : public_test.signature_loop1_loop2 ⟨0#usize, 256#usize⟩ b u v ⦃ r =>
    r = true ↔ b = true ∧ ∀ j < 256, v.val[j]!.val = u.val[j]!.val ⦄ := by
  unfold public_test.signature_loop1_loop2
  refine spec_mono (all_loop _ (fun j => v.val[j]!.val = u.val[j]!.val) _ _ _ (by simp) ?_ ?_) fun r h => by simpa using h
  · intro j it it' z _ hj e
    simp only [public_test.signature_loop1_loop2.body, e, bind_tc_ok]
    step with Mldsa.read_spec v j hj as ⟨a, ha⟩
    step with Mldsa.read_spec u j hj as ⟨d, hd⟩
    rw [← ha, ← hd]
    exact ite_spec (fun _ => (spec_ok _).2 ⟨_, rfl, nofun, fun _ => by scalar_tac⟩) fun _ =>
      (spec_ok _).2 ⟨_, rfl, fun h => ⟨h, by scalar_tac⟩, fun h => h.1⟩
  · intro it it' x e
    simp [public_test.signature_loop1_loop2.body, e]
include ht hc hw in
theorem hint_rows (n : Usize) (hn : n.val = 6) (w : Array Poly 8#usize) (h0) (hy : ∀ i : Fin 6, Row w.val[i.val]! (elt y i)) :
    let r := y - scale x (scaleUp fun i => .ofNat 1024 (t1.val[i.val / 256]!).val[i.val % 256]!.val)
    let h : Vec 6 Bool := fun k => (highBits r k).val ≠ w1.val[k.val]!.val
    public_test.signature_loop1 ⟨0#usize, n⟩ t1 c w1 w h0 true ⦃ o => v2 o.1.val 6 = rows h ∧
      (o.2 = true ↔ ∀ k, (useHint (h k) (r k)).val = w1.val[k.val]!.val) ⦄ := by
  intro r h
  unfold public_test.signature_loop1
  refine index_loop _ (fun m (s : Array Poly 8#usize × Array Mldsa.Hint 8#usize × Bool) =>
    (∀ i : Fin 6, m ≤ i.val → Row s.1.val[i.val]! (elt y i)) ∧ (∀ i : Fin 6, i.val < m → (r2 s.2.1.val[i.val]!).get = elt h i) ∧
    (s.2.2 = true ↔ ∀ i : Fin 6, i.val < m → ∀ j : Fin 256, (useHint (elt h i j) (elt r i j)).val = w1.val[256 * i.val + j.val]!.val))
    _ _ _ _ (by simp) ⟨fun i _ => hy i, by simp, by simp⟩ ?_ ?_
  · rintro i it it' ⟨w, g, b⟩ hi en ⟨i1, i2, i3⟩
    dsimp only at i1 i2 i3
    have hi : i.val < 6 := by omega
    have h8 : i.val < (8#usize).val := by simp; omega
    simp only [public_test.signature_loop1.body, en, bind_tc_ok]
    step with shifted_row t1 ht i hi as ⟨s, hs⟩
    step as ⟨a, back, e1, e2⟩
    have ha : Row a (elt y ⟨i.val, hi⟩) := by
      have := i1 ⟨i.val, hi⟩ le_rfl
      rwa [getElem!_pos w.val _ (by simpa using h8), ← e1] at this
    step with Mldsa.multiply_spec c s hc.red hs.red as ⟨a1, m1, m2⟩
    step with Mldsa.sub_assign_spec a a1 ha.red m1 as ⟨a2, s1, s2⟩
    have h2 : Row a2 (elt r ⟨i.val, hi⟩) := by
      have := row_of_red s1
      have e : (rq a2).get = (rq a).get - (rq a1).get := funext fun k => by rw [s2]; exact Vector.getElem_zipWith ..
      rwa [e, m2, Fips204.ringProduct_get, ha.get, hc.get, hs.get, ← Fips204.elt_scale] at this
    step with target_row w1 hw i hi as ⟨tg, htg⟩
    step with Mldsa.read_spec (back a2) i h8 as ⟨a3, e3⟩
    rw [e2, Mldsa.set_get _ _ _ _ h8, if_pos rfl] at e3
    subst e3
    step with Mldsa.high_bits_spec .MlDsa65 a3 h2.red as ⟨a4, _, e4⟩
    step with Mldsa.differences_spec a4 tg as ⟨a5, e5⟩
    have h5 : (r2 a5).get = elt h ⟨i.val, hi⟩ := funext fun k => by
      show (r2 a5)[k.val]'k.isLt = _
      rw [e5, Vector.getElem_zipWith, e4, Vector.getElem_map, h2.at, Mldsa.ri_getElem, htg k k.isLt, high_hint]
      simp only [h, elt, pair_val, highBits_form, ne_eq, Nat.cast_inj]
    step as ⟨g1, e6⟩
    step with Mldsa.read_spec g1 i h8 as ⟨a6, e7⟩
    rw [e6, Mldsa.set_get _ _ _ _ h8, if_pos rfl] at e7
    subst e7
    step with Mldsa.read_spec (back a3) i h8 as ⟨a7, e8⟩
    rw [e2, Mldsa.set_get _ _ _ _ h8, if_pos rfl] at e8
    subst e8
    step with Mldsa.use_hints_spec .MlDsa65 a6 a7 h2.red as ⟨ht, _, e9⟩
    step with same_row as ⟨b', hb⟩
    have e10 (k : Fin 256) : ht.val[k.val]!.val = (useHint (elt h ⟨i.val, hi⟩ k) (elt r ⟨i.val, hi⟩ k)).val := by
      have := Mldsa.ri_getElem ht k k.isLt
      rw [e9, Vector.getElem_zipWith, h2.at, hint_val, show (r2 a6)[k.val]'k.isLt = _ from congrFun h5 k] at this
      exact_mod_cast this.symm
    refine ⟨_, rfl, fun k hk => ?_, fun k hk => ?_, ?_⟩
    · simp only [e2]
      rw [Mldsa.set_get _ _ _ _ h8, if_neg (by omega)]
      exact i1 k (by omega)
    · simp only [e6]
      rw [Mldsa.set_get _ _ _ _ h8]
      split_ifs with c
      · rw [show k = ⟨i.val, hi⟩ from Fin.ext c]; exact h5
      · exact i2 k (by omega)
    · rw [hb, i3]
      refine ⟨fun ⟨f1, f2⟩ k hk j => ?_, fun f => ⟨fun k hk => f k (by omega), fun j hj => ?_⟩⟩
      · by_cases c : k.val = i.val
        · obtain rfl : k = ⟨i.val, hi⟩ := Fin.ext c
          rw [← e10, f2 j j.isLt, htg j j.isLt]
        · exact f1 k (by omega) j
      · rw [e10 ⟨j, hj⟩, f ⟨i.val, hi⟩ (by simp) ⟨j, hj⟩, htg j hj]
  · rintro it it' ⟨w, g, b⟩ en ⟨_, i2, i3⟩
    simp only [public_test.signature_loop1.body, en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_, i3.trans ⟨fun f k => ?_, fun f i _ j => ?_⟩⟩
    · exact congrArg Vector.ofFn (funext fun i => Fips204.get_ext ((i2 i (by rw [hn]; exact i.isLt)).trans (get_ofFn _).symm))
    · have := f ⟨k.val / 256, split_lt k⟩ (by have := split_lt k; simp only; omega) ⟨k.val % 256, Nat.mod_lt _ (by decide)⟩
      rwa [elt_split, elt_split, Nat.div_add_mod] at this
    · rw [← pair_val, elt, elt]; exact f (finProdFinEquiv (i, j))
end Hints

theorem count_rows (n : Usize) (hn : n.val = 6) (h : Array Mldsa.Hint 8#usize) :
    public_test.signature_loop2 ⟨0#usize, n⟩ h 0#u32 ⦃ r => r.val = Fips204.weight (v2 h.val 6) ⦄ := by
  unfold public_test.signature_loop2
  refine index_loop _ (fun m (s : U32) => s.val = ∑ i ∈ range m, (r2 h.val[i]!).count true ∧ s.val ≤ 256 * m) _ _ _ _
    (by simp) (by simp) ?_ ?_
  · rintro i it it' s hi en ⟨i1, i2⟩
    simp only [public_test.signature_loop2.body, en, bind_tc_ok]
    step with Mldsa.read_spec h i (by simp; omega) as ⟨a, ha⟩
    step with Mldsa.weight_spec a as ⟨u, hu⟩
    have : u.val ≤ 256 := hu ▸ Vector.count_le_size
    step as ⟨v, hv⟩
    exact ⟨_, rfl, by rw [sum_range_succ, hv, i1, hu, ha], by omega⟩
  · rintro it it' s en ⟨i1, _⟩
    simp only [public_test.signature_loop2.body, en, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, ?_⟩
    rw [i1, hn, Fips204.weight, v2, Vector.toList_ofFn, List.map_ofFn, List.sum_ofFn, ← Fin.sum_univ_eq_sum_range]
    simp only [Function.comp]

theorem assembles : Assembles := by
  intro P p t1 ct c z w1 x hp hc z' r h
  obtain ⟨A, _, hA, eA⟩ := hp.matrix
  have n1 : public_test.N1.val = 1280 := by simp [public_test.N1]
  have n2 : public_test.N2.val = 1536 := by simp [public_test.N2]
  have om : public_test.OMEGA.val = 55 := by simp [public_test.OMEGA]
  have ak := hA.1
  have al := hA.2.1
  unfold public_test.signature
  step as ⟨ps, hps⟩
  have pk : ps.k.val = 6 := hps.k
  have pl : ps.l.val = 5 := hps.l
  have ph : ps.hash.val = 48 := hps.hash
  iterate 2 refine ite_spec (fun _ => by scalar_tac) fun _ => ?_
  iterate 4 refine ite_spec (fun _ => (spec_ok _).2 (if_neg fun ⟨_, _, _, _, _⟩ => by scalar_tac).symm) fun _ => ?_
  have ⟨l1, l2, l3, l4⟩ : 6 ≤ t1.val.length ∧ z.val.length = 1280 ∧ w1.val.length = 1536 ∧ 48 ≤ ct.val.length := by scalar_tac
  step with response_rows z l2 as ⟨zp, b, g1, g2⟩
  have sz : b = true ↔ size z' < 524288 - 196 := by
    rw [g1, Nat.lt_iff_le_pred (by decide), size_le_iff]
    exact fin_forall (n := 5 * 256) fun k => by simp only [z']; omega
  refine ite_spec (fun cb => ?_) fun cb => (spec_ok _).2 (if_neg fun f => cb (sz.2 f.2.2.2.2.1)).symm
  have small (i : Fin 5) (j : Fin 256) : (elt z' i j).natAbs < 524092 := g1.1 cb _ (finProdFinEquiv (i, j)).isLt
  have rz (i : Fin 5) : Row zp.val[i.val]! (elt (modq z') i) := row_of fun j => by
    have := small i j
    simp only [elt, z', modq, pair_val] at this ⊢
    exact g2 i j (this.trans (by decide))
  step as ⟨s, es⟩
  step as ⟨s1, back, et, eb⟩
  step with times_rows p.stock.a s s1 hA (by simp [es]) (by simpa only [es, to_slice_val] using rz) (by simp [et]) as ⟨u, g3, g4⟩
  have eu : (back u).val = u.val := by simp [eb, g3, et]
  rw [eA, ← eu] at g4
  step with hint_rows t1 c w1 l1 hc l3 ps.k pk (back u) _ g4 as ⟨h1, reached, g5, g6⟩
  step with count_rows ps.k pk h1 as ⟨count, g7⟩
  rw [g5, ← Fips204.weight_toVec, toVec_rows] at g7
  refine ite_spec (fun cr => ?_) fun cr => (spec_ok _).2 (if_neg fun f => cr (g6.2 f.2.2.2.2.2.1)).symm
  refine ite_spec (fun cc => (spec_ok _).2 (if_neg fun f => ?_).symm) fun cc => ?_
  · have : count.val ≤ 55 := g7 ▸ f.2.2.2.2.2.2
    scalar_tac
  have hw : weight h ≤ 55 := g7 ▸ (by scalar_tac : count.val ≤ 55)
  rw [if_pos ⟨l1, l2, l3, l4, sz.1 cb, g6.1 cr, hw⟩]
  step as ⟨len, hl⟩
  step with alloc.vec.from_elem_spec core.clone.CloneU8 0#u8 len rfl as ⟨sig, _, ls⟩
  step as ⟨s3, e3⟩
  step as ⟨s4, e4⟩
  simp only [Std.lift, alloc.vec.Vec.deref_mut, bind_tc_ok]
  have ez : Fips204.centre (vq s3.val 5) = rows z' := Vector.ext fun i hi => Vector.ext fun j hj => by
    rw [Fips204.centre, Vector.getElem_map, Vector.getElem_map, Mldsa.vq_getElem, e3, to_slice_val, (rz ⟨i, hi⟩).at ⟨j, hj⟩]
    have := small ⟨i, hi⟩ ⟨j, hj⟩
    exact (Fips204.modpm_cast (elt z' ⟨i, hi⟩ ⟨j, hj⟩) (by omega)).trans (rows_get z' ⟨i, hi⟩ ⟨j, hj⟩).symm
  have within : Fips204.Within (-(524288 : ℕ)) (524288 : ℕ) (Fips204.centre (vq s3.val 5)) := fun i j => by
    have := small i j
    rw [ez, rows_get]
    omega
  have eh : v2 s4.val 6 = rows h := by rw [e4, to_slice_val]; exact g5
  step with Mldsa.sig_encode_spec .MlDsa65 ct s3 s4 sig.slice ⟨by simp [e3]; decide, fun i hi => by
    rw [e3, to_slice_val]; exact (rz ⟨i, hi⟩).red⟩ (fun i j => by
      exact within i j) (by simp [e4]; decide) as ⟨ok', s6, f1, _, f3⟩
  have : ok' = true := f1.2 ⟨ls.trans hl, l4, by
    change Fips204.weight (v2 s4.val 6) ≤ 55
    rwa [eh, ← Fips204.weight_toVec, toVec_rows]⟩
  subst this
  simp only [if_true, spec_ok, Option.map_some, vec_mk_val, f3 rfl, ← ez, ← eh]
  rfl
end Refine.GyreHelped
