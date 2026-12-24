import Refine.Freshet.Proof.HoldingReads
/-! # The ballot and the share of the response -/
noncomputable section
namespace Refine.Freshet
open Aeneas Aeneas.Std Aeneas.Std.WP Result Common Rust freshet Spec Classical
open Refine.Nilas (label first field Within modQ IsMat Words WordsK)
open Refine.RangeKeys (fq Red rowsOf arrays Wide Gives A32 A64)
open Refine.RangeKeys.Spec (Vals cut zeros pack unpack lagrange points numbers)
open Refine.QuorumLock (Elem elem elemBytes Reduced AllReduced)
variable {O : Oracles} {s : Setting} {x : setting.Setting}
open Refine.RangeKeys (branch_ok branch_err residual_err vrange vext aext vidx sidx vget sget vempty zref znew zmut bytes_cut
  party_loop upto_succ list_ext! uadd umul fq_get fq_length ofFn_value)
open Refine.Mldsa (rq)

/-! ## The ballot -/

/-- The first m entries of B are those up to k. -/
def Passed (B : List ℕ) (k m : ℕ) : Prop := m ≤ B.length ∧ ∀ i < B.length, i < m ↔ B[i]! ≤ k
theorem Passed.miss {B : List ℕ} {k m : ℕ} (h : Passed B k m) (hk : k + 1 ∉ B) : Passed B (k + 1) m :=
  ⟨h.1, fun i hi => by
    have : B[i]! ≠ k + 1 := fun e => hk (e ▸ Refine.QuorumLock.get_mem hi)
    have := h.2 i hi
    omega⟩
theorem Passed.hit {B : List ℕ} {k m : ℕ} (h : Passed B k m) (hB : B.Pairwise (· < ·)) (hk : k + 1 ∈ B) :
    m < B.length ∧ B[m]! = k + 1 ∧ Passed B (k + 1) (m + 1) := by
  have up (i j : ℕ) (hij : i < j) (hj : j < B.length) : B[i]! < B[j]! := by
    rw [getElem!_pos B i (by omega), getElem!_pos B j hj]
    exact List.pairwise_iff_getElem.1 hB i j _ hj hij
  obtain ⟨a, ha, e⟩ := List.getElem_of_mem hk
  rw [← getElem!_pos B a ha] at e
  have h1 := h.2 a ha
  have h2 := h.2 m (by omega)
  have h3 := up m a
  have h4 : B[m]! = k + 1 := by
    by_cases c : a = m
    · exact c ▸ e
    · omega
  refine ⟨by omega, h4, by omega, fun i hi => ?_⟩
  have := h.2 i hi
  have := up m i
  by_cases c : i = m
  · subst c; omega
  · omega
/-- The weights for the point a. -/
theorem TableGood.weights {T : table.Table} (hT : TableGood T) {a : ℕ} (ha : a ≤ (tableOf T).s.n) :
    a < T.extend.val.length ∧ Red (T.extend.val[a]!).val ∧ (T.extend.val[a]!).val.length ≤ (tableOf T).s.t ∧
      ((T.extend.val[a]!).val = [] ↔ a ∈ (tableOf T).base) ∧
      (a ∉ (tableOf T).base → fq (T.extend.val[a]!).val = lagrange (points (tableOf T).base) a) := by
  have hl : T.extend.val.length = (tableOf T).s.n + 1 := by simpa [rowsOf, tableOf] using congrArg List.length hT.extend
  have e := Refine.RangeKeys.rowsOf_row T.extend.val a
  rw [hT.extend, Refine.RangeKeys.range_map_get _ (show a < T.setting.n.val + 1 from Nat.lt_succ_of_le ha)] at e
  have e' := congrArg List.length e
  have z := hT.setting.ok.sizes
  have hb := hT.ok.2.2.1
  rw [fq_length] at e'
  refine ⟨by omega, hT.red _ (Refine.QuorumLock.get_mem (by omega)), ?_⟩
  rw [← List.length_eq_zero_iff]
  split_ifs at e e' with c
  · exact ⟨e' ▸ Nat.zero_le _, iff_of_true e'.symm c, fun h => (h c).elim⟩
  · simp only [Refine.RangeKeys.lagrange_len, points, List.length_map] at e'
    exact ⟨by omega, by simp only [c, iff_false]; omega, fun _ => e.symm⟩

section
variable [Lock]
theorem ballot_loop_spec [X : Ext] (hX : Runs X O) {T : table.Table} (hT : TableGood T) (e : Usize) (l : U8) (dig : A64)
    (column : Slice Elem) (me : U8) (sp : Std.Array U8 16#usize) (out : alloc.vec.Vec U8) (he : e.val = (tableOf T).s.n + 1)
    (hc : AllReduced column.val (tableOf T).s.t) (ho : out.val.length ≤ 2000) :
    holding.Holding.ballot_loop ⟨1#usize, e⟩ T.extend l dig column me sp out 0#usize ⦃ r => r.val.length ≤ 4000 ∧
      bytes r.val = bytes out.val ++ (tableOf T).s.parties.flatMap fun j =>
        tag O (bytes dig.val) l.val (bytes sp.val) me.val j ((tableOf T).across (elems column.val) j) ⦄ := by
  have big := usize_big
  have hn := hT.setting.ok.2
  obtain ⟨-, hB, hb, -⟩ := hT.ok
  unfold holding.Holding.ballot_loop
  refine party_loop _ (fun k (y : alloc.vec.Vec U8 × Usize) => Passed (tableOf T).base k y.2.val ∧
    y.1.val.length = out.val.length + 10 * k ∧ bytes y.1.val = bytes out.val ++ (List.range' 1 k).flatMap fun j =>
      tag O (bytes dig.val) l.val (bytes sp.val) me.val j ((tableOf T).across (elems column.val) j)) _ _ e _ he
    ⟨⟨by simp, fun i hi => ?_⟩, rfl, by simp⟩ ?_ ?_
  · have := (hB.2 _ (Refine.QuorumLock.get_mem hi)).1
    show i < 0 ↔ _ ≤ 0
    omega
  · rintro j k it it' ⟨v, m⟩ hj hk e' ⟨h1, h2, h3⟩
    dsimp only at h1 h2 h3
    obtain ⟨w1, w2, w3, w4, w5⟩ := hT.weights (a := k + 1) hk
    unfold holding.Holding.ballot_loop.body
    simp only [e', bind_tc_ok, uncurry_apply_pair, vget T.extend hj w1, vempty, decide_eq_true_eq, lift]
    step with carry_spec column _ hc.2 (by rw [deref_val]; exact w2) (by rw [deref_val, hc.1]; exact w3) as ⟨a, a1, a2⟩
    apply spec_bind (Pₘ := fun y : Usize × Elem => Passed (tableOf T).base (k + 1) y.1.val ∧ Reduced y.2 ∧
      elem U y.2 = (tableOf T).across (elems column.val) (k + 1))
    · by_cases c : k + 1 ∈ (tableOf T).base
      · obtain ⟨p1, p2, p3⟩ := h1.hit hB.1 c
        have hm : m.val < column.val.length := by rw [hc.1]; omega
        rw [if_pos (w4.2 c), sget column rfl hm, bind_tc_ok]
        step as ⟨m', hm'⟩
        refine ⟨hm' ▸ p3, hc.2 _ (Refine.QuorumLock.get_mem hm), ?_⟩
        rw [Table.across, ← p2, carry_at _ hB hT.setting.ok p1, elems_get _ hm]
      · rw [if_neg (fun e => c (w4.1 e))]
        exact (spec_ok _).2 ⟨h1.miss c, a1, by rw [a2, deref_val, w5 c]; rfl⟩
    rintro ⟨m', b⟩ ⟨b1, b2, b3⟩
    dsimp only at b1 b2 b3
    simp only [uncurry_apply_pair]
    step with label_tag_spec hX dig l sp.to_slice me _ b (by simp) b2 as ⟨t, ht⟩
    step with aext 10 v t (by omega) as ⟨v', v1, v2⟩
    step
    refine ⟨_, rfl, b1, by dsimp only; omega, ?_⟩
    rw [v1, h3, upto_succ, List.flatMap_append, List.flatMap_singleton, ht, b3, to_slice_val, List.append_assoc,
      show (UScalar.cast .U8 j).val = k + 1 by scalar_tac]
  · rintro it it' ⟨v, m⟩ e' ⟨-, h2, h3⟩
    unfold holding.Holding.ballot_loop.body
    simp only [e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by dsimp only at h2; omega, h3⟩
theorem ballot_spec [X : Ext] (hX : Runs X O) (hw : Wide) {T : table.Table} (hT : TableGood T) {h : holding.Holding}
    (hh : HoldingGood (tableOf T) h) (l : U8) (dig : A64) (row column : Slice Elem) (hr : AllReduced row.val ((tableOf T).s.f + 1))
    (hc : AllReduced column.val (tableOf T).s.t) : h.ballot T l dig row column ⦃ r key => r.val.length ≤ 4000 ∧
      bytes r.val = (holdingOf h).ballot O (tableOf T) l.val (bytes dig.val) (elems row.val) (elems column.val) ∧
      Reduced key ∧ elem U key = (tableOf T).across (elems column.val) 0 ⦄ := by
  have big := usize_big
  have z := hT.setting.ok.sizes
  have hn := hT.setting.n
  have hme := hh.me.2
  obtain ⟨w1, w2, w3, -, w5⟩ := hT.weights (a := 0) (by omega)
  have hl : 97 ≤ h.bytes.val.val.length := by rw [hh.length, Table.recordAt]; omega
  unfold holding.Holding.ballot
  simp only [lift, bind_tc_ok, vget T.extend (i := 0#usize) (k := 0) rfl w1, zref, head_eq]
  step with carry_spec column _ hc.2 (by rw [deref_val]; exact w2) (by rw [deref_val, hc.1]; exact w3) as ⟨a, a1, a2⟩
  rw [deref_val, w5 fun c => by have := (hT.ok.2.1.2 _ c).1; omega] at a2
  apply spec_bind (vrange h.bytes.val 65#usize 97#usize 32 rfl hl)
  rintro seed ⟨s1, s2⟩
  step with label_spice_spec hX hw seed l dig (by simp [Short, s2]) as ⟨sp, hsp⟩
  step with second_len_spec hT.setting as ⟨room, _⟩
  step with label_check_spec hX dig l _ a a1 as ⟨v0, h1, l1⟩
  apply spec_bind (extend_spec _ _ (by rw [with_capacity_val, deref_val, List.length_nil]; omega)); intro v h0
  rw [with_capacity_val, deref_val, List.nil_append] at h0
  rw [← h0] at h1 l1
  apply spec_bind (wipe_bytes v0); intro _ _
  step with aext 16 v sp (by omega) as ⟨v2, h2, l2⟩
  step with put_elements_spec v2 row hr.2 (by rw [hr.1]; omega) as ⟨v3, h3, l3⟩
  rw [hr.1] at l3
  step as ⟨e, he⟩
  step with ballot_loop_spec hX hT e l dig column _ sp v3 (by omega) hc (by omega) as ⟨r, r1, r2⟩
  refine ⟨r1, ?_, a1, a2⟩
  rw [r2, h3, h2, h1, hsp, a2, s1, bytes_cut, show (UScalar.cast .U8 h.me).val = h.me.val by scalar_tac]
  rfl
end

/-! ## The share of the response -/

theorem shareAt_pair (b : Bytes) (a n : ℕ) (g : Fin n) (k : Fin 256) (h : a + 736 * g.val ≤ b.length) :
    shareAt b a n (finProdFinEquiv (g, k)) = (polyAt b (a + 736 * g.val))[k] := by
  simp only [shareAt, polyAt, Fin.getElem_fin, Vector.getElem_ofFn, finProdFinEquiv_apply_val, field]
  rw [← List.drop_drop, (Refine.Nilas.number_split (b.drop a) (k := 736 * g.val) (by rw [List.length_drop]; omega)).2,
    Nat.div_div_eq_div_mul, show 256 ^ (736 * g.val) = (2 ^ 8) ^ (736 * g.val) from rfl, ← pow_mul, ← pow_add]
  congr 4
  ring
theorem scale_pair {n : ℕ} (c : Words) (c' : Fin 256 → ℤ) (he : ∀ k : Fin 256, ((c.val[k.val]!).val : Fq) = c' k) (v : Vec n Fq)
    (g : Fin n) (p : Fips204.Rq) (hp : ∀ k, v (finProdFinEquiv (g, k)) = p[k]) (j : Fin 256) :
    scale c' v (finProdFinEquiv (g, j)) = (Fips204.intt (Fips204.multiplyNTT (Fips204.ntt (rq c)) (Fips204.ntt p)))[j] := by
  rw [Fips204.intt_multiply]
  simp only [scale, ringMul, Refine.Flurry.div_pair, Refine.Flurry.mod_pair, Fips204.ringProduct, Fin.getElem_fin,
    Vector.getElem_ofFn, ← he, hp]
  refine Finset.sum_congr rfl fun e _ => ?_
  simp [rq]

theorem respond_inner (y : Slice U32) (i : Usize) (p : Words) (hi : 256 * i.val + 256 ≤ y.val.length) (hy : Red y.val)
    (hp : Refine.Mldsa.Red p) : holding.Holding.respond_loop0_loop0 ⟨0#usize, 256#usize⟩ y i p ⦃ r => Red r.val ∧
      r.val.length = y.val.length ∧ ∀ k, ((r.val[k]!).val : Fq) = (y.val[k]!).val +
        if 256 * i.val ≤ k ∧ k < 256 * i.val + 256 then ((p.val[k - 256 * i.val]!).val : Fq) else 0 ⦄ := by
  have big := y.property
  unfold holding.Holding.respond_loop0_loop0
  refine index_loop _ (fun j (r : Slice U32) => Red r.val ∧ r.val.length = y.val.length ∧ ∀ k, ((r.val[k]!).val : Fq) =
    (y.val[k]!).val + if 256 * i.val ≤ k ∧ k < 256 * i.val + j then ((p.val[k - 256 * i.val]!).val : Fq) else 0) _ _ _ _ (by simp)
    ⟨hy, rfl, fun k => by rw [if_neg (by simp), add_zero]⟩ ?_ ?_
  · rintro j it it' r hj e ⟨r1, r2, r3⟩
    have hj' : j.val < 256 := hj
    unfold holding.Holding.respond_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with sidx r i2 (by omega) as ⟨a, ha⟩
    step as ⟨b, hb⟩
    have hb' : b = p.val[j.val]! := by rw [hb, getElem!_pos p.val j.val (by simpa using hj')]
    step with Refine.RangeKeys.add_q a b (ha ▸ r1.get _) (hb' ▸ hp _ hj') as ⟨c, c1, c2⟩
    step as ⟨i6, h6⟩
    step as ⟨i7, h7⟩
    step as ⟨s, hs⟩
    have hs' : s.val = r.val.set i7.val c := by simp [hs]
    refine ⟨_, rfl, hs' ▸ r1.set _ c1, by simp [hs', r2], fun k => ?_⟩
    rw [hs']
    by_cases ck : k = i7.val
    · rw [ck, getElem!_pos _ _ (by simp; omega), List.getElem_set_self, c2, ha, hb', r3, if_neg (by omega), if_pos (by omega),
        show i7.val = i2.val by omega, show i2.val - 256 * i.val = j.val by omega, add_zero]
    · have : (r.val.set i7.val c)[k]! = r.val[k]! := by
        simp [List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm ck)]
      rw [this, r3]
      exact congrArg _ (if_congr (by omega) rfl rfl)
  · rintro it it' r e h
    unfold holding.Holding.respond_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

theorem respond_spec {T : table.Table} (hT : TableGood T) {h : holding.Holding} (hh : HoldingGood (tableOf T) h) (p : Usize)
    (hp : p.val < T.terms.views.val) (c : Words) (c' : Fin 256 → ℤ) (hc : ∀ k, (Refine.Nilas.coeffs c k : ℤ) = c' k % q)
    (y : Slice U32) (hy : Red y.val) (hl : y.val.length = (tableOf T).s.width) (out : alloc.vec.Vec U8) (ho : out.val.length ≤ 4000) :
    h.respond T p c y out ⦃ _ r => bytes r.val = bytes out.val ++ pack (List.ofFn fun i => (fq y.val)[i.val]! +
      ((holdingOf h).nonceShare (tableOf T) p.val + scale c' ((holdingOf h).keyShare (tableOf T) p.val)) i) ⦄ := by
  have big := usize_big
  obtain ⟨z1, z2⟩ := hT.records hp
  obtain ⟨-, -, z3, -, -, z4, -, z5⟩ := hT.sizes
  replace z5 := z5 _ hp
  have z := hT.setting.ok.sizes
  have hg := hT.setting.groups
  have hb := hh.length
  have hr := hh.records
  have hP := poly_len
  have y0 : (tableOf T).recordAt (p.val + 1) = (tableOf T).recordAt 0 + (tableOf T).s.recordLen * (p.val + 1) := by
    simp [Table.recordAt]
  have y1 : (tableOf T).s.shareLen ≤ (tableOf T).s.recordLen * (p.val + 1) :=
    (Nat.le_add_left _ _).trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))
  have y2 : (tableOf T).s.groups * (p.val / T.terms.span.val) + (tableOf T).s.groups ≤
      (tableOf T).s.groups * (tableOf T).terms.count := Nat.mul_le_mul_left _ (Nat.succ_le_of_lt z5)
  have y3 : (tableOf T).recordAt 0 = 97 + 736 * ((tableOf T).s.groups * (tableOf T).terms.count) := by
    simp [Table.recordAt, Setting.shareLen, mul_assoc]
  have y4 : (tableOf T).s.shareLen = 736 * (tableOf T).s.groups := rfl
  have y5 : (tableOf T).s.width = 256 * (tableOf T).s.groups := rfl
  have c1 : Refine.Mldsa.Red c := fun k hk => by
    have := hc ⟨k, hk⟩
    have := Int.emod_lt_of_pos (c' ⟨k, hk⟩) (b := q) (by decide)
    simp only [Refine.Nilas.coeffs] at *
    omega
  have c2 (k : Fin 256) : ((c.val[k.val]!).val : Fq) = c' k := by
    rw [← ZMod.intCast_mod, ← hc, Int.cast_natCast]; rfl
  unfold holding.Holding.respond holding.Holding.respond_loop0
  step with record_len_spec hT.setting as ⟨i, hi⟩
  step as ⟨i1, h1⟩
  step with umul i i1 (by rw [hi, h1]; omega) as ⟨i2, h2⟩
  rw [hi, h1] at h2
  step with uadd h.records i2 (by omega) as ⟨i3, h3⟩
  step with share_len_spec hT.setting as ⟨i4, h4⟩
  step as ⟨a, ha⟩
  step with Refine.Mldsa.ntt_spec c c1 as ⟨hat, t1, t2⟩
  generalize hz : (holdingOf h).nonceShare (tableOf T) p.val + scale c' ((holdingOf h).keyShare (tableOf T) p.val) = Z
  apply spec_bind (index_loop _ (fun g (r : Slice U32) => Red r.val ∧ r.val.length = y.val.length ∧ ∀ k, ((r.val[k]!).val : Fq) =
    (y.val[k]!).val + if k < 256 * g then (List.ofFn Z)[k]! else 0) (fun r => Red r.val ∧ r.val.length = y.val.length ∧
      fq r.val = List.ofFn fun i => (fq y.val)[i.val]! + Z i) _ _ _ (by simp) ⟨hy, rfl, fun k => by rw [if_neg (by simp), add_zero]⟩ ?_ ?_)
  · rintro r ⟨r1, r2, r3⟩
    step with put_share_spec out r r1 (by omega) (by omega) as ⟨v, hv, _⟩
    rw [hv, r3]
  · rintro g it it' r hi e ⟨r1, r2, r3⟩
    rw [hg] at hi
    unfold holding.Holding.respond_loop0.body
    simp only [e, bind_tc_ok, uncurry_apply_pair, zref]
    step as ⟨j1, e1⟩
    step with umul T.setting.groups j1 (by rw [hg, e1]; omega) as ⟨j2, e2⟩
    rw [hg, e1] at e2
    step with uadd j2 g (by omega) as ⟨j3, e3⟩
    have hk : j3.val < h.keys.val.val.length := by rw [hh.count]; omega
    step as ⟨u, hu⟩
    obtain ⟨u1, u2⟩ := hh.keys j3.val u (by rw [hu, getElem!_pos h.keys.val.val j3.val hk, List.getElem?_eq_getElem hk])
    step with Refine.Mldsa.multiply_out_spec hat u t1 u1 as ⟨m, m1, m2⟩
    step with umul setting.POLY_LEN g (by rw [hP]; omega) as ⟨j4, e4⟩
    rw [hP] at e4
    step with uadd a j4 (by omega) as ⟨j5, e5⟩
    step with poly_at_spec h.bytes.val.deref j5 (by rw [deref_val]; omega) as ⟨n, n1, n2⟩
    step with Refine.Mldsa.add_assign_spec m n m1 n1 as ⟨w, w1, w2⟩
    step with respond_inner r g w (by omega) r1 w1 as ⟨r', s1, s2, s3⟩
    step
    step
    refine ⟨_, rfl, s1, s2.trans r2, fun k => ?_⟩
    rw [s3, r3]
    by_cases d1 : k < 256 * g.val
    · rw [if_pos d1, if_neg (by omega), if_pos (by omega), add_zero]
    by_cases d2 : k < 256 * g.val + 256
    swap
    · rw [if_neg d1, if_neg (by omega), if_neg (by omega), add_zero]
    obtain ⟨j, rfl⟩ : ∃ j, k = 256 * g.val + j := ⟨k - 256 * g.val, by omega⟩
    have hj : j < 256 := by omega
    have ek : (⟨256 * g.val + j, by omega⟩ : Fin ((tableOf T).s.groups * 256)) = finProdFinEquiv (⟨g.val, hi⟩, ⟨j, hj⟩) :=
      Fin.ext (by rw [finProdFinEquiv_apply_val]; show 256 * g.val + j = j + 256 * g.val; omega)
    have hb' : (holdingOf h).bytes.length = h.bytes.val.val.length := bytes_length _
    rw [if_neg d1, if_pos (by omega), if_pos (by omega), add_zero, Nat.add_sub_cancel_left, ofFn_value _ (by omega), ek, ← hz,
      Pi.add_apply, Holding.nonceShare, shareAt_pair _ _ _ _ _ (by dsimp only; omega),
      scale_pair c c' c2 _ _ (polyAt (holdingOf h).bytes (97 + 736 * j3.val)) fun k => ?_]
    · have := congrArg (·[j]) w2
      simp only [rq, Vector.getElem_ofFn, Vector.getElem_zipWith] at this
      rw [deref_val] at n2
      rw [this, ← t2, show (tableOf T).recordAt (p.val + 1) - (tableOf T).s.shareLen + 736 * g.val = j5.val by omega,
        show polyAt (holdingOf h).bytes j5.val = rq n from n2.symm,
        show Fips204.ntt (polyAt (holdingOf h).bytes (97 + 736 * j3.val)) = rq u from u2.symm, ← m2]
      simp only [rq, Fin.getElem_fin, Vector.getElem_ofFn, add_comm]
    · have y6 : (tableOf T).s.shareLen * (p.val / (tableOf T).terms.span) = 736 * j2.val := by rw [y4, e2, mul_assoc]; rfl
      rw [Holding.keyShare, shareAt_pair _ _ _ _ _ (by dsimp only; omega), y6, e3, mul_add, add_assoc]
  · rintro it it' r e ⟨r1, r2, r3⟩
    unfold holding.Holding.respond_loop0.body
    simp only [e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, r1, r2, list_ext! (by rw [fq_length, List.length_ofFn]; omega) fun k hk => ?_⟩
    have hk' : k < (tableOf T).s.groups * 256 := by rw [fq_length] at hk; omega
    rw [fq_get, r3, if_pos (by omega), ofFn_value _ hk', ofFn_value _ hk', fq_get]

end Refine.Freshet
