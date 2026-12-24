import Refine.GlazeProof.Proof.Weights
/-! # The two relations of the IOP -/
noncomputable section
namespace Refine.Glaze.Argument
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_proof Finset Classical
open Common (Bytes)
open Fips204.Keccak (encodeString leftEncode)
open Mldsa (Took Gives cshakeHead)

/-- What the IOP reads at one point. -/
structure AtIs (a : lppc.AtPoint) (L : Level) (x : F) (row m1 m2 : ℕ → F) : Prop where
  (e : Canon a.e ∧ fp a.e = x) (rows : Holds a.rows.val ((List.range 146).map row))
  (m1 : Holds a.m1.val ((List.range L.reps).map m1)) (m2 : Holds a.m2.val ((List.range L.reps).map m2))

theorem target_spec (sys : lppc.System) (s : Input) (hs : SystemIs sys s) (g : Slice field.Fp) (γ : List F) (hγ : Holds g.val γ)
    (lγ : γ.length = 762) :
    lppc.System.target sys g ⦃ r => Canon r ∧ fp r = combine (γ.drop 103) ((globals s).map (·.target)) ⦄ := by
  have big := @usize_big
  obtain ⟨l1, l2⟩ := hs.lengths
  have lg : g.val.length = 762 := hγ.length.trans lγ
  have lG := globals_length s
  unfold lppc.System.target lppc.System.target_loop
  refine index_loop _ (fun j (r : field.Fp) => Canon r ∧ fp r = ∑ i ∈ range j, γ.getD (103 + i) 0 * ((globals s).map (·.target)).getD i 0)
    _ _ _ _ (by simp) ⟨zero_canon, by simp [zero_fp]⟩ ?_ ?_
  · rintro j it it' r hj en ⟨h1, h2⟩
    have hj : j.val < 659 := by rw [← l2]; simpa using hj
    simp only [lppc.System.target_loop.body, en, bind_tc_ok]
    step as ⟨i, hi⟩
    rw [vec_len_val, l1] at hi
    step as ⟨w, hw⟩
    have cw : Canon w := hw ▸ hγ.canon (by omega)
    have vw : fp w = γ.getD (103 + j.val) 0 := by rw [hw, hγ.get, hi]
    step as ⟨G, hG⟩
    obtain ⟨inside, -, tg, -⟩ := hG ▸ hs.global_at j.val (by omega)
    have ct := inside.target
    step as ⟨f1, c1, e1⟩
    step as ⟨f2, c2, e2⟩
    refine ⟨_, rfl, c2, ?_⟩
    rw [e2, e1, h2, vw, tg, sum_range_succ, List.getD_eq_getElem (List.map _ _) _ (by simpa [lG] using hj), List.getElem_map]
  · rintro it it' r en ⟨h1, h2⟩
    simp only [lppc.System.target_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    rw [h2, vec_len_val, l2, combine_range _ _ 659 (by simp [lγ]) (by simp [lG])]
    refine sum_congr rfl fun i _ => ?_
    simp only [List.getD_eq_getElem?_getD, List.getElem?_drop]

theorem parallel_at_spec (sys : lppc.System) (c : lppc.Parallel) (f : (ℕ → F) → F) (h : ParallelIs c f) (p : Slice field.Fp)
    (row : ℕ → F) (hp : Holds p.val ((List.range 146).map row)) :
    lppc.System.parallel_at sys c p ⦃ r => Canon r ∧ fp r = f row ⦄ := by
  have lp : p.val.length = 146 := by simpa using hp.length
  have get : ∀ i (hi : i < p.val.length), Canon p.val[i] ∧ fp p.val[i] = row i := fun i hi =>
    ⟨hp.canon hi, by rw [hp.get, getD_range_map _ _ _ _ (by omega)]⟩
  have c1 := one_canon
  unfold lppc.System.parallel_at
  cases c with
  | Digit r =>
    obtain ⟨h1, rfl⟩ := h
    dsimp only
    step as ⟨x, hx⟩
    obtain ⟨cx, vx⟩ := hx ▸ get r.val (by omega)
    unfold lppc.digit_poly
    step*
    refine ⟨‹_›, ?_⟩
    simp only [*, isDigit]
    simp
    ring
  | Bit r =>
    obtain ⟨h1, rfl⟩ := h
    dsimp only
    step as ⟨x, hx⟩
    obtain ⟨cx, vx⟩ := hx ▸ get r.val (by omega)
    step as ⟨y, hy⟩
    obtain ⟨cy, vy⟩ := hy ▸ get r.val (by omega)
    step as ⟨z, cz, hz⟩
    step as ⟨u, cu, hu⟩
    exact ⟨cu, by rw [hu, hz, vx, vy, one_fp]⟩
  | Off a b =>
    obtain ⟨h1, h2, rfl⟩ := h
    dsimp only
    step as ⟨x, hx⟩
    obtain ⟨cx, vx⟩ := hx ▸ get a.val (by omega)
    step as ⟨y, hy⟩
    obtain ⟨cy, vy⟩ := hy ▸ get b.val (by omega)
    step as ⟨z, cz, hz⟩
    step as ⟨u, cu, hu⟩
    exact ⟨cu, by rw [hu, hz, vx, vy, one_fp]⟩

theorem parallel_sum_spec (sys : lppc.System) (s : Input) (hs : SystemIs sys s) (g : Slice field.Fp) (γ : List F) (hγ : Holds g.val γ)
    (lγ : γ.length = 762) (p : Slice field.Fp) (row : ℕ → F) (hp : Holds p.val ((List.range 146).map row)) :
    lppc.System.parallel_sum sys g p ⦃ r => Canon r ∧ fp r = combine γ (parallels.map (· row)) ⦄ := by
  obtain ⟨l1, l2⟩ := hs.lengths
  have lg : g.val.length = 762 := hγ.length.trans lγ
  have lP := parallels_length
  unfold lppc.System.parallel_sum lppc.System.parallel_sum_loop
  refine index_loop _ (fun j (r : field.Fp) => Canon r ∧ fp r = ∑ i ∈ range j, γ.getD i 0 * (parallels.map (· row)).getD i 0)
    _ _ _ _ (by simp) ⟨zero_canon, by simp [zero_fp]⟩ ?_ ?_
  · rintro j it it' r hj en ⟨h1, h2⟩
    have hj : j.val < 103 := by rw [← l1]; simpa using hj
    simp only [lppc.System.parallel_sum_loop.body, en, bind_tc_ok]
    step as ⟨w, hw⟩
    have cw : Canon w := hw ▸ hγ.canon (by omega)
    have vw : fp w = γ.getD j.val 0 := by rw [hw, hγ.get]
    step as ⟨c, hc⟩
    have hc' : ParallelIs c (parallels[j.val]'(by omega)) := hc ▸ List.Forall₂.get hs.parallel (by omega) (by omega)
    step with parallel_at_spec sys c _ hc' p row hp as ⟨f, cf, vf⟩
    step as ⟨f1, c1, e1⟩
    step as ⟨f2, c2, e2⟩
    refine ⟨_, rfl, c2, ?_⟩
    rw [e2, e1, h2, vw, vf, sum_range_succ, List.getD_eq_getElem (List.map _ _) _ (by simpa [lP] using hj), List.getElem_map]
  · rintro it it' r en ⟨h1, h2⟩
    simp only [lppc.System.parallel_sum_loop.body, en, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, h1, ?_⟩
    rw [h2, vec_len_val, l1, combine_range _ _ 103 (by simp [lγ]) (by simp [lP])]

theorem global_sum_spec (sys : lppc.System) (s : Input) (hs : SystemIs sys s) (lin quad : Slice Fps) (f f' : ℕ → ℕ → F)
    (h1 : Grid lin.val 146 f) (h2 : Grid quad.val sys.pairs.val.length f') (lw p : Slice field.Fp) (wt row : ℕ → F)
    (hw : Holds lw.val ((List.range 16).map wt)) (hp : Holds p.val ((List.range 146).map row)) :
    lppc.System.global_sum sys lin quad lw p ⦃ r => Canon r ∧
      fp r = weigh 146 f wt row + weigh sys.pairs.val.length f' wt (pairValue sys.pairs.val row) ⦄ := by
  have lp : p.val.length = 146 := by simpa using hp.length
  have ll : lw.val.length = 16 := by simpa using hw.length
  have get : ∀ i (hi : i < p.val.length), Canon p.val[i] ∧ fp p.val[i] = row i := fun i hi =>
    ⟨hp.canon hi, by rw [hp.get, getD_range_map _ _ _ _ (by omega)]⟩
  have e16 := hs.s16
  have dot : ∀ (v : Fps) (y : ℕ → F), Holds v.val ((List.range 16).map y) →
      poly.dot (alloc.vec.Vec.deref v) lw sys.s ⦃ r => Canon r ∧ fp r = ∑ c ∈ range 16, y c * wt c ⦄ := fun v y hv => by
    have lv : v.val.length = 16 := by simpa using hv.length
    refine spec_mono (dot_spec _ lw sys.s _ _ (Holds.deref hv) hw (by simp [lv, e16]) (by simp [ll, e16])) fun r hr => ⟨hr.1, ?_⟩
    rw [hr.2, e16]
    exact sum_congr rfl fun c hc => by rw [getD_range_map _ _ _ _ (mem_range.1 hc), getD_range_map _ _ _ _ (mem_range.1 hc)]
  unfold lppc.System.global_sum
  have first : lppc.System.global_sum_loop0 ⟨0#usize, sys.rows⟩ sys.s lin lw p field.Fp.ZERO ⦃ r => Canon r ∧ fp r = weigh 146 f wt row ⦄ := by
    unfold lppc.System.global_sum_loop0
    refine index_loop _ (fun j (r : field.Fp) => Canon r ∧ fp r = weigh j f wt row) _ _ _ _ (by simp)
      ⟨zero_canon, by simp [zero_fp, weigh]⟩ ?_ ?_
    · rintro j it it' r hj en ⟨k1, k2⟩
      rw [hs.rows] at hj
      have l1 := h1.1
      simp only [lppc.System.global_sum_loop0.body, en, bind_tc_ok]
      step as ⟨v, hv⟩
      step with dot v _ (hv ▸ h1.2 _ (by omega)) as ⟨d, cd, vd⟩
      step as ⟨x, hx⟩
      obtain ⟨cx, vx⟩ := hx ▸ get j.val (by omega)
      step as ⟨f1, c1, e1⟩
      step as ⟨f2, c2, e2⟩
      refine ⟨_, rfl, c2, ?_⟩
      rw [e2, e1, k2, vd, vx, weigh, weigh, sum_range_succ (n := j.val)]
    · rintro it it' r en ⟨k1, k2⟩
      simp only [lppc.System.global_sum_loop0.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, k1, hs.rows ▸ k2⟩
  step with first as ⟨gl, cg, vg⟩
  unfold lppc.System.global_sum_loop1
  refine index_loop _ (fun j (r : field.Fp) => Canon r ∧ fp r = weigh 146 f wt row + weigh j f' wt (pairValue sys.pairs.val row))
    _ _ _ _ (by simp) ⟨cg, by simp [vg, weigh]⟩ ?_ ?_
  · rintro j it it' r hj en ⟨k1, k2⟩
    rw [vec_len_val] at hj
    have l1 := h2.1
    simp only [lppc.System.global_sum_loop1.body, en, bind_tc_ok]
    step as ⟨a, b, hab⟩
    obtain ⟨b1, b2⟩ := hs.inside _ (hab ▸ List.getElem_mem hj)
    dsimp only at b1 b2
    step as ⟨v, hv⟩
    step with dot v _ (hv ▸ h2.2 _ (by omega)) as ⟨d, cd, vd⟩
    step as ⟨x, hx⟩
    obtain ⟨cx, vx⟩ := hx ▸ get a.val (by omega)
    step as ⟨f1, c1, e1⟩
    step as ⟨y, hy⟩
    obtain ⟨cy, vy⟩ := hy ▸ get b.val (by omega)
    step as ⟨f2, c2, e2⟩
    step as ⟨f3, c3, e3⟩
    refine ⟨_, rfl, c3, ?_⟩
    rw [e3, e2, e1, k2, vd, vx, vy, weigh, weigh, weigh, sum_range_succ (n := j.val), pairValue, List.getElem?_eq_getElem hj, ← hab]
    ring
  · rintro it it' r en ⟨k1, k2⟩
    simp only [lppc.System.global_sum_loop1.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, k1, vec_len_val sys.pairs ▸ k2⟩

theorem constant_spec (L : Level) (fr : lppc.Frame) (hf : FrameIs fr L) (t : field.Fp) (ct : Canon t) (q : Slice field.Fp)
    (Q : List F) (hq : Holds q.val Q) : lppc.constant fr t q ⦃ r => Canon r ∧
      fp r = (fp t - ∑ h ∈ range 16, eval Q (h + 1 : ℕ) * (h + 1 : ℕ)) / 16 ⦄ := by
  have hp := hf.omega.points
  have lp : fr.omega.points.val.length = 16 := by simpa using hp.length
  unfold lppc.constant
  have first : lppc.constant_loop ⟨0#usize, fr.s⟩ fr.omega q field.Fp.ZERO ⦃ r => Canon r ∧
      fp r = ∑ h ∈ range 16, eval Q (h + 1 : ℕ) * (h + 1 : ℕ) ⦄ := by
    unfold lppc.constant_loop
    refine index_loop _ (fun j (r : field.Fp) => Canon r ∧ fp r = ∑ h ∈ range j, eval Q (h + 1 : ℕ) * (h + 1 : ℕ)) _ _ _ _ (by simp)
      ⟨zero_canon, by simp [zero_fp]⟩ ?_ ?_
    · rintro j it it' r hj en ⟨k1, k2⟩
      rw [hf.s] at hj
      simp only [lppc.constant_loop.body, en, bind_tc_ok]
      step as ⟨w, hw⟩
      have cw : Canon w := hw ▸ hp.canon (by omega)
      have vw : fp w = (j.val + 1 : ℕ) := by rw [hw, hp.get, getD_range_map _ _ _ _ hj]
      step with eval_spec q w Q hq cw as ⟨f, cf, vf⟩
      step as ⟨f1, c1, e1⟩
      step as ⟨f2, c2, e2⟩
      refine ⟨_, rfl, c2, ?_⟩
      rw [e2, e1, k2, vf, vw, sum_range_succ]
    · rintro it it' r en ⟨k1, k2⟩
      simp only [lppc.constant_loop.body, en, bind_tc_ok]
      exact (spec_ok _).2 ⟨_, rfl, k1, hf.s ▸ k2⟩
  step with first as ⟨sum, cs, vs⟩
  step as ⟨f, cf, vf⟩
  step as ⟨i, hi⟩
  step as ⟨f1, c1, e1⟩
  step as ⟨f2, c2, e2⟩
  step as ⟨r, cr, vr⟩
  refine ⟨cr, ?_⟩
  rw [vr, vf, vs, e2, e1, hi, usize_cast_u64, hf.s, div_eq_mul_inv, Nat.cast_ofNat]

theorem far_off {x : F} (h : 2 ^ 20 ≤ x.val) (j : ℕ) (hj : j < 4096) : x ≠ (j + 1 : ℕ) := by
  rintro rfl
  rw [ZMod.val_natCast, Nat.mod_eq_of_lt (by rw [P_eq]; omega)] at h
  omega
theorem Points.far {L : Level} {e : List F} (h : Points L e) {i : ℕ} (hi : i < L.points) : 2 ^ 20 ≤ (e.getD i 0).val := by
  rw [List.getD_eq_getElem _ _ (h.1 ▸ hi)]; exact h.2.2 _ (List.getElem_mem _)

theorem repetition_spec (L : Level) (s : Input) (sys : lppc.System) (hs : SystemIs sys s) (fr : lppc.Frame)
    (hf : FrameIs fr L) (g q1 q2 : Slice field.Fp) (γ Q1 Q2 : List F) (hγ : Holds g.val γ) (lγ : γ.length = 762)
    (h1 : Holds q1.val Q1) (h2 : Holds q2.val Q2)
    (a : Slice lppc.AtPoint) (e : List F) (he : Points L e) (row m1 m2 : ℕ → ℕ → F) (la : a.length = L.points)
    (ha : ∀ i (h : i < a.val.length), AtIs a.val[i] L (e.getD i 0) (row i) (m1 i) (m2 i)) (k : Usize) (hk : k.val < L.reps) :
    lppc.repetition sys fr g q1 q2 a k ⦃ b => b = true ↔ ∀ i < L.points,
      Relations s γ Q1 Q2 (e.getD i 0) (row i) (m1 i k.val) (m2 i k.val) ⦄ := by
  obtain ⟨V, hV, vV⟩ := hf.vanish
  unfold lppc.repetition
  step with target_spec sys s hs g γ hγ lγ as ⟨t, ct, vt⟩
  step with constant_spec L fr hf t ct q2 Q2 h2 as ⟨c, cc, vc⟩
  step with weights_spec' sys s hs g γ hγ lγ as ⟨lin, quad, f, f', g1, g2, g3⟩
  unfold lppc.repetition_loop
  refine spec_mono (all_loop _ (fun i => Relations s γ Q1 Q2 (e.getD i 0) (row i) (m1 i k.val) (m2 i k.val)) _ _ _ (by simp) ?_ ?_) ?_
  · intro i it it' ok1 _ hi en
    have hi : i.val < a.val.length := by simpa using hi
    have hi' : i.val < L.points := la ▸ hi
    obtain ⟨⟨ce, ve⟩, hr, k1, k2⟩ := ha i.val hi
    have far := he.far hi'
    have l1 : a.val[i.val].m1.val.length = L.reps := by simpa using k1.length
    have l2 : a.val[i.val].m2.val.length = L.reps := by simpa using k2.length
    simp only [lppc.repetition_loop.body, en, bind_tc_ok]
    step as ⟨ap, hap⟩
    step as ⟨ap1, hap1⟩
    subst hap hap1
    step with parallel_sum_spec sys s hs g γ hγ lγ _ (row i.val) (Holds.deref hr) as ⟨x, cx, vx⟩
    step with eval_spec _ _ V (Holds.deref hV) ce as ⟨x1, c1, v1⟩
    step with eval_spec q1 _ Q1 h1 ce as ⟨x2, c2, v2⟩
    step as ⟨ap2, hap2⟩
    subst hap2
    step as ⟨x3, v3⟩
    have c3 : Canon x3 := v3 ▸ k1.canon (by omega)
    have v3 : fp x3 = m1 i.val k.val := by rw [v3, k1.get, getD_range_map _ _ _ _ hk]
    step as ⟨x4, c4, v4⟩
    step as ⟨x5, c5, v5⟩
    step as ⟨b, hb⟩
    step with weights_spec fr.omega 16 _ hf.omega (by omega) ce (fun j hj => ve ▸ far_off far j (by omega)) as ⟨lw, hlw⟩
    step as ⟨ap3, hap3⟩
    subst hap3
    step with global_sum_spec sys s hs (alloc.vec.Vec.deref lin) (alloc.vec.Vec.deref quad) f f' (by rwa [deref_val])
      (by rwa [deref_val]) _ _ _ (row i.val) (Holds.deref hlw) (Holds.deref hr) as ⟨gl, cg, vg⟩
    step with eval_spec q2 _ Q2 h2 ce as ⟨x6, c6, v6⟩
    step as ⟨x7, c7, v7⟩
    step as ⟨x8, c8, v8⟩
    step as ⟨ap4, hap4⟩
    subst hap4
    step as ⟨x9, v9⟩
    have c9 : Canon x9 := v9 ▸ k2.canon (by omega)
    have v9 : fp x9 = m2 i.val k.val := by rw [v9, k2.get, getD_range_map _ _ _ _ hk]
    step as ⟨x10, c10, v10⟩
    step as ⟨b1, hb1⟩
    refine ⟨_, rfl, ?_⟩
    rw [Bool.and_eq_true, Bool.and_eq_true, hb, hb1, v5, v4, v1, v2, v3, vx, v8, v7, v6, vc, vt, v10, v9, vg, g3, vV, ve, and_assoc]
    rfl
  · intro it it' x en
    simp [lppc.repetition_loop.body, en]
  · intro r hr
    rw [hr, ← la]
    simp

@[step] theorem lppc_check_spec (L : Level) (s : Input) (sys : lppc.System) (hs : SystemIs sys s) (fr : lppc.Frame)
    (hf : FrameIs fr L) (gamma q1 q2 : Slice Fps) (γ Q1 Q2 : List (List F)) (hγ : Rows gamma.val γ) (sγ : Sized γ L.reps 762)
    (h1 : Rows q1.val Q1) (h2 : Rows q2.val Q2) (l1 : Q1.length = L.reps) (l2 : Q2.length = L.reps)
    (a : Slice lppc.AtPoint) (e : List F) (he : Points L e) (row m1 m2 : ℕ → ℕ → F) (la : a.length = L.points)
    (ha : ∀ i (h : i < a.val.length), AtIs a.val[i] L (e.getD i 0) (row i) (m1 i) (m2 i)) :
    lppc.check sys fr gamma q1 q2 a ⦃ b => b = true ↔ ∀ k < L.reps, ∀ i < L.points,
      Relations s (γ.getD k []) (Q1.getD k []) (Q2.getD k []) (e.getD i 0) (row i) (m1 i k) (m2 i k) ⦄ := by
  have lg : gamma.val.length = L.reps := hγ.length.trans sγ.1
  have k1 : q1.val.length = L.reps := h1.length.trans l1
  have k2 : q2.val.length = L.reps := h2.length.trans l2
  unfold lppc.check lppc.check_loop
  refine spec_mono (all_loop _ (fun k => ∀ i < L.points,
    Relations s (γ.getD k []) (Q1.getD k []) (Q2.getD k []) (e.getD i 0) (row i) (m1 i k) (m2 i k)) _ _ _ (by simp) ?_ ?_) ?_
  · intro k it it' ok1 _ hk en
    have hk : k.val < L.reps := by rw [← lg]; simpa using hk
    simp only [lppc.check_loop.body, en, bind_tc_ok]
    step as ⟨g, hg⟩
    step as ⟨x, hx⟩
    step as ⟨y, hy⟩
    have lγ : (γ.getD k.val []).length = 762 := by
      rw [List.getD_eq_getElem _ _ (by rw [sγ.1]; exact hk)]; exact sγ.2 _ (List.getElem_mem _)
    step with repetition_spec L s sys hs fr hf _ _ _ _ _ _ (Holds.deref (hg ▸ hγ.get (by omega))) lγ
      (Holds.deref (hx ▸ h1.get (by omega))) (Holds.deref (hy ▸ h2.get (by omega))) a e he row m1 m2 la ha k hk as ⟨b, hb⟩
    exact ⟨_, rfl, by rw [Bool.and_eq_true, hb]⟩
  · intro it it' x en
    simp [lppc.check_loop.body, en]
  · intro r hr
    rw [hr, ← lg]
    simp

end Refine.Glaze.Argument
