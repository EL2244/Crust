import Refine.GlazeLasting.Proof.Ring.Adjoint
/-! # quadratic -/
set_option maxRecDepth 20000
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin
variable {k : ℕ} {f F : ℕ → ZQ} {V : ring.Vectors} {a : List (List ZQ)}

/-- The first place of row u. -/
def start (k u : ℕ) : ℕ := ∑ s ∈ range u, (k - s)
theorem start_succ (k u : ℕ) : start k (u + 1) = start k u + (k - u) := sum_range_succ ..
theorem start_all : ∀ k ≤ 64, start k k = k * (k + 1) / 2 := by decide +kernel
theorem start_mono {u v : ℕ} (h : u ≤ v) : start k u ≤ start k v := sum_le_sum_of_subset (range_mono h)
theorem start_le {u : ℕ} (hk : k ≤ 64) (h : u < k) : start k u + (k - u) ≤ k * (k + 1) / 2 := by
  rw [← start_succ, ← start_all k hk]; exact start_mono h
theorem half_le (hk : k ≤ 64) : k * (k + 1) / 2 ≤ 2080 := by
  have := Nat.mul_le_mul hk (Nat.succ_le_succ hk); simp only [Nat.succ_eq_add_one] at this; omega
/-- The places below c hold the entries of the triangle, those off the diagonal twice. -/
def Held (x : List Four) (k : ℕ) (t : ℕ → ℕ → ZQ) (c : ℕ) : Prop := x.length = k * (k + 1) / 2 ∧
  ∀ u < k, ∀ d < k - u, start k u + d < c → IsFour (2 ^ 28) x[start k u + d]! fun l => (if d = 0 then 1 else 2) * t (start k u + d) l
theorem start_inj {u u' d d' : ℕ} (hd : d < k - u) (hd' : d' < k - u') (e : start k u + d = start k u' + d') : u = u' := by
  rcases lt_trichotomy u u' with h | h | h
  · have := start_mono (k := k) (show u + 1 ≤ u' from h); rw [start_succ] at this; omega
  · exact h
  · have := start_mono (k := k) (show u' + 1 ≤ u from h); rw [start_succ] at this; omega

variable [L : Quad.Laws] {x : Slice zq.Zq} {here : Fours}
theorem load_row (hk : k ≤ 64) (c g p u : Usize) (hc : c.val = k) (hg : g.val < 64) (hu : u.val < k) (hp : p.val = start k u.val)
    (h : Pt x.val (256 * (k * (k + 1) / 2)) f) (hh : Held here.val k (fun p l => f (256 * p + (4 * g.val + l))) p.val) :
    ring.Vectors.quadratic_loop0_loop0_loop0 ⟨u, c⟩ x here g p u ⦃ r q =>
      Held r.val k (fun p l => f (256 * p + (4 * g.val + l))) q.val ∧ q.val = start k (u.val + 1) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := half_le hk; have := start_le hk hu
  unfold ring.Vectors.quadratic_loop0_loop0_loop0
  refine range_loop _ k (fun v (s : Fours × Usize) => u.val ≤ v ∧ Held s.1.val k (fun p l => f (256 * p + (4 * g.val + l))) s.2.val ∧
    s.2.val = start k u.val + (v - u.val)) _ _ _ hc hu.le ⟨le_rfl, hh, by simpa using hp⟩ ?_ ?_
  · rintro v it it' ⟨s, q⟩ hv e ⟨h1, h2, h3⟩
    dsimp only at h2 h3
    have := h2.1
    unfold ring.Vectors.quadratic_loop0_loop0_loop0.body
    simp only [e, bind_tc_ok, secret_deref_mut]
    have m1 : params.DEGREE.val * q.val = 256 * q.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with at_pt h i2 (by omega) as ⟨y, hy⟩
    have : (if v = u then ok y else zq.four.Four.twice y) ⦃ z =>
        IsFour (2 ^ 28) z fun l => (if v.val - u.val = 0 then 1 else 2) * f (256 * q.val + (4 * g.val + l)) ⦄ := by
      split
      · next c => exact spec_ok _ |>.2 ((hy.mono (by norm_num)).congr fun l _ => by rw [if_pos (by rw [c]; omega), one_mul]; congr 1; omega)
      · next c =>
        have c : v.val ≠ u.val := fun d => c (UScalar.eq_of_val_eq d)
        exact spec_mono (L.twice hy) fun z hz => hz.congr fun l _ => by rw [if_neg (by omega)]; congr 2; omega
    step with this as ⟨z, hz⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨q', hq'⟩
    refine ⟨_, rfl, by omega, ⟨by simp [hb, h2.1], fun u' hu' d hd lt => ?_⟩, by dsimp only; omega⟩
    simp only [hb, alloc.vec.Vec.set_val_eq] at lt ⊢
    rw [get_set]
    by_cases c : start k u' + d = q.val ∧ q.val < s.val.length
    · rw [if_pos c]
      obtain rfl : u' = u.val := start_inj hd (d' := v.val - u.val) (by omega) (by omega)
      obtain rfl : d = v.val - u.val := by omega
      rw [c.1]; exact hz
    · rw [if_neg c]; exact h2.2 u' hu' d hd (by omega)
  · rintro it ⟨s, q⟩ e ⟨h1, h2, h3⟩
    unfold ring.Vectors.quadratic_loop0_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h2, by rw [start_succ]; exact h3⟩

theorem load_triangle (hV : IsVectors V k a) (g : Usize) (hg : g.val < 64) (h : Pt x.val (256 * (k * (k + 1) / 2)) f) (hh : here.val.length = k * (k + 1) / 2) :
    ring.Vectors.quadratic_loop0_loop0 V ⟨0#usize, V.rank⟩ x here g 0#usize ⦃ r => Held r.val k (fun p l => f (256 * p + (4 * g.val + l))) (start k k) ⦄ := by
  unfold ring.Vectors.quadratic_loop0_loop0
  refine range_loop _ k (fun u (s : Fours × Usize) => Held s.1.val k (fun p l => f (256 * p + (4 * g.val + l))) s.2.val ∧ s.2.val = start k u)
    _ _ _ hV.2.1 (by simp) ⟨⟨hh, fun _ _ _ _ lt => by simp at lt⟩, rfl⟩ ?_ ?_
  · rintro u it it' ⟨s, q⟩ hu e ⟨h1, h2⟩
    unfold ring.Vectors.quadratic_loop0_loop0.body
    simp only [e, bind_tc_ok]
    step with load_row hV.2.2.2.1 V.rank g q u hV.2.1 hg hu h2 h h1 as ⟨s', q', h3, h4⟩
    exact ⟨_, rfl, h3, h4⟩
  · rintro it ⟨s, q⟩ e ⟨h1, h2⟩
    unfold ring.Vectors.quadratic_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h2 ▸ h1⟩

theorem row_sums {rows : Fours} {y : Slice Four} {w t : ℕ → ℕ → ZQ} (hV : IsVectors V k a) (hh : Held here.val k t (start k k)) (hy : All y.val k (2 ^ 27) w)
    (hr : rows.val.length = k) : ring.Vectors.quadratic_loop0_loop1_loop0 V ⟨0#usize, V.rank⟩ here rows y 0#usize ⦃ r =>
      All r.val k (2 ^ 28) fun u l => ∑ d ∈ range (k - u), w (u + d) l * ((if d = 0 then 1 else 2) * t (start k u + d) l) ⦄ := by
  have hk := hV.2.2.2.1; have h2 := hV.2.1; have := usize_big; have := half_le hk; have l1 := hh.1; have l2 := hy.1
  unfold ring.Vectors.quadratic_loop0_loop1_loop0
  refine range_loop _ k (fun u (s : Fours × Usize) => Upto s.1.val k (2 ^ 28) u (fun u l => ∑ d ∈ range (k - u), w (u + d) l *
    ((if d = 0 then 1 else 2) * t (start k u + d) l)) ∧ s.2.val = start k u) _ _ _ h2 (by simp) ⟨⟨hr, fun _ lt => by simp at lt⟩, rfl⟩ ?_ ?_
  · rintro u it it' ⟨s, q⟩ hu e ⟨h1, h3⟩
    dsimp only at h1 h3
    have := h1.1; have le := start_le hk hu
    unfold ring.Vectors.quadratic_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut]
    step as ⟨p, hp, lp⟩
    step as ⟨o, ho, lo⟩
    replace lp : p.length = k - u.val := by rw [lp]; simp only [Slice.length]; omega
    step with L.products (A := 2 ^ 27) (A' := 2 ^ 28) (u := fun d => w (u.val + d)) (w := fun d l => (if d = 0 then 1 else 2) * t (start k u.val + d) l) p o
      (by omega) (by rw [lp, lo]; simp only [alloc.vec.Vec.length]; omega)
      (fun d hd => by rw [hp, List.getElem!_drop]; exact hy.2 _ (by have : d < p.length := hd; omega))
      (fun d hd => by rw [ho, List.getElem!_drop, h3]; exact hh.2 _ hu d (by omega) (by rw [start_all k hk]; omega)) (by norm_num) as ⟨z, hz⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨i, hi⟩
    step as ⟨q', hq'⟩
    refine ⟨_, rfl, ?_, by rw [start_succ]; dsimp only; omega⟩
    simp only [hb, alloc.vec.Vec.set_val_eq]
    exact h1.set hu (by rw [lp] at hz; exact hz.mono (by norm_num))
  · rintro it ⟨s, q⟩ e ⟨h1, h2⟩
    unfold ring.Vectors.quadratic_loop0_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h1⟩

theorem quadratic_row {rows : Fours} {out : alloc.vec.Vec zq.Zq} {t} (hV : IsVectors V k a) (g : Usize) (hg : g.val < 64) (hh : Held here.val k t (start k k))
    (hr : rows.val.length = k) (h : Pt out.val (256 * a.length) (cols F g.val 0))
    (hF : ∀ j < a.length, ∀ l < 4, F (256 * j + (4 * g.val + l)) = ∑ u ∈ range k, entry k a j u (4 * g.val + l) *
      ∑ d ∈ range (k - u), entry k a j (u + d) (4 * g.val + l) * ((if d = 0 then 1 else 2) * t (start k u + d) l)) :
    ring.Vectors.quadratic_loop0_loop1 V ⟨0#usize, V.samples⟩ V.samples V.rank V.hat out here rows g ⦃ r q =>
      Pt r.val (256 * a.length) (cols F (g.val + 1) 0) ∧ q.val.length = k ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have := hV.2.2.2.1
  unfold ring.Vectors.quadratic_loop0_loop1
  refine range_loop _ a.length (fun j (s : alloc.vec.Vec zq.Zq × Fours) => Pt s.1.val (256 * a.length) (cols F g.val j) ∧ s.2.val.length = k)
    _ _ _ hV.1 (by simp) ⟨h, hr⟩ ?_ ?_
  · rintro j it it' ⟨s, q⟩ hj e ⟨hs, hq⟩
    unfold ring.Vectors.quadratic_loop0_loop1.body
    simp only [e, bind_tc_ok, secret_deref_mut, secret_deref, lift, alloc.vec.Vec.deref_mut]
    step with group_spec hV g j hg hj as ⟨p, hp⟩
    have l1 : p.length = k := hp.1
    step with row_sums hV hh hp hq as ⟨q1, hq1⟩
    step with L.products p (alloc.vec.Vec.deref q1) (by omega) (by rw [l1]; simp [Slice.length, hq1.1]) hp.areFour
      (fun i hi => by rw [deref_val]; exact hq1.2 i (by omega)) (by norm_num) as ⟨y, hy⟩
    have m1 : params.DEGREE.val * j.val = 256 * j.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with scatter_col (x := s.slice) i2 hs hy (by norm_num) hg (by omega) (by omega) (fun l hl => by rw [hF _ hj l hl, l1]) as ⟨r, hr⟩
    exact ⟨_, rfl, hr, hq1.1⟩
  · rintro it ⟨s, q⟩ e ⟨hs, hq⟩
    unfold ring.Vectors.quadratic_loop0_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m hm => cols_next hm, hq⟩

theorem quadratic_pt [A : Arith.Laws] (hV : IsVectors V k a) (h : Pt x.val (256 * (k * (k + 1) / 2)) f) :
    V.quadratic x ⦃ r => Pt r.val (256 * a.length) fun m => ∑ u ∈ range k, ∑ v ∈ Ico u k,
      (if u = v then 1 else 2) * entry k a (m / 256) u (m % 256) * entry k a (m / 256) v (m % 256) * f (256 * place k u v + m % 256) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have hk := hV.2.2.2.1; have h1 := hV.1; have h2 := hV.2.1
  unfold ring.Vectors.quadratic
  have m1 : params.DEGREE.val * V.samples.val = 256 * a.length := by rw [dv, h1]
  step as ⟨i, hi⟩
  step with zeros_spec as ⟨o, ho⟩
  simp only [secret_new, bind_tc_ok]
  step as ⟨i1, hi1⟩
  have m2 : V.rank.val * i1.val = k * (k + 1) := by rw [hi1, h2]
  have : k * (k + 1) ≤ 64 * 65 := Nat.mul_le_mul hk (by omega)
  step as ⟨i2, hi2⟩
  step as ⟨i3, hi3⟩
  step with fours_spec as ⟨q, hq⟩
  step with fours_spec as ⟨w, hw⟩
  step as ⟨c, hc⟩
  rw [dv, lv] at hc
  unfold ring.Vectors.quadratic_loop0
  generalize hF : (fun m => ∑ u ∈ range k, ∑ v ∈ Ico u k,
      (if u = v then 1 else 2) * entry k a (m / 256) u (m % 256) * entry k a (m / 256) v (m % 256) * f (256 * place k u v + m % 256)) = F
  refine range_loop _ 64 (fun g (s : alloc.vec.Vec zq.Zq × Fours × Fours) => Pt s.1.val (256 * a.length) (cols F g 0) ∧
    s.2.1.val.length = k * (k + 1) / 2 ∧ s.2.2.val.length = k) _ _ _ hc (by simp)
    ⟨by rw [ho, hi, m1]; exact (Pt.replicate A.zero _).congr fun _ _ => by simp [cols], by simp [hq, hi3, hi2, m2], by simp [hw, h2]⟩ ?_ ?_
  · rintro g it it' ⟨s, p, r⟩ hg e ⟨hs, hp, hr⟩
    unfold ring.Vectors.quadratic_loop0.body
    simp only [e, bind_tc_ok]
    step with load_triangle hV g hg h hp as ⟨p1, hp1⟩
    step with quadratic_row hV g hg hp1 hr hs (fun j _ l hl => by
      rw [← hF]; dsimp only
      rw [show (256 * j + (4 * g.val + l)) / 256 = j by omega, show (256 * j + (4 * g.val + l)) % 256 = 4 * g.val + l by omega]
      refine sum_congr rfl fun u _ => ?_
      rw [sum_Ico_eq_sum_range, mul_sum]
      refine sum_congr rfl fun d _ => ?_
      simp only [place, start, Nat.add_sub_cancel_left, left_eq_add]; ring) as ⟨s1, r1, hs1, hr1⟩
    exact ⟨_, rfl, hs1, hp1.1, hr1⟩
  · rintro it ⟨s, p, r⟩ e ⟨hs, hp⟩
    unfold ring.Vectors.quadratic_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => by rw [cols, if_pos (by omega)]⟩
end Refine.GlazeLasting.Ring
