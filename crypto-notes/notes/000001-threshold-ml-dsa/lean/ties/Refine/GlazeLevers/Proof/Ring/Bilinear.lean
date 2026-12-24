import Refine.GlazeLevers.Proof.Ring.Inner
import Refine.GlazeLasting.Proof.Vectors
/-! # bilinear -/
set_option maxRecDepth 20000
namespace Refine.GlazeLevers.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.GlazeLasting Refine.GlazeLasting.Ring
variable {k : ℕ} {f F : ℕ → ZQ} {V : glaze_lasting_levers.ring.Vectors} {a : List (List ZQ)}

/-- The place of the entry (u, v) of the symmetric matrix in the triangle. -/
def both (k u v : ℕ) : ℕ := place k (min u v) (max u v)
theorem cell {k u v u' v' : ℕ} (hv : v < k) (hv' : v' < k) (e : k * u' + v' = k * u + v) : u' = u ∧ v' = v := by
  rw [mul_comm k, mul_comm k] at e; exact pair_inj hv' hv e
theorem cell_lt {k n u v : ℕ} (hu : u < n) (hv : v < k) : k * u + v < k * n := by
  have := Nat.mul_le_mul_left k (show u + 1 ≤ n from hu); rw [mul_add] at this; omega
theorem place_eq (k u v : ℕ) : place k u v = start k u + (v - u) := rfl
theorem place_inj {u v u' v' : ℕ} (h : u ≤ v) (hv : v < k) (h' : u' ≤ v') (hv' : v' < k) (e : place k u v = place k u' v') : u = u' ∧ v = v' := by
  rw [place_eq, place_eq] at e
  obtain rfl : u = u' := start_inj (d := v - u) (d' := v' - u') (by omega) (by omega) e
  exact ⟨rfl, by omega⟩
/-- The entries of the triangle below place c stand on both sides in w, and in h with those off the diagonal twice. -/
def Laid (w h : List Four) (k : ℕ) (t : ℕ → ℕ → ZQ) (c : ℕ) : Prop := w.length = k * k ∧ h.length = k * k ∧ ∀ u v, u ≤ v → v < k → place k u v < c →
  IsFour (2 ^ 27) w[k * u + v]! (t (place k u v)) ∧ IsFour (2 ^ 27) w[k * v + u]! (t (place k u v)) ∧
    IsFour (2 ^ 28) h[k * u + v]! fun l => (if u = v then 1 else 2) * t (place k u v) l

variable [L : Quad.Laws] {x : Slice zq.Zq} {whole half rows : Fours}
theorem lay_row (hk : k ≤ 64) (hr : V.rank.val = k) (g p u : Usize) (hg : g.val < 64) (hu : u.val < k) (hp : p.val = start k u.val)
    (h : Pt x.val (256 * (k * (k + 1) / 2)) f) (hh : Laid whole.val half.val k (fun p l => f (256 * p + (4 * g.val + l))) p.val) :
    glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0_loop0 V ⟨u, V.rank⟩ x whole half g p u ⦃ r =>
      Laid r.1.val r.2.1.val k (fun p l => f (256 * p + (4 * g.val + l))) r.2.2.val ∧ r.2.2.val = start k (u.val + 1) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := half_le hk; have := start_le hk hu
  have kk : k * k ≤ 64 * 64 := Nat.mul_le_mul hk hk
  unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0_loop0
  refine range_loop _ k (fun v (s : Fours × Fours × Usize) => u.val ≤ v ∧ Laid s.1.val s.2.1.val k (fun p l => f (256 * p + (4 * g.val + l))) s.2.2.val ∧
    s.2.2.val = start k u.val + (v - u.val)) _ _ _ hr hu.le ⟨le_rfl, hh, by simpa using hp⟩ ?_ ?_
  · rintro v it it' ⟨w, s, q⟩ hv e ⟨h1, h2, h3⟩
    dsimp only at h2 h3
    obtain ⟨l1, l2, h2⟩ := h2
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0_loop0.body
    simp only [e, bind_tc_ok, secret_deref_mut]
    have m1 : glaze_lasting_samples.params.DEGREE.val * q.val = 256 * q.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    have c1 := cell_lt hu hv; have c2 := cell_lt hv hu
    have m3 : V.rank.val * u.val = k * u.val := by rw [hr]
    have m4 : V.rank.val * v.val = k * v.val := by rw [hr]
    step as ⟨i, hi⟩
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step with at_pt h i2 (by omega) as ⟨y, hy⟩
    replace hy : IsFour (2 ^ 27) y fun l => f (256 * q.val + (4 * g.val + l)) := hy.congr fun l _ => by congr 1; omega
    step as ⟨i3, hi3⟩
    step as ⟨i4, hi4⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨i5, hi5⟩
    step as ⟨i6, hi6⟩
    have lb : (back y).val.length = k * k := by simp [hb, l1]
    step as ⟨_, back1, _, hb1⟩
    have : (if v = u then ok (back1 y, y) else do let z ← zq.four.Four.twice y; ok (back1 y, z)) ⦃ r => r.1 = back1 y ∧
        IsFour (2 ^ 28) r.2 fun l => (if u.val = v.val then 1 else 2) * f (256 * q.val + (4 * g.val + l)) ⦄ := by
      split
      · next c => exact spec_ok _ |>.2 ⟨rfl, (hy.mono (by norm_num)).congr fun l _ => by rw [if_pos (by rw [c]), one_mul]⟩
      · next c =>
        have c : v.val ≠ u.val := fun d => c (UScalar.eq_of_val_eq d)
        exact spec_bind (L.twice hy) fun z hz => spec_ok _ |>.2 ⟨rfl, hz.congr fun l _ => by rw [if_neg (by omega)]⟩
    refine spec_bind this ?_
    rintro ⟨w2, z⟩ ⟨rfl, hz⟩
    dsimp only at hz ⊢
    step as ⟨i7, hi7⟩
    step as ⟨i8, hi8⟩
    step as ⟨_, back2, _, hb2⟩
    step as ⟨q', hq'⟩
    have pq : place k u.val v.val = q.val := by rw [place_eq, h3]
    refine ⟨_, rfl, by omega, ⟨by simp [hb1, hb, l1], by simp [hb2, l2], fun u' v' le lt pl => ?_⟩, by dsimp only; omega⟩
    simp only [hb, hb1, hb2, alloc.vec.Vec.set_val_eq] at pl ⊢
    have e4 : i4.val = k * u.val + v.val := by omega
    have e6 : i6.val = k * v.val + u.val := by omega
    have e8 : i8.val = k * u.val + v.val := by omega
    rw [e4, e6, e8]
    by_cases c : place k u' v' = q.val
    · obtain ⟨rfl, rfl⟩ := place_inj le lt h1 hv (c.trans pq.symm)
      simp only [c, get_set, List.length_set, l1, l2, c1, c2, and_self, if_true, ite_self, and_true]
      exact ⟨hy, hy, hz⟩
    · have ne : ¬ (u' = u.val ∧ v' = v.val) := fun ⟨a, b⟩ => c (by rw [a, b, pq])
      have n1 : k * u' + v' ≠ k * u.val + v.val := fun d => ne (cell hv lt d)
      have n2 : k * u' + v' ≠ k * v.val + u.val := fun d => by have := cell hu lt d; exact ne (by omega)
      have n3 : k * v' + u' ≠ k * u.val + v.val := fun d => by have := cell hv (by omega) d; exact ne (by omega)
      have n4 : k * v' + u' ≠ k * v.val + u.val := fun d => by have := cell hu (by omega) d; exact ne (by omega)
      simp only [get_set, n1, n2, n3, n4, false_and, if_false]
      exact h2 u' v' le lt (by omega)
  · rintro it ⟨w, s, q⟩ e ⟨h1, h2, h3⟩
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h2, by rw [start_succ]; exact h3⟩

theorem lay (hk : k ≤ 64) (hr : V.rank.val = k) (g : Usize) (hg : g.val < 64) (h : Pt x.val (256 * (k * (k + 1) / 2)) f) (l1 : whole.val.length = k * k)
    (l2 : half.val.length = k * k) : glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0 V ⟨0#usize, V.rank⟩ x whole half g 0#usize ⦃ r =>
      Laid r.1.val r.2.val k (fun p l => f (256 * p + (4 * g.val + l))) (start k k) ⦄ := by
  unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0
  refine range_loop _ k (fun u (s : Fours × Fours × Usize) => Laid s.1.val s.2.1.val k (fun p l => f (256 * p + (4 * g.val + l))) s.2.2.val ∧ s.2.2.val = start k u)
    _ _ _ hr (by simp) ⟨⟨l1, l2, fun _ _ _ _ lt => by simp at lt⟩, rfl⟩ ?_ ?_
  · rintro u it it' ⟨w, s, q⟩ hu e ⟨h1, h2⟩
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0.body
    simp only [e, bind_tc_ok]
    refine spec_bind (lay_row hk hr g q u hg hu h2 h h1) ?_
    rintro ⟨w', s', q'⟩ ⟨h3, h4⟩
    exact spec_ok _ |>.2 ⟨_, rfl, h3, h4⟩
  · rintro it ⟨w, s, q⟩ e ⟨h1, h2⟩
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h2 ▸ h1⟩

/-- Entry u of t a, for a sample that leads a cross, and else the row of the triangle. -/
def rowOf (k : ℕ) (lead : Bool) (w t : ℕ → ℕ → ZQ) (u l : ℕ) : ZQ := if lead then ∑ v ∈ range k, w v l * t (both k u v) l
  else ∑ d ∈ range (k - u), w (u + d) l * ((if u = u + d then 1 else 2) * t (place k u (u + d)) l)
/-- The rows of the samples below j stand, and those of sample j below u. -/
def Rows (r : List Four) (k n : ℕ) (R : ℕ → ℕ → ℕ → ZQ) (j u : ℕ) : Prop := r.length = k * n ∧
  ∀ j' u', u' < k → j' < j ∨ (j' = j ∧ u' < u) → IsFour (2 ^ 28) r[k * j' + u']! (R j' u')
omit L in
theorem place_lt (hk : k ≤ 64) {u v : ℕ} (h : u ≤ v) (hv : v < k) : place k u v < start k k := by
  have := start_le hk (show u < k by omega); rw [start_all k hk, place_eq]; omega

theorem one_sample {y : Slice Four} {t : ℕ → ℕ → ZQ} {W R} {n : ℕ} {leads : alloc.vec.Vec Bool} (hk : k ≤ 64) (hr : V.rank.val = k) (hn : n ≤ 256) (j : Usize) (hj : j.val < n)
    (hl : leads.val.length = n) (hh : Laid whole.val half.val k t (start k k)) (hy : All y.val k (2 ^ 27) W) (hR : R j.val = rowOf k leads.val[j.val]! W t)
    (h : Rows rows.val k n R j.val 0) : glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1_loop0 V ⟨0#usize, V.rank⟩ leads whole half rows j y ⦃ r =>
      Rows r.val k n R (j.val + 1) 0 ⦄ := by
  have := usize_big; obtain ⟨l1, l2, hh⟩ := hh; have l3 := hy.1
  have kk : k * k ≤ 64 * 64 := Nat.mul_le_mul hk hk
  have kn : k * n ≤ 64 * 256 := Nat.mul_le_mul hk hn
  unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1_loop0
  refine range_loop _ k (fun u (s : Fours) => Rows s.val k n R j.val u) _ _ _ hr (by simp) h ?_ ?_
  · rintro u it it' s hu e ⟨h1, h2⟩
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1_loop0.body
    simp only [e, bind_tc_ok, secret_deref, secret_deref_mut]
    have c1 := cell_lt hu hu; have c2 := cell_lt hj hu
    have c3 : k * u.val + k ≤ k * k := by have := Nat.mul_le_mul_left k (show u.val + 1 ≤ k from hu); rwa [mul_add, mul_one] at this
    have m3 : V.rank.val * u.val = k * u.val := by rw [hr]
    have m4 : V.rank.val * j.val = k * j.val := by rw [hr]
    step as ⟨b, hb⟩
    rw [← getElem!_pos leads.val j.val (by omega)] at hb
    refine spec_bind (show _ ⦃ z => IsFour (2 ^ 28) z (R j.val u.val) ⦄ from ?_) fun z hz => ?_
    · rw [hR, ← hb]
      split
      · next c =>
        step as ⟨i, hi⟩
        step as ⟨o, ho, lo⟩
        refine spec_mono (L.products (A := 2 ^ 27) (A' := 2 ^ 27) (u := W) (w := fun v l => t (both k u.val v) l) y o (by simp [Slice.length]; omega)
          (by rw [lo]; simp only [alloc.vec.Vec.length, Slice.length]; omega) hy.areFour (fun v hv => ?_) (by norm_num)) fun z hz => ?_
        · have hv : v < k := l3 ▸ hv
          rw [ho, List.getElem!_drop, hi, m3, both]
          rcases le_total u.val v with d | d
          · rw [min_eq_left d, max_eq_right d]; exact (hh _ _ d hv (place_lt hk d hv)).1
          · rw [min_eq_right d, max_eq_left d]; exact (hh _ _ d hu (place_lt hk d hu)).2.1
        · exact (hz.mono (by norm_num)).congr fun l _ => by rw [rowOf, if_pos c, show y.length = k from l3]
      · next c =>
        step as ⟨p, hp, lp⟩
        replace lp : p.length = k - u.val := by rw [lp]; simp only [Slice.length]; omega
        step as ⟨i, hi⟩
        step as ⟨i1, hi1⟩
        step as ⟨o, ho, lo⟩
        refine spec_mono (L.products (A := 2 ^ 27) (A' := 2 ^ 28) (u := fun d => W (u.val + d))
          (w := fun d l => (if u.val = u.val + d then 1 else 2) * t (place k u.val (u.val + d)) l) p o (by omega)
          (by rw [lp, lo]; simp only [alloc.vec.Vec.length]; omega)
          (fun d hd => by rw [hp, List.getElem!_drop]; exact hy.2 _ (by have : d < p.length := hd; omega))
          (fun d hd => by
            rw [ho, List.getElem!_drop, hi1, hi, m3, add_assoc]
            exact (hh _ _ (by omega) (by omega) (place_lt hk (by omega) (by omega))).2.2) (by norm_num)) fun z hz => ?_
        exact (hz.mono (by norm_num)).congr fun l _ => by rw [rowOf, if_neg c, lp]
    · step as ⟨i, hi⟩
      step as ⟨i1, hi1⟩
      step as ⟨_, back, _, hk'⟩
      refine ⟨_, rfl, by simp [hk', h1], fun j' u' lt d => ?_⟩
      simp only [hk', alloc.vec.Vec.set_val_eq]
      rw [get_set, hi1, hi, m4]
      split_ifs with c
      · obtain ⟨rfl, rfl⟩ := cell hu lt c.1; exact hz
      · refine h2 j' u' lt ?_
        by_contra n
        obtain ⟨rfl, rfl⟩ : j' = j.val ∧ u' = u.val := by omega
        exact c ⟨rfl, by omega⟩
  · rintro it s e ⟨h1, h2⟩
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h1, fun j' u' lt d => h2 j' u' lt (by omega)⟩

theorem all_samples {t : ℕ → ℕ → ZQ} {leads : alloc.vec.Vec Bool} (hV : IsVectors V k a) (g : Usize) (hg : g.val < 64) (hl : leads.val.length = a.length)
    (hh : Laid whole.val half.val k t (start k k)) (h : rows.val.length = k * a.length) :
    glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1 V ⟨0#usize, V.samples⟩ V.samples V.rank V.hat leads whole half rows g ⦃ r =>
      Rows r.val k a.length (fun j => rowOf k leads.val[j]! (fun u l => entry k a j u (4 * g.val + l)) t) a.length 0 ⦄ := by
  unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1
  refine range_loop _ a.length (fun j (s : Fours) => Rows s.val k a.length (fun j => rowOf k leads.val[j]! (fun u l => entry k a j u (4 * g.val + l)) t) j 0)
    _ _ _ hV.1 (by simp) ⟨h, fun _ _ _ d => by simp at d⟩ ?_ ?_
  · rintro j it it' s hj e hs
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1.body
    simp only [e, bind_tc_ok]
    step with group_spec hV g j hg hj as ⟨p, hp⟩
    step with one_sample hV.2.2.2.1 hV.2.1 hV.2.2.1 j hj hl hh hp rfl hs as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

omit L in
theorem pairs_get (ps : Slice (Std.Array Usize 2#usize)) {p : ℕ} (hp : p < ps.val.length) :
    (pairs ps.val)[p]! = ((ps.val[p]).val[0]!.val, (ps.val[p]).val[1]!.val) := by rw [getElem!_pos _ _ (by simpa [pairs] using hp)]; simp [pairs]
theorem all_products {out : alloc.vec.Vec zq.Zq} {R} (ps : Slice (Std.Array Usize 2#usize)) (hV : IsVectors V k a) (g : Usize) (hg : g.val < 64) (hn : ps.length ≤ 2 ^ 16)
    (hps : ∀ p ∈ pairs ps.val, p.1 < a.length ∧ p.2 < a.length) (hr : Rows rows.val k a.length R a.length 0) (h : Pt out.val (256 * ps.length) (cols F g.val 0))
    (hF : ∀ p < ps.length, ∀ l < 4, F (256 * p + (4 * g.val + l)) = ∑ u ∈ range k, entry k a (pairs ps.val)[p]!.2 u (4 * g.val + l) * R (pairs ps.val)[p]!.1 u l) :
    glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop2 V ⟨0#usize, ps.len⟩ V.samples V.rank V.hat ps out rows g ⦃ r =>
      Pt r.val (256 * ps.length) (cols F (g.val + 1) 0) ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have hk := hV.2.2.2.1; have h2 := hV.2.1; have l1 := hr.1
  have kn : k * a.length ≤ 64 * 256 := Nat.mul_le_mul hk hV.2.2.1
  unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop2
  refine range_loop _ ps.length (fun j (s : alloc.vec.Vec zq.Zq) => Pt s.val (256 * ps.length) (cols F g.val j)) _ _ _ (by simp) (by simp) h ?_ ?_
  · rintro p it it' s hp e hs
    have pg := pairs_get ps hp
    obtain ⟨b1, b2⟩ := hps _ (by rw [getElem!_pos _ p.val (by simpa [pairs] using hp)]; exact List.getElem_mem _ : (pairs ps.val)[p.val]! ∈ _)
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop2.body
    simp only [e, bind_tc_ok, secret_deref_mut, secret_deref, lift, alloc.vec.Vec.deref_mut]
    step as ⟨q, hq⟩
    step as ⟨j2, hj2⟩
    have e2 : (pairs ps.val)[p.val]!.2 = j2.val := by rw [pg, hj2, hq]; simp
    step with group_spec hV g j2 hg (e2 ▸ b2) as ⟨y, hy⟩
    step as ⟨q', hq'⟩
    step as ⟨j1, hj1⟩
    have e1 : (pairs ps.val)[p.val]!.1 = j1.val := by rw [pg, hj1, hq']; simp
    have c3 : k * j1.val + k ≤ k * a.length := by have := Nat.mul_le_mul_left k (show j1.val + 1 ≤ a.length from e1 ▸ b1); rwa [mul_add, mul_one] at this
    have m4 : V.rank.val * j1.val = k * j1.val := by rw [h2]
    step as ⟨i4, hi4⟩
    step as ⟨o, ho, lo⟩
    have ly : y.length = k := hy.1
    step with L.products (A := 2 ^ 27) (A' := 2 ^ 28) (w := R j1.val) y o (by omega) (by rw [lo, ly]; simp only [alloc.vec.Vec.length]; omega) hy.areFour
      (fun u hu => by rw [ho, List.getElem!_drop, hi4, m4]; exact hr.2 _ _ (by omega) (.inl (e1 ▸ b1))) (by norm_num) as ⟨z, hz⟩
    have m1 : glaze_lasting_samples.params.DEGREE.val * p.val = 256 * p.val := by rw [dv]
    have m2 : zq.four.LANES.val * g.val = 4 * g.val := by rw [lv]
    step as ⟨i, hi⟩
    step as ⟨i1, h1⟩
    step as ⟨i2, h2⟩
    step with scatter_col (x := s.slice) i2 hs hz (by norm_num) hg (by omega) (by omega) (fun l hl => by rw [hF _ hp l hl, ly, e1, e2]) as ⟨r, hr⟩
    exact ⟨_, rfl, hr⟩
  · rintro it s e hs
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1_loop2.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m hm => cols_next hm⟩

omit L in
theorem leads_spec (ps : Slice (Std.Array Usize 2#usize)) (n : ℕ) (hps : ∀ p ∈ pairs ps.val, p.1 < n ∧ p.2 < n) (leads : alloc.vec.Vec Bool) (hl : leads.val.length = n) :
    glaze_lasting_levers.ring.Vectors.bilinear_loop0 ⟨0#usize, ps.len⟩ ps leads ⦃ r => r.val.length = n ∧
      ∀ p < ps.length, (pairs ps.val)[p]!.1 ≠ (pairs ps.val)[p]!.2 → r.val[(pairs ps.val)[p]!.1]! = true ⦄ := by
  unfold glaze_lasting_levers.ring.Vectors.bilinear_loop0
  refine range_loop _ ps.length (fun j (s : alloc.vec.Vec Bool) => s.val.length = n ∧
    ∀ p < j, (pairs ps.val)[p]!.1 ≠ (pairs ps.val)[p]!.2 → s.val[(pairs ps.val)[p]!.1]! = true) _ _ _ (by simp) (by simp) ⟨hl, fun _ h => by simp at h⟩ ?_ ?_
  · rintro p it it' s hp e ⟨h1, h2⟩
    have pg := pairs_get ps hp
    obtain ⟨b1, b2⟩ := hps _ (by rw [getElem!_pos _ p.val (by simpa [pairs] using hp)]; exact List.getElem_mem _ : (pairs ps.val)[p.val]! ∈ _)
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop0.body
    simp only [e, bind_tc_ok]
    step as ⟨q, hq⟩
    step as ⟨i, hi⟩
    step as ⟨q1, hq1⟩
    step as ⟨i1, hi1⟩
    step as ⟨q2, hq2⟩
    step as ⟨i2, hi2⟩
    have e0 : (pairs ps.val)[p.val]!.1 = i.val := by rw [pg, hi, hq]; simp
    have e1 : (pairs ps.val)[p.val]!.2 = i1.val := by rw [pg, hi1, hq1]; simp
    have e2 : (pairs ps.val)[p.val]!.1 = i2.val := by rw [pg, hi2, hq2]; simp
    step as ⟨b, back, hb, hk⟩
    refine ⟨_, rfl, by simp [hk, h1], fun r hr ne => ?_⟩
    simp only [hk, alloc.vec.Vec.set_val_eq]
    rw [get_set]
    split_ifs with c
    · by_cases d : r = p.val
      · subst d
        have : i ≠ i1 := fun z => ne (by rw [e0, e1, z])
        simp [this]
      · have := h2 r (by omega) ne
        rw [c.1, getElem!_pos s.val i2.val c.2, ← hb] at this
        simp [this]
    · exact h2 r (by by_contra z; exact c ⟨by rw [show r = p.val by omega, e2], by omega⟩) ne
  · rintro it s e hs
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop0.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

omit L in
/-- A sum over a square, on a symmetric matrix, is the sum over the triangle. -/
theorem square_sum (T : ℕ → ℕ → ZQ) (a b : ℕ → ZQ) : ∀ k, ∑ u ∈ range k, b u * ∑ v ∈ range k, a v * T (min u v) (max u v) =
    ∑ u ∈ range k, ∑ v ∈ Ico u k, T u v * if u = v then a u * b u else a u * b v + a v * b u
  | 0 => by simp
  | k + 1 => by
    rw [sum_range_succ, sum_range_succ _ k, sum_range_succ (fun u => ∑ v ∈ Ico u (k + 1), _),
      sum_congr rfl fun u (hu : u ∈ range k) => sum_Ico_succ_top (mem_range.1 hu).le _, sum_add_distrib, ← square_sum T a b k]
    simp only [sum_range_succ, mul_add, sum_add_distrib, Nat.Ico_succ_singleton, sum_singleton, min_self, max_self, if_true]
    rw [mul_sum, sum_congr rfl fun u (hu : u ∈ range k) => show b u * (a k * T (min u k) (max u k)) = T u k * (a k * b u) by
        rw [min_eq_left (mem_range.1 hu).le, max_eq_right (mem_range.1 hu).le]; ring,
      sum_congr rfl fun v (hv : v ∈ range k) => show b k * (a v * T (min k v) (max k v)) = T v k * (a v * b k) by
        rw [min_eq_right (mem_range.1 hv).le, max_eq_left (mem_range.1 hv).le]; ring,
      sum_congr rfl fun u (hu : u ∈ range k) => show (T u k * if u = k then a u * b u else a u * b k + a k * b u) = T u k * (a u * b k) + T u k * (a k * b u) by
        rw [if_neg (mem_range.1 hu).ne]; ring, sum_add_distrib]
    ring

theorem bilinear_pt [A : Arith.Laws] (ps : Slice (Std.Array Usize 2#usize)) (hV : IsVectors V k a) (h : Pt x.val (256 * (k * (k + 1) / 2)) f) (hn : ps.length ≤ 2 ^ 16)
    (hps : ∀ p ∈ pairs ps.val, p.1 < a.length ∧ p.2 < a.length) : V.bilinear x ps ⦃ r => Pt r.val (256 * ps.length) fun m =>
      let p := (pairs ps.val)[m / 256]!; let i := m % 256
      ∑ u ∈ range k, ∑ v ∈ Ico u k, f (256 * place k u v + i) * if u = v then entry k a p.1 u i * entry k a p.2 u i
        else entry k a p.1 u i * entry k a p.2 v i + entry k a p.1 v i * entry k a p.2 u i ⦄ := by
  have dv := degree_val; have lv := lanes_val; have := usize_big; have := hV.2.2.1; have hk := hV.2.2.2.1; have h1 := hV.1; have h2 := hV.2.1
  have kk : k * k ≤ 64 * 64 := Nat.mul_le_mul hk hk
  have kn : k * a.length ≤ 64 * 256 := Nat.mul_le_mul hk hV.2.2.1
  unfold glaze_lasting_levers.ring.Vectors.bilinear
  have m1 : glaze_lasting_samples.params.DEGREE.val * ps.len.val = 256 * ps.length := by rw [dv]; simp
  have m2 : V.rank.val * V.rank.val = k * k := by rw [h2]
  have m3 : V.rank.val * V.samples.val = k * a.length := by rw [h2, h1]
  step as ⟨i, hi⟩
  step with zeros_spec as ⟨o, ho⟩
  simp only [secret_new, bind_tc_ok]
  have : alloc.vec.from_elem core.clone.CloneBool false V.samples ⦃ r => r.val.length = a.length ⦄ := by
    step as ⟨r, hr⟩ <;> first | rfl | simp [hr, h1]
  step with this as ⟨l0, hl0⟩
  step with leads_spec ps _ hps l0 hl0 as ⟨leads, hl, hlead⟩
  step as ⟨i3, hi3⟩
  step with fours_spec as ⟨w, hw⟩
  step as ⟨i4, hi4⟩
  step with fours_spec as ⟨q, hq⟩
  step as ⟨i5, hi5⟩
  step with fours_spec as ⟨s, hs⟩
  step as ⟨c, hc⟩
  rw [dv, lv] at hc
  unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1
  generalize hF : (fun m => let p := (pairs ps.val)[m / 256]!; let i := m % 256
      ∑ u ∈ range k, ∑ v ∈ Ico u k, f (256 * place k u v + i) * if u = v then entry k a p.1 u i * entry k a p.2 u i
        else entry k a p.1 u i * entry k a p.2 v i + entry k a p.1 v i * entry k a p.2 u i) = F
  refine range_loop _ 64 (fun g (s : alloc.vec.Vec zq.Zq × Fours × Fours × Fours) => Pt s.1.val (256 * ps.length) (cols F g 0) ∧
    s.2.1.val.length = k * k ∧ s.2.2.1.val.length = k * k ∧ s.2.2.2.val.length = k * a.length) _ _ _ hc (by simp)
    ⟨by rw [ho, hi, m1]; exact (Pt.replicate A.zero _).congr fun _ _ => by simp [cols], by simp [hw, hi3, m2], by simp [hq, hi4, m2], by simp [hs, hi5, m3]⟩ ?_ ?_
  · rintro g it it' ⟨s, w, q, r⟩ hg e ⟨hs, hw, hq, hr⟩
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1.body
    simp only [e, bind_tc_ok]
    refine spec_bind (lay hk h2 g hg h hw hq) ?_
    rintro ⟨w1, q1⟩ hh
    dsimp only at hh ⊢
    step with all_samples hV g hg hl hh hr as ⟨r1, hr1⟩
    step with all_products ps hV g hg hn hps hr1 hs (fun p hp l hl' => by
      rw [← hF]; dsimp only
      rw [show (256 * p + (4 * g.val + l)) / 256 = p by omega, show (256 * p + (4 * g.val + l)) % 256 = 4 * g.val + l by omega]
      unfold rowOf
      split
      · exact (square_sum (fun u v => f (256 * place k u v + (4 * g.val + l))) _ _ k).symm
      · next c =>
        have same : (pairs ps.val)[p]!.1 = (pairs ps.val)[p]!.2 := by by_contra z; exact c (hlead p hp z)
        rw [← same]
        refine sum_congr rfl fun u _ => ?_
        rw [sum_Ico_eq_sum_range, mul_sum]
        refine sum_congr rfl fun d _ => ?_
        split_ifs with z
        · rw [← z]; ring
        · ring) as ⟨s1, hs1⟩
    exact ⟨_, rfl, hs1, hh.1, hh.2.1, hr1.1⟩
  · rintro it ⟨s, w, q, r⟩ e ⟨hs, _⟩
    unfold glaze_lasting_levers.ring.Vectors.bilinear_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.congr fun m _ => by rw [cols, if_pos (by omega)]⟩
end Refine.GlazeLevers.Ring
