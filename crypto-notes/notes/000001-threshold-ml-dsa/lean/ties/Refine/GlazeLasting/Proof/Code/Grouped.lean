import Refine.GlazeLasting.Proof.Code.Tables
/-! # Rows in groups of four: encode_grouped and dots -/
noncomputable section
namespace Refine.GlazeLasting.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset
open Refine.Moulin (secret_deref secret_deref_mut secret_new)

/-- The values with the sign turned at the even places below 2 k. -/
def flipped (v : List ZQ) (k : ℕ) : List ZQ := (List.range v.length).map fun i => if i % 2 = 0 ∧ i < 2 * k then -v[i]! else v[i]!
theorem flipped_get (v : List ZQ) {k r j : ℕ} (hk : v.length ≤ 2 * k) (hj : j < 12) : (flipped v k).getD (12 * r + j) 0 = turned 12 (v.drop (12 * r)) j := by
  rw [turned, show (v.drop (12 * r)).getD j 0 = v.getD (12 * r + j) 0 by simp [List.getD_eq_getElem?_getD], sg]
  by_cases h : 12 * r + j < v.length
  · rw [← bang_z, flipped, range_get _ h, bang_z]
    by_cases p : j % 2 = 0
    · rw [if_pos (by omega), if_neg (by omega)]; simp
    · rw [if_neg (by omega), if_pos (by omega)]; simp
  · rw [List.getD_eq_default _ _ (by simp [flipped]; omega), List.getD_eq_default _ _ (by omega), mul_zero]
theorem fours_spec (z : zq.four.Four) (n : Usize) : alloc.vec.from_elem zq.four.Four.Insts.CoreCloneClone z n ⦃ r => r.val = List.replicate n.val z ⦄ := by
  step as ⟨r, hr⟩
  all_goals first | assumption | rfl
variable [L : Arith.Laws] [K : Quad.Laws]

omit K in
theorem flip_loop (x : alloc.vec.Vec zq.Zq) {v} (h : AreZ x.val v) (n : Usize) (hn : n.val = (v.length + 1) / 2) :
    code.encode_grouped_loop0 ⟨0#usize, n⟩ x ⦃ r => AreZ r.val (flipped v n.val) ⦄ := by
  unfold code.encode_grouped_loop0
  refine index_loop _ (fun k (s : alloc.vec.Vec zq.Zq) => AreZ s.val (flipped v k)) _ _ _ _ (by simp)
    (.of_fun h.length fun i hi => by simpa using h.get! (h.length ▸ hi)) ?_ ?_
  · intro i it it' s hi en hs
    have l : s.val.length = v.length := by simpa [flipped] using hs.length
    have big : s.val.length ≤ Usize.max := s.property
    unfold code.encode_grouped_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨i1, e1⟩
    step as ⟨z, ez⟩
    have hz : IsZ z v[2 * i.val]! := by
      have := hs.get (i := i1.val) (by omega)
      rwa [← ez, e1, flipped, range_get _ (by omega), if_neg (by omega)] at this
    step with L.neg hz as ⟨z1, ez1⟩
    step as ⟨i2, e2⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, .of_fun (by simp [eb, l]) fun j hj => ?_⟩
    rw [eb, alloc.vec.Vec.set_val_eq, get_set, e2]
    by_cases c : j = 2 * i.val
    · rw [if_pos ⟨c, by omega⟩, if_pos (by omega), c]; exact ez1
    · have := hs.get! (i := j) (by omega)
      rw [flipped, range_get _ hj] at this
      rw [if_neg (by tauto)]
      simpa only [show (j % 2 = 0 ∧ j < 2 * (i.val + 1)) ↔ (j % 2 = 0 ∧ j < 2 * i.val) by omega] using this
  · intro it it' s en hs
    unfold code.encode_grouped_loop0.body
    simp only [en, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩

omit L in
theorem gather_loop (x : alloc.vec.Vec zq.Zq) {v} (h : AreZ x.val v) (g : Usize) (hg : g.val ≤ 2 ^ 24) (four : Std.Array zq.four.Four 12#usize) :
    code.encode_grouped_loop1_loop0 ⟨0#usize, params.WIDTH⟩ four x g ⦃ r =>
      ∀ j < 12, IsFour (2 ^ 27) r.val[j]! fun l => v.getD (12 * (4 * g.val + l) + j) 0 ⦄ := by
  unfold code.encode_grouped_loop1_loop0
  have big := usize_big
  have w := width_val; have lv := lanes_val
  refine spec_mono (fill_loop _ (fun j y => IsFour (2 ^ 27) y fun l => v.getD (12 * (4 * g.val + l) + j) 0) 0#usize params.WIDTH four (by simp) (by simp) ?_ ?_) ?_
  · intro j it it' o _ hj en _ _
    have hj : j.val < 12 := by simpa using hj
    unfold code.encode_grouped_loop1_loop0.body
    simp only [en, bind_tc_ok]
    step as ⟨i, ei⟩
    have ei : i.val = 48 := by rw [ei, w, lv]
    have f : i.val * g.val ≤ Usize.max := by rw [ei]; omega
    step as ⟨i1, e1⟩
    rw [ei] at e1
    step as ⟨i2, e2⟩
    step with K.gather (alloc.vec.Vec.deref x) i2 params.WIDTH (v := v) (by simpa using h) (by omega) as ⟨y, ey⟩
    step as ⟨a, ea⟩
    exact ⟨y, ey.congr fun l _ => by rw [w, show i2.val + 12 * l = 12 * (4 * g.val + l) + j.val by omega], by rw [ea]⟩
  · intro it it' a en
    unfold code.encode_grouped_loop1_loop0.body
    simp [en]
  · exact fun r ⟨h1, _⟩ j hj => h1 j (by simp) (by simpa using hj)

omit L in
theorem sums_loop {t} (et : code.FROM_ROW = ok t) (ht : Sized 12#usize 31#usize t) (four : Std.Array zq.four.Four 12#usize) {f : ℕ → ℕ → ZQ}
    (h : ∀ j < 12, IsFour (2 ^ 27) four.val[j]! (f j)) (c : Usize) (hc : c.val < 31) :
    code.encode_grouped_loop1_loop1_loop0 ⟨0#usize, params.WIDTH⟩ four c zq.four.Sums.ZERO ⦃ s =>
      IsSums (12 * 2 ^ 55) s fun l => ∑ j ∈ range 12, (wt 12 (j + 1) (13 + c.val) : ℕ) * f j l ⦄ := by
  unfold code.encode_grouped_loop1_loop1_loop0
  have lt : t.val.length = 31 := by simpa using t.property
  have lf : four.val.length = 12 := by simpa using four.property
  refine index_loop _ (fun k s => IsSums (k * 2 ^ 55) s fun l => ∑ j ∈ range k, (wt 12 (j + 1) (13 + c.val) : ℕ) * f j l) _ _ _ _ (by simp)
    (K.sums_zero.congr (by simp) |>.mono (by simp)) ?_ ?_
  · intro j it it' s hj en hs
    have hj : j.val < 12 := by simpa using hj
    unfold code.encode_grouped_loop1_loop1_loop0.body
    simp only [en, bind_tc_ok, et]
    step as ⟨y, ey⟩
    step as ⟨a, ea⟩
    have la : a.val.length = 12 := by simpa using a.property
    step as ⟨k, ek⟩
    have vk : k.val = wt 12 (j.val + 1) (13 + c.val) := by
      rw [ek, ← getElem!_pos a.val j.val (by omega), ea, ← getElem!_pos t.val c.val (by omega), ht _ (by simpa using hc) j hj]; rfl
    have hy : IsFour (2 ^ 27) y (f j.val) := by rw [ey, ← getElem!_pos four.val j.val (by omega)]; exact h _ hj
    have small := row_small _ hc _ hj
    step with K.add_small k hs hy (by omega) (by omega) as ⟨s1, e1⟩
    exact ⟨s1, rfl, (e1.congr fun l _ => by rw [sum_range_succ, vk]).mono (by omega)⟩
  · intro it it' s en hs
    unfold code.encode_grouped_loop1_loop1_loop0.body
    simp only [en, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by simpa using hs⟩

omit L in
theorem columns_loop {t} (et : code.FROM_ROW = ok t) (ht : Sized 12#usize 31#usize t) (n g : Usize) (hg : g.val < n.val)
    (four : Std.Array zq.four.Four 12#usize) {f : ℕ → ℕ → ZQ} (h : ∀ j < 12, IsFour (2 ^ 27) four.val[j]! (f j)) (T : ℕ → Cols)
    (e : ∀ l < 4, ∀ c : Fin 31, T (4 * g.val + l) c = ∑ j ∈ range 12, (wt 12 (j + 1) (13 + c.val) : ℕ) * f j l) (s : alloc.vec.Vec zq.four.Four)
    (hs : Cells s.val n.val fun c k y => k < g.val → ∀ hc : c < 31, IsFour (2 ^ 28) y fun l => T (4 * k + l) ⟨c, hc⟩) :
    code.encode_grouped_loop1_loop1 ⟨0#usize, params.COLUMNS⟩ n four s g ⦃ s' =>
      Cells s'.val n.val fun c k y => k < g.val + 1 → ∀ hc : c < 31, IsFour (2 ^ 28) y fun l => T (4 * k + l) ⟨c, hc⟩ ⦄ := by
  unfold code.encode_grouped_loop1_loop1
  refine index_loop _ (fun m (s : alloc.vec.Vec zq.four.Four) => Cells s.val n.val fun c k y => k < g.val ∨ (k = g.val ∧ c < m) →
    ∀ hc : c < 31, IsFour (2 ^ 28) y fun l => T (4 * k + l) ⟨c, hc⟩) _ _ _ _ (by simp) (hs.mono fun c _ r' _ y hy k => hy (by simpa using k)) ?_ ?_
  · intro c it it' s hc en hs
    have hc : c.val < 31 := by simpa using hc
    have lt := cell_lt hc hg
    have l := hs.1
    have big : s.val.length ≤ Usize.max := s.property
    unfold code.encode_grouped_loop1_loop1.body
    simp only [en, bind_tc_ok]
    step with sums_loop et ht four h c hc as ⟨m, hm⟩
    step with K.reduce hm (by norm_num) as ⟨y, hy⟩
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    step as ⟨_, back, _, eb⟩
    refine ⟨_, rfl, ?_⟩
    simp only [eb, alloc.vec.Vec.set_val_eq, e1, ei]
    exact hs.set hc hg (fun _ _ => (hy.mono (by norm_num)).congr fun l hl => (e l hl ⟨_, hc⟩).symm) fun c' _ r' _ ne y hy k => hy (by omega)
  · intro it it' s en hs
    unfold code.encode_grouped_loop1_loop1.body
    simp only [en, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs.mono fun c hc r' _ y hy k => hy (by simp; omega)⟩

theorem grouped_ok (x : Slice zq.Zq) (v) (h : AreZ x.val v) (few : v.length ≤ 2 ^ 24) : code.encode_grouped x ⦃ g => IsGrouped g (encode v) ⦄ := by
  have hl := h.length
  have big := usize_big
  obtain ⟨t, et, ht⟩ := from_row
  unfold code.encode_grouped code.encode_grouped_loop1
  have w := width_val; have cv := columns_val; have lv := lanes_val
  step as ⟨n, en⟩
  have en : n.val = (v.length + 11) / 12 := by rw [en, w]; simp [hl]
  step as ⟨m, em⟩
  have em : m.val = (n.val + 3) / 4 := by rw [em, lv]; rfl
  refine spec_bind (alloc.slice.Slice.to_vec_spec zq.Zq.Insts.CoreCloneClone x fun _ _ => rfl) fun y ey => ?_
  have hy : AreZ y.val v := by rw [ey] at h; exact h
  step as ⟨i, ei⟩
  step with fours_spec as ⟨z, ez⟩
  step as ⟨k, ek⟩
  have ek : k.val = (v.length + 1) / 2 := by rw [ek]; simp [hy.length]
  step with flip_loop y hy k ek as ⟨y1, h1⟩
  refine spec_bind (index_loop _ (fun g (s : Std.Array zq.four.Four 12#usize × alloc.vec.Vec zq.four.Four) => Cells s.2.val m.val fun c k y => k < g →
      ∀ hc : c < 31, IsFour (2 ^ 28) y fun l => (encode v).getD (4 * k + l) 0 ⟨c, hc⟩)
    (fun (s : alloc.vec.Vec zq.four.Four) => Cells s.val m.val fun c k y => k < m.val → ∀ hc : c < 31, IsFour (2 ^ 28) y fun l => (encode v).getD (4 * k + l) 0 ⟨c, hc⟩)
    _ _ _ (by simp) ⟨by rw [ez, List.length_replicate, ei, cv], fun _ _ _ _ k => by simp at k⟩ ?_ ?_) fun s hs => ?_
  · rintro g it it' ⟨four, s⟩ hg e hs
    unfold code.encode_grouped_loop1.body
    simp only [e, bind_tc_ok]
    step with gather_loop y1 h1 g (by omega) four as ⟨f1, hf⟩
    step with columns_loop et ht m g hg f1 hf (fun r => (encode v).getD r 0) (fun l _ c => by
      rw [encode_get, row_eval]; exact sum_congr rfl fun j hj => by rw [flipped_get v (by omega) (mem_range.1 hj)]) s hs as ⟨s1, hs1⟩
    exact ⟨_, rfl, hs1⟩
  · rintro it it' ⟨four, s⟩ e hs
    unfold code.encode_grouped_loop1.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hs⟩
  · simp only [spec_ok]
    exact ⟨by simp [en], by simp [em, en], hs.1, fun c k hk => hs.2 c c.2 k hk hk c.2⟩
end Refine.GlazeLasting.Code
