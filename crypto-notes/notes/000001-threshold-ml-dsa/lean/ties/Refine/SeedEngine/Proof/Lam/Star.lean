import Refine.SeedEngine.Proof.Lam.StarLoops
/-! # Stars -/
noncomputable section
namespace Refine.SeedEngine.Polys
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Finset Refine.SeedEngine.Proof
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}

section
variable (L : Laws I φ) {B : ℕ} (hw : ∀ a, I.wide a ⦃ r => w64 R r = φ a ∧ r.val < B ⦄) (hB : 0 < B)
include L hw hB
theorem star_on_spec {m : ℕ} {z : R} (root : modulusE m z = 0) (e : small.Small) (he : IsSmall e m) (v s : Slice U64) {p count : ℕ}
    (hp : 1 ≤ p) (hc : 256 ∣ count) (hs : s.val.length = m * (256 * p)) (hv : v.val.length = m * (p * count)) :
    lam.star_on I e v s ⦃ r => r.val.length = m * count ∧ (∀ u ∈ r.val, u.val < B) ∧ ∀ i < count,
      laneAt z m count r.val i = starAt p (laneAt z m (p * count) v.val) (laneAt z m (256 * p) s.val) (i / 256) (i % 256) ⦄ := by
  obtain ⟨em, m2, m8, lo, el⟩ := small_facts he
  have hm := he.1
  subst em
  have L0 := L.lane (l := 0) (by norm_num)
  have cl := clone_array (N := 256#usize) L.clone
  have cl8 {N : Usize} := clone_array (N := N) (lanes_clone L)
  have sm8 : 8 / e.m.val * e.m.val = 8 ∧ 0 < 8 / e.m.val := by rcases hm with q | q | q <;> simp [q]
  have := s.property
  have := v.property
  unfold lam.star_on lam.star_on_loop1
  step as ⟨i1, e1⟩
  step as ⟨n, en⟩
  have en : n.val = p := by rw [en, e1]; simp [hs, Nat.mul_div_cancel_left _ (show 0 < e.m.val by omega)]
  step as ⟨i3, e3⟩
  step as ⟨cnt, ec⟩
  have ec : cnt.val = count := by
    rw [ec, e3, en]; simp [hv, Nat.mul_div_cancel_left _ (show 0 < e.m.val by omega), Nat.mul_div_cancel_left _ (show 0 < p by omega)]
  subst en ec
  have b0 : e.m.val * cnt.val ≤ e.m.val * (n.val * cnt.val) := Nat.mul_le_mul_left _ (Nat.le_mul_of_pos_left _ hp)
  have b1 : n.val * e.m.val ≤ e.m.val * (256 * n.val) := by rw [Nat.mul_comm]; exact Nat.mul_le_mul_left _ (by omega)
  step with room_new L as ⟨room, hr⟩
  step as ⟨side, es⟩
  have es : side.val = 8 / e.m.val := es
  step as ⟨i4, e4⟩
  step as ⟨out, eo, lo'⟩
  refine spec_bind (spec_all (n := 8) (by norm_num) fun l hl => zero_spec (L.lane hl)) fun z0 hz0 => ?_
  step as ⟨calls, ek⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl8 _)) fun right ⟨er, lr⟩ => ?_
  step with zero_spec L0 as ⟨z1, _⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl8 _)) fun left ⟨_, ll⟩ => ?_
  step with lanes_default L as ⟨z2, _⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl8 _)) fun sum ⟨_, ls⟩ => ?_
  step with zero_spec L as ⟨z3, _⟩
  step as ⟨i6, e6⟩
  step as ⟨i7, e7⟩
  refine spec_bind (alloc.vec.from_elem_spec _ _ _ (cl _)) fun rows ⟨_, lw⟩ => ?_
  step as ⟨total, et⟩
  have lr : right.val.length = calls.val := lr
  have lw : rows.val.length = 2 * e.m.val - 1 := by rw [← e6, ← e7]; exact lw
  have c1 : n.val ≤ right.val.length * side.val := by
    have := Nat.div_add_mod (n.val + side.val - 1) side.val
    have := Nat.mod_lt (n.val + side.val - 1) (show 0 < side.val by omega)
    rw [lr, ek, Nat.mul_comm]; omega
  have c2 (k : ℕ) (hk : k < right.val.length) : 8 / e.m.val * k < n.val := by
    have := Nat.mul_le_mul_left side.val (Nat.succ_le_of_lt hk)
    have := Nat.div_add_mod (n.val + side.val - 1) side.val
    rw [lr, ek, Nat.mul_succ] at *
    rw [← es]; omega
  refine spec_bind (turn_all L e.m n side total s right rows hm es et hs c1 (fun k j a => ?zero) (by omega)) ?_
  case zero =>
    by_cases hj : j < 8
    · rw [er]; exact rd_replicate (φ := cell (cell φ j) a) _ (hz0 j hj a) k
    · rw [er, rd_replicate']
      split
      · exact cell_past _ (by simp; omega) a
      · rfl
  rintro ⟨right', rows'⟩ ⟨lr', lw', hS⟩
  step as ⟨groups, eg⟩
  refine spec_bind (index_loop _ (fun k (r : lam.eight.Room W × alloc.vec.Vec U64 × Eights W × Longs W × Rows W) => Roomy r.1 ∧
      r.2.1.val.length = e.m.val * cnt.val ∧ (∀ u ∈ r.2.1.val, u.val < B) ∧ r.2.2.1.val.length = 1 ∧ r.2.2.2.1.val.length = 1 ∧
      r.2.2.2.2.val.length = 2 * e.m.val - 1 ∧ ∀ i < cnt.val, i / 256 < k → laneAt z e.m.val cnt.val r.2.1.val i =
        starAt n.val (laneAt z e.m.val (n.val * cnt.val) v.val) (laneAt z e.m.val (256 * n.val) s.val) (i / 256) (i % 256))
    (fun r => r.1.val.length = e.m.val * cnt.val ∧ (∀ u ∈ r.1.val, u.val < B) ∧ ∀ i < cnt.val, laneAt z e.m.val cnt.val r.1.val i =
        starAt n.val (laneAt z e.m.val (n.val * cnt.val) v.val) (laneAt z e.m.val (256 * n.val) s.val) (i / 256) (i % 256)) _ _ _ (by simp)
    ⟨hr, lo'.trans e4, fun u hu => by rw [eo] at hu; rw [List.eq_of_mem_replicate hu]; exact hB, ll, ls, lw'.trans lw,
      fun i _ h => by simp at h⟩ ?_ ?_) ?_
  · rintro g it it' ⟨rm, t, lf, sm', rw'⟩ hg e' ⟨hr, lt, bt, ll, ls, lw, ht⟩
    dsimp only at hr lt bt ll ls lw ht
    have hg' : 256 * g.val + 256 ≤ cnt.val := by omega
    simp only [lam.star_on_loop1.body, e', bind_tc_ok]
    step with lend_vec as ⟨s0, k0, es0, f0⟩
    step with zero_spec L as ⟨z4, hz⟩
    refine spec_bind (fill_spec s0 z4 (cl _)) fun s1 h1 => ?_
    refine spec_bind (meet_all L z e.m n cnt g v rm right' lf sm' (k0 s1) hm hv hg' hr ll ls (by simp [f0, h1, es0, lw])
      (lr' ▸ c2) (lr' ▸ es ▸ c1) hS) ?_
    rintro ⟨rm', lf', sm'', rw''⟩ ⟨hr', ll', ls', lw', h2⟩
    dsimp only at hr' ll' ls' lw' h2
    step with lend_vec as ⟨s2, k2, es2, f2⟩
    refine spec_bind (lower_spec L root ⟨e.m, e.low⟩ he s2 (by rw [es2, lw'])) fun s3 ⟨l3, h3⟩ => ?_
    refine spec_bind (write_rows hw e.m cnt g t (k2 s3) lt bt (by rw [f2, l3, es2, lw']; omega) hg') fun y ⟨ly, by', hy⟩ =>
      (spec_ok _).2 ⟨_, rfl, hr', ly.trans lt, by', ll', ls', by dsimp only; rw [f2, l3, es2, lw'], fun i hi hi' => ?_⟩
    dsimp only
    rw [laneAt, sm_congr fun c hc => hy c hc i hi]
    by_cases q : i / 256 = g.val
    · simp only [q, if_true]
      rw [f2, h3, es2, h2 _ (Nat.mod_lt _ (by norm_num)), f0, h1, sm_zero fun c _ => rows_zero hz _ _ c, zero_add, starAt,
        sum_congr rfl fun c _ => sum_comm, sum_comm]
      refine sum_congr rfl fun l _ => ?_
      rw [← meets_sm]
      exact sum_congr rfl fun b _ => rfl
    · simp only [q, if_false]
      exact ht i hi (by omega)
  · rintro it it' ⟨rm, t, lf, sm', rw'⟩ e' ⟨-, lt, bt, -, -, -, ht⟩
    simp only [lam.star_on_loop1.body, e', bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lt, bt, fun i hi => ht i hi (by omega)⟩
  · rintro ⟨t, lf, sm', rw'⟩ h
    exact spec_bind (((wipes_lanes L).arrays _).vec _) fun _ _ => spec_bind (((wipes_lanes L).arrays _).vec _) fun _ _ =>
      spec_bind (((wipes_lanes L).arrays _).vec _) fun _ _ => spec_bind ((L.wipes.arrays _).vec _) fun _ _ => (spec_ok _).2 h
end

theorem Plain.star {w : ℕ} {val : W → ℕ} (P : Plain I w val) (hv : ∀ a, val a < 2 ^ w) {m} (e : small.Small) (he : IsSmall e m) (x s : Slice U64)
    {p count : ℕ} (hp : 1 ≤ p) (hc : 256 ∣ count) (hs : s.val.length = m * (256 * p)) (hx : x.val.length = m * (p * count)) :
    lam.star_on I e x s ⦃ r => r.val.length = m * count ∧ Under w r.val ∧ ∀ k ≤ w, ∀ i < count,
      laneG m k count r.val i = starAt p (laneG m k (p * count) x.val) (laneG m k (256 * p) s.val) (i / 256) (i % 256) ⦄ := by
  refine spec_mono (spec_all (n := w + 1) (by omega) fun k hk => star_on_spec (P.laws _ (two_pow_G m (n := k) (by omega)))
    (fun a => spec_mono (P.wide a) fun _ h => ⟨congrArg Nat.cast h, h ▸ hv a⟩) (Nat.two_pow_pos w) (root_G m k) e he x s hp hc hs hx)
    fun r h => ⟨(h 0 (by omega)).1, (h 0 (by omega)).2.1, fun k hk i hi => ?_⟩
  simp only [funext (laneG_at m k _ _)]
  exact (h k (by omega)).2.2 i hi

theorem star_spec (_ : Words64) {m} (e : small.Small) (he : IsSmall e m) (n : Usize) (x s : Slice U64) {p count : ℕ}
    (hp : 1 ≤ p) (hc : 256 ∣ count) (hs : s.val.length = m * (256 * p)) (hx : x.val.length = m * (p * count)) :
    lam.star e x s n ⦃ r => r.val.length = m * count ∧ Under (wordBits n.val) r.val ∧ ∀ w ≤ wordBits n.val, ∀ i < count,
      laneG m w count r.val i = starAt p (laneG m w (p * count) x.val) (laneG m w (256 * p) s.val) (i / 256) (i % 256) ⦄ := by
  obtain ⟨em, m2, m8, -⟩ := small_facts he
  have n0 : 0 < m * (256 * p) := Nat.mul_pos (by omega) (by omega)
  have d1 : s.val.length % (256 * m) = 0 := by rw [hs, Nat.mul_left_comm, ← Nat.mul_assoc, Nat.mul_mod_right]
  have d2 : x.val.length % s.val.length = 0 := by
    obtain ⟨runs, rfl⟩ := hc
    rw [hx, hs, show m * (p * (256 * runs)) = m * (256 * p) * runs by ring, Nat.mul_mod_right]
  unfold lam.star wordBits
  step as ⟨b, hb⟩
  have : ¬ b = true := by rw [hb]; scalar_tac
  step
  step as ⟨i, ei⟩
  simp only [core.num.Usize.is_multiple_of, UScalar.is_multiple_of, Slice.len_val, Slice.length, ei, em, d1, d2, bind_tc_ok]
  step
  step
  split <;> rename_i c
  · rw [if_pos (by scalar_tac)]; exact plain32.star (fun a => a.hBounds) e he x s hp hc hs hx
  · rw [if_neg (by scalar_tac)]; exact plain64.star (fun a => a.hBounds) e he x s hp hc hs hx

end Refine.SeedEngine.Polys
