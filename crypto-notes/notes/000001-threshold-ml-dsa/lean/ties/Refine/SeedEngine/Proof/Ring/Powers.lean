import Refine.SeedEngine.Proof.Ring.Grid
/-! # Elements times powers, and one turn of a star -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable (w64' : Words64) (L : Laws I φ) (root : modulusK x = 0)
include w64' L root

theorem by_powers_spec (a powers : Slice (Poly W)) (count : Usize) (h0 : 0 < powers.val.length) (h8 : powers.val.length ≤ 8)
    (hc : count.val ≤ a.val.length) (hc' : count.val < 2 ^ 40) : check.ring.by_powers I a powers count ⦃ r =>
      r.val.length = count.val * powers.val.length ∧ ∀ j < count.val * powers.val.length,
        rd (ev φ x) r.val j = rd (ev φ x) a.val (j / powers.val.length) * rd (ev φ x) powers.val (j % powers.val.length) ⦄ := by
  unfold check.ring.by_powers check.ring.by_powers_loop
  have b : count.val * powers.val.length ≤ 2 ^ 40 * 8 := Nat.mul_le_mul hc'.le h8
  refine spec_bind (mul_ok w64' count _ (by rw [len_val]; omega)) fun i ei => ?_
  rw [len_val] at ei
  rw [← ei]
  refine index_loop _ (fun k (r : alloc.vec.Vec (Poly W)) => Pushed (ev φ x) (fun j =>
    rd (ev φ x) a.val (j / powers.val.length) * rd (ev φ x) powers.val (j % powers.val.length)) k r.val) _ _ _ _ (by simp) (pushed_nil ..) ?_ ?_
  · rintro j it it' out hj e g
    simp only [check.ring.by_powers_loop.body, e, bind_tc_ok]
    have := g.1
    refine spec_bind (div_ok j _ (by rw [len_val]; omega)) fun i1 e1 => ?_
    rw [len_val] at e1
    have : j.val / powers.val.length < count.val := Nat.div_lt_of_lt_mul (by rw [Nat.mul_comm]; omega)
    refine spec_bind (slice_at a i1 (by omega)) fun a1 h1 => spec_bind (rem_ok j _ (by rw [len_val]; omega)) fun i2 e2 => ?_
    rw [len_val] at e2
    refine spec_bind (slice_at powers i2 (by rw [e2]; exact Nat.mod_lt _ h0)) fun a2 h2 => spec_bind (times_spec L root a1 a2) fun a3 h3 => ?_
    refine spec_bind (push_ok w64' out a3 (by omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, ?_⟩
    rw [eo]
    exact g.push (by rw [h3, ← e1, ← e2, h1.rd, h2.rd])
  · rintro it it' out e g
    simp only [check.ring.by_powers_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

omit root in
theorem cut_all_spec (x : R) (a : Slice (Poly W)) (h : a.val.length < 2 ^ 60) : check.ring.cut_all I a ⦃ r => r.val.length = a.val.length ∧
    ∀ i s, At r.val i s → IsSpread φ x s (rd (ev φ x) a.val i) ⦄ := by
  unfold check.ring.cut_all check.ring.cut_all_loop
  refine index_loop _ (fun k (r : alloc.vec.Vec (lam.Spread W)) => r.val.length = k ∧ ∀ i s, At r.val i s → IsSpread φ x s (rd (ev φ x) a.val i))
    _ _ _ _ (by simp) ⟨rfl, fun i s h => by simp [At] at h⟩ ?_ ?_
  · rintro j it it' out hj e ⟨g1, g2⟩
    simp only [check.ring.cut_all_loop.body, e, bind_tc_ok]
    rw [len_val] at hj
    refine spec_bind (slice_at a j hj) fun a1 h1 => spec_bind (of_spec L x a1) fun s hs => ?_
    refine spec_bind (push_ok w64' out s (by omega)) fun o eo => (spec_ok _).2 ⟨_, rfl, by simp [eo, g1], fun i t ht => ?_⟩
    rw [At, eo] at ht
    by_cases c : i < out.val.length
    · rw [List.getElem?_append_left c] at ht; exact g2 i t ht
    · rw [List.getElem?_append_right (by omega)] at ht
      have : i = j.val := by
        by_contra k
        rw [List.getElem?_eq_none (by simp; omega)] at ht; cases ht
      subst this
      rw [g1, Nat.sub_self] at ht
      obtain rfl : s = t := by simpa using ht
      rwa [h1.rd]
  · rintro it it' out e g
    simp only [check.ring.cut_all_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

omit root in
theorem add_shifted_spec (x : R) (wide : Array W 512#usize) (t : Poly W) (shift : Usize) (h : shift.val ≤ 256) :
    check.ring.add_shifted I wide t shift ⦃ r => ev φ x r = ev φ x wide + x ^ shift.val * ev φ x t ⦄ := by
  unfold check.ring.add_shifted check.ring.add_shifted_loop
  refine index_loop _ (fun k (r : Array W 512#usize) => ev φ x r = ev φ x wide + x ^ shift.val * sm x k (rd φ t.val)) _ _ _ _
    (by simp) (by simp [sm]) ?_ ?_
  · rintro a it it' r ha e g
    have ha : a.val < 256 := ha
    simp only [check.ring.add_shifted_loop.body, e, bind_tc_ok]
    refine spec_bind (add_ok w64' shift a (by omega)) fun i ei => spec_bind (array_at r i (by simp; omega)) fun t1 h1 => ?_
    refine spec_bind (array_at t a (by simp; omega)) fun t2 h2 => spec_bind (L.add t1 t2) fun t3 h3 => ?_
    refine spec_bind (add_ok w64' shift a (by omega)) fun i1 e1 => spec_bind (array_put r i1 t3 (by simp; omega)) fun r' er => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_⟩
    have : r.val.length = 512 := len_array r
    rw [ev, er, sm_set φ x r.val t3 (by simp; omega) (by omega), ← ev, g, sm_succ, h3, e1, ← ei, h1.rd, h2.rd, ei, pow_add]
    ring
  · rintro it it' r e g
    simp only [check.ring.add_shifted_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, g⟩

omit w64' root in
theorem less_at {β : Type} (x : R) (out sum : Poly W) (i : Usize) (hi : i.val < 256) {k : Poly W → Result β} {post : β → Prop}
    (h : ∀ r : Poly W, ev φ x r = ev φ x out - rd φ sum.val 0 * x ^ i.val → k r ⦃ post ⦄) :
    (do let t ← Array.index_usize out i; let s ← Array.index_usize sum 0#usize; let u ← I.sub t s; let r ← Array.update out i u; k r) ⦃ post ⦄ := by
  refine spec_bind (array_at out i (by simpa using hi)) fun t h1 => spec_bind (array_at sum 0#usize (by simp)) fun s h2 => ?_
  refine spec_bind (L.sub t s) fun u h3 => spec_bind (array_put out i u (by simpa using hi)) fun r er => h r ?_
  have : out.val.length = 256 := len_array out
  have h2 : rd φ sum.val 0 = φ s := h2.rd φ
  rw [ev, er, sm_set φ x out.val u (by simpa using hi) (by omega), ← ev, h3, h1.rd, h2]
  ring

omit w64' root in
theorem less_last (x : R) (out sum : Poly W) (i : Usize) (hi : i.val < 256) :
    (do let t ← Array.index_usize out i; let s ← Array.index_usize sum 0#usize; let u ← I.sub t s; Array.update out i u)
      ⦃ r => ev φ x r = ev φ x out - rd φ sum.val 0 * x ^ i.val ⦄ := by
  refine spec_bind (array_at out i (by simpa using hi)) fun t h1 => spec_bind (array_at sum 0#usize (by simp)) fun s h2 => ?_
  refine spec_bind (L.sub t s) fun u h3 => spec_mono (array_put out i u (by simpa using hi)) fun r er => ?_
  have : out.val.length = 256 := len_array out
  have h2 : rd φ sum.val 0 = φ s := h2.rd φ
  rw [ev, er, sm_set φ x out.val u (by simpa using hi) (by omega), ← ev, h3, h1.rd, h2]
  ring

theorem next_spec (v t : Poly W) : check.ring.next I v t ⦃ r => x * ev φ x r = ev φ x v + (x ^ 10 + x ^ 5 + x ^ 2) * ev φ x t ⦄ := by
  unfold check.ring.next
  refine spec_bind L.zero fun z hz => spec_bind (array_to_lend _ 256#usize (by simp)) ?_
  rintro ⟨s, back⟩ ⟨es, hb⟩
  simp only [lift, bind_tc_ok]
  have lv : v.val.length = 256 := len_array v
  have lr : (Array.repeat 512#usize z).val.length = 512 := len_array _
  have zr : ∀ i, rd φ (Array.repeat 512#usize z).val i = 0 := fun i => by rw [Array.repeat_val]; exact rd_replicate _ hz i
  generalize Array.repeat 512#usize z = blank at es hb lr zr
  refine spec_bind (copy_spec _ s v.to_slice (by rw [es, List.length_take, lr, to_slice_val, lv]; rfl)) fun s2 e2 => ?_
  have e2 : s2.val = v.val := by rw [e2, to_slice_val]
  have w1 : ev φ x (back s2) = ev φ x v := by
    rw [ev, ev, sm_cut (k := 256) (by simp) fun i h1 h2 => by
      rw [hb, e2, rd_setSlice _ _ _ _ (by omega), if_neg (by omega), zr]]
    exact sm_congr fun i hi => by rw [hb, e2, rd_setSlice _ _ _ _ (by omega), if_pos (by omega)]; rfl
  refine spec_bind (add_shifted_spec w64' L x _ t 2#usize (by simp)) fun w2 h2 => ?_
  refine spec_bind (add_shifted_spec w64' L x _ t 5#usize (by simp)) fun w3 h3 => ?_
  refine spec_bind (add_shifted_spec w64' L x _ t 10#usize (by simp)) fun w4 h4 => ?_
  refine spec_bind (reduce_spec L root w4) fun sum hs => spec_bind (zero_spec L) fun out ho => ?_
  refine spec_bind (array_to_lend _ 255#usize (by simp)) ?_
  rintro ⟨s3, back1⟩ ⟨e3, hb1⟩
  refine spec_bind (array_rest sum 1#usize (by simp)) fun s4 e4 => ?_
  have ls : sum.val.length = 256 := len_array sum
  have lo : out.val.length = 256 := len_array out
  have l4 : s4.val.length = 255 := by simp [e4]
  refine spec_bind (copy_spec _ s3 s4 (by simp [e3, e4])) fun s5 e5 => ?_
  subst e5
  have o1 : x * ev φ x (back1 s5) = ev φ x sum - rd φ sum.val 0 := by
    have a : ev φ x (back1 s5) = sm x 255 fun i => rd φ sum.val (1 + i) := by
      rw [ev, sm_cut (k := 255) (by simp) fun i h1 h2 => by
        rw [hb1, rd_setSlice _ _ _ _ (by simp [l4]), if_neg (by omega), ho]]
      exact sm_congr fun i hi => by rw [hb1, rd_setSlice _ _ _ _ (by simp [l4]), if_pos (by omega), e4, rd_drop]; simp
    have b : ev φ x sum = sm x (1 + 255) (rd φ sum.val) := rfl
    rw [a, b, sm_split]
    simp [sm]
  refine less_at L x _ sum 1#usize (by simp) fun o2 g2 => less_at L x _ sum 4#usize (by simp) fun o3 g3 => ?_
  refine less_at L x _ sum 9#usize (by simp) fun o4 g4 => ?_
  refine spec_mono (less_last L x o4 sum 255#usize (by simp)) fun r g5 => ?_
  simp only [show (1#usize).val = 1 from rfl, show (4#usize).val = 4 from rfl, show (9#usize).val = 9 from rfl,
    show (255#usize).val = 255 from rfl, show (2#usize).val = 2 from rfl, show (5#usize).val = 5 from rfl,
    show (10#usize).val = 10 from rfl] at *
  unfold modulusK at root
  rw [g5, g4, g3, g2]
  linear_combination o1 + hs + h4 + h3 + h2 + w1 - rd φ sum.val 0 * root

omit root in
theorem lanes_spec (xs : Slice U64) (m run b : Usize) (values : Slice W) (hm : 0 < m.val) (hx : xs.val.length < 2 ^ 60)
    (hb : ∀ i < values.val.length, i % m.val * (xs.val.length / m.val) + run.val * (i / m.val) + b.val < xs.val.length) :
    check.ring.lanes I xs m run b values ⦃ r => r.val.length = values.val.length ∧ ∀ i < values.val.length,
      rd φ r.val i = rd (w64 R) xs.val (i % m.val * (xs.val.length / m.val) + run.val * (i / m.val) + b.val) ⦄ := by
  unfold check.ring.lanes check.ring.lanes_loop
  refine spec_bind (div_ok _ m hm) fun count ec => ?_
  rw [len_val] at ec
  rw [← ec] at hb ⊢
  refine index_loop _ (fun k (r : Slice W) => r.val.length = values.val.length ∧ ∀ i < k,
    rd φ r.val i = rd (w64 R) xs.val (i % m.val * count.val + run.val * (i / m.val) + b.val)) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro j it it' r hj e ⟨g1, g2⟩
    simp only [check.ring.lanes_loop.body, e, bind_tc_ok]
    rw [len_val] at hj
    have := hb j.val hj
    refine spec_bind (rem_ok j m hm) fun i1 e1 => spec_bind (mul_ok w64' i1 count (by rw [e1]; omega)) fun i2 e2 => ?_
    refine spec_bind (div_ok j m hm) fun i3 e3 => spec_bind (mul_ok w64' run i3 (by rw [e3]; omega)) fun i4 e4 => ?_
    rw [e1] at e2; rw [e3] at e4
    refine spec_bind (add_ok w64' i2 i4 (by omega)) fun i5 e5 => spec_bind (add_ok w64' i5 b (by omega)) fun i6 e6 => ?_
    refine spec_bind (slice_at xs i6 (by omega)) fun u hu => spec_bind (L.of u) fun t ht => ?_
    refine spec_bind (slice_put r j t (by omega)) fun s es => (spec_ok _).2 ⟨_, rfl, by simp [es, g1], fun i hi => ?_⟩
    rw [es, rd_set]
    split
    · next c => rw [c.1, ← e2, ← e4, ← e5, ← e6, hu.rd, ht]; rfl
    · next c => exact g2 i (by omega)
  · rintro it it' r e g
    simp only [check.ring.lanes_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩

theorem first_turn_spec (spread : Slice (lam.Spread W)) (F : ℕ → R) (hs : ∀ i s, At spread.val i s → IsSpread φ x s (F i)) (xs : Slice U64)
    (m run l : Usize) (hm : 0 < m.val) (hx : xs.val.length < 2 ^ 60)
    (hb : ∀ i < spread.val.length, i % m.val * (xs.val.length / m.val) + run.val * (i / m.val) + 256 * l.val ≤ xs.val.length)
    (sum : lam.Sum W) (plane : lam.Spread W) (hp : Padded φ plane) :
    check.ring.first_turn I spread xs (m, run, l) sum plane ⦃ r _ plane' => Padded φ plane' ∧ ev φ x r = ∑ i ∈ range spread.val.length,
      F i * sm x 256 fun a => rd (w64 R) xs.val (i % m.val * (xs.val.length / m.val) + run.val * (i / m.val) + 256 * l.val + a) ⦄ := by
  unfold check.ring.first_turn check.ring.first_turn_loop
  refine spec_bind (div_ok _ m hm) fun count ec => spec_bind (sum_default L x) fun s0 h0 => ?_
  rw [len_val] at ec
  rw [← ec] at hb ⊢
  refine spec_bind (index_loop _ (fun k (r : lam.Sum W × lam.Spread W) => Padded φ r.2 ∧ sumOf φ x r.1 = ∑ i ∈ range k,
    F i * sm x 256 fun a => rd (w64 R) xs.val (i % m.val * count.val + run.val * (i / m.val) + 256 * l.val + a))
    (fun r => Padded φ r.2 ∧ sumOf φ x r.1 = ∑ i ∈ range spread.val.length,
    F i * sm x 256 fun a => rd (w64 R) xs.val (i % m.val * count.val + run.val * (i / m.val) + 256 * l.val + a)) _ _ _ (by simp) ⟨hp, by simpa using h0⟩ ?_ ?_) ?_
  · rintro j it it' ⟨s, pl⟩ hj e ⟨g1, g2⟩
    simp only [check.ring.first_turn_loop.body, e, bind_tc_ok]
    rw [len_val] at hj
    have := hb j.val hj
    refine spec_bind (rem_ok j m hm) fun i1 e1 => spec_bind (mul_ok w64' i1 count (by rw [e1]; omega)) fun i2 e2 => ?_
    refine spec_bind (div_ok j m hm) fun i3 e3 => spec_bind (mul_ok w64' run i3 (by rw [e3]; omega)) fun i4 e4 => ?_
    rw [e1] at e2; rw [e3] at e4
    refine spec_bind (add_ok w64' i2 i4 (by omega)) fun i5 e5 => spec_bind (mul_ok w64' 256#usize l (by simp; omega)) fun i6 e6 => ?_
    have e6 : i6.val = 256 * l.val := by simpa using e6
    refine spec_bind (add_ok w64' i5 i6 (by omega)) fun i7 e7 => spec_bind (slice_from xs i7 (by omega)) fun u eu => ?_
    refine spec_bind (read_spec L u) fun a ha => spec_bind (set_spec L x pl a g1) fun pl' hpl => ?_
    refine spec_bind (slice_at spread j hj) fun s1 h1 => spec_bind (sum_add_spec L s s1 pl' (hs _ _ h1) hpl) fun s' hs' => ?_
    refine (spec_ok _).2 ⟨_, rfl, hpl.1, ?_⟩
    dsimp only at g2 ⊢
    rw [hs', g2, sum_range_succ, ← e2, ← e4, ← e5, ← e6, ← e7]
    congr 2
    exact sm_congr fun i hi => by rw [ha i hi, eu, rd_drop]
  · rintro it it' ⟨s, pl⟩ e g
    simp only [check.ring.first_turn_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, by simpa using g⟩
  · rintro ⟨s, pl⟩ ⟨g1, g2⟩
    exact spec_bind (sum_reduce_spec L root s) fun r hr => (spec_ok _).2 ⟨g1, hr.trans g2⟩

end Refine.SeedEngine.Polys.Ring
