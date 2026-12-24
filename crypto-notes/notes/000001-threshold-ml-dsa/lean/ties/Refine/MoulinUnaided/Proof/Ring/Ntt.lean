import Refine.MoulinUnaided.Proof.Ring.NttTable
/-! # src/ring/ntt.rs: the transform and its inverse -/
noncomputable section
namespace Refine.MoulinUnaided.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust moulin_unaided moulin_mpc Finset
open ring.ntt

theorem level_fine {R : Type} [CommRing R] (psi : R) (x : ℕ → R) (β b j : ℕ) {q i : ℕ} (h : i < q) :
    level psi x β q (4 * q * b + (q * j + i)) = fold psi x β q (4 * b + j) i := by
  rw [show 4 * q * b + (q * j + i) = q * (4 * b + j) + i by ring, level_at _ _ _ h]
theorem in_quarter {q j i : ℕ} (hj : j < 4) (hi : i < q) : q * j + i < 4 * q := by nlinarith
theorem by_quarters {q : ℕ} {P : ℕ → Prop} (h : ∀ j < 4, ∀ i < q, P (q * j + i)) : ∀ m < 4 * q, P m := fun m hm => by
  have pos : 0 < q := by omega
  have := h (m / q) (Nat.div_lt_of_lt_mul (by omega)) (m % q) (Nat.mod_lt _ pos)
  rwa [Nat.div_add_mod] at this
theorem block_le {s b n : ℕ} (h : b < n) : s * b + s ≤ n * s := by nlinarith
theorem umul (x y : Usize) {n : ℕ} (e : x.val * y.val = n) (h : n ≤ Usize.max) : x * y ⦃ r => r.val = n ⦄ :=
  spec_mono (Usize.mul_spec (e ▸ h)) fun _ hr => hr.trans e
theorem Done.loose {p b n : ℕ} {x : ℕ → ZMod p} {l₀ l : List U64} (h : Done (fun n u => Near' p b u (x n)) l₀ n l)
    (e : l₀.length = n) : Loose p b l n x := ⟨h.1.trans e, h.2.1⟩
theorem Loose.mono {p b b' n : ℕ} {x y : ℕ → ZMod p} {l : List U64} (h : Loose p b l n x) (hb : b ≤ b') (e : ∀ i < n, x i = y i) :
    Loose p b' l n y := ⟨h.1, fun i hi => Near'.mono (h.2 i hi) hb (e i hi)⟩
theorem four_iff {p b : ℕ} {z : Array U64 4#usize} {g : ℕ → ZMod p} :
    (∀ j < 4, Near' p b z.val[j]! (g j)) ↔ Four p b z (g 0) (g 1) (g 2) (g 3) :=
  ⟨fun h => ⟨h 0 (by omega), h 1 (by omega), h 2 (by omega), h 3 (by omega)⟩,
    fun h j hj => by interval_cases j; exacts [h.1, h.2.1, h.2.2.1, h.2.2.2]⟩
theorem pow_small {β : ℕ} (h : β + 2 ≤ 14) : 4 * 2 ^ β ≤ 2 ^ 14 := by
  rw [show 4 * 2 ^ β = 2 ^ (β + 2) by ring]; exact Nat.pow_le_pow_right (by norm_num) h

variable {t : Ntt} {p : ℕ} {psi : ZMod p} (h : NttIs t p psi) {x : ℕ → ZMod p}
include h
theorem split_fold {β b q i : ℕ} (hβ : β + 2 ≤ 14) (hb : b < 2 ^ β) {y w}
    (hy : ∀ j < 4, Near' p (8 * p) y.val[j]! (fold psi x β (4 * q) b (q * j + i)))
    (hw : Roots p w (rootAt psi (2 ^ β + b)) (rootAt psi (2 * (2 ^ β + b))) (rootAt psi (2 * (2 ^ β + b) + 1))) :
    split y w t.prime ⦃ z => ∀ j < 4, Near' p (8 * p) z.val[j]! (fold psi x (β + 2) q (4 * b + j) i) ⦄ := by
  obtain ⟨e0, e1, e2, e3⟩ := two_forward h.root x hβ hb q i
  refine spec_mono (split_spec h.prime h.range.2.1 (four_iff.1 hy) hw) fun z hz => four_iff.2 ?_
  dsimp only at e0 e1 e2 e3 ⊢
  rw [e0, e1, e2, e3]; exact hz
theorem join_fold {β b q i : ℕ} {c : ZMod p} (hβ : β + 2 ≤ 14) (hb : b < 2 ^ β) {y w}
    (hy : ∀ j < 4, Near' p (2 * p) y.val[j]! (c * fold psi x (β + 2) q (4 * b + j) i))
    (hw : Roots p w (rootAt psi (2 * 2 ^ β - 1 - b)) (rootAt psi (2 * (2 * 2 ^ β - 1 - b) + 1)) (rootAt psi (2 * (2 * 2 ^ β - 1 - b)))) :
    join y w t.prime ⦃ z => ∀ j < 4, Near' p (2 * p) z.val[j]! (4 * c * fold psi x β (4 * q) b (q * j + i)) ⦄ := by
  obtain ⟨e0, e1, e2, e3⟩ := two_backward h.root x hβ hb q i c
  refine spec_mono (join_spec h.prime h.range.2.1 (four_iff.1 hy) hw) fun z hz => four_iff.2 ?_
  dsimp only at e0 e1 e2 e3 ⊢
  rw [← e0, ← e1, ← e2, ← e3]; exact hz

/-! ## Forward -/
theorem forward_blocks {β q : ℕ} (hβ : β + 2 ≤ 14) (blocks size : Usize) (hb : blocks.val = 2 ^ β) (hs : size.val = 4 * q)
    (a : Slice U64) (ha : Loose p (8 * p) a.val (2 ^ β * (4 * q)) (level psi x β (4 * q))) :
    Ntt.forward_loop1_loop0 t ⟨0#usize, blocks⟩ t.prime t.inverse t.roots t.quotients a blocks size ⦃ r =>
      Loose p (8 * p) r.val (2 ^ β * (4 * q)) (level psi x (β + 2) q) ⦄ := by
  have big : 2 ^ β * (4 * q) ≤ Usize.max := ha.1 ▸ a.property
  have := pow_small hβ
  have := usize_big
  unfold Ntt.forward_loop1_loop0
  refine range_loop _ (2 ^ β) (fun b (s : Slice U64) => Done (fun n u => Near' p (8 * p) u (level psi x (β + 2) q n)) a.val
    (4 * q * b) s.val) _ _ _ hb (by simp) .start ?_ ?_
  · intro b it it' s lt e d
    have le := block_le (s := 4 * q) lt
    simp only [Ntt.forward_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    refine spec_bind (umul size b (n := 4 * q * b.val) (by rw [hs]) (by omega)) fun i hi => ?_
    step as ⟨b', hb'⟩
    refine spec_bind (umul size b' (n := 4 * q * b.val + 4 * q) (by rw [hs, hb']; ring) (by omega)) fun j hj => ?_
    refine borrow s i j (s := 4 * q) (by omega) (by rw [d.1, ha.1]; omega) fun y back ey ly eb => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨k0, h0⟩
    step as ⟨k0', h0'⟩
    step as ⟨k1, h1⟩
    refine spec_bind (three_spec h k k0 k1 (by omega)) fun w hw => ?_
    rw [h1, h0', h0, hk, hb] at hw
    rw [split_block_eq]
    refine spec_bind (inQuarters_spec ly (fun j i u => Near' p (8 * p) u (fold psi x (β + 2) q (4 * b.val + j) i))
      fun i' lt' z hz => split_fold h hβ lt (fun j hj => ?_) hw) fun r hr => spec.ret ⟨_, rfl, ?_⟩
    · have := in_quarter hj lt'
      rw [hz j hj, ey, hi, d.read (by rw [ha.1]; omega) this, ← level_at x β b.val this]
      exact ha.2 _ (by omega)
    · rw [eb, hi, mul_add, mul_one]
      exact d.put (by rw [ha.1]; omega) hr.1 (by_quarters fun j hj i' lt' => by rw [level_fine _ _ _ _ _ lt']; exact hr.2 j hj i' lt')
  · intro it s e d
    simp only [Ntt.forward_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨s, rfl, ?_⟩
    rw [mul_comm (4 * q)] at d
    exact d.loose ha.1
theorem forward_layers {e w β r : ℕ} (he : e ≤ 14) (hw : 0 < w) (d len blocks : Usize) (hd : d.val = 2 ^ e)
    (hl : len.val = 2 ^ e * w) (hr : β + 2 * r = e) (hb : blocks.val = 2 ^ β) (a : Slice U64)
    (ha : Loose p (8 * p) a.val (2 ^ e * w) (level psi x β (4 ^ r * w))) :
    Ntt.forward_loop1 t t.prime t.inverse t.roots t.quotients a d len blocks ⦃ y =>
      (y.2.val = 2 ^ e ∧ Loose p (8 * p) y.1.val (2 ^ e * w) (level psi x e w)) ∨
      ∃ β, β + 2 = e ∧ w = 1 ∧ y.2.val = 2 ^ β ∧ Loose p (8 * p) y.1.val (2 ^ β * 4) (level psi x β 4) ⦄ := by
  have := usize_big
  unfold Ntt.forward_loop1
  refine loop.spec_decr_nat (fun y => d.val - y.2.val) (fun y => ∃ β r, β + 2 * r = e ∧ y.2.val = 2 ^ β ∧
    Loose p (8 * p) y.1.val (2 ^ e * w) (level psi x β (4 ^ r * w))) _ _ _ ?_ ⟨β, r, hr, hb, ha⟩
  rintro ⟨a, blocks⟩ ⟨β, r, hr, hb, ha⟩
  dsimp only at hb ha
  simp only [Ntt.forward_loop1.body]
  split_ifs with c
  · have lt : 2 ^ β < 2 ^ e := by scalar_tac
    obtain ⟨r, rfl⟩ : ∃ r', r = r' + 1 := ⟨r - 1, by have := (Nat.pow_lt_pow_iff_right (by norm_num)).1 lt; omega⟩
    have := pow_small (show β + 2 ≤ 14 by omega)
    have el : 2 ^ e * w = 2 ^ β * (4 * (4 ^ r * w)) := by rw [← hr, pow_add, pow_mul]; ring
    have pos : 0 < 4 ^ r * w := by positivity
    have pb : 0 < 2 ^ β := by positivity
    step as ⟨m, hm⟩
    split_ifs with c'
    · step as ⟨size, hs⟩
      rw [hl, hb, el, Nat.mul_div_cancel_left _ pb] at hs
      rw [show 4 ^ (r + 1) * w = 4 * (4 ^ r * w) by ring, el] at ha
      refine spec_bind (forward_blocks h (by omega) blocks size hb hs a ha) fun a' ha' => ?_
      step as ⟨b', hb'⟩
      have : 2 ^ (β + 2) ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) (by omega)
      rw [pow_add] at this
      exact ⟨⟨β + 2, r, by omega, by rw [hb', hb]; ring, el ▸ ha'⟩, by omega⟩
    · have le : 2 ^ β * (4 * (4 ^ r * w)) ≤ 2 ^ β * (4 * 1) := by scalar_tac
      have one : 4 ^ r * w = 1 := by have := Nat.le_of_mul_le_mul_left le pb; omega
      have w1 : w = 1 := Nat.eq_one_of_mul_eq_one_left one
      have r0 : r = 0 := by simpa using Nat.eq_one_of_mul_eq_one_right one
      rw [show 4 ^ (r + 1) * w = 4 * (4 ^ r * w) by ring, el, one] at ha
      exact spec.ret (.inr ⟨β, by omega, w1, hb, ha⟩)
  · have le : 2 ^ e ≤ 2 ^ β := by scalar_tac
    obtain rfl : β = e := by have := (Nat.pow_le_pow_iff_right (by norm_num)).1 le; omega
    obtain rfl : r = 0 := by omega
    exact spec.ret (.inl ⟨hb, by simpa using ha⟩)
theorem forward_fours {β : ℕ} (hβ : β + 2 ≤ 14) (blocks : Usize) (hb : blocks.val = 2 ^ β)
    (a : Slice U64) (ha : Loose p (8 * p) a.val (2 ^ β * 4) (level psi x β 4)) :
    Ntt.forward_loop2 t ⟨0#usize, blocks⟩ t.prime t.inverse t.roots t.quotients a blocks ⦃ r =>
      Loose p p r.val (2 ^ β * 4) (level psi x (β + 2) 1) ⦄ := by
  have := pow_small hβ
  have := usize_big
  unfold Ntt.forward_loop2
  refine range_loop _ (2 ^ β) (fun b (s : Slice U64) => Done (fun n u => Near' p p u (level psi x (β + 2) 1 n)) a.val
    (4 * b) s.val) _ _ _ hb (by simp) .start ?_ ?_
  · intro b it it' s lt e d
    simp only [Ntt.forward_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨k, hk⟩
    step as ⟨i, hi⟩
    step as ⟨i', hi'⟩
    step as ⟨j, hj⟩
    refine borrow s i j (s := 4) (by omega) (by rw [d.1, ha.1]; omega) fun y back ey ly eb => ?_
    simp only [Std.uncurry_apply_pair, slice_at y 0#usize (by simp [ly]), slice_at y 1#usize (by simp [ly]),
      slice_at y 2#usize (by simp [ly]), slice_at y 3#usize (by simp [ly]), bind_tc_ok]
    step as ⟨k0, h0⟩
    step as ⟨k0', h0'⟩
    step as ⟨k1, h1⟩
    refine spec_bind (three_spec h k k0 k1 (by omega)) fun w hw => ?_
    rw [h1, h0', h0, hk, hb] at hw
    have inp (j : ℕ) (hj : j < 4) : Near' p (8 * p) y.val[j]! (fold psi x β (4 * 1) b.val (1 * j + 0)) := by
      rw [ey, hi, d.read (by rw [ha.1]; omega) hj, one_mul, add_zero, ← level_at x β b.val hj]
      exact ha.2 _ (by omega)
    refine spec_bind (split_fold h (q := 1) (i := 0) hβ lt (fun j hj => by have := inp j hj; interval_cases j <;> exact this) hw) fun z hz => ?_
    simp only [index_at z 0#usize, index_at z 1#usize, index_at z 2#usize, index_at z 3#usize, bind_tc_ok]
    refine spec_bind (least_spec h.prime h.range.2.1 (hz 0 (by omega))) fun z0 g0 => ?_
    refine spec_bind (least_spec h.prime h.range.2.1 (hz 1 (by omega))) fun z1 g1 => ?_
    refine spec_bind (least_spec h.prime h.range.2.1 (hz 2 (by omega))) fun z2 g2 => ?_
    refine spec_bind (least_spec h.prime h.range.2.1 (hz 3 (by omega))) fun z3 g3 => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [ly])) ?_
    rintro _ rfl
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [eb, hi, mul_add, mul_one]
    refine d.put (by rw [ha.1]; omega) (by simp) fun j hj => ?_
    have := level_fine psi x (β + 2) b.val j (q := 1) (i := 0) one_pos
    rw [mul_one, one_mul, add_zero] at this
    rw [this]
    interval_cases j
    exacts [g0, g1, g2, g3]
  · intro it s e d
    simp only [Ntt.forward_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨s, rfl, ?_⟩
    rw [mul_comm 4] at d
    exact d.loose ha.1
theorem forward_least {n : ℕ} (len : Usize) (hl : len.val = n) (a : Slice U64) (ha : Loose p (8 * p) a.val n x) :
    Ntt.forward_loop3 t ⟨0#usize, len⟩ a ⦃ r => Loose p p r.val n x ⦄ := by
  unfold Ntt.forward_loop3
  refine range_loop _ n (fun i (s : Slice U64) => Done (fun n u => Near' p p u (x n)) a.val i s.val) _ _ _ hl (by simp) .start ?_ ?_
  · intro i it it' s lt e d
    have := d.1; have := ha.1
    simp only [Ntt.forward_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at s i (by omega), d.2.2 _ le_rfl]
    refine spec_bind (least_spec h.prime h.range.2.1 (ha.2 i lt)) fun v hv => ?_
    rw [slice_put s i _ (by omega), bind_tc_ok]
    exact spec.ret ⟨_, rfl, d.set (by omega) hv⟩
  · intro it s e d
    simp only [Ntt.forward_loop3.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨s, rfl, d.loose ha.1⟩
theorem forward_halves {n : ℕ} {u v : ℕ → ZMod p} (len : Usize) (hl : len.val = n) (lo hi : Slice U64)
    (h0 : Loose p (4 * p) lo.val n u) (h1 : Loose p (4 * p) hi.val n v) :
    Ntt.forward_loop0 t ⟨0#usize, len⟩ t.roots t.quotients lo hi ⦃ r =>
      Loose p (8 * p) r.1.val n (fun i => u i + v i * rootAt psi 1) ∧ Loose p (8 * p) r.2.val n fun i => u i - v i * rootAt psi 1 ⦄ := by
  obtain ⟨m2, e2, h2⟩ := spec_imp_exists (mul_prime h.prime h.range.2.1 2#u64 (by decide))
  unfold Ntt.forward_loop0
  refine range_loop _ n (fun i (s : Slice U64 × Slice U64) => Done (fun n w => Near' p (8 * p) w (u n + v n * rootAt psi 1)) lo.val i s.1.val ∧
    Done (fun n w => Near' p (8 * p) w (u n - v n * rootAt psi 1)) hi.val i s.2.val) _ _ _ hl (by simp) ⟨.start, .start⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ lt e ⟨d0, d1⟩
    have := d0.1; have := d1.1; have := h0.1; have := h1.1
    dsimp only at *
    simp only [Ntt.forward_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at a i (by omega), slice_at b i (by omega),
      d0.2.2 _ le_rfl, d1.2.2 _ le_rfl, index_at t.roots 1#usize, index_at t.quotients 1#usize, e2, Std.lift]
    refine spec_bind (times_spec h.prime h.range.2.1 (h1.2 i lt).2 (h.rootAt (k := 1) (by norm_num))) fun y hy => ?_
    rw [slice_put b i _ (by omega), slice_put a i _ (by omega), bind_tc_ok, bind_tc_ok]
    exact spec.ret ⟨_, rfl, d0.set (by omega) ((add_near h.prime h.range.2.1 (h0.2 i lt) hy (by omega)).mono (by omega)),
      d1.set (by omega) ((sub_near h.prime h.range.2.1 (c := 2) (h0.2 i lt) hy h2 (by omega)).mono (by omega))⟩
  · rintro it ⟨a, b⟩ e d
    simp only [Ntt.forward_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, d.1.loose h0.1, d.2.loose h1.1⟩
omit h in
theorem Loose.append {b n : ℕ} {u v y : ℕ → ZMod p} {l l' : List U64} (h0 : Loose p b l n u) (h1 : Loose p b l' n v)
    (e0 : ∀ i < n, y i = u i) (e1 : ∀ i < n, y (n + i) = v i) : Loose p b (l ++ l') (2 * n) y := by
  refine ⟨by rw [List.length_append, h0.1, h1.1]; ring, fun i hi => ?_⟩
  rw [get_append, h0.1]
  split_ifs with c
  · rw [e0 i c]; exact h0.2 i c
  · rw [show y i = y (n + (i - n)) by congr 1; omega, e1 _ (by omega)]; exact h1.2 _ (by omega)
omit h in
theorem shape {e : ℕ} (he : 2 ≤ e ∧ e ≤ 14) (d : Usize) (hd : d.val = 2 ^ e) :
    core.num.Usize.is_power_of_two d = ok true ∧ d ≥ 4#usize ∧ d ≤ ring.N ∧ core.num.Usize.ilog2 d ⦃ r => r.val = e ⦄ := by
  have l1 : 2 ^ 2 ≤ 2 ^ e := Nat.pow_le_pow_right (by norm_num) he.1
  have l2 : 2 ^ e ≤ 2 ^ 14 := Nat.pow_le_pow_right (by norm_num) he.2
  have := n_val
  refine ⟨?_, by scalar_tac, by scalar_tac, spec_mono (core.num.Usize.ilog2_spec d (by omega)) fun r hr => ?_⟩
  · simp only [core.num.Usize.is_power_of_two, decide_eq_true (show d.val.isPowerOfTwo from ⟨e, hd⟩)]
  · rw [hr, hd, Nat.log2_two_pow]
theorem forward_rest {e w β r : ℕ} (he : e ≤ 14) (hw : 0 < w) (d len blocks : Usize) (hd : d.val = 2 ^ e)
    (hl : len.val = 2 ^ e * w) (hr : β + 2 * r = e) (hb : blocks.val = 2 ^ β) (a : Slice U64)
    (ha : Loose p (8 * p) a.val (2 ^ e * w) (level psi x β (4 ^ r * w))) :
    (do
      let (a2, blocks) ← Ntt.forward_loop1 t t.prime t.inverse t.roots t.quotients a d len blocks
      if blocks < d then Ntt.forward_loop2 t ⟨0#usize, blocks⟩ t.prime t.inverse t.roots t.quotients a2 blocks
      else Ntt.forward_loop3 t ⟨0#usize, len⟩ a2) ⦃ y => Loose p p y.val (2 ^ e * w) (level psi x e w) ⦄ := by
  refine spec_bind (forward_layers h he hw d len blocks hd hl hr hb a ha) ?_
  rintro ⟨a, blocks⟩ (⟨e1, e2⟩ | ⟨β, rfl, rfl, e1, e2⟩) <;> simp only [Std.uncurry_apply_pair]
  · rw [if_neg (by scalar_tac)]
    exact forward_least h len hl a e2
  · have : 0 < 2 ^ β := by positivity
    rw [pow_add] at hd
    rw [if_pos (by scalar_tac), show 2 ^ (β + 2) * 1 = 2 ^ β * 4 by ring]
    exact forward_fours h he blocks e1 a e2
/-- Column c of d rows of width w is an element of degree d = 2^e, and row j gets its value at point j. -/
theorem forward_spec {e w : ℕ} (he : 2 ≤ e ∧ e ≤ 14) (hw : 0 < w) (d : Usize) (hd : d.val = 2 ^ e) (a : Slice U64)
    {x : ℕ → ZMod p} (ha : Loose p (4 * p) a.val (2 ^ e * w) x) :
    Ntt.forward t a d ⦃ r => Loose p p r.val (2 ^ e * w)
      fun n => at' (2 ^ e) (fun i => x (w * i + n % w)) (pointOf psi e (n / w)) ⦄ := by
  obtain ⟨s1, s2, s3, s4⟩ := shape he d hd
  have hl : a.len.val = 2 ^ e * w := by simp [ha.1]
  have last : level psi x e w = fun n => at' (2 ^ e) (fun i => x (w * i + n % w)) (pointOf psi e (n / w)) :=
    funext (level_last x e w)
  rw [← last]
  unfold Ntt.forward
  simp only [s1, bind_tc_ok, massert, s2, s3, if_true]
  step as ⟨m, hm⟩
  rw [hl, hd, Nat.mul_mod_right] at hm
  rw [if_pos (by scalar_tac), bind_tc_ok]
  refine spec_bind s4 fun l el => ?_
  step as ⟨o, ho⟩
  split_ifs with c
  · obtain ⟨r, rfl⟩ : ∃ r, e = 1 + 2 * r := ⟨e / 2, by scalar_tac⟩
    have el' : 2 ^ (1 + 2 * r) * w = 2 * (4 ^ r * w) := by rw [pow_add, pow_mul]; ring
    step as ⟨n, hn⟩
    rw [hl, el', Nat.mul_div_cancel_left _ two_pos] at hn
    rw [el'] at ha
    refine halves a n (by rw [ha.1, hn]) fun lo hi back l0 l1 f0 f1 eb => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (forward_halves h (u := x) (v := fun i => x (n.val + i)) lo.len (by simp [l0]) lo hi
      ⟨l0, fun i hi => by rw [f0 i hi]; exact ha.2 i (by omega)⟩ ⟨l1, fun i hi => by rw [f1]; exact ha.2 _ (by omega)⟩) ?_
    rintro ⟨lo', hi'⟩ ⟨g0, g1⟩
    refine forward_rest h he.2 hw d a.len 2#usize hd hl (β := 1) rfl rfl _ ?_
    rw [eb _ _ g0.1 g1.1, el', ← hn]
    refine g0.append g1 (fun i hi => ?_) fun i hi => ?_
    · have := level_at (psi := psi) x 1 0 hi
      rw [mul_zero, zero_add] at this
      rw [this, fold_even x (β := 0) (b := 0) (by norm_num) (by norm_num)]; simp [fold]
    · have := level_at (psi := psi) x 1 1 hi
      rw [mul_one] at this
      rw [this, fold_odd h.root x (β := 0) (b := 0) (by norm_num) (by norm_num)]; simp [fold]
  · obtain ⟨r, rfl⟩ : ∃ r, e = 0 + 2 * r := ⟨e / 2, by scalar_tac⟩
    refine forward_rest h he.2 hw d a.len 1#usize hd hl (β := 0) rfl rfl _ (ha.mono (by omega) fun i hi => ?_)
    rw [level_zero x (by rwa [zero_add, pow_mul] at hi)]

/-! ## Backward -/
theorem backward_fours {β : ℕ} (hβ : β + 2 ≤ 14) (blocks : Usize) (hb : blocks.val = 2 ^ β)
    (a : Slice U64) (ha : Loose p (2 * p) a.val (2 ^ β * 4) (level psi x (β + 2) 1)) :
    Ntt.backward_loop0 t ⟨0#usize, blocks⟩ t.prime t.inverse t.roots t.quotients a blocks ⦃ r =>
      Loose p (2 * p) r.val (2 ^ β * 4) fun n => 4 * level psi x β 4 n ⦄ := by
  have := pow_small hβ
  have := usize_big
  unfold Ntt.backward_loop0
  refine range_loop _ (2 ^ β) (fun b (s : Slice U64) => Done (fun n u => Near' p (2 * p) u (4 * level psi x β 4 n)) a.val
    (4 * b) s.val) _ _ _ hb (by simp) .start ?_ ?_
  · intro b it it' s lt e d
    simp only [Ntt.backward_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨m, hm⟩
    step as ⟨m', hm'⟩
    step as ⟨k, hk⟩
    step as ⟨i, hi⟩
    step as ⟨i', hi'⟩
    step as ⟨j, hj⟩
    refine borrow s i j (s := 4) (by omega) (by rw [d.1, ha.1]; omega) fun y back ey ly eb => ?_
    simp only [Std.uncurry_apply_pair, slice_at y 0#usize (by simp [ly]), slice_at y 1#usize (by simp [ly]),
      slice_at y 2#usize (by simp [ly]), slice_at y 3#usize (by simp [ly]), bind_tc_ok]
    step as ⟨k0', h0'⟩
    step as ⟨k0, h0⟩
    step as ⟨k1, h1⟩
    refine spec_bind (three_spec h k k0 k1 (by omega)) fun w hw => ?_
    rw [h1, h0, h0', show k.val = 2 * 2 ^ β - 1 - b.val by omega] at hw
    have inp (j : ℕ) (hj : j < 4) : Near' p (2 * p) y.val[j]! (1 * fold psi x (β + 2) 1 (4 * b.val + j) 0) := by
      have := level_fine psi x (β + 2) b.val j (q := 1) (i := 0) one_pos
      rw [mul_one, one_mul, add_zero] at this
      rw [ey, hi, d.read (by rw [ha.1]; omega) hj, one_mul, ← this]
      exact ha.2 _ (by omega)
    refine spec_bind (join_fold h (q := 1) (i := 0) hβ lt (fun j hj => by have := inp j hj; interval_cases j <;> exact this) hw)
      fun z hz => ?_
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (core.slice.Slice.copy_from_slice.step_spec _ _ _ (by simp [ly])) ?_
    rintro _ rfl
    refine spec.ret ⟨_, rfl, ?_⟩
    rw [eb, hi, mul_add, mul_one]
    refine d.put (by rw [ha.1]; omega) (by simp) fun j hj => ?_
    rw [level_at x β b.val hj]
    simpa using hz j hj
  · intro it s e d
    simp only [Ntt.backward_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨s, rfl, ?_⟩
    rw [mul_comm 4] at d
    exact d.loose ha.1
theorem backward_blocks {β q : ℕ} {c : ZMod p} (hβ : β + 2 ≤ 14) (blocks size : Usize) (hb : blocks.val = 2 ^ β) (hs : size.val = 4 * q)
    (a : Slice U64) (ha : Loose p (2 * p) a.val (2 ^ β * (4 * q)) fun n => c * level psi x (β + 2) q n) :
    Ntt.backward_loop1_loop0 t ⟨0#usize, blocks⟩ t.prime t.inverse t.roots t.quotients a blocks size ⦃ r =>
      Loose p (2 * p) r.val (2 ^ β * (4 * q)) fun n => 4 * c * level psi x β (4 * q) n ⦄ := by
  have big : 2 ^ β * (4 * q) ≤ Usize.max := ha.1 ▸ a.property
  have := pow_small hβ
  have := usize_big
  unfold Ntt.backward_loop1_loop0
  refine range_loop _ (2 ^ β) (fun b (s : Slice U64) => Done (fun n u => Near' p (2 * p) u (4 * c * level psi x β (4 * q) n)) a.val
    (4 * q * b) s.val) _ _ _ hb (by simp) .start ?_ ?_
  · intro b it it' s lt e d
    have le := block_le (s := 4 * q) lt
    simp only [Ntt.backward_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    step as ⟨m, hm⟩
    step as ⟨m', hm'⟩
    step as ⟨k, hk⟩
    refine spec_bind (umul size b (n := 4 * q * b.val) (by rw [hs]) (by omega)) fun i hi => ?_
    step as ⟨b', hb'⟩
    refine spec_bind (umul size b' (n := 4 * q * b.val + 4 * q) (by rw [hs, hb']; ring) (by omega)) fun j hj => ?_
    refine borrow s i j (s := 4 * q) (by omega) (by rw [d.1, ha.1]; omega) fun y back ey ly eb => ?_
    simp only [Std.uncurry_apply_pair]
    step as ⟨k0', h0'⟩
    step as ⟨k0, h0⟩
    step as ⟨k1, h1⟩
    refine spec_bind (three_spec h k k0 k1 (by omega)) fun w hw => ?_
    rw [h1, h0, h0', show k.val = 2 * 2 ^ β - 1 - b.val by omega] at hw
    rw [join_block_eq]
    refine spec_bind (inQuarters_spec ly (fun j i u => Near' p (2 * p) u (4 * c * fold psi x β (4 * q) b.val (q * j + i)))
      fun i' lt' z hz => join_fold h hβ lt (fun j hj => ?_) hw) fun r hr => spec.ret ⟨_, rfl, ?_⟩
    · have := in_quarter hj lt'
      rw [hz j hj, ey, hi, d.read (by rw [ha.1]; omega) this, ← level_fine psi x _ _ _ lt']
      exact ha.2 _ (by omega)
    · rw [eb, hi, mul_add, mul_one]
      exact d.put (by rw [ha.1]; omega) hr.1 (by_quarters fun j hj i' lt' => by
        rw [level_at x β b.val (in_quarter hj lt')]; exact hr.2 j hj i' lt')
  · intro it s e d
    simp only [Ntt.backward_loop1_loop0.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    refine spec.ret ⟨s, rfl, ?_⟩
    rw [mul_comm (4 * q)] at d
    exact d.loose ha.1
theorem backward_layers {e β r : ℕ} (he : e ≤ 14) (d blocks : Usize) (hd : d.val = 2 ^ e) (hr : β + 2 * r = e)
    (hb : blocks.val = 2 ^ β / 4) (a : Slice U64) (ha : Loose p (2 * p) a.val (2 ^ e) fun n => 4 ^ r * level psi x β (4 ^ r) n) :
    Ntt.backward_loop1 t t.prime t.inverse t.roots t.quotients a d blocks ⦃ y =>
      Loose p (2 * p) y.val (2 ^ e) fun n => 4 ^ (e / 2) * level psi x (e % 2) (4 ^ (e / 2)) n ⦄ := by
  unfold Ntt.backward_loop1
  refine loop.spec_decr_nat (fun y => y.2.val) (fun y => ∃ β r, β + 2 * r = e ∧ y.2.val = 2 ^ β / 4 ∧
    Loose p (2 * p) y.1.val (2 ^ e) fun n => 4 ^ r * level psi x β (4 ^ r) n) _ _ _ ?_ ⟨β, r, hr, hb, ha⟩
  rintro ⟨a, blocks⟩ ⟨β, r, hr, hb, ha⟩
  dsimp only at hb ha
  simp only [Ntt.backward_loop1.body]
  split_ifs with c
  · obtain ⟨β, rfl⟩ : ∃ β', β = β' + 2 := ⟨β - 2, by
      have : 2 ^ 2 ≤ 2 ^ β := by scalar_tac
      have := (Nat.pow_le_pow_iff_right (by norm_num)).1 this; omega⟩
    rw [pow_add, show 2 ^ 2 = 4 from rfl, Nat.mul_div_cancel _ four_pos] at hb
    have el : 2 ^ e = 2 ^ β * (4 * 4 ^ r) := by rw [← hr, pow_add, pow_mul]; ring
    have pb : 0 < 2 ^ β := by positivity
    step as ⟨size, hs⟩
    rw [hd, hb, el, Nat.mul_div_cancel_left _ pb] at hs
    rw [el] at ha
    refine spec_bind (backward_blocks h (by omega) blocks size hb hs a ha) fun a' ha' => ?_
    step as ⟨b', hb'⟩
    refine ⟨⟨β, r + 1, by omega, by rw [hb', hb], ?_⟩, by omega⟩
    rw [el, pow_succ', pow_succ']; exact ha'
  · have lt : β < 2 := by
      by_contra n
      have : 2 ^ 2 ≤ 2 ^ β := Nat.pow_le_pow_right (by norm_num) (by omega)
      scalar_tac
    rw [show e / 2 = r by omega, show e % 2 = β by omega]
    exact spec.ret ha
theorem backward_halves {n : ℕ} {u v : ℕ → ZMod p} (len : Usize) (hl : len.val = n) (lo hi : Slice U64)
    (h0 : Loose p (2 * p) lo.val n u) (h1 : Loose p (2 * p) hi.val n v) :
    Ntt.backward_loop2 t ⟨0#usize, len⟩ t.roots t.quotients lo hi ⦃ r =>
      Loose p (2 * p) r.1.val n (fun i => u i + v i) ∧ Loose p (2 * p) r.2.val n fun i => (v i - u i) * rootAt psi 1 ⦄ := by
  obtain ⟨m2, e2, h2⟩ := spec_imp_exists (mul_prime h.prime h.range.2.1 2#u64 (by decide))
  unfold Ntt.backward_loop2
  refine range_loop _ n (fun i (s : Slice U64 × Slice U64) => Done (fun n w => Near' p (2 * p) w (u n + v n)) lo.val i s.1.val ∧
    Done (fun n w => Near' p (2 * p) w ((v n - u n) * rootAt psi 1)) hi.val i s.2.val) _ _ _ hl (by simp) ⟨.start, .start⟩ ?_ ?_
  · rintro i it it' ⟨a, b⟩ lt e ⟨d0, d1⟩
    have := d0.1; have := d1.1; have := h0.1; have := h1.1
    dsimp only at *
    simp only [Ntt.backward_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair, slice_at a i (by omega), slice_at b i (by omega),
      d0.2.2 _ le_rfl, d1.2.2 _ le_rfl, index_at t.roots 1#usize, index_at t.quotients 1#usize, e2, Std.lift]
    refine spec_bind (less_near h.prime h.range.2.1 (c := 2) (add_near h.prime h.range.2.1 (h0.2 i lt) (h1.2 i lt) (by omega)) h2
      (by omega) (by omega)) fun y hy => ?_
    rw [slice_put a i _ (by omega), bind_tc_ok]
    refine spec_bind (times_spec h.prime h.range.2.1 (sub_near h.prime h.range.2.1 (c := 2) (h1.2 i lt) (h0.2 i lt) h2 (by omega)).2
      (h.rootAt (k := 1) (by norm_num))) fun z hz => ?_
    rw [slice_put b i _ (by omega), bind_tc_ok]
    exact spec.ret ⟨_, rfl, d0.set (by omega) hy, d1.set (by omega) hz⟩
  · rintro it ⟨a, b⟩ e d
    simp only [Ntt.backward_loop2.body, e, bind_tc_ok, Std.uncurry_apply_pair]
    exact spec.ret ⟨_, rfl, d.1.loose h0.1, d.2.loose h1.1⟩
theorem backward_spec {e : ℕ} (he : 2 ≤ e ∧ e ≤ 14) (a : Slice U64) {x : ℕ → ZMod p}
    (ha : Loose p (2 * p) a.val (2 ^ e) fun j => at' (2 ^ e) x (pointOf psi e j)) :
    Ntt.backward t a ⦃ r => Loose p (2 * p) r.val (2 ^ e) fun i => 2 ^ e * x i ⦄ := by
  have hd : a.len.val = 2 ^ e := by simp [ha.1]
  obtain ⟨s1, s2, s3, s4⟩ := shape he a.len hd
  obtain ⟨β, rfl⟩ : ∃ β, e = β + 2 := ⟨e - 2, by omega⟩
  have el : 2 ^ (β + 2) = 2 ^ β * 4 := pow_add _ _ _
  unfold Ntt.backward
  simp only [s1, bind_tc_ok, massert, s2, s3, if_true]
  step as ⟨b, hb⟩
  refine spec_bind (backward_fours h (x := x) he.2 b (by omega) a (el ▸ ha.mono le_rfl fun i _ => ?_)) fun a1 h1 => ?_
  · simp [level_last, Nat.mod_one]
  step as ⟨b1, hb1⟩
  refine spec_bind (backward_layers h (x := x) (β := β) (r := 1) he.2 a.len b1 hd rfl (by omega) a1
    (by simpa only [pow_one, el] using h1)) fun a2 h2 => ?_
  refine spec_bind s4 fun l hl => ?_
  step as ⟨o, ho⟩
  generalize β + 2 = e at *
  split_ifs with c
  · obtain ⟨r, rfl⟩ : ∃ r, e = 1 + 2 * r := ⟨e / 2, by scalar_tac⟩
    have el' : 2 ^ (1 + 2 * r) = 2 * 4 ^ r := by rw [pow_add, pow_mul]; ring
    rw [show (1 + 2 * r) / 2 = r by omega, show (1 + 2 * r) % 2 = 1 by omega, el'] at h2
    step as ⟨n, hn⟩
    rw [hd, el', Nat.mul_div_cancel_left _ two_pos] at hn
    refine halves a2 n (by rw [h2.1, hn]) fun lo hi back l0 l1 f0 f1 eb => ?_
    simp only [Std.uncurry_apply_pair]
    refine spec_bind (backward_halves h (u := fun i => 4 ^ r * level psi x 1 (4 ^ r) i)
      (v := fun i => 4 ^ r * level psi x 1 (4 ^ r) (n.val + i)) lo.len (by simp [l0]) lo hi
      ⟨l0, fun i hi => by rw [f0 i hi]; exact h2.2 i (by omega)⟩ ⟨l1, fun i hi => by rw [f1]; exact h2.2 _ (by omega)⟩) ?_
    rintro ⟨lo', hi'⟩ ⟨g0, g1⟩
    refine spec.ret ?_
    rw [eb _ _ g0.1 g1.1, el', ← hn]
    have inv := rootAt_inverse h.root (β := 0) (b := 0) (by norm_num) (by norm_num)
    have two : (2 : ZMod p) ^ (1 + 2 * r) = 2 * 4 ^ r := by rw [pow_add, pow_mul]; norm_num
    have at01 (i : ℕ) (hi : i < n.val) : level psi x 1 (4 ^ r) i = x i + x (n.val + i) * rootAt psi 1 ∧
        level psi x 1 (4 ^ r) (n.val + i) = x i - x (n.val + i) * rootAt psi 1 := by
      have a0 := level_at (psi := psi) x 1 0 hi
      have a1 := level_at (psi := psi) x 1 1 hi
      rw [mul_zero, zero_add, fold_even x (β := 0) (b := 0) (by norm_num) (by norm_num)] at a0
      rw [mul_one, fold_odd h.root x (β := 0) (b := 0) (by norm_num) (by norm_num)] at a1
      rw [← hn, a0, a1]; simp [fold]
    refine g0.append g1 (fun i hi => ?_) fun i hi => ?_
    · rw [(at01 i hi).1, (at01 i hi).2, two]; ring
    · rw [(at01 i hi).1, (at01 i hi).2, two]
      norm_num at inv
      linear_combination (2 * 4 ^ r * x (n.val + i)) * inv
  · obtain ⟨r, rfl⟩ : ∃ r, e = 2 * r := ⟨e / 2, by scalar_tac⟩
    rw [show 2 * r / 2 = r by omega, show 2 * r % 2 = 0 by omega] at h2
    refine spec.ret (h2.mono le_rfl fun i hi => ?_)
    rw [level_zero x (by rwa [pow_mul] at hi), pow_mul]; norm_num
end Refine.MoulinUnaided.Ring
