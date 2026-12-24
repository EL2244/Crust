import Refine.GlazeLasting.Proof.Matrix.Base
/-! # G v over the integers, and G^T chi modulo Q -/
noncomputable section
namespace Refine.GlazeLasting.Matrix
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust Rust.Scalar glaze_lasting Classical Finset
open Glaze.Rotation (bmod_small shl128 shl64)
open MoulinUnaided.Ring (big)

theorem sec_new {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.new W x = ok x := rfl
theorem sec_deref {T : Type} (W : moulin_core.secret.Wipe T) (x : T) : moulin_core.secret.Secret.Insts.CoreOpsDerefDeref.deref W x = ok x := rfl
theorem sec_deref_mut {T : Type} (W : moulin_core.secret.Wipe T) (x : T) :
    moulin_core.secret.Secret.Insts.CoreOpsDerefDerefMut.deref_mut W x = ok (x, fun y => y) := rfl
theorem and_low64 (x m : I64) (h : m.val = 2 ^ 30 - 1) : (x &&& m).val = x.val % 2 ^ 30 := by
  have hm : m.bv.toNat = 2 ^ 30 - 1 := by
    have h' : m.bv.toInt = 2 ^ 30 - 1 := by rw [IScalar.bv_toInt_eq, h]
    have : m.bv.toNat < 2 ^ 64 := m.bv.isLt
    rw [BitVec.toInt_eq_toNat_cond] at h'
    split_ifs at h' <;> omega
  have ha : (x.bv &&& m.bv).toNat = x.bv.toNat % 2 ^ 30 := by rw [BitVec.toNat_and, hm, Nat.and_two_pow_sub_one_eq_mod]
  show (x.bv &&& m.bv).toInt = x.bv.toInt % 2 ^ 30
  have : x.bv.toNat < 2 ^ 64 := x.bv.isLt
  rw [BitVec.toInt_eq_toNat_of_lt (by rw [ha]; omega), ha, BitVec.toInt_eq_toNat_cond]
  split_ifs <;> omega
theorem set_get {α} [Inhabited α] (l : List α) {i} (c) (x : α) (h : i < l.length) : (l.set i x)[c]! = if c = i then x else l[c]! := by
  split
  · next q => rw [q, getElem!_pos _ _ (by simpa using h), List.getElem_set_self]
  · next q => rw [List.getElem!_eq_getElem?_getD, List.getElem!_eq_getElem?_getD, List.getElem?_set_ne (Ne.symm q)]
theorem mul_le {x y a b : ℤ} (hx : |x| ≤ a) (hy : |y| ≤ b) : |x * y| ≤ a * b := by
  rw [abs_mul]; exact mul_le_mul hx hy (abs_nonneg _) ((abs_nonneg _).trans hx)

theorem halves_spec {row n x} (hr : RowIs row n x) (low high : Slice I32) (f g : ℕ → ℤ) (ll : low.val.length = n) (lh : high.val.length = n)
    (hl : ∀ c < n, low.val[c]!.val = f c ∧ |f c| ≤ 2 ^ 30) (hh : ∀ c < n, high.val[c]!.val = g c ∧ |g c| ≤ 2 ^ 30) :
    matrix.Matrix.times_loop1_loop0 ⟨0#usize, row.len⟩ row low high 0#i64 0#i64 ⦃ r =>
      r.1.val = ∑ c ∈ range n, x[c]! * f c ∧ r.2.val = ∑ c ∈ range n, x[c]! * g c ⦄ := by
  obtain ⟨a1, -, a3, a4⟩ := hr
  have a1 : row.val.length = n := a1
  unfold matrix.Matrix.times_loop1_loop0
  refine index_loop _ (fun k (s : I64 × I64) => s.1.val = ∑ c ∈ range k, x[c]! * f c ∧ s.2.val = ∑ c ∈ range k, x[c]! * g c) _ _ _ _ (by simp) (by simp) ?_ ?_
  · intro c it it' ⟨a, b⟩ hc e ⟨ha, hb⟩
    have hc : c.val < n := by simpa [a1] using hc
    simp only [matrix.Matrix.times_loop1_loop0.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    step as ⟨u, hu⟩
    step as ⟨y', hy'⟩
    step as ⟨v, hv⟩
    obtain ⟨r1, r2⟩ := a4 _ hc; obtain ⟨l1, l2⟩ := hl _ hc; obtain ⟨h1, h2⟩ := hh _ hc
    rw [getElem!_pos row.val _ (by omega)] at r1
    rw [getElem!_pos low.val _ (by omega), ← hu] at l1; rw [getElem!_pos high.val _ (by omega), ← hv] at h1
    have s1 := sum_le (f := fun c => x[c]! * f c) (n := c.val + 1) fun k hk => mul_le (a4 k (by omega)).2 (hl k (by omega)).2
    have s2 := sum_le (f := fun c => x[c]! * g c) (n := c.val + 1) fun k hk => mul_le (a4 k (by omega)).2 (hh k (by omega)).2
    have p1 := mul_le r2 l2; have p2 := mul_le r2 h2
    have m1 : (core.num.I64.wrapping_mul (IScalar.cast .I64 y) (IScalar.cast .I64 u)).val = x[c.val]! * f c.val := by
      rw [mul64] <;> rw [widen _ _ (by decide), widen _ _ (by decide), hy, r1, l1]; omega
    have m2 : (core.num.I64.wrapping_mul (IScalar.cast .I64 y') (IScalar.cast .I64 v)).val = x[c.val]! * g c.val := by
      rw [mul64] <;> rw [widen _ _ (by decide), widen _ _ (by decide), hy', r1, h1]; omega
    rw [sum_range_succ] at s1 s2
    dsimp only at ha hb
    refine ⟨_, rfl, ?_, ?_⟩ <;> rw [sum_range_succ, add64]
    · rw [m1, ha]
    · rw [m1, ha]; push_cast at s1; omega
    · rw [m2, hb]
    · rw [m2, hb]; push_cast at s2; omega
  · intro it it' ⟨a, b⟩ e h
    simp only [matrix.Matrix.times_loop1_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa [a1] using h⟩

theorem times_spec {m n G} (v : Slice I64) (h : Is m n G) (lv : v.length = n) (hv : ∀ a ∈ v.val, |a.val| < 2 ^ 60) :
    m.times v ⦃ r => r.val.map (·.val) = times G (v.val.map (·.val)) ∧ ∀ a ∈ r.val, |a.val| < 2 ^ 84 ⦄ := by
  have lv : v.val.length = n := lv
  have en := h.size.1
  have bv c (hc : c < n) : |v.val[c]!.val| < 2 ^ 60 := by rw [getElem!_pos v.val c (by omega)]; exact hv _ (List.getElem_mem _)
  unfold matrix.Matrix.times matrix.Matrix.times_loop0 matrix.Matrix.times_loop1
  simp only [sec_new, bind_tc_ok]
  step as ⟨low, h1⟩
  step as ⟨high, h2⟩
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec I32 × alloc.vec.Vec I32) => s.1.val.length = n ∧ s.2.val.length = n ∧
      ∀ c < k, s.1.val[c]!.val = v.val[c]!.val % 2 ^ 30 ∧ s.2.val[c]!.val = v.val[c]!.val / 2 ^ 30)
    (fun s => s.1.val.length = n ∧ s.2.val.length = n ∧ ∀ c < n, s.1.val[c]!.val = v.val[c]!.val % 2 ^ 30 ∧ s.2.val[c]!.val = v.val[c]!.val / 2 ^ 30)
    _ _ _ (by simp) ⟨by simp [h1, en], by simp [h2, en], by simp⟩ ?_ ?_) ?_
  · intro c it it' ⟨a, b⟩ hc e ⟨la, lb, I⟩
    dsimp only at la lb I
    rw [en] at hc
    simp only [matrix.Matrix.times_loop0.body, e, bind_tc_ok, lift, sec_deref_mut]
    step as ⟨y, hy⟩
    step as ⟨one, ho⟩
    rw [shl64 (by norm_num)] at ho
    step as ⟨mask, hm⟩
    step as ⟨y', hy'⟩
    step as ⟨s, hs⟩
    step as ⟨_, back, _, hb⟩
    step as ⟨_, back', _, hb'⟩
    subst hb hb'
    have := abs_lt.1 (bv _ hc)
    rw [getElem!_pos v.val _ (by omega)] at this
    have e1 := and_low64 y mask (by omega)
    refine ⟨_, rfl, by simpa using la, by simpa using lb, fun k hk => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    rw [set_get _ _ _ (by omega), set_get _ _ _ (by omega)]
    split
    · next q =>
      rw [q, getElem!_pos v.val _ (by omega), narrow _ (by rw [e1, abs_lt]; omega), e1, hy, narrow _ (by rw [hs, shr_eq, hy', abs_lt]; omega), hs, shr_eq, hy']
      exact ⟨rfl, rfl⟩
    · exact I k (by omega)
  · intro it it' ⟨a, b⟩ e I
    simp only [matrix.Matrix.times_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, en ▸ I⟩
  rintro ⟨low, high⟩ ⟨ll, lh, I⟩
  dsimp only at ll lh I
  step as ⟨out, ho⟩
  refine index_loop _ (fun k (s : alloc.vec.Vec I128) => s.val.length = 48 ∧ ∀ r < 48, |s.val[r]!.val| < 2 ^ 84 ∧
    (r < k → s.val[r]!.val = inner G[r]! (v.val.map (·.val)))) _ _ _ _ (by simp) ⟨by simp [ho], fun r hr => ⟨?_, by simp⟩⟩ ?_ ?_
  · rw [ho, getElem!_pos _ _ (by rw [List.length_replicate, masks_val]; exact hr), List.getElem_replicate]; decide
  · intro r it it' s hr e ⟨ls, J⟩
    rw [masks_val] at hr
    simp only [matrix.Matrix.times_loop1.body, e, bind_tc_ok, lift, sec_deref_mut, sec_deref]
    step with row_spec h r hr as ⟨row, hrow⟩
    step as ⟨l1, e1⟩
    step as ⟨l2, e2⟩
    rw [en, List.slice, List.drop_zero, List.take_of_length_le (by omega)] at e1 e2
    step with halves_spec hrow l1 l2 (fun c => v.val[c]!.val % 2 ^ 30) (fun c => v.val[c]!.val / 2 ^ 30) (e1 ▸ ll) (e2 ▸ lh)
      (fun c hc => ⟨e1 ▸ (I c hc).1, by rw [abs_le]; omega⟩) (fun c hc => ⟨e2 ▸ (I c hc).2, by have := abs_lt.1 (bv c hc); rw [abs_le]; omega⟩) as ⟨a, b, ha, hb⟩
    have whole : a.val + b.val * 2 ^ 30 = inner G[r.val]! (v.val.map (·.val)) := by
      rw [ha, hb, inner, hrow.2.1, sum_mul, ← sum_add_distrib]
      refine sum_congr rfl fun c hc => ?_
      have := mem_range.1 hc
      rw [getElem!_pos (v.val.map _) c (by simp; omega), List.getElem_map, getElem!_pos v.val c (by omega), mul_assoc, ← mul_add]; congr 1; omega
    have small : |a.val + b.val * 2 ^ 30| < 2 ^ 84 := by
      have := sum_le (f := fun c => (G[r.val]!)[c]! * (v.val.map (·.val))[c]!) (b := 733 * 2 ^ 60) (n := n) fun c hc => mul_le (hrow.2.2.2 c hc).2 (by
        have := bv c hc
        rw [getElem!_pos (v.val.map _) c (by simp; omega), List.getElem_map]; rw [getElem!_pos v.val c (by omega)] at this; exact this.le)
      have := h.size.2
      rw [whole, inner, hrow.2.1]; omega
    have := b.hBounds
    step as ⟨t, ht⟩
    rw [widen _ _ (by decide), shl128 (by rw [abs_lt]; scalar_tac)] at ht
    step as ⟨_, back, _, hb⟩
    subst hb
    have w : (core.num.I128.wrapping_add (IScalar.cast .I128 a) t).val = a.val + b.val * 2 ^ 30 := by
      rw [add128] <;> rw [widen _ _ (by decide), ht]; omega
    refine ⟨_, rfl, by simpa using ls, fun k hk => ?_⟩
    simp only [alloc.vec.Vec.set_val_eq]
    rw [set_get _ _ _ (by omega)]
    split
    · next q => rw [w, q]; exact ⟨small, fun _ => whole⟩
    · exact ⟨(J k hk).1, fun _ => (J k hk).2 (by omega)⟩
  · intro it it' s e ⟨ls, J⟩
    simp only [matrix.Matrix.times_loop1.body, e, bind_tc_ok, spec_ok]
    refine ⟨_, rfl, List.ext_getElem (by simp [times, ls, h.rows.1]) fun r h1 h2 => ?_, fun a m => ?_⟩
    · have hr : r < 48 := by simpa [ls] using h1
      have := (J r hr).2 (by simpa using hr)
      rw [getElem!_pos s.val r (by omega), getElem!_pos G r (by rw [h.rows.1]; exact hr)] at this
      simpa [times] using this
    · obtain ⟨r, hr, rfl⟩ := List.getElem_of_mem m
      have := (J r (by omega)).1
      rwa [getElem!_pos s.val r hr] at this

/-- Piece p of 22 bits. -/
def piece (x p : ℕ) : ℤ := (x / 2 ^ (22 * p) % 2 ^ 22 : ℕ)
theorem piece_le (x p) : |piece x p| ≤ 2 ^ 22 := by
  have := Nat.mod_lt (x / 2 ^ (22 * p)) (show 0 < 2 ^ 22 by norm_num); rw [piece, abs_of_nonneg (by positivity)]; omega
theorem pieces (x : ZQ) : ∑ p ∈ range 6, (piece x.val p : ZQ) * 2 ^ (22 * p) = x := by
  have := (val_lt x).trans_eq Q_eq
  have e : ∑ p ∈ range 6, piece x.val p * 2 ^ (22 * p) = x.val := by simp only [sum_range_succ, range_zero, sum_empty, piece]; omega
  have := congrArg (Int.cast : ℤ → ZQ) e
  simpa using this
theorem add_row {row n x} (hr : RowIs row n x) (k : I32) (part : Slice I64) (lp : part.val.length = n) (hk : |k.val| ≤ 2 ^ 22)
    (hp : ∀ c < n, |part.val[c]!.val| ≤ 2 ^ 40) : matrix.Matrix.back_loop0_loop0_loop0 ⟨0#usize, row.len⟩ row k part ⦃ r =>
      r.val.length = n ∧ ∀ c < n, r.val[c]!.val = part.val[c]!.val + x[c]! * k.val ⦄ := by
  obtain ⟨a1, -, a3, a4⟩ := hr
  have a1 : row.val.length = n := a1
  unfold matrix.Matrix.back_loop0_loop0_loop0
  refine index_loop _ (fun j (s : Slice I64) => s.val.length = n ∧ ∀ c < n, s.val[c]!.val = part.val[c]!.val + if c < j then x[c]! * k.val else 0)
    _ _ _ _ (by simp) ⟨lp, by simp⟩ ?_ ?_
  · intro c it it' s hc e ⟨ls, I⟩
    have hc : c.val < n := by simpa [a1] using hc
    simp only [matrix.Matrix.back_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    step as ⟨y, hy⟩
    step as ⟨z, hz⟩
    step as ⟨s', hs⟩
    obtain ⟨r1, r2⟩ := a4 _ hc
    rw [getElem!_pos row.val _ (by omega), ← hz] at r1
    have p := mul_le r2 hk
    have m : (core.num.I64.wrapping_mul (IScalar.cast .I64 z) (IScalar.cast .I64 k)).val = x[c.val]! * k.val := by
      rw [mul64] <;> rw [widen _ _ (by decide), widen _ _ (by decide), r1]; omega
    have old := I _ hc; have b := hp _ hc
    rw [if_neg (by omega), getElem!_pos s.val _ (by omega), ← hy, add_zero] at old
    refine ⟨_, rfl, by simp [hs, ls], fun j hj => ?_⟩
    rw [hs, Slice.set_val_eq, set_get _ _ _ (by omega)]
    split
    · next q => rw [q, if_pos (by omega), add64] <;> rw [m, old]; rw [abs_le] at p b; rw [abs_lt]; omega
    · rw [I j hj]; congr 1; split_ifs <;> first | rfl | omega
  · intro it it' s e ⟨ls, I⟩
    simp only [matrix.Matrix.back_loop0_loop0_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, ls, fun c hc => by rw [I c hc, if_pos (by simpa [a1] using hc)]⟩

theorem back_spec [Arith.Laws] {m n G chi} (x : Slice zq.Zq) (h : Is m n G) (hx : AreZ x.val chi) (lc : chi.length = 48) :
    m.back x ⦃ r => AreZ r.val (back G n chi) ⦄ := by
  have en := h.size.1; have le := h.size.2; have := usize_big; have lx := hx.length
  set S : ℕ → ℕ → ℕ → ℤ := fun k p c => ∑ r ∈ range k, (G[r]!)[c]! * piece chi[r]!.val p with hS
  have ent (r : ℕ) (hr : r < 48) (c : ℕ) (hc : c < n) : |(G[r]!)[c]!| ≤ (733 : ℤ) := by
    have m : G[r]! ∈ G := by rw [getElem!_pos G _ (by rw [h.rows.1]; exact hr)]; exact List.getElem_mem _
    rw [getElem!_pos G[r]! c (by rw [(h.rows.2 _ m).1]; exact hc)]; exact (h.rows.2 _ m).2 _ (List.getElem_mem _)
  have bS k (hk : k ≤ 48) p c (hc : c < n) : |S k p c| ≤ 2 ^ 40 := by
    have := sum_le (f := fun r => (G[r]!)[c]! * piece chi[r]!.val p) (n := k) fun r hr => mul_le (ent r (by omega) c hc) (piece_le _ _)
    simp only [hS]; omega
  unfold matrix.Matrix.back matrix.Matrix.back_loop0 matrix.Matrix.back_loop1
  step as ⟨six, h6⟩
  step as ⟨sums, hs⟩
  refine spec_bind (index_loop _ (fun k (s : alloc.vec.Vec I64) => s.val.length = 6 * n ∧ ∀ p < 6, ∀ c < n, s.val[n * p + c]!.val = S k p c)
    (fun s => s.val.length = 6 * n ∧ ∀ p < 6, ∀ c < n, s.val[n * p + c]!.val = S 48 p c) _ _ _ (by simp) ⟨by simp [hs, h6, en], fun p hp c hc => ?_⟩ ?_ ?_) ?_
  · have : n * p ≤ n * 5 := Nat.mul_le_mul_left _ (by omega)
    rw [hs, getElem!_pos _ _ (by simp; omega)]; simp [hS]
  · intro r it it' s hr e ⟨ls, I⟩
    rw [masks_val] at hr
    simp only [matrix.Matrix.back_loop0.body, e, bind_tc_ok]
    step with row_spec h r hr as ⟨row, hrow⟩
    unfold matrix.Matrix.back_loop0_loop0
    refine spec_bind (index_loop _ (fun q (s : alloc.vec.Vec I64) => s.val.length = 6 * n ∧ ∀ p < 6, ∀ c < n, s.val[n * p + c]!.val = S (if p < q then r.val + 1 else r.val) p c)
      (fun s => s.val.length = 6 * n ∧ ∀ p < 6, ∀ c < n, s.val[n * p + c]!.val = S (r.val + 1) p c) _ _ _ (by simp) ⟨ls, by simpa using I⟩ ?_ ?_)
      fun a ha => (spec_ok _).2 ⟨_, rfl, ha⟩
    · intro p it it' s hp e ⟨ls, I⟩
      have hp : p.val < 6 := by simpa using hp
      simp only [matrix.Matrix.back_loop0_loop0.body, e, bind_tc_ok, lift]
      step as ⟨z, hz⟩
      have iz : IsZ z chi[r.val]! := hz ▸ hx.get (by omega)
      step with Arith.value_spec iz as ⟨w, hw⟩
      have cp : (UScalar.cast .U32 p).val = p.val := by scalar_tac
      step as ⟨k, hk⟩
      step with MoulinUnaided.Ring.shr_spec w k (by omega) as ⟨u, hu⟩
      step as ⟨t, ht⟩
      have word := MoulinUnaided.Ring.big_word u
      rw [getElem!_pos u.val 0 (by simp), hu, hw, hk, cp] at word
      have pc : (UScalar.hcast .I32 (t &&& 4194303#u64)).val = piece chi[r.val]!.val p.val := by
        have a := and_low (x := t) (m := 4194303#u64) (k := 22) (by simp)
        have : (t.val : ℤ) = (chi[r.val]!.val / 2 ^ (22 * p.val) : ℕ) % 2 ^ 64 := by rw [ht]; push_cast; exact word
        rw [UScalar.hcast_val_eq, a, piece]
        exact (bmod_small (k := 31) (by rw [abs_of_nonneg (Int.natCast_nonneg _)]; omega)).trans (by omega)
      have b1 : n * (p.val + 1) ≤ n * 6 := Nat.mul_le_mul_left _ hp
      have b2 : n * (p.val + 1) = n * p.val + n := by ring
      step as ⟨a, ha⟩
      step as ⟨p1, hp1⟩
      step as ⟨b, hb⟩
      rw [en] at ha; rw [en, hp1] at hb
      step as ⟨part, back, e1, e2, e3⟩
      have get c (hc : c < n) : part.val[c]!.val = S r.val p.val c := by
        have := I _ hp c hc
        rw [if_neg (by omega)] at this
        rw [← this, e1, List.slice, getElem!_pos _ c (by simp; omega), getElem!_pos s.val _ (by omega)]; simp [ha]
      step with add_row hrow _ part (by simp only [Slice.length] at e2; omega) (pc ▸ piece_le _ _) (fun c hc => get c hc ▸ bS _ hr.le _ _ hc) as ⟨part', l', h'⟩
      have ev : (back part').val = s.val.setSlice! a.val part'.val := by rw [e3]; simp [alloc.vec.Vec.setSlice!]; rfl
      refine ⟨_, rfl, by rw [ev, List.length_setSlice!, ls], fun q hq c hc => ?_⟩
      have b3 : n * q ≤ n * 5 := Nat.mul_le_mul_left _ (by omega)
      rw [ev]
      rcases lt_trichotomy q p.val with o | rfl | o
      · have : n * (q + 1) ≤ n * p.val := Nat.mul_le_mul_left _ o
        rw [List.getElem!_setSlice!_prefix _ _ _ _ (by rw [Nat.mul_succ] at this; omega), I q hq c hc, if_pos o, if_pos (by omega)]
      · rw [List.getElem!_setSlice!_middle _ _ _ _ (by omega), show n * p.val + c - a.val = c by omega, h' c hc, get c hc, pc, if_pos (by omega)]
        simp only [hS, sum_range_succ]
      · have : n * (p.val + 1) ≤ n * q := Nat.mul_le_mul_left _ o
        rw [List.getElem!_setSlice!_suffix _ _ _ _ (by omega), I q hq c hc, if_neg (by omega), if_neg (by omega)]
    · intro it it' s e ⟨ls, I⟩
      simp only [matrix.Matrix.back_loop0_loop0.body, e, bind_tc_ok, spec_ok]
      exact ⟨_, rfl, ls, fun p hp c hc => by rw [I p hp c hc, if_pos (by simpa using hp)]⟩
  · intro it it' s e I
    simp only [matrix.Matrix.back_loop0.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, by simpa using I⟩
  intro s ⟨ls, I⟩
  refine index_loop _ (fun k (o : alloc.vec.Vec zq.Zq) => AreZ o.val (back G k chi)) _ _ _ _ (by simp) (by simpa [back] using AreZ.empty) ?_ ?_
  · intro c it it' o hc e J
    rw [en] at hc
    have lo : o.val.length = c.val := by rw [J.length]; simp [back]
    simp only [matrix.Matrix.back_loop1.body, e, bind_tc_ok]
    have whole : matrix.Matrix.back_loop1_loop0 ⟨0#usize, 6#usize⟩ m.n s c moulin_mpc.ring.int192.I192.ZERO ⦃ w => big w = ∑ p ∈ range 6, S 48 p c.val * 2 ^ (22 * p) ⦄ := by
      unfold matrix.Matrix.back_loop1_loop0
      refine index_loop _ (fun k w => big w = ∑ p ∈ range k, S 48 p c.val * 2 ^ (22 * p)) _ _ _ _ (by simp) (by simp [MoulinUnaided.Ring.big_zero]) ?_ ?_
      · intro p it it' w hp e hw
        have hp : p.val < 6 := by simpa using hp
        have b1 : n * p.val ≤ n * 5 := Nat.mul_le_mul_left _ (by omega)
        have term q (hq : q < 6) : |S 48 q c.val * 2 ^ (22 * q)| ≤ 2 ^ 40 * 2 ^ 110 :=
          mul_le (bS _ le_rfl _ _ hc) (by rw [abs_of_nonneg (by positivity)]; exact pow_le_pow_right₀ (by norm_num) (by omega))
        have u := sum_le (f := fun q => S 48 q c.val * 2 ^ (22 * q)) (n := p.val + 1) fun q hq => term q (by omega)
        have v := term _ hp
        simp only [matrix.Matrix.back_loop1_loop0.body, e, bind_tc_ok, lift]
        step as ⟨a, ha⟩
        rw [en] at ha
        step as ⟨b, hb⟩
        step as ⟨y, hy⟩
        have ey : y.val = S 48 p.val c.val := by rw [← I _ hp _ hc, hy, getElem!_pos s.val _ (by omega)]; simp only [hb, ha]
        step with MoulinUnaided.Ring.from_i64_spec y as ⟨z, hz⟩
        have cp : (UScalar.cast .U32 p).val = p.val := by scalar_tac
        step as ⟨k, hk⟩
        step with MoulinUnaided.Ring.shl_spec z k (by omega) as ⟨t, ht⟩
        rw [hz, ey, hk, cp, MoulinUnaided.Ring.wrap_eq (by omega)] at ht
        step with MoulinUnaided.Ring.big_add w t as ⟨w', hw'⟩
        rw [sum_range_succ] at u
        exact ⟨_, rfl, by rw [sum_range_succ, hw', hw, ht, MoulinUnaided.Ring.wrap_eq (by push_cast at u; omega)]⟩
      · intro it it' w e hw
        simp only [matrix.Matrix.back_loop1_loop0.body, e, bind_tc_ok, spec_ok]
        exact ⟨_, rfl, hw⟩
    step with whole as ⟨w, hw⟩
    step as ⟨z, hz⟩
    step as ⟨o', ho⟩
    refine ⟨_, rfl, ?_⟩
    rw [ho, back, List.range_succ, List.map_append]
    refine J.push (hz.congr ?_)
    simp only [hw, hS, Int.cast_sum, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, sum_mul]
    rw [sum_comm]
    exact sum_congr rfl fun r _ => by simp only [mul_assoc, ← mul_sum, pieces]
  · intro it it' o e J
    simp only [matrix.Matrix.back_loop1.body, e, bind_tc_ok, spec_ok]
    exact ⟨_, rfl, en ▸ J⟩
end Refine.GlazeLasting.Matrix
