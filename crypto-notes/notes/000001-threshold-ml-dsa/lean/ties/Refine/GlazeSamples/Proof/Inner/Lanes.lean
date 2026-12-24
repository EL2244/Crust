import Refine.GlazeSamples.Proof.Inner.Consts
import Refine.GlazeLasting.Proof.Ring.Base
/-! # Products and sums in each lane -/
noncomputable section
namespace Refine.GlazeSamples.Inner.Own
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust glaze_lasting_samples Finset
open ControlFlow
open GlazeLasting (get_set)

theorem arr_set {α : Type} [Inhabited α] {N : Usize} (a : Std.Array α N) (i : Usize) (v : α) (k : ℕ) (h : i.val < N.val) :
    (a.set i v).val[k]! = if k = i.val then v else a.val[k]! := by
  rw [Array.set_val_eq, get_set]; have := a.property; by_cases c : k = i.val <;> simp [c, this, h]
theorem at_index {α : Type} [Inhabited α] {N : Usize} (a : Std.Array α N) (i : Usize) (h : i.val < N.val) : a.index_usize i ⦃ v => v = a.val[i.val]! ⦄ :=
  spec_mono (Array.index_usize_spec a i (by simpa using h)) fun v e => by rw [e, getElem!_pos]
theorem size32 : UScalar.size .U32 = 2 ^ 32 := by simp [U32.size, U32.numBits]
theorem size64 : UScalar.size .U64 = 2 ^ 64 := by simp [U64.size, U64.numBits]
theorem lt32 (x : U32) : x.val < 2 ^ 32 := by scalar_tac
theorem lt64 (x : U64) : x.val < 2 ^ 64 := by scalar_tac
theorem prime_word (i : Usize) (h : i.val < 8) : inner.primes.PRIMES.index_usize i ⦃ v => v.val = P ⟨i.val, h⟩ ⦄ :=
  spec_mono (at_index _ i h) fun v e => by rw [e]; exact primes_at ⟨_, h⟩
theorem apart_eq : inner.primes.apart = ok () := by unfold inner.primes.apart core.hint.black_box; rfl

theorem shoup {x w p q : ℕ} (hx : x < 2 ^ 32) (hw : w < p) (hq : q = x * (w * 2 ^ 32 / p) / 2 ^ 32) : q * p ≤ x * w ∧ x * w - q * p < 2 * p := by
  have p0 : 0 < p := by omega
  have a1 := Nat.div_mul_le_self (w * 2 ^ 32) p
  have a2 := Nat.lt_div_mul_add (a := w * 2 ^ 32) p0
  have b1 := Nat.div_mul_le_self (x * (w * 2 ^ 32 / p)) (2 ^ 32)
  have b2 := Nat.lt_div_mul_add (a := x * (w * 2 ^ 32 / p)) (show 0 < 2 ^ 32 by norm_num)
  rw [← hq] at b1 b2
  generalize w * 2 ^ 32 / p = t at *
  have c1 : q * p * 2 ^ 32 ≤ x * w * 2 ^ 32 := by nlinarith [Nat.mul_le_mul_left x a1, Nat.mul_le_mul_right p b1]
  have c2 : x * w * 2 ^ 32 < (q * p + 2 * p) * 2 ^ 32 := by nlinarith [Nat.mul_le_mul_left x a2.le, Nat.mul_lt_mul_of_pos_right b2 p0, Nat.mul_le_mul_right p hx.le]
  have := Nat.le_of_mul_le_mul_right c1 (by norm_num); have := Nat.lt_of_mul_lt_mul_right c2
  omega

theorem widen (a : U32) : (UScalar.cast .U64 a).val = a.val := by scalar_tac
theorem narrow (a : U64) : (UScalar.cast .U32 a).val = a.val % 2 ^ 32 := by rw [UScalar.cast_val_eq]; rfl
theorem shoup_word (a c w p : U32) (q : U64) (hp : p.val < 2 ^ 27) (hw : w.val < p.val) (hc : c.val = w.val * 2 ^ 32 / p.val)
    (hq : q.val = (core.num.U64.wrapping_mul (UScalar.cast .U64 a) (UScalar.cast .U64 c)).val >>> 32) :
    let r := core.num.U32.wrapping_sub (core.num.U32.wrapping_mul a w) (core.num.U32.wrapping_mul (UScalar.cast .U32 q) p)
    r.val < 2 * p.val ∧ (r.val : ZMod p.val) = a.val * w.val := by
  intro r
  have al := lt32 a; have cl := lt32 c
  rw [core.num.U64.wrapping_mul_val_eq, size64, Nat.shiftRight_eq_div_pow, widen, widen, Nat.mod_eq_of_lt (by nlinarith)] at hq
  have ql : q.val < 2 ^ 32 := by rw [hq]; exact Nat.div_lt_of_lt_mul (by nlinarith)
  obtain ⟨s1, s2⟩ := shoup al hw (hc ▸ hq)
  have val : r.val = a.val * w.val - q.val * p.val := by
    rw [core.num.U32.wrapping_sub_val_eq, core.num.U32.wrapping_mul_val_eq, core.num.U32.wrapping_mul_val_eq, size32, narrow, Nat.mod_eq_of_lt ql]; omega
  rw [val, Nat.cast_sub s1]; exact ⟨s2, by simp⟩

theorem times_spec (x : E) {w u} (hw : IsFactor w u) : inner.primes.times x w ⦃ r => Eight 2 r fun k => (x.val[k.val]!.val : ZMod (P k)) * u k ⦄ := by
  unfold inner.primes.times inner.primes.times_loop
  refine index_loop _ (fun i (s : inner.primes.Factor × E) => s.1 = w ∧ ∀ k : Fin 8, k.val < i → s.2.val[k.val]!.val < 2 * P k ∧
    (s.2.val[k.val]!.val : ZMod (P k)) = (x.val[k.val]!.val : ZMod (P k)) * u k) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨w', out⟩ hi e ⟨ew, h⟩
    obtain rfl : w = w' := ew.symm
    have hi : i.val < 8 := hi
    obtain ⟨w1, w2, w3⟩ := hw ⟨_, hi⟩
    have pl := (P_lt ⟨_, hi⟩).2
    simp only [inner.primes.times_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (at_index x i hi) fun a ea => spec_bind (at_index _ 1#usize (by simp)) fun b eb => spec_bind (at_index b i hi) fun c ec => ?_
    step as ⟨q, hq⟩
    refine spec_bind (at_index x i hi) fun a' ea' => spec_bind (at_index _ 0#usize (by simp)) fun b' eb' => spec_bind (at_index b' i hi) fun c' ec' =>
      spec_bind (prime_word i hi) fun p ep => ?_
    step as ⟨o, eo⟩
    refine ⟨_, rfl, rfl, fun k hk => ?_⟩
    rw [eo, arr_set _ _ _ _ hi]
    split_ifs with c1
    · obtain rfl : k = ⟨_, hi⟩ := Fin.ext c1
      have e0 : c' = (w.val[0]!).val[i.val]! := by rw [ec', eb']; rfl
      have e1 : c = (w.val[1]!).val[i.val]! := by rw [ec, eb]; rfl
      dsimp only at w1 w2 w3 ⊢
      rw [← e0] at w1 w2 w3; rw [← e1] at w3; rw [← w2, ← ea, ea', ← ea]
      have := shoup_word a c c' p q (ep ▸ pl) (ep ▸ w1) (ep ▸ w3) hq
      rwa [ep] at this
    · exact h k (by have : k.val ≠ i.val := c1; omega)
  · rintro it it' ⟨_, out⟩ e ⟨rfl, h⟩
    simp only [inner.primes.times_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, fun k => h k k.2⟩
theorem Eight.times {b x f w u} (h : Eight b x f) (hw : IsFactor w u) : inner.primes.times x w ⦃ r => Eight 2 r (f * u) ⦄ :=
  spec_mono (times_spec x hw) fun _ e k => ⟨(e k).1, (e k).2.trans (congrArg (· * u k) (h k).2)⟩

theorem sign_mask (y : U32) : (UScalar.hcast .I32 y) >>> 31#i32 ⦃ r => (IScalar.hcast .U32 r).val = if y.val < 2 ^ 31 then 0 else 2 ^ 32 - 1 ⦄ := by
  step as ⟨r, hr⟩
  have := lt32 y
  rw [UScalar.hcast_val_eq, Int.shiftRight_eq_div_pow] at hr
  rw [IScalar.hcast_val_eq, hr, Int.bmod_def]
  simp only [IScalarTy.numBits, UScalarTy.numBits]
  split_ifs <;> push_cast at * <;> omega

theorem less_spec {x : E} {f} (m : U32) (hm : m.val ≤ 2) (h : Eight (2 * m.val) x f) : inner.primes.less x m ⦃ r => Eight m.val r f ⦄ := by
  unfold inner.primes.less inner.primes.less_loop
  refine spec_mono (fill_loop _ (fun k (v : U32) => ∀ hk : k < 8, v.val < m.val * P ⟨k, hk⟩ ∧ (v.val : ZMod (P ⟨k, hk⟩)) = f ⟨k, hk⟩) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r ⟨a, _⟩ k => a k.val (by simp) k.2 k.2
  · intro i it it' out _ hi e _ _
    have hi : i.val < 8 := hi
    obtain ⟨h1, h2⟩ := h ⟨_, hi⟩
    have pl := (P_lt ⟨_, hi⟩).2
    simp only [inner.primes.less_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (at_index x i hi) fun a ea => spec_bind (prime_word i hi) fun p ep => ?_
    have mp : m.val * p.val < 2 ^ 28 := by rw [ep]; nlinarith
    step as ⟨t, et⟩
    refine spec_bind (sign_mask _) fun s es => spec_bind (prime_word i hi) fun p' ep' => ?_
    have mp' : m.val * p'.val < 2 ^ 28 := by rw [ep']; nlinarith
    step as ⟨t', et'⟩
    step as ⟨o, eo⟩
    refine ⟨_, fun _ => ?_, by rw [eo]⟩
    rw [← ea] at h1 h2; rw [ep] at et mp; rw [ep'] at et'
    rw [mul_assoc] at h1
    rw [core.num.U32.wrapping_add_val_eq, UScalar.val_and, es, core.num.U32.wrapping_sub_val_eq, size32, et, et', ← h2]
    have z : ((m.val * P ⟨_, hi⟩ : ℕ) : ZMod (P ⟨_, hi⟩)) = 0 := by simp
    generalize m.val * P ⟨_, hi⟩ = M at *
    by_cases c : a.val < M
    · rw [if_neg (by omega), Nat.and_comm, Nat.and_two_pow_sub_one_of_lt_two_pow (by omega), show ((a.val + (2 ^ 32 - M)) % 2 ^ 32 + M) % 2 ^ 32 = a.val by omega]
      exact ⟨c, rfl⟩
    · rw [if_pos (by omega), Nat.zero_and, show ((a.val + (2 ^ 32 - M)) % 2 ^ 32 + 0) % 2 ^ 32 = a.val - M by omega, Nat.cast_sub (by omega), z, sub_zero]
      exact ⟨by omega, rfl⟩
  · intro it it' out e; simp [inner.primes.less_loop.body, e]

theorem low_half (a : U64) : (a &&& 4294967295#u64).val = a.val % 2 ^ 32 := by
  rw [UScalar.val_and]; exact Nat.and_two_pow_sub_one_eq_mod _ 32
theorem mul_add_word (s a b : U64) (h : s.val + a.val * b.val < 2 ^ 64) : (core.num.U64.wrapping_add s (core.num.U64.wrapping_mul a b)).val = s.val + a.val * b.val := by
  rw [core.num.U64.wrapping_add_val_eq, core.num.U64.wrapping_mul_val_eq, size64]; omega
theorem half_even (y : Two) (i : ℕ) : half y (2 * i) = y.val[i]!.val % 2 ^ 32 := by simp [half]
theorem half_odd (y : Two) (i : ℕ) : half y (2 * i + 1) = y.val[i]!.val >>> 32 := by
  have := lt64 y.val[i]!
  rw [half, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega, Nat.shiftRight_eq_div_pow]; omega
/-- One turn of a loop on sums. -/
theorem cells_step {s r : Sums} {g : ℕ → ℕ} (i : Usize) (hi : i.val < 4) (hr : ∀ k < 8, cell r k = if k / 2 < i.val then cell s k + g k else cell s k) (u v : U64)
    (hu : u.val = cell r (2 * i.val) + g (2 * i.val)) (hv : v.val = cell r (2 * i.val + 1) + g (2 * i.val + 1)) : ∀ k < 8,
    cell ((r.set 0#usize ((r.val[0]!).set i u)).set 1#usize ((r.val[1]!).set i v)) k = if k / 2 < i.val + 1 then cell s k + g k else cell s k := by
  intro k hk
  have a := hr _ (show 2 * i.val < 8 by omega); have b := hr _ (show 2 * i.val + 1 < 8 by omega); have c := hr k hk
  rw [if_neg (by omega)] at a b
  rw [cell, arr_set _ _ _ _ (by simp), arr_set _ _ _ _ (by simp)]
  rcases Nat.mod_two_eq_zero_or_one k with p | p <;> simp only [p, UScalar.ofNatCore_val_eq, zero_ne_one, if_true, if_false] <;> rw [arr_set _ _ _ _ hi] <;>
    rw [cell, p] at c <;> split_ifs at c ⊢ <;> first | omega | (rw [show k = 2 * i.val by omega]; omega) | (rw [show k = 2 * i.val + 1 by omega]; omega)
theorem cell_even (r : Sums) (i : ℕ) : cell r (2 * i) = (r.val[0]!).val[i]!.val := by simp [cell]
theorem cell_odd (r : Sums) (i : ℕ) : cell r (2 * i + 1) = (r.val[1]!).val[i]!.val := by
  rw [cell, show (2 * i + 1) / 2 = i by omega, show (2 * i + 1) % 2 = 1 by omega]
theorem mut_at {α : Type} [Inhabited α] {N : Usize} (a : Std.Array α N) (i : Usize) (h : i.val < N.val) :
    a.index_mut_usize i ⦃ r => r.1 = a.val[i.val]! ∧ r.2 = a.set i ⦄ :=
  spec_mono (Array.index_mut_usize_spec a i (by simpa using h)) fun ⟨_, _⟩ ⟨e, f⟩ => ⟨by rw [e, getElem!_pos], f⟩
theorem update_at {α : Type} {N : Usize} (a : Std.Array α N) (i : Usize) (v : α) (h : i.val < N.val) : a.update i v ⦃ r => r = a.set i v ⦄ :=
  Array.update_spec a i v (by simpa using h)

theorem add_times_spec (s : Sums) (x : U64) (y : Two) (h : ∀ k < 8, cell s k + x.val % 2 ^ 32 * half y k < 2 ^ 64) :
    inner.primes.add_times s x y ⦃ r => ∀ k < 8, cell r k = cell s k + x.val % 2 ^ 32 * half y k ⦄ := by
  unfold inner.primes.add_times inner.primes.add_times_loop
  refine index_loop _ (fun i (r : Sums) => ∀ k < 8, cell r k = if k / 2 < i then cell s k + x.val % 2 ^ 32 * half y k else cell s k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e hr
    have hi : i.val < 4 := hi
    simp only [inner.primes.add_times_loop.body, e, bind_tc_ok, lift]
    have h0 := h (2 * i.val) (by omega); have h1 := h (2 * i.val + 1) (by omega)
    have r0 := hr (2 * i.val) (by omega); have r1 := hr (2 * i.val + 1) (by omega)
    rw [if_neg (by omega)] at r0 r1
    refine spec_bind (at_index r 0#usize (by simp)) fun a ea => spec_bind (at_index a i hi) fun u eu => spec_bind (at_index y i hi) fun c ec =>
      spec_bind (mut_at r 0#usize (by simp)) fun ⟨a1, bk⟩ ⟨e1, e2⟩ => spec_bind (update_at a1 i _ hi) fun a2 e3 => spec_bind (at_index _ 1#usize (by simp)) fun a3 e4 =>
      spec_bind (at_index a3 i hi) fun v ev => spec_bind (at_index y i hi) fun c' ec' => ?_
    step as ⟨d, ed⟩
    refine spec_bind (mut_at _ 1#usize (by simp)) fun ⟨a4, bk'⟩ ⟨e5, e6⟩ => spec_bind (update_at a4 i _ hi) fun a5 e7 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at e1 e2 e5 e6
    subst e2 e6; rw [arr_set _ _ _ _ (by simp), if_neg (by simp)] at e4 e5
    rw [e7, e3, e5, e1]
    refine cells_step (g := fun k => x.val % 2 ^ 32 * half y k) i hi hr _ _ ?_ ?_
    · have q : u.val = cell s (2 * i.val) := by rw [← r0, cell_even, eu, ea]; rfl
      rw [mul_add_word _ _ _ (by rw [low_half, low_half, q, ec, ← half_even]; exact h0), low_half, low_half, r0, q, ec, ← half_even]
    · have q : v.val = cell s (2 * i.val + 1) := by rw [← r1, cell_odd, ev, e4]; rfl
      rw [mul_add_word _ _ _ (by rw [low_half, q, ed, ec', ← half_odd]; exact h1), low_half, r1, q, ed, ec', ← half_odd]
  · rintro it it' r e hr
    simp only [inner.primes.add_times_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, fun k hk => by rw [hr k hk, if_pos (by simp; omega)]⟩

theorem add_spec (s : Sums) (x y : Two) (h : ∀ k < 8, cell s k + half x k * half y k < 2 ^ 64) :
    inner.primes.add s x y ⦃ r => ∀ k < 8, cell r k = cell s k + half x k * half y k ⦄ := by
  unfold inner.primes.add inner.primes.add_loop
  refine index_loop _ (fun i (r : Sums) => ∀ k < 8, cell r k = if k / 2 < i then cell s k + half x k * half y k else cell s k) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' r hi e hr
    have hi : i.val < 4 := hi
    simp only [inner.primes.add_loop.body, e, bind_tc_ok, lift]
    have h0 := h (2 * i.val) (by omega); have h1 := h (2 * i.val + 1) (by omega)
    have r0 := hr (2 * i.val) (by omega); have r1 := hr (2 * i.val + 1) (by omega)
    rw [if_neg (by omega)] at r0 r1
    refine spec_bind (at_index r 0#usize (by simp)) fun a ea => spec_bind (at_index a i hi) fun u eu => spec_bind (at_index x i hi) fun b eb =>
      spec_bind (at_index y i hi) fun c ec =>
      spec_bind (mut_at r 0#usize (by simp)) fun ⟨a1, bk⟩ ⟨e1, e2⟩ => spec_bind (update_at a1 i _ hi) fun a2 e3 => spec_bind (at_index _ 1#usize (by simp)) fun a3 e4 =>
      spec_bind (at_index a3 i hi) fun v ev => spec_bind (at_index x i hi) fun b' eb' => ?_
    step as ⟨g, eg⟩
    refine spec_bind (at_index y i hi) fun c' ec' => ?_
    step as ⟨d, ed⟩
    refine spec_bind (mut_at _ 1#usize (by simp)) fun ⟨a4, bk'⟩ ⟨e5, e6⟩ => spec_bind (update_at a4 i _ hi) fun a5 e7 => (spec_ok _).2 ⟨_, rfl, ?_⟩
    dsimp only at e1 e2 e5 e6
    subst e2 e6; rw [arr_set _ _ _ _ (by simp), if_neg (by simp)] at e4 e5
    rw [e7, e3, e5, e1]
    refine cells_step (g := fun k => half x k * half y k) i hi hr _ _ ?_ ?_
    · have q : u.val = cell s (2 * i.val) := by rw [← r0, cell_even, eu, ea]; rfl
      rw [mul_add_word _ _ _ (by rw [low_half, low_half, q, ec, eb, ← half_even, ← half_even]; exact h0), low_half, low_half, r0, q, ec, eb, ← half_even, ← half_even]
    · have q : v.val = cell s (2 * i.val + 1) := by rw [← r1, cell_odd, ev, e4]; rfl
      rw [mul_add_word _ _ _ (by rw [q, ed, eg, ec', eb', ← half_odd, ← half_odd]; exact h1), r1, q, ed, eg, ec', eb', ← half_odd, ← half_odd]
  · rintro it it' r e hr
    simp only [inner.primes.add_loop.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, fun k hk => by rw [hr k hk, if_pos (by simp; omega)]⟩

/-- A loop that fills two arrays of eight words. -/
theorem two_loop (body : Span × E × E → Result (ControlFlow (Span × E × E) (E × E))) (A B : Fin 8 → U32 → Prop) (l h : E)
    (hs : ∀ (i : Usize) (hi : i.val < 8) it it' (a b : E), nextOf it = ok (some i, it') → a.val[i.val]! = l.val[i.val]! → b.val[i.val]! = h.val[i.val]! →
      body (it, a, b) ⦃ r => ∃ u v, A ⟨_, hi⟩ u ∧ B ⟨_, hi⟩ v ∧ r = cont (it', a.set i u, b.set i v) ⦄)
    (hd : ∀ it it' a b, nextOf it = ok (none, it') → body (it, a, b) = ok (done (a, b))) :
    loop body (⟨0#usize, 8#usize⟩, l, h) ⦃ r => ∀ k : Fin 8, A k r.1.val[k.val]! ∧ B k r.2.val[k.val]! ⦄ := by
  refine index_loop _ (fun i (s : E × E) => ∀ k : Fin 8, if k.val < i then A k s.1.val[k.val]! ∧ B k s.2.val[k.val]! else
    s.1.val[k.val]! = l.val[k.val]! ∧ s.2.val[k.val]! = h.val[k.val]!) _ _ _ _ (by simp) (by simp) ?_ ?_
  · rintro i it it' ⟨a, b⟩ hi e hr
    have hi : i.val < 8 := hi
    have := hr ⟨_, hi⟩
    rw [if_neg (by simp)] at this
    refine spec_mono (hs i hi it it' a b e this.1 this.2) ?_
    rintro _ ⟨u, v, hu, hv, rfl⟩
    refine ⟨_, rfl, fun k => ?_⟩
    have hk := hr k
    dsimp only at hk ⊢
    rw [arr_set _ _ _ _ hi, arr_set _ _ _ _ hi]
    by_cases c : k.val = i.val
    · obtain rfl : k = ⟨_, hi⟩ := Fin.ext c
      simp [hu, hv]
    · simp only [c, if_false]; split_ifs at hk ⊢ <;> first | exact hk | omega
  · rintro it it' ⟨a, b⟩ e hr
    rw [hd it it' a b e]
    exact (spec_ok _).2 ⟨_, rfl, fun k => by have := hr k; rwa [if_pos (show k.val < (8#usize).val from k.2)] at this⟩

theorem sum_word {a t : U32} {p m n : ℕ} (ha : a.val < m * p) (ht : t.val < n * p) (h : m + n ≤ 32) (hp : p < 2 ^ 27) :
    (core.num.U32.wrapping_add a t).val < (m + n) * p ∧ ((core.num.U32.wrapping_add a t).val : ZMod p) = a.val + t.val := by
  have : (m + n) * p ≤ 32 * 2 ^ 27 := Nat.mul_le_mul h hp.le
  rw [core.num.U32.wrapping_add_val_eq, size32, Nat.mod_eq_of_lt (by rw [add_mul] at this; omega), add_mul]
  exact ⟨by omega, by simp⟩
theorem gap_word {a t d : U32} {p m : ℕ} (ha : a.val < m * p) (ht : t.val < 2 * p) (hd : d.val = 2 * p) (h : m + 2 ≤ 32) (hp : p < 2 ^ 27) :
    let r := core.num.U32.wrapping_sub (core.num.U32.wrapping_add a d) t; r.val < (m + 2) * p ∧ (r.val : ZMod p) = a.val - t.val := by
  intro r
  have : (m + 2) * p ≤ 32 * 2 ^ 27 := Nat.mul_le_mul h hp.le
  have v : r.val = a.val + 2 * p - t.val := by
    rw [core.num.U32.wrapping_sub_val_eq, core.num.U32.wrapping_add_val_eq, size32, hd]; rw [add_mul] at this; omega
  rw [v, Nat.cast_sub (by omega), add_mul]
  exact ⟨by omega, by simp⟩

theorem reduced_spec (s : Sums) {f : Std.Array inner.primes.Factor 2#usize} {u : W} (h0 : IsFactor f.val[0]! u) (h1 : IsFactor f.val[1]! (u * 2 ^ 32)) :
    inner.primes.reduced s f ⦃ r => Eight 2 r fun k => u k * cell s k ⦄ := by
  unfold inner.primes.reduced inner.primes.reduced_loop0
  refine spec_bind (two_loop _ (fun k v => v.val = cell s k % 2 ^ 32) (fun k v => v.val = cell s k / 2 ^ 32) _ _ ?_ ?_) fun ⟨low, high⟩ e => ?_
  · intro i hi it it' a b e _ _
    simp only [inner.primes.reduced_loop0.body, e, bind_tc_ok, lift]
    step as ⟨j, ej⟩
    step as ⟨m, em⟩
    refine spec_bind (at_index s j (by simp; omega)) fun c ec => spec_bind (at_index c m (by simp; omega)) fun v ev => ?_
    step as ⟨j', ej'⟩
    step as ⟨m', em'⟩
    refine spec_bind (at_index s j' (by simp; omega)) fun c' ec' => spec_bind (at_index c' m' (by simp; omega)) fun v' ev' => ?_
    step as ⟨z, ez⟩
    refine spec_bind (update_at a i _ hi) fun _ e1 => spec_bind (update_at b i _ hi) fun _ e2 => (spec_ok _).2 ⟨_, _, ?_, ?_, congrArg₂ (fun p q => cont (it', p, q)) e1 e2⟩
    · rw [narrow, ev, ec, ej, em]; rfl
    · have := lt64 v'
      rw [narrow, ez, Nat.shiftRight_eq_div_pow, Nat.mod_eq_of_lt (by omega), ev', ec', ej', em']; rfl
  · intro it it' a b e; simp [inner.primes.reduced_loop0.body, e]
  refine spec_bind (at_index f 0#usize (by simp)) fun f0 e0 => spec_bind (times_spec low (e0 ▸ h0)) fun l2 hl =>
    spec_bind (at_index f 1#usize (by simp)) fun f1 e1 => spec_bind (times_spec high (e1 ▸ h1)) fun h2 hh => ?_
  unfold inner.primes.reduced_loop1
  refine spec_bind (fill_loop _ (fun k (v : U32) => ∀ hk : k < 8, v.val < 2 * 2 * P ⟨k, hk⟩ ∧ (v.val : ZMod (P ⟨k, hk⟩)) = u ⟨k, hk⟩ * cell s k) _ _ _ (by simp) (by simp) ?_ ?_)
    fun r ⟨a, _⟩ => less_spec 2#u32 (by simp) fun k => a k.val (by simp) k.2 k.2
  · intro i it it' out _ hi e' _ keep
    have hi : i.val < 8 := hi
    simp only [inner.primes.reduced_loop1.body, e', bind_tc_ok, lift]
    refine spec_bind (at_index out i hi) fun a ea => spec_bind (at_index h2 i hi) fun b eb => spec_bind (update_at out i _ hi) fun _ e2 =>
      (spec_ok _).2 ⟨_, fun _ => ?_, congrArg (fun p => cont (it', p)) e2⟩
    rw [keep _ (.inr le_rfl)] at ea
    obtain ⟨a1, a2⟩ := hl ⟨_, hi⟩; obtain ⟨b1, b2⟩ := hh ⟨_, hi⟩; obtain ⟨c1, c2⟩ := e ⟨_, hi⟩
    dsimp only at a1 a2 b1 b2 c1 c2
    rw [← ea] at a1 a2; rw [← eb] at b1 b2
    obtain ⟨s1, s2⟩ := sum_word a1 b1 (by norm_num) (P_lt _).2
    refine ⟨s1, ?_⟩
    rw [s2, a2, b2, c1, c2]
    conv_rhs => rw [← Nat.mod_add_div (cell s i.val) (2 ^ 32)]
    simp only [Pi.mul_apply, Pi.pow_apply, Pi.ofNat_apply]; push_cast; ring
  · intro it it' out e; simp [inner.primes.reduced_loop1.body, e]

theorem twice_at (i : Usize) (hi : i.val < 8) {p : U32} (h : p.val = P ⟨_, hi⟩) : 2#u32 * p ⦃ d => d.val = 2 * P ⟨_, hi⟩ ⦄ := by
  have := (P_lt ⟨_, hi⟩).2
  step as ⟨d, hd⟩; rw [hd, h]
theorem cross_spec {b x y f g w u} {b' : ℕ} (hx : Eight b x f) (hy : Eight b' y g) (hw : IsFactor w u) (hb : b + 2 ≤ 32) :
    inner.primes.cross x y w ⦃ r => Eight (b + 2) r.1 (f + g * u) ∧ Eight (b + 2) r.2 (f - g * u) ⦄ := by
  unfold inner.primes.cross inner.primes.cross_loop
  refine spec_bind (hy.times hw) fun t ht => spec_mono (two_loop _ (fun k v => v.val < (b + 2) * P k ∧ (v.val : ZMod (P k)) = (f + g * u) k)
    (fun k v => v.val < (b + 2) * P k ∧ (v.val : ZMod (P k)) = (f - g * u) k) _ _ ?_ ?_) fun r e => ⟨fun k => (e k).1, fun k => (e k).2⟩
  · intro i hi it it' a c e _ _
    obtain ⟨x1, x2⟩ := hx ⟨_, hi⟩; obtain ⟨t1, t2⟩ := ht ⟨_, hi⟩
    simp only [inner.primes.cross_loop.body, e, bind_tc_ok, lift]
    refine spec_bind (at_index x i hi) fun p ep => spec_bind (at_index t i hi) fun q eq => spec_bind (update_at a i _ hi) fun _ e1 =>
      spec_bind (at_index x i hi) fun p' ep' => spec_bind (prime_word i hi) fun m em => spec_bind (twice_at i hi em) fun d ed =>
      spec_bind (at_index t i hi) fun q' eq' => spec_bind (update_at c i _ hi) fun _ e2 => (spec_ok _).2 ⟨_, _, ?_, ?_, congrArg₂ (fun p q => cont (it', p, q)) e1 e2⟩
    · subst ep eq; obtain ⟨s1, s2⟩ := sum_word x1 t1 hb (P_lt _).2; exact ⟨s1, by rw [s2, x2, t2]; rfl⟩
    · subst ep' eq'; obtain ⟨s1, s2⟩ := gap_word x1 t1 ed hb (P_lt _).2; exact ⟨s1, by rw [s2, x2, t2]; rfl⟩
  · intro it it' a b e; simp [inner.primes.cross_loop.body, e]
theorem sum_gap {x y f g} (hx : Eight 2 x f) (hy : Eight 2 y g) (l h : E) :
    inner.primes.backward_loop0_loop0_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ x y l h ⦃ r => Eight 4 r.1 (f + g) ∧ Eight 4 r.2 (f - g) ⦄ := by
  unfold inner.primes.backward_loop0_loop0_loop0_loop0_loop0
  refine spec_mono (two_loop _ (fun k v => v.val < 4 * P k ∧ (v.val : ZMod (P k)) = (f + g) k)
    (fun k v => v.val < 4 * P k ∧ (v.val : ZMod (P k)) = (f - g) k) _ _ ?_ ?_) fun r e => ⟨fun k => (e k).1, fun k => (e k).2⟩
  · intro i hi it it' a c e _ _
    obtain ⟨x1, x2⟩ := hx ⟨_, hi⟩; obtain ⟨t1, t2⟩ := hy ⟨_, hi⟩
    simp only [inner.primes.backward_loop0_loop0_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (at_index x i hi) fun p ep => spec_bind (at_index y i hi) fun q eq => spec_bind (update_at a i _ hi) fun _ e1 =>
      spec_bind (at_index x i hi) fun p' ep' => spec_bind (prime_word i hi) fun m em => spec_bind (twice_at i hi em) fun d ed =>
      spec_bind (at_index y i hi) fun q' eq' => spec_bind (update_at c i _ hi) fun _ e2 => (spec_ok _).2 ⟨_, _, ?_, ?_, congrArg₂ (fun p q => cont (it', p, q)) e1 e2⟩
    · subst ep eq; obtain ⟨s1, s2⟩ := sum_word x1 t1 (by norm_num) (P_lt _).2; exact ⟨s1, by rw [s2, x2, t2]; rfl⟩
    · subst ep' eq'; obtain ⟨s1, s2⟩ := gap_word x1 t1 ed (by norm_num) (P_lt _).2; exact ⟨s1, by rw [s2, x2, t2]; rfl⟩
  · intro it it' a b e; simp [inner.primes.backward_loop0_loop0_loop0_loop0_loop0.body, e]
theorem lifted_word (v : I32) (hv : |v.val| ≤ 2 ^ 24) {a : U32} {k : Fin 8} (ha : a.val = P k) : let r := core.num.U32.wrapping_add a (IScalar.hcast .U32 v)
    r.val < 2 * P k ∧ (r.val : ZMod (P k)) = (v.val : W) k := by
  intro r
  obtain ⟨p1, p2⟩ := P_lt k
  have ab := abs_le.1 hv
  have e : (r.val : ℤ) = P k + v.val := by
    rw [core.num.U32.wrapping_add_val_eq, size32, ha, IScalar.hcast_val_eq]; simp only [UScalarTy.numBits]; omega
  refine ⟨by omega, ?_⟩
  rw [← Int.cast_natCast, e]; simp
theorem lifted_pair (u v : I32) (hu : |u.val| ≤ 2 ^ 24) (hv : |v.val| ≤ 2 ^ 24) :
    inner.primes.short_loop0_loop0_loop0 ⟨0#usize, 8#usize⟩ (IScalar.hcast .U32 u) (IScalar.hcast .U32 v) inner.primes.PRIMES inner.primes.PRIMES
      ⦃ r => Eight 2 r.1 (u.val : W) ∧ Eight 2 r.2 (v.val : W) ⦄ := by
  unfold inner.primes.short_loop0_loop0_loop0
  refine spec_mono (two_loop _ (fun k z => z.val < 2 * P k ∧ (z.val : ZMod (P k)) = (u.val : W) k)
    (fun k z => z.val < 2 * P k ∧ (z.val : ZMod (P k)) = (v.val : W) k) _ _ ?_ ?_) fun r e => ⟨fun k => (e k).1, fun k => (e k).2⟩
  · intro i hi it it' a c e ea ec
    simp only [inner.primes.short_loop0_loop0_loop0.body, e, bind_tc_ok, lift]
    refine spec_bind (at_index a i hi) fun p ep => spec_bind (update_at a i _ hi) fun _ e1 => spec_bind (at_index c i hi) fun q eq =>
      spec_bind (update_at c i _ hi) fun _ e2 => (spec_ok _).2 ⟨_, _, lifted_word u hu ?_, lifted_word v hv ?_, congrArg₂ (fun p q => cont (it', p, q)) e1 e2⟩
    · rw [ep, ea]; exact primes_at ⟨_, hi⟩
    · rw [eq, ec]; exact primes_at ⟨_, hi⟩
  · intro it it' a b e; simp [inner.primes.short_loop0_loop0_loop0.body, e]

end Refine.GlazeSamples.Inner.Own

