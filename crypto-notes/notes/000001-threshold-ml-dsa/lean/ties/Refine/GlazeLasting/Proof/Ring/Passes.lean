import Rust.GlazeLastingRing.Funs
import Refine.GlazeLasting.Proof.Ring.Base
import Refine.GlazeLasting.Proof.Ring.Math
/-! # The butterflies on four elements side by side -/
namespace Refine.GlazeLasting.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust glaze_lasting Finset Refine.Moulin Refine.Moulin.Slots
abbrev Four := zq.four.Four
abbrev Fours := alloc.vec.Vec zq.four.Four

/-- The n groups hold f, with limbs below b. -/
def All (x : List Four) (n b : ℕ) (f : ℕ → ℕ → ZQ) : Prop := x.length = n ∧ ∀ i < n, IsFour b x[i]! (f i)
/-- The places that meet D hold new values, and the others old ones. -/
def Mid (x : List Four) (b : ℕ) (old new : ℕ → ℕ → ZQ) (D : ℕ → Prop) : Prop :=
  x.length = 256 ∧ ∀ n < 256, (D n → IsFour (b + 2 ^ 28) x[n]! (new n)) ∧ (¬ D n → IsFour b x[n]! (old n))
variable {x : List Four} {n b : ℕ} {f g old new : ℕ → ℕ → ZQ} {D D' : ℕ → Prop}
theorem All.congr (h : All x n b f) (e : ∀ i < n, ∀ l < 4, f i l = g i l) : All x n b g := ⟨h.1, fun i hi => (h.2 i hi).congr (e i hi)⟩
theorem All.mono {b'} (h : All x n b f) (e : b ≤ b') : All x n b' f := ⟨h.1, fun i hi => (h.2 i hi).mono e⟩
theorem All.get (h : All x n b f) {i : ℕ} (hi : i < x.length) : IsFour b x[i] (f i) := by
  have := h.2 i (h.1 ▸ hi); rwa [getElem!_pos x i hi] at this
theorem All.areFour (h : All x n b f) : AreFour b x f := fun i hi => h.2 i (h.1 ▸ hi)
theorem All.slice (h : All x n b f) {a c : ℕ} (hac : a ≤ c) (hc : c ≤ n) : All (x.slice a c) (c - a) b fun i => f (a + i) := by
  have := h.1
  refine ⟨by simp [List.slice]; omega, fun i hi => ?_⟩
  rw [List.getElem!_slice _ _ _ _ ⟨by omega, by omega⟩]; exact h.2 _ (by omega)
theorem Mid.start (h : All x 256 b old) (e : ∀ n < 256, ¬ D n) : Mid x b old new D := ⟨h.1, fun n hn => ⟨fun d => absurd d (e n hn), fun _ => h.2 n hn⟩⟩
theorem Mid.stop (h : Mid x b old new D) (e : ∀ n < 256, D n) : All x 256 (b + 2 ^ 28) new := ⟨h.1, fun n hn => (h.2 n hn).1 (e n hn)⟩
theorem Mid.congr (h : Mid x b old new D) (e : ∀ n < 256, D n ↔ D' n) : Mid x b old new D' :=
  ⟨h.1, fun n hn => ⟨fun d => (h.2 n hn).1 ((e n hn).2 d), fun d => (h.2 n hn).2 fun d' => d ((e n hn).1 d')⟩⟩
/-- The places below k hold f. -/
def Upto (x : List Four) (n b k : ℕ) (f : ℕ → ℕ → ZQ) : Prop := x.length = n ∧ ∀ i < k, IsFour b x[i]! (f i)
theorem Upto.set {k : ℕ} (h : Upto x n b k f) (hk : k < n) {y : Four} (hy : IsFour b y (f k)) : Upto (x.set k y) n b (k + 1) f := by
  refine ⟨by simp [h.1], fun i hi => ?_⟩
  rw [get_set]; split_ifs with c
  · exact c.1 ▸ hy
  · exact h.2 i (by have := h.1; omega)

variable [L : Quad.Laws]
theorem butterfly_spec {s : Slice Four} (h : Mid s.val b old new D) (j len : Usize) {root : Four} {r : ZQ} (hr : IsFour (2 ^ 27) root fun _ => r)
    (hb : b + 2 ^ 28 ≤ 2 ^ 32) (hl : 0 < len.val) (hj : j.val + len.val < 256) (n1 : ¬ D j.val) (n2 : ¬ D (j.val + len.val))
    (e : ∀ l < 4, new j.val l = old j.val l + old (j.val + len.val) l * r ∧ new (j.val + len.val) l = old j.val l - old (j.val + len.val) l * r) :
    ring.butterfly s j len root ⦃ t => Mid t.val b old new fun n => D n ∨ n = j.val ∨ n = j.val + len.val ⦄ := by
  have len1 := h.1
  unfold ring.butterfly
  step as ⟨u, hu⟩
  step as ⟨i, hi⟩
  step as ⟨v, hv⟩
  have fu : IsFour b u (old j.val) := by have := (h.2 j.val (by omega)).2 n1; rwa [getElem!_pos _ _ (by omega), ← hu] at this
  have fv : IsFour b v (old (j.val + len.val)) := by
    have := (h.2 i.val (by omega)).2 (hi ▸ n2); rwa [getElem!_pos _ _ (by omega), ← hv, hi] at this
  step with L.times (fv.mono (by omega)) hr as ⟨w, hw⟩
  step with L.both fu hw hb as ⟨p, q, hp, hq⟩
  step as ⟨x1, hx1⟩
  step as ⟨i1, hi1⟩
  have len2 : x1.val.length = 256 := by rw [hx1]; simpa using len1
  step as ⟨x2, hx2⟩
  rw [hx2, hx1, Slice.set_val_eq, Slice.set_val_eq]
  refine ⟨by simpa using len1, fun n hn => ?_⟩
  rw [get_set, get_set]
  simp only [List.length_set, len1]
  by_cases c2 : n = i1.val
  · rw [if_pos ⟨c2, by omega⟩]
    refine ⟨fun _ => ?_, fun d => absurd (.inr (.inr (by omega))) d⟩
    rw [c2, hi1]; exact hq.congr fun l hl => (e l hl).2.symm
  by_cases c1 : n = j.val
  · rw [if_neg (by omega), if_pos ⟨c1, by omega⟩]
    refine ⟨fun _ => ?_, fun d => absurd (.inr (.inl c1)) d⟩
    rw [c1]; exact hp.congr fun l hl => (e l hl).1.symm
  · rw [if_neg (by omega), if_neg (by omega)]
    exact ⟨fun d => (h.2 n hn).1 (by rcases d with d | d | d; exacts [d, absurd d c1, absurd (by omega) c2]), fun d => (h.2 n hn).2 fun d' => d (.inl d')⟩

theorem powers_spec [A : Arith.Laws] {a c : zq.Zq} {u v : ZQ} (ha : IsZ a u) (hc : IsZ c v) :
    ring.powers a c ⦃ r => All r.val 256 (2 ^ 27) fun i _ => u * v ^ i ⦄ := by
  unfold ring.powers ring.powers_loop
  refine range_loop _ 256 (fun k (s : Fours × zq.Zq) => All s.1.val k (2 ^ 27) (fun i _ => u * v ^ i) ∧ IsZ s.2 (u * v ^ k)) _ _ _
    degree_val (by simp) ⟨⟨by simp [alloc.vec.Vec.with_capacity], fun i hi => by simp at hi⟩, by simpa using ha⟩ ?_ ?_
  · rintro i it it' ⟨o, p⟩ hi e ⟨h1, h2⟩
    have len := h1.1
    have := usize_big
    dsimp only at *
    unfold ring.powers_loop.body
    simp only [e, bind_tc_ok]
    step with L.of (v := List.replicate 4 (u * v ^ i.val)) (Array.repeat 4#usize p) (by
      simp [AreZ, Array.repeat, List.replicate, h2]) as ⟨y, hy⟩
    step as ⟨o', ho'⟩
    step with A.mul h2 hc as ⟨p', hp'⟩
    refine ⟨_, rfl, ⟨by simp [ho', len], fun k hk => ?_⟩, by rw [pow_succ, ← mul_assoc]; exact hp'⟩
    dsimp only
    rw [ho']
    by_cases c : k < i.val
    · rw [List.getElem!_append_left _ _ _ (by omega)]; exact h1.2 k c
    · obtain rfl : k = i.val := by omega
      rw [List.getElem!_append_right _ _ _ (by omega), len, Nat.sub_self]
      exact hy.congr fun l hl => by interval_cases l <;> rfl
  · rintro it ⟨o, p⟩ e h
    unfold ring.powers_loop.body
    simp only [e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h.1⟩

omit L in
theorem reverse_val (k : U8) : core.num.U8.reverse_bits k ⦃ r => r.val = brv k.val ⦄ := by
  have : ∀ i < 256, (BitVec.ofNat 8 i).reverse.toNat = brv i := by decide +kernel
  unfold core.num.U8.reverse_bits
  have h := this k.val (by scalar_tac)
  rw [show BitVec.ofNat 8 k.val = k.bv by simp] at h
  exact spec_ok _ |>.2 h

/-- One block of a layer forward. -/
theorem forward_block {four roots : Fours} {rt : ℕ → ZQ} (a c len : Usize) (k : U8) (hr : All roots.val 256 (2 ^ 27) fun i _ => rt i)
    (h : Mid four.val b old new (· < a.val)) (hc : c.val = a.val + len.val) (hb : b + 2 ^ 28 ≤ 2 ^ 32) (hl : 0 < len.val) (fit : a.val + 2 * len.val ≤ 256)
    (e : ∀ i < len.val, ∀ l < 4, new (a.val + i) l = old (a.val + i) l + old (a.val + i + len.val) l * rt (brv k.val) ∧
      new (a.val + i + len.val) l = old (a.val + i) l - old (a.val + i + len.val) l * rt (brv k.val)) :
    ring.forward_loop0_loop1_loop0_loop0 ⟨a, c⟩ roots four len k ⦃ t => Mid t.val b old new (· < a.val + 2 * len.val) ⦄ := by
  unfold ring.forward_loop0_loop1_loop0_loop0
  refine index_loop _ (fun j (s : Fours) => a.val ≤ j ∧ Mid s.val b old new fun n => n < j ∨ (a.val + len.val ≤ n ∧ n < j + len.val)) _ _ _ _
    (by omega) ⟨le_rfl, h.congr fun n _ => by omega⟩ ?_ ?_
  · rintro j it it' s hj e' ⟨h1, h2⟩
    have := hr.1
    unfold ring.forward_loop0_loop1_loop0_loop0.body
    simp only [e', bind_tc_ok, secret_deref_mut, lift, alloc.vec.Vec.deref_mut]
    step with reverse_val k as ⟨i, hi⟩
    have ib : (UScalar.cast .Usize i).val = brv k.val := by rw [← hi]; scalar_tac
    have : brv k.val < 256 := brv_lt _ (by scalar_tac)
    step as ⟨y, hy⟩
    have fy : IsFour (2 ^ 27) y fun _ => rt (brv k.val) := by have := hr.get (i := (UScalar.cast .Usize i).val) (by omega); rwa [← hy, ib] at this
    obtain ⟨m, hm⟩ : ∃ m, j.val = a.val + m := ⟨j.val - a.val, by omega⟩
    step with butterfly_spec (s := s.slice) h2 j len fy hb hl (by omega) (by omega) (by omega) (by rw [hm]; exact e m (by omega)) as ⟨t, ht⟩
    exact ⟨_, rfl, by omega, ht.congr fun n _ => by omega⟩
  · rintro it it' s e' ⟨h1, h2⟩
    unfold ring.forward_loop0_loop1_loop0_loop0.body
    simp only [e', bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h2.congr fun n _ => by omega⟩

/-- One block of a layer backward. -/
theorem backward_block {four roots : Fours} {rt : ℕ → ZQ} (len block : Usize) {a : ℕ} (hr : All roots.val 256 (2 ^ 27) fun i _ => rt i)
    (ha : a = 2 * len.val * block.val) (h : Mid four.val b old new (· < a)) (hb : b + 2 ^ 28 ≤ 2 ^ 32) (hl : 0 < len.val) (fit : a + 2 * len.val ≤ 256)
    (e : ∀ i < len.val, ∀ l < 4, new (a + i) l = old (a + i) l + old (a + i + len.val) l * rt (i * (256 / len.val)) ∧
      new (a + i + len.val) l = old (a + i) l - old (a + i + len.val) l * rt (i * (256 / len.val))) :
    ring.backward_loop0_loop1_loop0_loop0 ⟨0#usize, len⟩ four roots len block ⦃ t => Mid t.val b old new (· < a + 2 * len.val) ⦄ := by
  unfold ring.backward_loop0_loop1_loop0_loop0
  refine index_loop _ (fun j (s : Fours) => Mid s.val b old new fun n => n < a + j ∨ (a + len.val ≤ n ∧ n < a + j + len.val)) _ _ _ _
    (by simp) (h.congr fun n _ => by simp) ?_ ?_
  · rintro j it it' s hj e' h2
    have := hr.1
    have := usize_big
    have dv := degree_val
    unfold ring.backward_loop0_loop1_loop0_loop0.body
    simp only [e', bind_tc_ok, secret_deref_mut, lift, alloc.vec.Vec.deref_mut]
    step as ⟨i, hi⟩
    have ia : i.val * block.val = a := by rw [ha, hi]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    step as ⟨i3, hi3⟩
    rw [dv] at hi3
    have lt : j.val * i3.val < 256 := by
      have := Nat.mul_div_le 256 len.val
      have p : 0 < i3.val := hi3 ▸ Nat.div_pos (by omega) hl
      rw [← hi3] at this; nlinarith
    step as ⟨i4, hi4⟩
    step as ⟨y, hy⟩
    have fy : IsFour (2 ^ 27) y fun _ => rt (j.val * (256 / len.val)) := by have := hr.get (i := i4.val) (by omega); rwa [← hy, hi4, hi3] at this
    have hm : i2.val = a + j.val := by omega
    step with butterfly_spec (s := s.slice) h2 i2 len fy hb hl (by omega) (by omega) (by omega) (by rw [hm]; exact e _ hj) as ⟨t, ht⟩
    exact ⟨_, rfl, ht.congr fun n _ => by omega⟩
  · rintro it it' s e' h2
    unfold ring.backward_loop0_loop1_loop0_loop0.body
    simp only [e', bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, h2.congr fun n _ => by omega⟩
end Refine.GlazeLasting.Ring
