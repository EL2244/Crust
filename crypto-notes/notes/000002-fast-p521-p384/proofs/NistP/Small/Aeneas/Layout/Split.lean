import NistP.Small.Aeneas.Layout.Table
/-! # table, where secret entries lie in halves of words -/
namespace NistP.Small.Aeneas.Layout
open _root_.Aeneas _root_.Aeneas.Std WP fastp Seam
open Isa (W)
variable {F : Form} (f : shape F ∈ forms) {e size : Usize} {secret : Bool} (hz : secret = true → size.val % F.least = 0) (he : e.val < size.val) (small : size.val ≤ 1024)

/-- The first k words V of an entry are written. -/
def Both (F : Form) (secret : Bool) (z e : ℕ) (V : ℕ → ℕ → W) (t : List U64) (k : ℕ) (t' : List U64) : Prop :=
  if secret then Half (e % 2) t t' (spots F z e) (parts F.limbs V) (2 * k)
  else Set t t' (fun k => loc F false z e (k / F.limbs) (k % F.limbs)) (fun k => V (k / F.limbs) (k % F.limbs)) k

theorem Both.zero {z e V t} : Both F secret z e V t 0 t := by
  unfold Both; split; exacts [⟨rfl, nofun, fun _ => rfl, fun _ _ => rfl⟩, Set.zero ..]

include f he in
theorem Both.open {V t t' h j q} {w : U64} (s : Both F false size.val e.val V t (h * F.limbs + j) t') (l : F.entry * size.val ≤ t.length) (hh : h < 2) (hj : j < F.limbs)
    (hq : q = F.entry * e.val + h * F.limbs + j) (v : w.bv = V h j) : q < t'.length ∧ Both F false size.val e.val V t (h * F.limbs + j + 1) (t'.set q w) := by
  simp only [Both, Bool.false_eq_true, if_false] at s ⊢
  have a : (h * F.limbs + j) / F.limbs = h ∧ (h * F.limbs + j) % F.limbs = j :=
    ⟨by rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hj, Nat.zero_add], by rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt hj]⟩
  have lt := loc_lt f (s := false) nofun he hh hj
  have lc (k) : loc F false size.val e.val (k / F.limbs) (k % F.limbs) = F.entry * e.val + k := by simp only [loc, Bool.false_eq_true, if_false, Nat.add_assoc, Nat.div_add_mod']
  refine ⟨by rw [s.1, hq]; simp only [loc, Bool.false_eq_true, if_false] at lt; omega, s.step (by rw [lc]; omega) (by rw [a.1, a.2]; omega) (fun k hk => by rw [lc, lc]; omega) (by rw [a.1, a.2, v])⟩

include f he in
theorem Both.half {V t t' h j b q} {w x : U64} (hz : size.val % F.least = 0) (s : Half (e.val % 2) t t' (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j) + b)) (l : F.entry * size.val ≤ t.length)
    (hh : h < 2) (hj : j < F.limbs) (hb : b < 2) (hq : q = loc2 F size.val e.val h j b) (v : w.bv = V h j)
    (hx : x.bv = (g t' q &&& ~~~(4294967295#64 <<< (e.val % 2 * 32))) ||| (((w.bv >>> (32 * b)) &&& 4294967295#64) <<< (e.val % 2 * 32))) :
    Half (e.val % 2) t (t'.set q x) (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j) + (b + 1)) := by
  obtain ⟨a1, a2, a3, a4⟩ := thirds_of hh hj hb
  obtain ⟨lt, new⟩ := spots_new f hz he a4
  have at' : q = spots F size.val e.val (2 * (h * F.limbs + j) + b) := by simp only [spots, a1, a2, a3, hq]
  have := merged (g t' q) w.bv (b := e.val % 2) (h := b) (by omega)
  simp only [← hx] at this
  exact s.step at' (by omega) new (by simp only [parts, a1, a2, a3, ← v]; exact this.1) (at' ▸ this.2)

include f he small

theorem avx2_half (L : Usize) (hL : L = 8#usize ∨ L = 9#usize) (hf : shape F = (L.val, 600, 1, 2 * L.val, 4)) (o k : Usize) (ho' : o.val = e.val)  (hz : size.val % F.least = 0) {V t0 h j} (l : F.entry * size.val ≤ t0.length) (hh : h < 2) (hj : j < F.limbs) (hk : k.val = h * L.val + j) (t : Slice U64) (w : U64) (v : w.bv = V h j)
    (s : Half (e.val % 2) t0 t.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j))) :
    avx2.table_loop0_loop0_loop0 L { start := 0#usize, «end» := 2#usize } t o k w ⦃ t' => Half (e.val % 2) t0 t'.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j + 1)) ⦄ := by
  unfold avx2.table_loop0_loop0_loop0
  refine for_loop (fun b (t' : Slice U64) => Half (e.val % 2) t0 t'.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j) + b)) s (fun r t' e' lt s => ?_) fun r t' e' eq s => ?_
  · have len := s.1
    have hb : r.start.val < 2 := lt
    have bound := loc2_lt f hz he hh hj hb
    have fin := @Both.half _ f _ _ he V t0 t'.val h j r.start.val
    simp only [avx2.table_loop0_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    have hz' := hz; have l' := l; have hj' := hj
    simp only [shape, Prod.mk.injEq] at hf
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hf
    simp only [loc2, h1', h2', h3', h4', h5', if_true, if_false, OfNat.ofNat_ne_one] at bound l hz hj
    rcases hL with rfl | rfl <;> interval_cases h <;> step* <;> (
      refine ⟨_, _, rfl, h2.trans e', h1, ?_⟩
      rw [index_mut_back_post, Slice.set_val_eq]
      refine fin hz' s l' (by decide) hj' hb (by simp only [loc2, h1', h2', h3', h4', h5', if_true, if_false, OfNat.ofNat_ne_one]; scalar_tac) v ?_
      rw [g_get (by scalar_tac), ← word_post]
      have : i12.bv = ~~~i11.bv := by rw [i12_post]; rfl
      simp only [U64.bv] at word1_post1 i13_post1 i17_post1 i16_post1 i15_post1 i11_post1 this ⊢
      rw [word1_post1, i13_post1, i17_post1, i16_post1, i15_post1, this, i11_post1, shift_post, i10_post, i14_post, ho']; rfl)
  · simp only [avx2.table_loop0_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, s⟩

theorem mulx_half (hf : shape F = (6, 1, 6, 12, 4)) (o k : Usize) (ho' : o.val = e.val) (hz : size.val % F.least = 0) {V t0 h j} (l : F.entry * size.val ≤ t0.length) (hh : h < 2) (hj : j < F.limbs) (hk : k.val = h * 6 + j) (t : Slice U64) (w : U64) (v : w.bv = V h j)
    (s : Half (e.val % 2) t0 t.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j))) :
    mulx.table384_loop0_loop0 { start := 0#usize, «end» := 2#usize } t size o k w ⦃ t' => Half (e.val % 2) t0 t'.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j + 1)) ⦄ := by
  unfold mulx.table384_loop0_loop0
  refine for_loop (fun b (t' : Slice U64) => Half (e.val % 2) t0 t'.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j) + b)) s (fun r t' e' lt s => ?_) fun r t' e' eq s => ?_
  · have len := s.1
    have hb : r.start.val < 2 := lt
    have bound := loc2_lt f hz he hh hj hb
    have fin := @Both.half _ f _ _ he V t0 t'.val h j r.start.val
    simp only [mulx.table384_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    have hz' := hz; have l' := l; have hj' := hj
    simp only [shape, Prod.mk.injEq] at hf
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hf
    simp only [loc2, h1', h2', h3', h4', h5', if_true, if_false, OfNat.ofNat_ne_one] at bound l hz hj
    step as ⟨i, ei⟩
    step as ⟨i1, e1⟩
    have m : i1.val * size.val = h * 6 * size.val := by rw [show i1.val = h * 6 by omega]
    have : i1.val * size.val ≤ 6144 := by rw [m]; interval_cases h <;> omega
    step as ⟨i2, e2⟩
    replace e2 := e2.trans m
    clear m this
    interval_cases h <;> step* <;> (
      refine ⟨_, _, rfl, h2.trans e', h1, ?_⟩
      rw [index_mut_back_post, Slice.set_val_eq]
      refine fin hz' s l' (by decide) hj' hb (by simp only [loc2, h1', h2', h3', h4', h5', if_true]; scalar_tac) v ?_
      rw [g_get (by scalar_tac), ← word_post]
      have : i16.bv = ~~~i15.bv := by rw [i16_post]; rfl
      simp only [U64.bv] at word1_post1 i17_post1 i21_post1 i20_post1 i19_post1 i15_post1 this ⊢
      rw [word1_post1, i17_post1, i21_post1, i20_post1, i19_post1, this, i15_post1, shift_post, i14_post, i18_post, ho']; rfl)
  · simp only [mulx.table384_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, s⟩

theorem neon_half (L : Usize) (hL : L = 6#usize ∨ L = 8#usize ∨ L = 9#usize) (hf : shape F = (L.val, 1, L.val, 2 * L.val, 8)) (o half k up : Usize) (ho' : o.val = e.val) (hu : up.val = e.val % 2 * 32) (hz : size.val % F.least = 0) {V t0 h j} (l : F.entry * size.val ≤ t0.length) (hh : h < 2) (hj : j < F.limbs) (hhalf : half.val = h * L.val) (hk : k.val = j) (t : Slice U64) (w : U64) (v : w.bv = V h j)
    (s : Half (e.val % 2) t0 t.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j))) :
    neon.table_loop0_loop0_loop0 L { start := 0#usize, «end» := 2#usize } t size o half k w up ⦃ t' => Half (e.val % 2) t0 t'.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j + 1)) ⦄ := by
  unfold neon.table_loop0_loop0_loop0
  refine for_loop (fun b (t' : Slice U64) => Half (e.val % 2) t0 t'.val (spots F size.val e.val) (parts F.limbs V) (2 * (h * F.limbs + j) + b)) s (fun r t' e' lt s => ?_) fun r t' e' eq s => ?_
  · have len := s.1
    have hb : r.start.val < 2 := lt
    have bound := loc2_lt f hz he hh hj hb
    have fin := @Both.half _ f _ _ he V t0 t'.val h j r.start.val
    simp only [neon.table_loop0_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    have hz' := hz; have l' := l; have hj' := hj
    simp only [shape, Prod.mk.injEq] at hf
    obtain ⟨h1', h2', h3', h4', h5'⟩ := hf
    simp only [loc2, h1', h2', h3', h4', h5', if_true, if_false, OfNat.ofNat_ne_one] at bound l hz hj
    have m : half.val * size.val = h * L.val * size.val := by rw [hhalf]
    rcases hL with rfl | rfl | rfl <;> interval_cases h <;> step* <;> (
      refine ⟨_, _, rfl, h2.trans e', h1, ?_⟩
      rw [index_mut_back_post, Slice.set_val_eq]
      refine fin hz' s l' (by decide) hj' hb (by simp only [loc2, h1', h2', h3', h4', h5', if_true]; scalar_tac) v ?_
      rw [g_get (by scalar_tac), ← to_post, ← other_half (Nat.mod_lt _ two_pos)]
      simp only [U64.bv] at to1_post1 i16_post1 i17_post1 part_post1 i1_post1 i15_post1 ⊢
      rw [to1_post1, i16_post1, i17_post1, part_post1, i1_post1, i15_post1, i14_post, i_post, hu]; rfl)
  · simp only [neon.table_loop0_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, s⟩

variable {m : machine.Memory} {x n : machine.Run} {t : Slice U64} (l : F.entry * size.val ≤ t.length) (x1 : x.n.val = 1) (hx : Reads F x.at.val) (hn : Reads F n.at.val)
include hz l x1 hx hn

omit f he small hz l x1 in
theorem reads_source {y : machine.Run} {i : Usize} {h} (hh : h < 2) (e : i.val = h) {b} (ey : y = (Std.Array.make 2#usize [({ «at» := x.at, n := x.n } : machine.Run), n]).val[i.val]'b) : y.at.val = source x n h ∧ Reads F y.at.val := by
  have hy : y.at.val = source x n h := by subst e; rcases (show i.val = 0 ∨ i.val = 1 by omega) with c | c <;> simp [ey, source, c]
  exact ⟨hy, by rw [hy, source]; split <;> assumption⟩

/-- The words of the two elements -/
abbrev held (F : Form) (m : machine.Memory) (x n : machine.Run) (h j : ℕ) : W := g m.val (cell F (source x n h) j)

theorem avx2_table (L : Usize) (hL : L = 8#usize ∨ L = 9#usize) (hf : shape F = (L.val, 600, 1, 2 * L.val, 4)) :
    avx2.table L m x n t e secret ⦃ t' => Both F secret size.val e.val (held F m x n) t.val (2 * F.limbs) t'.val ⦄ := by
  have ⟨k1, k2, k3, k4, k5⟩ : F.limbs = L.val ∧ F.step = 600 ∧ F.unit = 1 ∧ F.entry = 2 * L.val ∧ F.least = 4 := by simpa [shape] using hf
  have Ls : 8 ≤ L.val ∧ L.val ≤ 9 := by rcases hL with rfl | rfl <;> decide
  have cl (e j) : cell F e j = 504 + e + j * 600 := by rw [cell, if_neg (by omega), k3, k2, Nat.mul_one]
  unfold avx2.table avx2.table_loop0
  refine for_loop (fun i (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ secret = s.2.2 ∧ Both F secret size.val e.val (held F m x n) t.val (i * (2 * L.val)) s.2.1.val)
    ⟨rfl, rfl, by rw [Nat.zero_mul]; exact .zero⟩ (fun q ⟨m', t', b⟩ e' lt ⟨hm, hb, d⟩ => ?_) fun q ⟨m', t', b⟩ e' eq ⟨_, _, d⟩ => ?_
  · obtain rfl : m = m' := hm
    obtain rfl : secret = b := hb
    have q0 : q.start.val = 0 := by omega
    simp only [avx2.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨o, eo⟩
    have eo : o.val = e.val := by omega
    step as ⟨two, htwo⟩
    apply spec_bind (Pₘ := fun s : machine.Memory × Slice U64 × Bool => m = s.1 ∧ secret = s.2.2 ∧ Both F secret size.val e.val (held F m x n) t.val two.val s.2.1.val)
    · unfold avx2.table_loop0_loop0
      refine for_loop (fun k (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ secret = s.2.2 ∧ Both F secret size.val e.val (held F m x n) t.val k s.2.1.val) ⟨rfl, rfl, by simpa [q0] using d⟩
        (fun r ⟨m', t', b⟩ e' lt ⟨hm, hb, s⟩ => ?_) fun r ⟨m', t', b⟩ e' eq s => ?_
      · obtain rfl : m = m' := hm
        obtain rfl : secret = b := hb
        have lt : r.start.val < 2 * L.val := htwo ▸ lt
        have hh : r.start.val / L.val < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hj : r.start.val % L.val < F.limbs := k1 ▸ Nat.mod_lt _ (by omega)
        have hr : r.start.val = r.start.val / L.val * F.limbs + r.start.val % L.val := by rw [k1, Nat.div_add_mod']
        have cap := capacity
        simp only [avx2.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
        subst ho
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨i7, e7⟩
        step as ⟨y, ey⟩
        obtain ⟨hy, ry⟩ := reads_source hx hn hh e7 ey
        have := ry _ hj
        rw [cl] at this
        step as ⟨i8, e8⟩
        step as ⟨i9, e9⟩
        step as ⟨w, hw'⟩
        have val : w.bv = held F m x n (r.start.val / L.val) (r.start.val % L.val) := by
          rw [held, ← hy, cl, hw', g_get (by simp; omega)]; congr 2; rw [e3, cap] at e4; omega
        rw [hr] at s
        cases secret <;> simp only [if_true, if_false, Bool.false_eq_true]
        · have : two.val * o.val ≤ 18432 := by rw [htwo]; nlinarith
          step as ⟨i11, e11⟩
          step as ⟨i12, e12⟩
          obtain ⟨b, s'⟩ := s.open f he (q := i12.val) l hh hj (by rw [e12, e11, htwo, eo, k4]; omega) val
          step as ⟨t2, ht2⟩
          exact ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, by rw [ht2, Slice.set_val_eq, hr]; exact s'⟩
        · step with avx2_half f he small L hL hf o r.start eo (hz rfl) l hh hj (k1 ▸ hr) t' w val s as ⟨t2, s2⟩
          exact ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, by rw [hr]; exact s2⟩
      · simp only [avx2.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
        subst ho
        exact (spec_ok _).2 ⟨_, rfl, s⟩
    rintro ⟨m1, t1, b⟩ ⟨hm, hb, w⟩
    exact (spec_ok _).2 ⟨_, _, rfl, h2.trans e', h1, hm, hb, by rw [q0, Nat.zero_add, Nat.one_mul, ← htwo]; exact w⟩
  · simp only [avx2.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, by rw [x1, Nat.one_mul, ← k1] at d; exact d⟩

theorem mulx_table384 (hf : shape F = (6, 1, 6, 12, 4)) :
    mulx.table384 m x n t e size secret ⦃ t' => Both F secret size.val e.val (held F m x n) t.val (2 * F.limbs) t'.val ⦄ := by
  have ⟨k1, k2, k3, k4, k5⟩ : F.limbs = 6 ∧ F.step = 1 ∧ F.unit = 6 ∧ F.entry = 12 ∧ F.least = 4 := by simpa [shape] using hf
  have cl (e j) : cell F e j = 504 + e * 6 + j := by rw [cell, if_neg (by omega), k3, k2, Nat.mul_one]
  unfold mulx.table384 mulx.table384_loop0
  step as ⟨all, hall⟩
  refine for_loop (fun k (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ secret = s.2.2 ∧ Both F secret size.val e.val (held F m x n) t.val k s.2.1.val)
    ⟨rfl, rfl, .zero⟩ (fun r ⟨m', t', b⟩ e' lt ⟨hm, hb, s⟩ => ?_) fun q ⟨m', t', b⟩ e' eq ⟨_, _, d⟩ => ?_
  · obtain rfl : m = m' := hm
    obtain rfl : secret = b := hb
    have lt : r.start.val < 12 := by omega
    have hh : r.start.val / 6 < 2 := by omega
    have hj : r.start.val % 6 < F.limbs := by omega
    have hr : r.start.val = r.start.val / 6 * F.limbs + r.start.val % 6 := by rw [k1]; omega
    simp only [mulx.table384_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨i3, e3⟩
    step as ⟨o, eo⟩
    step as ⟨j, ej⟩
    step as ⟨i4, e4⟩
    step as ⟨y, ey⟩
    obtain ⟨hy, ry⟩ := reads_source hx hn hh (show i4.val = _ by omega) ey
    have := ry _ hj
    rw [cl] at this
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨w, hw'⟩
    have val : w.bv = held F m x n (r.start.val / 6) (r.start.val % 6) := by
      rw [held, ← hy, cl, hw', g_get (by simp; omega)]; congr 2; omega
    rw [hr] at s
    cases secret <;> simp only [if_true, if_false, Bool.false_eq_true]
    · step as ⟨i11, e11⟩
      step as ⟨i12, e12⟩
      obtain ⟨b, s'⟩ := s.open f he (q := i12.val) l hh hj (by rw [k4, k1]; omega) val
      step as ⟨t2, ht2⟩
      exact ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, by rw [ht2, Slice.set_val_eq, hr]; exact s'⟩
    · step with mulx_half f he small hf o j (by omega) (hz rfl) l hh hj (by omega) t' w val s as ⟨t2, s2⟩
      exact ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, by rw [hr]; exact s2⟩
  · simp only [mulx.table384_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, by rw [show all.val = 2 * F.limbs by omega] at d; exact d⟩

theorem neon_table (L : Usize) (hL : L = 6#usize ∨ L = 8#usize ∨ L = 9#usize) (hf : shape F = (L.val, 1, L.val, 2 * L.val, 8)) :
    neon.table L m x n t e size secret ⦃ t' => Both F secret size.val e.val (held F m x n) t.val (2 * F.limbs) t'.val ⦄ := by
  have ⟨k1, k2, k3, k4, k5⟩ : F.limbs = L.val ∧ F.step = 1 ∧ F.unit = L.val ∧ F.entry = 2 * L.val ∧ F.least = 8 := by simpa [shape] using hf
  have Ls : 6 ≤ L.val ∧ L.val ≤ 9 := by rcases hL with rfl | rfl | rfl <;> decide
  have cl (e j) : cell F e j = 504 + L.val * e + j := by rw [cell, if_neg (by omega), k3, k2, Nat.mul_one, Nat.mul_comm]
  unfold neon.table neon.table_loop0
  step as ⟨two, htwo⟩
  refine for_loop (fun i (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ secret = s.2.2 ∧ Both F secret size.val e.val (held F m x n) t.val (i * F.limbs) s.2.1.val)
    ⟨rfl, rfl, by rw [Nat.zero_mul]; exact .zero⟩ (fun q ⟨m', t', b⟩ e' lt ⟨hm, hb, d⟩ => ?_) fun q ⟨m', t', b⟩ e' eq ⟨_, _, d⟩ => ?_
  · obtain rfl : m = m' := hm
    obtain rfl : secret = b := hb
    have hh : q.start.val < 2 := by omega
    simp only [neon.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨i3, e3⟩
    step as ⟨o, eo⟩
    have eo : o.val = e.val := by omega
    step as ⟨i4, e4⟩
    have e4 : i4.val = q.start.val := by omega
    have : i4.val * L.val ≤ 9 := by nlinarith
    step as ⟨half, ehalf⟩
    step as ⟨y, ey⟩
    obtain ⟨hy, ry⟩ := reads_source hx hn hh e4 ey
    have far := ry (L.val - 1) (by omega)
    rw [cl] at far
    have : y.at.val ≤ L.val * y.at.val := Nat.le_mul_of_pos_left _ (by omega)
    step as ⟨i5, e5⟩
    have e5 : i5.val = y.at.val := by omega
    step as ⟨i6, e6⟩
    rw [e5] at e6
    step as ⟨i7, e7⟩
    step as ⟨fr, efr⟩
    apply spec_bind (Pₘ := fun s : machine.Memory × Slice U64 × Bool => m = s.1 ∧ secret = s.2.2 ∧ Both F secret size.val e.val (held F m x n) t.val (q.start.val * F.limbs + L.val) s.2.1.val)
    · unfold neon.table_loop0_loop0
      refine for_loop (fun k (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ secret = s.2.2 ∧ Both F secret size.val e.val (held F m x n) t.val (q.start.val * F.limbs + k) s.2.1.val) ⟨rfl, rfl, d⟩
        (fun r ⟨m', t', b⟩ e' lt ⟨hm, hb, s⟩ => ?_) fun r ⟨m', t', b⟩ e' eq s => ?_
      · obtain rfl : m = m' := hm
        obtain rfl : secret = b := hb
        have hj : r.start.val < F.limbs := k1 ▸ lt
        simp only [neon.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
        subst ho
        step as ⟨i, ei⟩
        step as ⟨w, hw'⟩
        have val : w.bv = held F m x n q.start.val r.start.val := by
          rw [held, ← hy, cl, hw', g_get (by simp; omega)]; congr 2; omega
        step as ⟨i1, e1⟩
        step as ⟨up, eup⟩
        cases secret <;> simp only [if_true, if_false, Bool.false_eq_true]
        · step as ⟨i2, e2⟩
          have : i2.val * o.val ≤ 18432 := by rw [e2]; nlinarith
          step as ⟨i11, e11⟩
          step as ⟨i12, e12⟩
          step as ⟨i13, e13⟩
          obtain ⟨b, s'⟩ := s.open f he (q := i13.val) l hh hj (by rw [e13, e12, e11, e2, eo, k4, ehalf, e4, k1]) val
          step as ⟨t2, ht2⟩
          exact ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, by rw [ht2, Slice.set_val_eq]; exact s'⟩
        · step with neon_half f he small L hL hf o half r.start up eo (by omega) (hz rfl) l hh hj (by rw [ehalf, e4]) rfl t' w val s as ⟨t2, s2⟩
          exact ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, s2⟩
      · simp only [neon.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
        subst ho
        exact (spec_ok _).2 ⟨_, rfl, s⟩
    rintro ⟨m1, t1, b⟩ ⟨hm, hb, w⟩
    exact (spec_ok _).2 ⟨_, _, rfl, h2.trans e', h1, hm, hb, by rw [Nat.add_mul, Nat.one_mul]; rw [← k1] at w; exact w⟩
  · simp only [neon.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, by rw [show two.val = 2 by omega] at d; exact d⟩

end NistP.Small.Aeneas.Layout
