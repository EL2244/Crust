import NistP.Small.Aeneas.Layout.Split
/-! # table, for public entries in a row -/
namespace NistP.Small.Aeneas.Layout
open _root_.Aeneas _root_.Aeneas.Std WP fastp Seam
open Isa (W)
variable {p : ℕ} {X : Format p} {F : Form}

/-- The element from which half number i comes -/
def src (x n : machine.Run) (i : ℕ) : ℕ := (if i % 2 = 0 then x.at.val else n.at.val) + i / 2
/-- The first k words are copied. -/
abbrev Copied (F : Form) (m : machine.Memory) (x n : machine.Run) (e : Usize) (t : List U64) (k : ℕ) (t' : List U64) : Prop :=
  Set t t' (F.entry * e.val + ·) (fun k => g m.val (cell F (src x n (k / F.limbs)) (k % F.limbs))) k
/-- The first k halves are written. -/
abbrev Laid (X : Format p) (F : Form) (e : Usize) (uv : ℕ → ZMod p) (t : List U64) (k : ℕ) (t' : List U64) : Prop := Done X F.limbs (fun i j => F.entry * e.val + F.limbs * i + j) uv t k t'

theorem Copied.laid {m x n e t t' k c} {uv : ℕ → ZMod p} (h : Copied F m x n e t (k * F.limbs) t') (down : ∀ l v, X.rep c l v → X.rep 0 l v)
    (r : ∀ i < k, X.rep c (words (wl m.val) (F.element (src x n i))) (uv i)) : Laid X F e uv t k t' := by
  refine ⟨h.1, fun i hi => ?_, fun q hq => h.2.2 q fun a ha c => hq (a / F.limbs) (Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])) (a % F.limbs) (Nat.mod_lt _ (Nat.pos_of_ne_zero fun z => by simp [z] at ha))
    (by rw [c]; beta_reduce; rw [Nat.add_assoc, Nat.div_add_mod])⟩
  have := down _ _ (r i hi)
  rw [element_eq, words_g] at this
  rwa [List.map_congr_left fun j hj => ?_]
  have hj := List.mem_range.1 hj
  have := h.2.1 (F.limbs * i + j) (by nlinarith)
  beta_reduce at this ⊢
  rwa [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hj, Nat.mul_add_mod, Nat.mod_eq_of_lt hj, ← Nat.add_assoc] at this

theorem picked {x n y : machine.Run} {i : Usize} {h} (hh : h < 2) (e : i.val = h) {b} (ey : y = (Std.Array.make 2#usize [({ «at» := x.at, n := x.n } : machine.Run), n]).val[i.val]'b) :
    y.at.val = if h = 0 then x.at.val else n.at.val := by subst e; rcases (show i.val = 0 ∨ i.val = 1 by omega) with c | c <;> simp [ey, c]

theorem words_row {L : Usize} (k : L.val = 6 ∨ L.val = 9) (t : Slice U64) (size o half : Usize) (z : Std.Array U64 L) {a} (e : a = 2 * (L).val * o.val + half.val) (l : a + (L).val ≤ t.length) :
    words.table_loop0_loop0 { start := 0#usize, «end» := L } t size false o half z ⦃ t' => Set t.val t'.val (a + ·) (g z.val) (L).val ⦄ := by
  unfold words.table_loop0_loop0
  refine for_loop (fun k (t' : Slice U64) => Set t.val t'.val (a + ·) (g z.val) k) (Set.zero ..) (fun r t' e' lt s => ?_) fun r t' e' eq s => ?_
  · have len := s.1
    have big := t.property
    simp only [words.table_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨w, hw⟩
    apply spec_bind (Pₘ := fun q : Usize => q.val = a + r.start.val)
    · rw [if_neg Bool.false_ne_true]
      have : 2 * L.val ≤ t.length + 18 ∧ L.val ≤ 9 := by omega
      step as ⟨i2, e2⟩
      have : i2.val * o.val + half.val = a := by rw [e2]; omega
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      scalar_tac
    intro q hq
    step as ⟨t2, ht2⟩
    refine ⟨_, _, rfl, h2.trans e', h1, ?_⟩
    rw [ht2, Slice.set_val_eq]
    exact s.step hq (by scalar_tac) (fun j hj => by beta_reduce; omega) (by rw [hw, g_get])
  · simp only [words.table_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, s⟩

theorem mulx_row (t : Slice U64) (size o half : Usize) (z : Std.Array U64 9#usize) {a} (e : a = 2 * (9#usize).val * o.val + half.val) (l : a + (9#usize).val ≤ t.length) :
    mulx.table_loop0_loop0 { start := 0#usize, «end» := 9#usize } t size false o half z ⦃ t' => Set t.val t'.val (a + ·) (g z.val) (9#usize).val ⦄ := by
  unfold mulx.table_loop0_loop0
  refine for_loop (fun k (t' : Slice U64) => Set t.val t'.val (a + ·) (g z.val) k) (Set.zero ..) (fun r t' e' lt s => ?_) fun r t' e' eq s => ?_
  · have len := s.1
    have big := t.property
    simp only [mulx.table_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨w, hw⟩
    apply spec_bind (Pₘ := fun q : Usize => q.val = a + r.start.val)
    · rw [if_neg Bool.false_ne_true]
      have : 18 * o.val + half.val = a ∧ a + 9 ≤ t.length := by scalar_tac
      step as ⟨i3, e3⟩
      step as ⟨i4, e4⟩
      step as ⟨i5, e5⟩
      omega
    intro q hq
    step as ⟨t2, ht2⟩
    refine ⟨_, _, rfl, h2.trans e', h1, ?_⟩
    rw [ht2, Slice.set_val_eq]
    exact s.step hq (by scalar_tac) (fun j hj => by beta_reduce; omega) (by rw [hw, g_get])
  · simp only [mulx.table_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, s⟩

variable {m : machine.Memory} {x n : machine.Run} {t : Slice U64} {e size : Usize} (l : F.entry * (e.val + x.n.val) ≤ t.length) (hx : x.at.val + x.n.val ≤ 600) (hn : n.at.val + x.n.val ≤ 600)
include l hx hn

section
variable {uv : ℕ → ZMod p} {cin : ℕ} (r : ∀ i < 2 * x.n.val, X.rep cin (words (wl m.val) (F.element (src x n i))) (uv i))
include r

theorem words_rows {E L} (inst : words.Entry E L) (k : L.val = 6 ∨ L.val = 9) (hf : F.limbs = L.val ∧ F.step = 1 ∧ F.unit = L.val ∧ F.entry = 2 * L.val)
    (canon : ∀ a u, X.rep cin (wl a.val) u → inst.canonical a ⦃ z => X.rep 0 (wl z.val) u ⦄) : words.table inst m x n t e size false ⦃ t' => Laid X F e uv t.val (2 * x.n.val) t'.val ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := hf
  have big := t.property
  unfold words.table words.table_loop0
  step as ⟨two, htwo⟩
  rw [← htwo]
  refine for_loop (fun i (s : machine.Memory × Slice U64) => m = s.1 ∧ Laid X F e uv t.val i s.2.val) ⟨rfl, rfl, nofun, fun _ _ => rfl⟩
    (fun q ⟨m', t'⟩ e' lt ⟨hm, d⟩ => ?_) fun q ⟨m', t'⟩ e' eq ⟨_, d⟩ => ?_
  · obtain rfl : m = m' := hm
    have far : 2 * L.val * e.val + L.val * q.start.val + L.val ≤ t.length ∧ e.val + x.n.val ≤ t.length := by rw [k4] at l; rcases k with k | k <;> rw [k] at l ⊢ <;> omega
    simp only [words.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨i3, e3⟩
    step as ⟨o, eo⟩
    step as ⟨i4, e4⟩
    have : i4.val * L.val ≤ 9 := by rcases k with k | k <;> rw [k] <;> omega
    step as ⟨half, ehalf⟩
    step as ⟨s, es⟩
    step as ⟨y, ey⟩
    have hy := picked (x := x) (Nat.mod_lt _ two_pos) e4 ey
    have ry : y.at.val + x.n.val ≤ 600 := by rw [hy]; split <;> assumption
    step as ⟨i5, e5⟩
    have : L.val * i5.val + L.val ≤ 7200 := by rcases k with k | k <;> rw [k] <;> omega
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨a, ea⟩
    have ra : X.rep cin (wl a.val) (uv q.start.val) := by
      have := r q.start.val (by omega)
      rw [show src x n q.start.val = i5.val by rw [src, ← hy]; omega, element_eq, show cell F i5.val = (i8.val + ·) by funext j; simp [cell, k1, k2, k3, e8, e7, e6, Nat.mul_comm], k1, ← List.range'_eq_map_range] at this
      rw [ea, es, slice_words _ (by simp; omega)]; simpa using this
    step with canon a _ ra as ⟨z, hz'⟩
    step with words_row k t' size o half z (a := F.entry * e.val + F.limbs * q.start.val) (by rw [k4, k1, ehalf]; rcases k with k | k <;> rw [k] <;> omega) (by rw [k4, k1, Slice.length, d.1]; exact far.1) as ⟨t1, w⟩
    exact ⟨_, _, rfl, h2.trans e', h1, rfl, d.step (z := g z.val) (by rw [← k1] at w; exact w) (by rwa [range_g _ (by simp [k1])]) fun a ha j hj j' hj' => by beta_reduce; have := Nat.mul_le_mul_left F.limbs (Nat.succ_le_of_lt ha); rw [Nat.mul_succ] at this; omega⟩
  · simp only [words.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, d⟩

theorem mulx_rows (hf : F.limbs = 9 ∧ F.step = 1 ∧ F.unit = 12 ∧ F.entry = 18) (canon : ∀ a u, X.rep cin (wl a.val) u → p521.P521.Insts.FastpWordsEntry9.canonical a ⦃ z => X.rep 0 (wl z.val) u ⦄) :
    mulx.table m x n t e size false ⦃ t' => Laid X F e uv t.val (2 * x.n.val) t'.val ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := hf
  have big := t.property
  rw [k4] at l
  unfold mulx.table mulx.table_loop0
  step as ⟨two, htwo⟩
  rw [← htwo]
  refine for_loop (fun i (t' : Slice U64) => Laid X F e uv t.val i t'.val) ⟨rfl, nofun, fun _ _ => rfl⟩ (fun q t' e' lt d => ?_) fun q t' e' eq d => ?_
  · simp only [mulx.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨i3, e3⟩
    step as ⟨o, eo⟩
    step as ⟨i4, e4⟩
    step as ⟨half, ehalf⟩
    step with array_spec 9#usize core.marker.CopyU64 core.default.DefaultU64 mulx.table.closure.Insts.CoreOpsFunctionFnTupleUsizeU64 (m, ⟨x.at, x.n⟩, n, q.start) (fun j w => w.bv = g m.val (cell F (src x n q.start.val) j)) (spec_ok _ |>.2 trivial) (fun j hj => by
      simp only [mulx.table.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
      step as ⟨i1, e1⟩
      step as ⟨y, ey⟩
      have hy := picked (x := x) (Nat.mod_lt _ two_pos) e1 ey
      have ry : y.at.val + x.n.val ≤ 600 := by rw [hy]; split <;> assumption
      have hj : j.val < 9 := hj
      simp only [cell, k1, k3, src, ← hy, Nat.reduceLT, if_true]
      step*
      rw [g_get (by simp; omega)]; simp [*]) as ⟨a, ea⟩
    have ra : X.rep cin (wl a.val) (uv q.start.val) := by
      have := r q.start.val (by omega)
      rw [element_eq, words_g, k1] at this
      rwa [← range_g (n := 9) _ (by simp), List.map_congr_left fun j hj => (g_get (by simpa using hj)).trans ((getElem!_pos a.val j _).symm ▸ ea j (List.mem_range.1 hj))]
    step with canon a _ ra as ⟨z, hz'⟩
    step with mulx_row t' size o half z (a := F.entry * e.val + F.limbs * q.start.val) (by rw [k4, k1]; scalar_tac) (by rw [k4, k1, Slice.length, d.1]; scalar_tac) as ⟨t1, w⟩
    exact ⟨_, _, rfl, h2.trans e', h1, d.step (z := g z.val) (by rw [k1] at w ⊢; exact w) (by rwa [range_g _ (by simp [k1])]) fun a ha j hj j' hj' => by beta_reduce; rw [k1] at hj ⊢; omega⟩
  · simp only [mulx.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, d⟩
end

theorem ifma_rows (L : Usize) (hL : L.val = 8 ∨ L.val = 11) (hf : F.limbs = L.val ∧ F.step = 600 ∧ F.unit = 1 ∧ F.entry = 2 * L.val) :
    ifma.table L m x n t e false ⦃ t' => Copied F m x n e t.val (2 * x.n.val * F.limbs) t'.val ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := hf
  have cl (e j) : cell F e j = 504 + e + j * 600 := by rw [cell, if_neg (by omega), k3, k2, Nat.mul_one]
  have big := t.property
  unfold ifma.table ifma.table_loop0
  refine for_loop (fun i (s : machine.Memory × Slice U64) => m = s.1 ∧ Copied F m x n e t.val (i * (2 * L.val)) s.2.val) ⟨rfl, by rw [Nat.zero_mul]; exact Set.zero ..⟩
    (fun q ⟨m', t'⟩ e' lt ⟨hm, d⟩ => ?_) fun q ⟨m', t'⟩ e' eq ⟨hm, d⟩ => ?_
  · obtain rfl : m = m' := hm
    have far : 2 * L.val * (e.val + q.start.val) + 2 * L.val ≤ t.length := by rw [k4] at l; rcases hL with k | k <;> rw [k] at l ⊢ <;> omega
    have apart : 2 * L.val * (e.val + q.start.val) = 2 * L.val * e.val + q.start.val * (2 * L.val) := by ring
    have : 2 * (e.val + q.start.val) ≤ t.length := by rcases hL with k | k <;> rw [k] at far <;> omega
    simp only [ifma.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨o, eo⟩
    step as ⟨two, htwo⟩
    apply spec_bind (Pₘ := fun s : machine.Memory × Slice U64 => m = s.1 ∧ Copied F m x n e t.val (q.start.val * (2 * L.val) + two.val) s.2.val)
    · unfold ifma.table_loop0_loop0
      refine for_loop (fun k (s : machine.Memory × Slice U64) => m = s.1 ∧ Copied F m x n e t.val (q.start.val * (2 * L.val) + k) s.2.val) ⟨rfl, d⟩
        (fun r ⟨m', t'⟩ e' lt ⟨hm, s⟩ => ?_) fun r ⟨m', t'⟩ e' eq s => ?_
      · obtain rfl : m = m' := hm
        have lt : r.start.val < 2 * L.val := htwo ▸ lt
        have hh : r.start.val / L.val < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hj : r.start.val % L.val < L.val := Nat.mod_lt _ (by omega)
        have cap := capacity
        have : r.start.val % L.val * 600 ≤ 6000 := by omega
        have len := s.1
        simp only [ifma.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
        subst ho
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨i7, e7⟩
        step as ⟨y, ey⟩
        have hy := picked (x := x) hh e7 ey
        have ry : y.at.val + x.n.val ≤ 600 := by rw [hy]; split <;> assumption
        rw [e3, cap] at e4
        step as ⟨i8, e8⟩
        step as ⟨i9, e9⟩
        step as ⟨w, hw'⟩
        have val : w.bv = g m.val (cell F (src x n ((q.start.val * (2 * L.val) + r.start.val) / F.limbs)) ((q.start.val * (2 * L.val) + r.start.val) % F.limbs)) := by
          have sx : src x n ((q.start.val * (2 * L.val) + r.start.val) / L.val) = y.at.val + q.start.val ∧ (q.start.val * (2 * L.val) + r.start.val) % L.val = r.start.val % L.val := by
            rw [show q.start.val * (2 * L.val) + r.start.val = r.start.val + 2 * q.start.val * L.val by ring, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, src, hy]
            clear * - hh
            generalize r.start.val / L.val = h at hh ⊢
            refine ⟨?_, rfl⟩
            split <;> split <;> omega
          rw [k1, sx.1, sx.2, cl, hw', g_get (by simp; omega)]; congr 2; omega
        apply spec_bind (Pₘ := fun u : Usize => u.val = 2 * L.val * (e.val + q.start.val) + r.start.val)
        · rw [if_neg Bool.false_ne_true]
          step as ⟨i12, e12⟩
          have : i12.val * L.val = 2 * L.val * (e.val + q.start.val) := by rw [e12, eo]; ring
          step as ⟨i13, e13⟩
          step as ⟨i14, e14⟩
          omega
        intro u hu
        step as ⟨t2, ht2⟩
        refine ⟨_, _, rfl, h2.trans e', h1, rfl, ?_⟩
        rw [ht2, Slice.set_val_eq]
        exact Set.step s (by beta_reduce; rw [k4]; omega) (by beta_reduce; rw [k4]; rw [Slice.length] at far; omega) (fun j hj => by beta_reduce; omega) val
      · simp only [ifma.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
        subst ho
        exact (spec_ok _).2 ⟨_, rfl, s⟩
    rintro ⟨m1, t1⟩ ⟨hm, w⟩
    exact (spec_ok _).2 ⟨_, _, rfl, h2.trans e', h1, hm, by rw [Nat.add_mul, Nat.one_mul, ← htwo]; rwa [← htwo] at w⟩
  · simp only [ifma.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, by rw [k1, Nat.mul_comm 2, Nat.mul_assoc]; exact d⟩

theorem avx2_rows (L : Usize) (hL : L.val = 8 ∨ L.val = 9) (hf : F.limbs = L.val ∧ F.step = 600 ∧ F.unit = 1 ∧ F.entry = 2 * L.val) :
    avx2.table L m x n t e false ⦃ t' => Copied F m x n e t.val (2 * x.n.val * F.limbs) t'.val ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := hf
  have cl (e j) : cell F e j = 504 + e + j * 600 := by rw [cell, if_neg (by omega), k3, k2, Nat.mul_one]
  have big := t.property
  unfold avx2.table avx2.table_loop0
  refine for_loop (fun i (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ false = s.2.2 ∧ Copied F m x n e t.val (i * (2 * L.val)) s.2.1.val) ⟨rfl, rfl, by rw [Nat.zero_mul]; exact Set.zero ..⟩
    (fun q ⟨m', t', b⟩ e' lt ⟨hm, hb, d⟩ => ?_) fun q ⟨m', t', b⟩ e' eq ⟨hm, hb, d⟩ => ?_
  · obtain rfl : m = m' := hm
    obtain rfl : false = b := hb
    have far : 2 * L.val * (e.val + q.start.val) + 2 * L.val ≤ t.length := by rw [k4] at l; rcases hL with k | k <;> rw [k] at l ⊢ <;> omega
    have apart : 2 * L.val * (e.val + q.start.val) = 2 * L.val * e.val + q.start.val * (2 * L.val) := by ring
    have : 2 * (e.val + q.start.val) ≤ t.length := by rcases hL with k | k <;> rw [k] at far <;> omega
    simp only [avx2.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨o, eo⟩
    step as ⟨two, htwo⟩
    apply spec_bind (Pₘ := fun s : machine.Memory × Slice U64 × Bool => m = s.1 ∧ false = s.2.2 ∧ Copied F m x n e t.val (q.start.val * (2 * L.val) + two.val) s.2.1.val)
    · unfold avx2.table_loop0_loop0
      refine for_loop (fun k (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ false = s.2.2 ∧ Copied F m x n e t.val (q.start.val * (2 * L.val) + k) s.2.1.val) ⟨rfl, rfl, d⟩
        (fun r ⟨m', t', b⟩ e' lt ⟨hm, hb, s⟩ => ?_) fun r ⟨m', t', b⟩ e' eq s => ?_
      · obtain rfl : m = m' := hm
        obtain rfl : false = b := hb
        have lt : r.start.val < 2 * L.val := htwo ▸ lt
        have hh : r.start.val / L.val < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hj : r.start.val % L.val < L.val := Nat.mod_lt _ (by omega)
        have cap := capacity
        have : r.start.val % L.val * 600 ≤ 6000 := by omega
        have len := s.1
        simp only [avx2.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
        subst ho
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨i7, e7⟩
        step as ⟨y, ey⟩
        have hy := picked (x := x) hh e7 ey
        have ry : y.at.val + x.n.val ≤ 600 := by rw [hy]; split <;> assumption
        rw [e3, cap] at e4
        step as ⟨i8, e8⟩
        step as ⟨i9, e9⟩
        step as ⟨w, hw'⟩
        have val : w.bv = g m.val (cell F (src x n ((q.start.val * (2 * L.val) + r.start.val) / F.limbs)) ((q.start.val * (2 * L.val) + r.start.val) % F.limbs)) := by
          have sx : src x n ((q.start.val * (2 * L.val) + r.start.val) / L.val) = y.at.val + q.start.val ∧ (q.start.val * (2 * L.val) + r.start.val) % L.val = r.start.val % L.val := by
            rw [show q.start.val * (2 * L.val) + r.start.val = r.start.val + 2 * q.start.val * L.val by ring, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, src, hy]
            clear * - hh
            generalize r.start.val / L.val = h at hh ⊢
            refine ⟨?_, rfl⟩
            split <;> split <;> omega
          rw [k1, sx.1, sx.2, cl, hw', g_get (by simp; omega)]; congr 2; omega
        simp only [Bool.false_eq_true, if_false]
        have : two.val * o.val = 2 * L.val * (e.val + q.start.val) := by rw [htwo, eo]
        step as ⟨i11, e11⟩
        step as ⟨i12, e12⟩
        step as ⟨t2, ht2⟩
        refine ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, ?_⟩
        rw [ht2, Slice.set_val_eq]
        exact Set.step s (by beta_reduce; rw [k4]; omega) (by beta_reduce; rw [k4]; rw [Slice.length] at far; omega) (fun j hj => by beta_reduce; omega) val
      · simp only [avx2.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
        subst ho
        exact (spec_ok _).2 ⟨_, rfl, s⟩
    rintro ⟨m1, t1, b⟩ ⟨hm, hb, w⟩
    exact (spec_ok _).2 ⟨_, _, rfl, h2.trans e', h1, hm, hb, by rw [Nat.add_mul, Nat.one_mul, ← htwo]; rwa [← htwo] at w⟩
  · simp only [avx2.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, by rw [k1, Nat.mul_comm 2, Nat.mul_assoc]; exact d⟩

theorem mulx_rows384 (hf : F.limbs = 6 ∧ F.step = 1 ∧ F.unit = 6 ∧ F.entry = 12) : mulx.table384 m x n t e size false ⦃ t' => Copied F m x n e t.val (2 * x.n.val * F.limbs) t'.val ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := hf
  have cl (e j) : cell F e j = 504 + e * 6 + j := by rw [cell, if_neg (by omega), k3, k2, Nat.mul_one]
  have big := t.property
  rw [k4] at l
  unfold mulx.table384 mulx.table384_loop0
  step as ⟨all, hall⟩
  refine for_loop (fun k (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ false = s.2.2 ∧ Copied F m x n e t.val k s.2.1.val)
    ⟨rfl, rfl, Set.zero ..⟩ (fun r ⟨m', t', b⟩ e' lt ⟨hm, hb, s⟩ => ?_) fun q ⟨m', t', b⟩ e' eq ⟨_, _, d⟩ => ?_
  · obtain rfl : m = m' := hm
    obtain rfl : false = b := hb
    have len := s.1
    simp only [mulx.table384_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨i3, e3⟩
    step as ⟨o, eo⟩
    step as ⟨j, ej⟩
    step as ⟨i4, e4⟩
    step as ⟨y, ey⟩
    have hy := picked (x := x) (h := i4.val) (by omega) rfl ey
    have ry : y.at.val + x.n.val ≤ 600 := by rw [hy]; split <;> assumption
    step as ⟨i5, e5⟩
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    step as ⟨i9, e9⟩
    step as ⟨i10, e10⟩
    step as ⟨w, hw'⟩
    have val : w.bv = g m.val (cell F (src x n (r.start.val / F.limbs)) (r.start.val % F.limbs)) := by
      have sx : src x n (r.start.val / 6) = i5.val := by rw [src, e5, hy]; clear * - e3 ej e4; split <;> split <;> omega
      rw [k1, sx, cl, hw', g_get (by simp; omega)]; congr 2; omega
    simp only [Bool.false_eq_true, if_false]
    step as ⟨i11, e11⟩
    step as ⟨i12, e12⟩
    step as ⟨t2, ht2⟩
    refine ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, ?_⟩
    rw [ht2, Slice.set_val_eq]
    exact Set.step s (by rw [k4]; omega) (by rw [k4]; scalar_tac) (fun j hj => by beta_reduce; omega) val
  · simp only [mulx.table384_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, by rw [show 2 * x.n.val * F.limbs = all.val by rw [k1]; omega]; exact d⟩

theorem neon_rows (L : Usize) (hL : L.val = 6 ∨ L.val = 8 ∨ L.val = 9) (hf : F.limbs = L.val ∧ F.step = 1 ∧ F.unit = L.val ∧ F.entry = 2 * L.val) :
    neon.table L m x n t e size false ⦃ t' => Copied F m x n e t.val (2 * x.n.val * F.limbs) t'.val ⦄ := by
  obtain ⟨k1, k2, k3, k4⟩ := hf
  have cl (e j) : cell F e j = 504 + L.val * e + j := by rw [cell, if_neg (by omega), k3, k2, Nat.mul_one, Nat.mul_comm]
  have big := t.property
  unfold neon.table neon.table_loop0
  step as ⟨two, htwo⟩
  refine for_loop (fun i (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ false = s.2.2 ∧ Copied F m x n e t.val (i * L.val) s.2.1.val)
    ⟨rfl, rfl, by rw [Nat.zero_mul]; exact Set.zero ..⟩ (fun q ⟨m', t', b⟩ e' lt ⟨hm, hb, d⟩ => ?_) fun q ⟨m', t', b⟩ e' eq ⟨_, _, d⟩ => ?_
  · obtain rfl : m = m' := hm
    obtain rfl : false = b := hb
    have far : 2 * L.val * e.val + q.start.val * L.val + L.val ≤ t.length ∧ e.val + x.n.val ≤ t.length := by rw [k4] at l; rcases hL with k | k | k <;> rw [k] at l ⊢ <;> omega
    simp only [neon.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨i3, e3⟩
    step as ⟨o, eo⟩
    step as ⟨i4, e4⟩
    have : i4.val * L.val ≤ 9 := by rcases hL with k | k | k <;> rw [k] <;> omega
    step as ⟨half, ehalf⟩
    step as ⟨y, ey⟩
    have hy := picked (x := x) (Nat.mod_lt _ two_pos) e4 ey
    have ry : y.at.val + x.n.val ≤ 600 := by rw [hy]; split <;> assumption
    step as ⟨i5, e5⟩
    have room : L.val * i5.val + L.val ≤ 7200 := by rcases hL with k | k | k <;> rw [k] <;> omega
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨fr, efr⟩
    apply spec_bind (Pₘ := fun s : machine.Memory × Slice U64 × Bool => m = s.1 ∧ false = s.2.2 ∧ Copied F m x n e t.val (q.start.val * L.val + L.val) s.2.1.val)
    · unfold neon.table_loop0_loop0
      refine for_loop (fun k (s : machine.Memory × Slice U64 × Bool) => m = s.1 ∧ false = s.2.2 ∧ Copied F m x n e t.val (q.start.val * L.val + k) s.2.1.val) ⟨rfl, rfl, d⟩
        (fun r ⟨m', t', b⟩ e' lt ⟨hm, hb, s⟩ => ?_) fun r ⟨m', t', b⟩ e' eq s => ?_
      · obtain rfl : m = m' := hm
        obtain rfl : false = b := hb
        have len := s.1
        simp only [neon.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
        subst ho
        step as ⟨i, ei⟩
        step as ⟨w, hw'⟩
        have val : w.bv = g m.val (cell F (src x n ((q.start.val * L.val + r.start.val) / F.limbs)) ((q.start.val * L.val + r.start.val) % F.limbs)) := by
          have lt : r.start.val < L.val := lt
          rw [k1, Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.add_mul_mod_self_right, Nat.div_eq_of_lt lt, Nat.mod_eq_of_lt lt, Nat.zero_add, show src x n q.start.val = i5.val by rw [src, ← hy]; omega,
            cl, hw', g_get (by simp; omega)]; congr 2; omega
        step as ⟨i1, e1⟩
        step as ⟨up, eup⟩
        simp only [Bool.false_eq_true, if_false]
        step as ⟨i2, e2⟩
        have : i2.val * o.val + half.val = 2 * L.val * e.val + q.start.val * L.val := by rw [e2, ehalf]; rcases hL with k | k | k <;> rw [k] <;> omega
        step as ⟨i11, e11⟩
        step as ⟨i12, e12⟩
        step as ⟨i13, e13⟩
        step as ⟨t2, ht2⟩
        refine ⟨_, _, rfl, h2.trans e', h1, rfl, rfl, ?_⟩
        rw [ht2, Slice.set_val_eq]
        exact Set.step s (by rw [k4]; omega) (by rw [k4]; scalar_tac) (fun j hj => by beta_reduce; omega) val
      · simp only [neon.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
        subst ho
        exact (spec_ok _).2 ⟨_, rfl, s⟩
    rintro ⟨m1, t1, b⟩ ⟨hm, hb, w⟩
    exact (spec_ok _).2 ⟨_, _, rfl, h2.trans e', h1, hm, hb, by rw [Nat.add_mul, Nat.one_mul]; exact w⟩
  · simp only [neon.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, by rw [k1, ← htwo]; exact d⟩

end NistP.Small.Aeneas.Layout
