import NistP.Small.Aeneas.Layout.Wrote
import NistP.Small.Aeneas.Layout.Pick
/-! # table -/
namespace NistP.Small.Aeneas.Layout
open _root_.Aeneas _root_.Aeneas.Std WP fastp Seam
open Isa (W)
variable {p : ℕ} {X : Format p} {F : Form} (f : shape F ∈ forms) {e size : Usize} {secret : Bool} (hz : secret = true → size.val % F.least = 0) (he : e.val < size.val) (small : size.val ≤ 1024)
include f hz he small

theorem words_inner {L : Usize} (hL : L.val = F.limbs) (hs : F.step = 1) (k1 : F.least = 4) (t : Slice U64) (l : F.entry * size.val ≤ t.length) (o half : Usize) (z : Std.Array U64 L) {h} (hh : h < 2)
    (ho' : o.val = e.val) (hf : half.val = h * L.val) :
    words.table_loop0_loop0 { start := 0#usize, «end» := L } t size secret o half z ⦃ t' => Set t.val t'.val (loc F secret size.val e.val h) (g z.val) F.limbs ⦄ := by
  have ⟨k2, k3⟩ : F.entry = 2 * L.val ∧ (L.val = 6 ∨ L.val = 9) := by rw [hL]; by_forms f
  unfold words.table_loop0_loop0
  refine for_loop (fun k (t' : Slice U64) => Set t.val t'.val (loc F secret size.val e.val h) (g z.val) k) (Set.zero ..) (fun r t' e' lt s => ?_) fun r t' e' eq s => ?_
  · have bound := loc_lt f (s := secret) hz he hh (j := r.start.val) (by omega)
    have len := s.1
    simp only [words.table_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨w, hw⟩
    apply spec_bind (Pₘ := fun q : Usize => q.val = loc F secret size.val e.val h r.start.val)
    · simp only [loc, hs, k1, k2, ← hL, if_true]
      clear hL bound s
      rcases k3 with k | k <;> interval_cases h <;> split <;> step* <;> simp only [*] <;> scalar_tac
    intro q hq
    step as ⟨t2, ht2⟩
    refine ⟨_, _, rfl, h2.trans e', h1, ?_⟩
    rw [ht2, Slice.set_val_eq]
    exact s.step hq (by scalar_tac) (fun j hj c => by have := loc_inj f hz he hh (by omega) he hh (by omega) c; omega) (by rw [hw, g_get])
  · simp only [words.table_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, hL ▸ s⟩

theorem mulx_inner' (hf : F.limbs = 9 ∧ F.step = 1) (hu : F.unit = 12) (t : Slice U64) (l : F.entry * size.val ≤ t.length) (o half : Usize) (z : Nine) {h} (hh : h < 2) (ho' : o.val = e.val) (hf' : half.val = h * 9) :
    mulx.table_loop0_loop0 { start := 0#usize, «end» := 9#usize } t size secret o half z ⦃ t' => Set t.val t'.val (loc F secret size.val e.val h) (g z.val) F.limbs ⦄ := by
  have hL : (9#usize).val = F.limbs := hf.1.symm
  have ⟨k1, k2⟩ : F.least = 4 ∧ F.entry = 18 := by clear hL; by_forms f
  unfold mulx.table_loop0_loop0
  refine for_loop (fun k (t' : Slice U64) => Set t.val t'.val (loc F secret size.val e.val h) (g z.val) k) (Set.zero ..) (fun r t' e' lt s => ?_) fun r t' e' eq s => ?_
  · have bound := loc_lt f (s := secret) hz he hh (j := r.start.val) (by omega)
    have len := s.1
    simp only [mulx.table_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨w, hw⟩
    apply spec_bind (Pₘ := fun q : Usize => q.val = loc F secret size.val e.val h r.start.val)
    · simp only [loc, hf, k1, k2, if_true]
      clear hL bound s
      interval_cases h <;> split <;> step* <;> simp only [*] <;> scalar_tac
    intro q hq
    step as ⟨t2, ht2⟩
    refine ⟨_, _, rfl, h2.trans e', h1, ?_⟩
    rw [ht2, Slice.set_val_eq]
    exact s.step hq (by scalar_tac) (fun j hj c => by have := loc_inj f hz he hh (by omega) he hh (by omega) c; omega) (by rw [hw, g_get])
  · simp only [mulx.table_loop0_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, hL ▸ s⟩

omit f hz he small in
def Reads (F : Form) (e : ℕ) : Prop := ∀ j < F.limbs, cell F e j < 7704

variable {m : machine.Memory} {x n : machine.Run} {t : Slice U64} (l : F.entry * size.val ≤ t.length) (x1 : x.n.val = 1) (hx : Reads F x.at.val) (hn : Reads F n.at.val)
include l x1 hx hn

/-- The element from which half h comes -/
def source (x n : machine.Run) (h : ℕ) : ℕ := if h = 0 then x.at.val else n.at.val

variable {uv : ℕ → ZMod p} {cin : ℕ} (r : ∀ h < 2, X.rep cin (words (wl m.val) (F.element (source x n h))) (uv h))
include r

theorem words_table {E L} (inst : words.Entry E L) (hL : L.val = F.limbs) (hu : F.unit = L.val) (hs : F.step = 1) (k1 : F.least = 4)
    (canon : ∀ a u, X.rep cin (wl a.val) u → inst.canonical a ⦃ z => X.rep 0 (wl z.val) u ⦄) :
    words.table inst m x n t e size secret ⦃ t' => Done X F.limbs (loc F secret size.val e.val) uv t.val 2 t'.val ⦄ := by
  have room {e} (h : Reads F e) : 504 + L.val * e + L.val ≤ 7704 ∧ L.val ≤ 9 ∧ e < 7200 := by
    have := h (F.limbs - 1) (by by_forms f)
    rw [hL] at hu ⊢; clear h hx hn; unfold cell at this; by_forms f
  have ⟨r1, r2⟩ := And.intro (room hx) (room hn)
  unfold words.table words.table_loop0
  step as ⟨two, htwo⟩
  apply spec_mono (P₀ := fun t' : Slice U64 => Done X F.limbs (loc F secret size.val e.val) uv t.val two.val t'.val) _ fun _ h => by rwa [htwo, x1] at h
  refine for_loop (fun i (s : machine.Memory × Slice U64) => m = s.1 ∧ Done X F.limbs (loc F secret size.val e.val) uv t.val i s.2.val) ⟨rfl, rfl, nofun, fun _ _ => rfl⟩
    (fun q ⟨m', t'⟩ e' lt ⟨hm, d⟩ => ?_) fun q ⟨m', t'⟩ e' eq ⟨_, d⟩ => ?_
  · obtain rfl : m = m' := hm
    have hh : q.start.val < 2 := by omega
    simp only [words.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨i3, e3⟩
    step as ⟨o, eo⟩
    step as ⟨i4, e4⟩
    step as ⟨half, ehalf⟩
    step as ⟨s, es⟩
    step as ⟨y, ey⟩
    have hy : y.at.val = source x n q.start.val := by
      rw [ey, source]; split <;> simp [show i4.val = q.start.val by omega, *] <;> simp [show q.start.val = 1 by omega]
    have ry := room (e := y.at.val) (by rw [hy, source]; split <;> assumption)
    step as ⟨i5, e5⟩
    have e5' : i5.val = y.at.val := by omega
    step as ⟨i6, e6⟩
    step as ⟨i7, e7⟩
    step as ⟨i8, e8⟩
    rw [e5'] at e6
    step as ⟨a, ea⟩
    have ra : X.rep cin (wl a.val) (uv q.start.val) := by
      have := r _ hh
      rw [← hy, element_eq, show cell F y.at.val = (i8.val + ·) by funext j; simp [cell, hu, hL, hs, e8, e7, e6, Nat.mul_comm], ← hL, ← List.range'_eq_map_range] at this
      rw [ea, es, slice_words _ (by simp; omega)]; simpa using this
    step with canon a _ ra as ⟨z, hz'⟩
    step with words_inner f hz he small hL hs k1 t' (le_of_le_of_eq l d.1.symm) o half z hh (by omega) (by rw [ehalf]; congr 1; omega) as ⟨t1, w⟩
    exact ⟨_, _, rfl, h2.trans e', h1, rfl, d.step w (by rwa [range_g _ (by simp [hL])]) fun a ha j hj j' hj' c => by have := loc_inj f hz he (by omega) hj he hh hj' c; omega⟩
  · simp only [words.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, d⟩

theorem mulx_table (hf : F.limbs = 9 ∧ F.unit = 12 ∧ F.step = 1) (canon : ∀ a u, X.rep cin (wl a.val) u → p521.P521.Insts.FastpWordsEntry9.canonical a ⦃ z => X.rep 0 (wl z.val) u ⦄) :
    mulx.table m x n t e size secret ⦃ t' => Done X F.limbs (loc F secret size.val e.val) uv t.val 2 t'.val ⦄ := by
  unfold mulx.table mulx.table_loop0
  step as ⟨two, htwo⟩
  apply spec_mono (P₀ := fun t' : Slice U64 => Done X F.limbs (loc F secret size.val e.val) uv t.val two.val t'.val) _ fun _ h => by rwa [htwo, x1] at h
  refine for_loop (fun i (t' : Slice U64) => Done X F.limbs (loc F secret size.val e.val) uv t.val i t'.val) ⟨rfl, nofun, fun _ _ => rfl⟩ (fun q t' e' lt d => ?_) fun q t' e' eq d => ?_
  · have hh : q.start.val < 2 := by omega
    simp only [mulx.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨i3, e3⟩
    step as ⟨o, eo⟩
    step as ⟨i4, e4⟩
    step as ⟨half, ehalf⟩
    step with array_spec 9#usize core.marker.CopyU64 core.default.DefaultU64 mulx.table.closure.Insts.CoreOpsFunctionFnTupleUsizeU64 (m, ⟨x.at, x.n⟩, n, q.start) (fun j w => w.bv = g m.val (cell F (source x n q.start.val) j)) (spec_ok _ |>.2 trivial) (fun j hj => by
      simp only [mulx.table.closure.Insts.CoreOpsFunctionFnTupleUsizeU64.call]
      step as ⟨i1, e1⟩
      step as ⟨y, ey⟩
      have hy : y.at.val = source x n (q.start.val) := by
        rw [ey, source]; split <;> simp [show i1.val = q.start.val by omega, *] <;> simp [show q.start.val = 1 by omega]
      have ry : Reads F y.at.val := by rw [hy, source]; split <;> assumption
      have := ry j.val (by rw [hf.1]; exact hj)
      have last := ry 8 (by omega)
      simp only [cell, hf, ← hy, Nat.reduceLT, if_true] at this last ⊢
      step*
      rw [g_get (by simp; omega)]; simp [*, show q.start.val / 2 = 0 by omega]) as ⟨a, ea⟩
    have ra : X.rep cin (wl a.val) (uv q.start.val) := by
      have := r _ hh
      rw [element_eq, words_g, hf.1] at this
      rwa [← range_g (n := 9) _ (by simp), List.map_congr_left fun j hj => (g_get (by simpa using hj)).trans ((getElem!_pos a.val j _).symm ▸ ea j (List.mem_range.1 hj))]
    step with canon a _ ra as ⟨z, hz'⟩
    step with mulx_inner' f hz he small ⟨hf.1, hf.2.2⟩ hf.2.1 t' (le_of_le_of_eq l d.1.symm) o half z hh (by omega) (by omega) as ⟨t1, w⟩
    exact ⟨_, _, rfl, h2.trans e', h1, d.step w (by rwa [range_g _ (by simp [hf])]) fun a ha j hj j' hj' c => by have := loc_inj f hz he (by omega) hj he hh hj' c; omega⟩
  · simp only [mulx.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, d⟩

omit r in
theorem ifma_table (L : Usize) (hL : L.val = F.limbs) (hf : F.least = 8 ∧ F.unit = 1 ∧ F.step = 600) : ifma.table L m x n t e secret ⦃ t' =>
    Set t.val t'.val (fun k => loc F secret size.val e.val (k / F.limbs) (k % F.limbs)) (fun k => g m.val (cell F (source x n (k / F.limbs)) (k % F.limbs))) (2 * F.limbs) ⦄ := by
  have ⟨k2, k3⟩ : F.entry = 2 * L.val ∧ (L.val = 8 ∨ L.val = 11) := by rw [hL]; by_forms f
  have cl (e j) : cell F e j = 504 + e + j * 600 := by rw [cell, if_neg (by omega), hf.2.1, hf.2.2, Nat.mul_one]
  generalize hP : (fun k => loc F secret size.val e.val (k / F.limbs) (k % F.limbs)) = P
  generalize hV : (fun k => g m.val (cell F (source x n (k / F.limbs)) (k % F.limbs))) = V
  unfold ifma.table ifma.table_loop0
  refine for_loop (fun i (s : machine.Memory × Slice U64) => m = s.1 ∧ Set t.val s.2.val P V (i * (2 * F.limbs))) ⟨rfl, by simpa using Set.zero ..⟩
    (fun q ⟨m', t'⟩ e' lt ⟨hm, d⟩ => ?_) fun q ⟨m', t'⟩ e' eq ⟨_, d⟩ => ?_
  · obtain rfl : m = m' := hm
    have q0 : q.start.val = 0 ∧ L.val ≤ 11 := by omega
    simp only [ifma.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
    subst ho
    step as ⟨o, eo⟩
    step as ⟨two, htwo⟩
    apply spec_bind (Pₘ := fun s : machine.Memory × Slice U64 => m = s.1 ∧ Set t.val s.2.val P V two.val)
    · unfold ifma.table_loop0_loop0
      refine for_loop (fun k (s : machine.Memory × Slice U64) => m = s.1 ∧ Set t.val s.2.val P V k) ⟨rfl, by simpa [q0] using d⟩
        (fun r ⟨m', t'⟩ e' lt ⟨hm, s⟩ => ?_) fun r ⟨m', t'⟩ e' eq s => ?_
      · obtain rfl : m = m' := hm
        have hh : r.start.val / L.val < 2 := Nat.div_lt_of_lt_mul (by omega)
        have hj : r.start.val % L.val < F.limbs := hL ▸ Nat.mod_lt _ (by omega)
        have bound := loc_lt f (s := secret) hz he hh hj
        have len := s.1
        have := capacity
        simp only [ifma.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_some_spec as ⟨o, r', ho, h1, h2⟩
        subst ho
        step as ⟨i3, e3⟩
        step as ⟨i4, e4⟩
        step as ⟨i5, e5⟩
        step as ⟨i6, e6⟩
        step as ⟨i7, e7⟩
        step as ⟨y, ey⟩
        have hy : y.at.val = source x n (r.start.val / L.val) := by
          rw [← e7]; rcases (show i7.val = 0 ∨ i7.val = 1 by omega) with c | c <;> simp [ey, source, c]
        have ry : Reads F y.at.val := by rw [hy, source]; split <;> assumption
        have := ry _ hj
        rw [cl] at this
        step as ⟨i8, e8⟩
        step as ⟨i9, e9⟩
        step as ⟨w, hw⟩
        apply spec_bind (Pₘ := fun q : Usize => q.val = P r.start.val)
        · simp only [← hP, loc, hf, k2, ← hL]
          clear hL bound s hP hV hj cl
          rcases k3 with k | k <;> split <;> step* <;> simp only [*] <;> scalar_tac
        intro u hu
        step as ⟨t2, ht2⟩
        refine ⟨_, _, rfl, h2.trans e', h1, rfl, ?_⟩
        rw [ht2, Slice.set_val_eq]
        refine s.step hu (by rw [← hP]; simp only [← hL]; scalar_tac) (fun j hj' c => ?_) ?_
        · rw [← hP] at c
          obtain ⟨-, a, b⟩ := loc_inj f hz he (Nat.div_lt_of_lt_mul (by omega)) (Nat.mod_lt _ (by omega)) he (hL ▸ hh) (hL ▸ hj) c
          exact hj'.ne (by rw [← Nat.div_add_mod j F.limbs, a, b, Nat.div_add_mod])
        · rw [← hV]; simp only [← hL, ← hy, cl, hw]
          rw [g_get (by simp; omega)]; congr 2; simp only [*]; omega
      · simp only [ifma.table_loop0_loop0.body]
        step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
        subst ho
        exact (spec_ok _).2 ⟨_, rfl, s⟩
    rintro ⟨m1, t1⟩ ⟨hm, w⟩
    exact (spec_ok _).2 ⟨_, _, rfl, h2.trans e', h1, hm, by simpa [q0, htwo, hL] using w⟩
  · simp only [ifma.table_loop0.body]
    step with core.iter.range.IteratorRange.next_Usize_none_spec as ⟨o, r', ho, h1⟩
    subst ho
    exact (spec_ok _).2 ⟨_, rfl, by simpa [x1] using d⟩

end NistP.Small.Aeneas.Layout
