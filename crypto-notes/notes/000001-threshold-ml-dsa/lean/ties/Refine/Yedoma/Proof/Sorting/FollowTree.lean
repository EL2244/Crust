import Refine.Yedoma.Statement.Sorting
import Refine.Yedoma.Proof.Basics
/-! # The code follows the steps on counts -/
namespace Refine.Yedoma.Proof.Sorting
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma
variable {C σ W S : Type} {I : gates.Gates C W S} {G : Gates σ W S} {R : C → σ → Prop}

def cOf (c : sort.Counts W) : Counts W := ⟨c.wire, c.outer.val, c.start.val, c.stride.val, c.len.val⟩
/-- The numbers of a count are small. -/
def Small (T B : ℕ) (c : Counts W) : Prop := 1 ≤ c.len ∧ c.len ≤ 64 ∧ c.start < c.stride ∧ c.stride ≤ T ∧ c.stride * c.outer ≤ B
theorem Small.mono {T B T' B' : ℕ} {c : Counts W} (h : Small T B c) (hT : T ≤ T') (hB : B ≤ B') : Small T' B' c :=
  ⟨h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hT, h.2.2.2.2.trans hB⟩
theorem Small.outer {T B : ℕ} {c : Counts W} (h : Small T B c) : c.outer ≤ B :=
  le_trans (Nat.le_mul_of_pos_left _ (by have := h.2.2.1; omega)) h.2.2.2.2
theorem small_whole {T B : ℕ} (w : W) {outer len : ℕ} (hT : 1 ≤ T) (ho : outer ≤ B) (h1 : 1 ≤ len) (h2 : len ≤ 64) :
    Small T B (Counts.whole w outer len) := ⟨h1, h2, by simp [Counts.whole], hT, by simpa [Counts.whole] using ho⟩
theorem Small.child {T B m k : ℕ} {c : Counts W} (h : Small T B c) (hk : k < m) : Small (T * m) B (c.child m k) := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := h
  refine ⟨h1, h2, ?_, Nat.mul_le_mul_right _ h4, le_trans ?_ h5⟩
  · show c.start * m + k < c.stride * m
    have : (c.start + 1) * m ≤ c.stride * m := Nat.mul_le_mul_right _ h3
    rw [Nat.add_mul] at this; omega
  · show c.stride * m * (c.outer / m) ≤ _
    rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left _ (Nat.mul_div_le _ _)

/-- The bounds on a shape that the code needs. -/
structure Fine (s : Shape) : Prop where
  levels : s.levels ≤ 4
  fans : ∀ i ≤ s.levels, 1 ≤ s.fans[i]! ∧ s.fans[i]! ≤ 6
  caps : ∀ i < 5, s.caps[i]! ≤ 63
  prefixes : ∀ i < 6, s.prefixes[i]! ≤ 63
  slots : 1 ≤ s.slots ∧ s.slots ≤ 32
theorem fine_shape (k : profile.Kind) : Fine (shape k) := by
  cases k <;> exact ⟨by decide, by decide, by decide, by decide, by decide⟩
theorem nats_get {l : List Usize} {i : ℕ} (h : i < l.length) : (nats l)[i]! = l[i].val := by
  simp [nats, h]

@[step] theorem whole_spec (i : core.marker.Copy W) (w : W) (outer len : Usize) :
    sort.Counts.whole i w outer len ⦃ c => cOf c = .whole w outer.val len.val ⦄ := by
  simp [sort.Counts.whole, cOf, Counts.whole]
@[step] theorem lesser_spec (a b : Usize) : sort.lesser a b ⦃ r => r.val = min a.val b.val ⦄ := by
  unfold sort.lesser; split <;> simp <;> scalar_tac
theorem child_spec (i : core.marker.Copy W) (c : sort.Counts W) (m k : Usize) {B : ℕ} (h : Small (2 ^ 16) B (cOf c))
    (hm : m.val ≤ 6) (hk : k.val < m.val) : sort.Counts.child i c m k ⦃ r => cOf r = (cOf c).child m.val k.val ⦄ := by
  obtain ⟨-, -, h3, h4, -⟩ := h
  simp only [cOf] at h3 h4
  have := usize_big
  have e1 : c.start.val * m.val ≤ 2 ^ 16 * 6 := Nat.mul_le_mul (by omega) hm
  have e2 : c.stride.val * m.val ≤ 2 ^ 16 * 6 := Nat.mul_le_mul h4 hm
  unfold sort.Counts.child
  step as ⟨o, ho⟩
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  step as ⟨d, hd⟩
  simp [cOf, Counts.child, *]
theorem entry_spec (i : core.marker.Copy W) (c : sort.Counts W) (k f : Usize) (zeros : W) (h : Small (2 ^ 16) (2 ^ 25) (cOf c))
    (hf : f.val ≤ c.outer.val) : sort.Counts.entry i c k f zeros ⦃ r => runs [r] = [(cOf c).entry k.val f.val zeros] ⦄ := by
  have ho := h.outer
  obtain ⟨-, h2, h3, h4, h5⟩ := h
  simp only [cOf] at h2 h3 h4 h5 ho
  have := usize_big
  unfold sort.Counts.entry
  split
  · next hk =>
    have hk : k.val < c.len.val := by scalar_tac
    have e1 : k.val * c.stride.val ≤ 63 * c.stride.val := Nat.mul_le_mul_right _ (by omega)
    have e2 : (c.start.val + k.val * c.stride.val) * c.outer.val ≤ 64 * c.stride.val * c.outer.val := Nat.mul_le_mul_right _ (by omega)
    rw [Nat.mul_assoc] at e2
    step as ⟨a, ha⟩
    step as ⟨b, hb⟩
    step as ⟨d, hd⟩
    have hd' : d.val = (c.start.val + k.val * c.stride.val) * c.outer.val := by rw [hd, hb, ha]
    step as ⟨e, he⟩
    step as ⟨g, hg⟩
    simp [runs, cOf, Counts.entry, hk, he, hd', hg]
  · next hk =>
    have hk : ¬ k.val < c.len.val := by scalar_tac
    step as ⟨g, hg⟩
    simp [runs, cOf, Counts.entry, hk, hg]

theorem cast_small (x : Usize) (h : x.val ≤ 2 ^ 16) : (UScalar.hcast .Isize x).val = x.val := by
  have := UScalar.hcast_inBounds_spec .Isize x (by scalar_tac)
  simpa [lift] using this

theorem dot_part (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (a b : sort.Counts W) (cap : Usize) {T B : ℕ} {r : Counts W}
    (ha : Small T B (cOf a)) (hb : Small T B (cOf b)) (hT' : T ≤ 2 ^ 16) (hc : cap.val ≤ 63) (hab : a.len.val ≤ b.len.val)
    (run : G.convolve (cOf a) (cOf b) cap.val s = some (r, t)) :
    sort.sided I c a b cap ⦃ x c' => cOf x = r ∧ Small T B r ∧ R c' t ⦄ := by
  have ho := ha.outer
  obtain ⟨a1, a2, a3, a4, -⟩ := ha
  obtain ⟨b1, b2, b3, b4, -⟩ := hb
  simp only [cOf] at a1 a2 a3 a4 b1 b2 b3 b4 ho
  simp only [Gates.convolve, cOf, hab, if_true, run_bind, run_pure] at run
  obtain ⟨w, t', run, e⟩ := run
  cases e
  have := usize_big
  unfold sort.sided
  step as ⟨i7, h7⟩
  step as ⟨i8, h8⟩
  step as ⟨i9, h9⟩
  step as ⟨cols, hcols⟩
  simp only [lift, bind_tc_ok]
  have c1 := cast_small b.stride (by omega)
  have c2 := cast_small a.start (by omega)
  have c3 := cast_small a.stride (by omega)
  have c4 := cast_small b.start (by omega)
  step as ⟨i13, h13⟩
  step as ⟨i14, h14⟩
  have hc' : cols.val = min cap.val (a.len.val + b.len.val - 2) + 1 := by omega
  have := hT.dot c s ⟨a.wire, UScalar.hcast .Isize a.start, 0#isize, UScalar.hcast .Isize a.stride⟩
    ⟨b.wire, UScalar.hcast .Isize b.start, UScalar.hcast .Isize b.stride, i13⟩ ⟨a.outer, 1#usize, cols, i14⟩ hR w t
    (by simpa [Side.of, Sizes.of, c1, c2, c3, c4, h13, h14, hc'] using run)
  step with this as ⟨x, c', hx, hR'⟩
  step as ⟨y, hy⟩
  subst hx
  exact ⟨by rw [hy, hc'], small_whole _ (by omega) ho (by omega) (by omega), hR'⟩

theorem convolve_spec (hT : Tracks I G R) {c : C} {s t : σ} (hR : R c s) (a b : sort.Counts W) (cap : Usize) {T B : ℕ} {r : Counts W}
    (ha : Small T B (cOf a)) (hb : Small T B (cOf b)) (hT' : T ≤ 2 ^ 16) (hc : cap.val ≤ 63)
    (run : G.convolve (cOf a) (cOf b) cap.val s = some (r, t)) :
    sort.convolve I c a b cap ⦃ x c' => cOf x = r ∧ Small T B r ∧ R c' t ⦄ := by
  unfold sort.convolve
  split
  · next h => exact dot_part hT hR a b cap ha hb hT' hc (by scalar_tac) run
  · next h =>
    have h' : ¬ a.len.val ≤ b.len.val := by scalar_tac
    refine dot_part hT hR b a cap hb ha hT' hc (by omega) ?_
    have h'' : b.len.val ≤ a.len.val := by omega
    simpa only [Gates.convolve, cOf, h', h'', if_true, if_false] using run
end Refine.Yedoma.Proof.Sorting
