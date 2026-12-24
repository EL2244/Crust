import Refine.MoulinLines.Proof.Meet
import Refine.MoulinLines.Proof.Forward
import Refine.MoulinLines.Proof.Backward
import Refine.MoulinLines.Proof.Pieces
/-! # The correlation with the character -/
noncomputable section
namespace Refine.MoulinLines
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust Finset moulin_lines MoulinTracked.Lines MoulinTracked.Rejection Refine.Moulin
open _root_.Moulin (P Fp sign)

open paley
theorem pieces_spec (x : Slice U64) (length piece : Usize) (v : alloc.vec.Vec U64) {c m p : ℕ} {f : ℕ → Fp} (hx : Fps x.val p f)
    (hc : 0 < c) (hp : p ≤ c * m) (hl : length.val = 2 * c) (hpiece : piece.val = c) (hv : Fps v.val (2 * c * m) fun _ => 0) :
    Paley.correlate_loop0 ⟨0#usize, x.len⟩ x length piece v ⦃ r => Fps (held r) (2 * c * m) (placed c p f) ⦄ := by
  unfold Paley.correlate_loop0
  refine Circ.span_loop _ (fun j (s : alloc.vec.Vec U64) => Fps s.val (2 * c * m) (placed c j f)) _ _ _ _
    (by simp) (hv.congr fun _ _ => by simp [placed]) ?_ ?_
  · intro j it it' s _ hj e hs
    have hj : j.val < p := by simpa [hx.1] using hj
    have h1 := hx.1
    have h2 := hs.1
    have h3 := Nat.mul_le_mul_left (2 * c) (Nat.div_lt_of_lt_mul (hj.trans_le hp))
    have h4 := Nat.mod_lt j.val hc
    have h5 := s.property
    rw [Nat.mul_succ] at h3
    simp only [Paley.correlate_loop0.body, e, secret_deref_mut, bind_tc_ok, uncurry_apply_pair]
    step as ⟨u, hu⟩
    step as ⟨i, hi⟩
    rw [hpiece] at hi
    have h6 : length.val * i.val = 2 * c * (j.val / c) := by rw [hi, hl]
    step as ⟨i1, hi1⟩
    step as ⟨i2, hi2⟩
    rw [hpiece] at hi2
    step as ⟨i3, hi3⟩
    step as ⟨w, back, hw, hback⟩
    refine ⟨_, rfl, ?_⟩
    rw [hback, alloc.vec.Vec.set_val_eq]
    refine (hs.set i3.val (hu ▸ hx.get _)).congr fun k _ => ?_
    rw [hi3, hi1, hi2, h6]
    exact placed_step hc _ f k
  · intro it it' s e hs
    simp only [Paley.correlate_loop0.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, by simpa [hx.1] using hs⟩

/-- One turn of a loop that applies a call to each stretch. -/
theorem stretch_spec (call : Slice U64 → Result (Slice U64)) (T : (ℕ → Fp) → ℕ → Fp) (length s : Usize) (v : alloc.vec.Vec U64)
    {m : ℕ} {g : ℕ → Fp} (hc : ∀ x f, Fps x.val length.val f → call x ⦃ r => Fps r.val length.val (T f) ⦄) (h0 : 0 < length.val)
    (hs : s.val < m) (hv : Fps v.val (length.val * m) (stretches length.val s.val T g)) (it : Circ.Span) : (do
      let i ← length * s
      let i1 ← s + 1#usize
      let i2 ← length * i1
      let (s1, back) ← alloc.vec.Vec.index_mut (core.slice.index.SliceIndexRangeUsizeSlice U64) v ⟨i, i2⟩
      let s2 ← call s1
      ok (.cont (it, back s2) : ControlFlow (Circ.Span × alloc.vec.Vec U64) (alloc.vec.Vec U64))) ⦃ r =>
    ∃ v' : alloc.vec.Vec U64, r = .cont (it, v') ∧ Fps v'.val (length.val * m) (stretches length.val (s.val + 1) T g) ⦄ := by
  have h1 := hv.1
  have h2 := v.property
  have h3 := Nat.mul_le_mul_left length.val hs
  have h4 := Nat.le_mul_of_pos_left m h0
  rw [Nat.mul_succ] at h3
  step as ⟨i, hi⟩
  step as ⟨i1, hi1⟩
  have h5 : length.val * i1.val = length.val * s.val + length.val := by rw [hi1, Nat.mul_succ]
  step as ⟨i2, hi2⟩
  step as ⟨s1, back, e1, e2, e3⟩
  have hx : Fps s1.val length.val fun y => g (length.val * s.val + y) := by
    have := fps_slice hv (a := i.val) (b := i2.val) (by omega)
    rw [← e1, show i2.val - i.val = length.val by omega] at this
    exact this.congr fun y _ => by rw [hi]; exact if_neg (by omega)
  refine spec_bind (hc _ _ hx) fun r hr => (spec_ok _).2 ⟨_, rfl, ?_⟩
  have : (back r).val = v.val.setSlice! i.val r.val := by rw [e3]; simp [alloc.vec.Vec.setSlice!, alloc.vec.Vec.val]
  rw [this, hi]
  exact (fps_setSlice hv hr h3).congr fun k _ => stretches_step _ T g k

variable {t : transform.Transform} {n : ℕ} (h : Tabled t n) (m length : Usize) (v : alloc.vec.Vec U64) {g : ℕ → Fp}
  (hl : length.val = 2 ^ n) (hv : Fps v.val (2 ^ n * m.val) g)
include h hl hv in
theorem forwards_spec : Paley.correlate_loop1 ⟨0#usize, m⟩ t length v ⦃ r =>
    Fps (held r) (2 ^ n * m.val) (stretches (2 ^ n) m.val (spread n) g) ⦄ := by
  unfold Paley.correlate_loop1
  rw [← hl] at hv ⊢
  refine Circ.span_loop _ (fun s (w : alloc.vec.Vec U64) => Fps w.val (length.val * m.val) (stretches length.val s (spread n) g))
    _ _ _ _ (by simp) (hv.congr fun _ _ => by simp [stretches]) ?_ ?_
  · intro s it it' w _ hs e hw
    simp only [Paley.correlate_loop1.body, e, secret_deref_mut, bind_tc_ok, uncurry_apply_pair]
    exact stretch_spec _ _ length s w (fun x f hx => hl ▸ forward_spec h x (hl ▸ hx)) (hl ▸ Nat.two_pow_pos n) hs hw it'
  · intro it it' w e hw
    simp only [Paley.correlate_loop1.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hw⟩
include h hl hv in
theorem backwards_spec : Paley.correlate_loop2 ⟨0#usize, m⟩ t length v ⦃ r =>
    Fps (held r) (2 ^ n * m.val) (stretches (2 ^ n) m.val (gather n) g) ⦄ := by
  unfold Paley.correlate_loop2
  rw [← hl] at hv ⊢
  refine Circ.span_loop _ (fun s (w : alloc.vec.Vec U64) => Fps w.val (length.val * m.val) (stretches length.val s (gather n) g))
    _ _ _ _ (by simp) (hv.congr fun _ _ => by simp [stretches]) ?_ ?_
  · intro s it it' w _ hs e hw
    simp only [Paley.correlate_loop2.body, e, secret_deref_mut, bind_tc_ok, uncurry_apply_pair]
    exact stretch_spec _ _ length s w (fun x f hx => hl ▸ backward_spec h x (hl ▸ hx)) (hl ▸ Nat.two_pow_pos n) hs hw it'
  · intro it it' w e hw
    simp only [Paley.correlate_loop2.body, e, bind_tc_ok]
    exact spec_ok _ |>.2 ⟨_, rfl, hw⟩

theorem correlate_spec (h64 : Words64) {U : Paley} {H n : ℕ} (h : Made U H n) (x : Slice U64) {f : ℕ → Fp} (hx : Fps x.val (H - 1) f) :
    Paley.correlate U x ⦃ r => ∃ g, Fps (held r) (2 ^ (n + 1) * piecesOf H n) g ∧ ∀ i < H - 1,
      g (2 ^ (n + 1) * (i / 2 ^ n) + 2 ^ n - 1 + i % 2 ^ n) = ∑ j ∈ range (H - 1), chi (H - 1) (j - i) * f j ⦄ := by
  have hL : 2 ^ (n + 1) = 2 * 2 ^ n := pow_succ' 2 n
  have hm := usize_max h64
  have h1 := pieces_hold H n
  have h2 : 2 ^ (n + 1) ≤ 2 ^ 17 := Nat.pow_le_pow_right (by decide) h.tabled.le
  have h3 := h.cap
  unfold Paley.correlate
  step with length_spec h.tabled as ⟨length, hl⟩
  step as ⟨piece, hpiece⟩
  have h4 : length.val * U.pieces.val = 2 * (2 ^ n * piecesOf H n) := by rw [hl, h.pieces, hL, mul_assoc]
  have h5 : length.val * U.pieces.val ≤ Usize.max := by omega
  step as ⟨i, hi⟩
  step with zeros_spec as ⟨v, hv⟩
  rw [hi, hl, hL, h.pieces] at hv
  simp only [secret_new, secret_deref_mut, bind_tc_ok, lift, alloc.vec.Vec.deref_mut]
  step with pieces_spec x length piece v hx (Nat.two_pow_pos n) h1.1 (hl.trans hL) (by omega) hv as ⟨v1, hv1⟩
  rw [← hL, ← h.pieces] at hv1
  step with forwards_spec h.tabled U.pieces length v1 hl hv1 as ⟨v2, hv2⟩
  rw [h.pieces] at hv2
  step with meet_spec h64 h v2.slice hv2 as ⟨s, hs⟩
  refine spec_mono (backwards_spec h.tabled U.pieces length ⟨s⟩ hl (by rw [h.pieces]; exact hs)) fun r hr => ?_
  rw [h.pieces] at hr
  exact ⟨_, hr, fun i hi => correlated h.tabled.le f hi⟩
end Refine.MoulinLines
