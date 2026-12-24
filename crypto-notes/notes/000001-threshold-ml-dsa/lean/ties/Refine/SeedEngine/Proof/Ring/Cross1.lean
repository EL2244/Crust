import Refine.SeedEngine.Proof.Ring.Defs
/-! # The planes and weights at the places of all blocks -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch.Check (upto)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
open Refine.SeedEngine.Batch.Check.Proof (upto_le upto_pos le_mul_upto mul_upto_lt upto_le_of)

section Loans
variable {T : Type}
theorem range_read (s : Slice T) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length) :
    core.slice.index.Slice.index (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } ⦃ r =>
      r.val = s.val.slice a.val b.val ∧ r.val.length = b.val - a.val ⦄ :=
  core.slice.index.SliceIndexRangeUsizeSlice.index.step_spec _ s h1 h2
theorem range_lend (s : Slice T) (a b : Usize) (h1 : a.val ≤ b.val) (h2 : b.val ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeUsizeSlice T) s { start := a, «end» := b } ⦃ r back =>
      r.val.length = b.val - a.val ∧ ∀ t, (back t).val = s.val.setSlice! a.val t.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeUsizeSlice.index_mut.step_spec ⟨a, b⟩ s h1 h2) ?_
  rintro ⟨r, back⟩ ⟨-, e, e'⟩
  exact ⟨e, fun t => by rw [e']; simp⟩
theorem from_lend (s : Slice T) (a : Usize) (h : a.val ≤ s.val.length) :
    core.slice.index.Slice.index_mut (core.slice.index.SliceIndexRangeFromUsizeSlice T) s { start := a } ⦃ r back =>
      r.val.length = s.val.length - a.val ∧ ∀ t, (back t).val = s.val.setSlice! a.val t.val ⦄ := by
  refine spec_mono (core.slice.index.SliceIndexRangeFromUsizeSlice.index_mut.step_spec ⟨a⟩ s h) ?_
  rintro ⟨r, back⟩ ⟨-, e, e'⟩
  exact ⟨e, e'⟩
theorem len_setSlice (l t : List T) (a : ℕ) (h : a + t.length ≤ l.length) : (l.setSlice! a t).length = l.length := by
  simp only [List.setSlice!, List.length_append, List.length_take, List.length_drop]; omega
theorem rd_mul (f g : T → R) (c : R) (l : List T) (j : ℕ) : rd (fun e => f e * c * g e) l j = rd f l j * c * rd g l j := by
  unfold rd; cases l[j]? <;> simp
theorem rd_sm (z : R) (m : ℕ) (g : T → ℕ → R) (l : List T) (j : ℕ) : (sm z m fun c => rd (fun e => g e c) l j) = rd (fun e => sm z m (g e)) l j := by
  unfold rd; cases l[j]? <;> simp [sm]
end Loans

theorem block_apart {m k k' c : ℕ} (hc : c < m) (h : k' < k) : m * k' + c < m * k := by
  have := Nat.mul_le_mul_left m (show k' + 1 ≤ k from h); rw [Nat.mul_succ] at this; omega
theorem lt_here {N size i k : ℕ} (hs : 0 < size) (hi : i ≤ N) : k < upto (N - i) size ↔ k * size + i < N := by
  have h1 := le_mul_upto (N - i) hs
  have h2 := mul_upto_lt (N - i) hs
  constructor
  · intro h
    have := Nat.mul_le_mul_left size (show k + 1 ≤ _ from h)
    rw [Nat.mul_succ, Nat.mul_comm size k] at this; omega
  · intro h
    by_contra c
    have := Nat.mul_le_mul_left size (Nat.not_lt.1 c)
    rw [Nat.mul_comm size k] at this; omega
theorem here_le {N i : ℕ} (h : 0 < N) : upto (N - i) (upto N 8) ≤ 8 :=
  upto_le_of (upto_pos h (by norm_num)) (by have := le_mul_upto N (b := 8) (by norm_num); omega)

/-- Coordinate c of lane a of the group g of a wire. -/
def planeAt (R : Type) [CommRing R] (cnt : ℕ → ℕ) (s : store.Store) (w g c a : ℕ) : R :=
  if 256 * g + a < cnt w then rd (w64 R) (words s w) (c * cnt w + (256 * g + a)) else 0
theorem sm_planeAt (z : R) (m : ℕ) (cnt : ℕ → ℕ) (s : store.Store) (w g a : ℕ) :
    (sm z m fun c => planeAt R cnt s w g c a) = pts z m cnt s w (256 * g + a) := by
  unfold planeAt pts pt
  split
  · rfl
  · exact sm_zero fun _ _ => rfl
def onLeft (R : Type) [CommRing R] (cnt : ℕ → ℕ) (s : store.Store) (e : check.Entry) (c a : ℕ) : R := planeAt R cnt s e.left.val e.group.val c a
def onRight (R : Type) [CommRing R] (cnt : ℕ → ℕ) (s : store.Store) (e : check.Entry) (c a : ℕ) : R := planeAt R cnt s e.right.val e.group.val c a
/-- The first K blocks of m planes hold the groups at place i. -/
def Col (φ : W → R) (g : check.Entry → ℕ → ℕ → R) (es : List check.Entry) (m size i K : ℕ) (l : List (Poly W)) : Prop :=
  ∀ k < K, ∀ c < m, ∀ a < 256, rd (cell φ a) l (m * k + c) = rd (fun e => g e c a) es (k * size + i)
theorem Col.step {g es m size i K} {l t l' : List (Poly W)} (h : Col φ g es m size i K l) {e} (he : At es (K * size + i) e)
    (ht : t.length = m) (hl : m * K + m ≤ l.length) (e' : l' = l.setSlice! (m * K) t)
    (hv : ∀ c < m, ∀ a < 256, rd (cell φ a) t c = g e c a) : Col φ g es m size i (K + 1) l' := by
  intro k hk c hc a ha
  rw [e', rd_setSlice _ _ _ _ (by omega), ht]
  rcases Nat.lt_succ_iff_lt_or_eq.1 hk with h' | rfl
  · rw [if_neg (by have := block_apart hc h'; omega), h k h' c hc a ha]
  · rw [if_pos (by omega), Nat.add_sub_cancel_left, hv c hc a ha, he.rd]
theorem Col.fill {g es m size i K} {l t l' : List (Poly W)} (h : Col φ g es m size i K l) (hK : ∀ k, K ≤ k → es.length ≤ k * size + i)
    (hl : m * K + t.length = l.length) (e' : l' = l.setSlice! (m * K) t) (hv : ∀ a j, rd (cell φ a) t j = 0) : Col φ g es m size i 8 l' := by
  intro k _ c hc a ha
  rw [e', rd_setSlice _ _ _ _ (by omega)]
  rcases Nat.lt_or_ge k K with h' | h'
  · rw [if_neg (by have := block_apart hc h'; omega), h k h' c hc a ha]
  · have := Nat.mul_le_mul_left m h'
    rw [rd_past (hK k h')]
    split
    · exact hv _ _
    · exact rd_past (by omega)

variable (w64' : Words64) (L : Laws I φ)
include w64' L

theorem column_spec {m : ℕ} (h0 : 0 < m) (h8 : m ≤ 8) (es : Slice check.Entry) (s : store.Store) (cnt : ℕ → ℕ) {nw : ℕ}
    (hl : es.val.length < 2 ^ 40) (he : ∀ e ∈ es.val, Named s m cnt nw e) (M i : Usize) (hM : M.val = m) (hi : i.val < upto es.val.length 8)
    (u v : Slice (Poly W)) (hu : u.val.length = 8 * m) (hv : v.val.length = 8 * m) :
    check.ring.column I es s (M, i) u v ⦃ here u' v' => here.val = upto (es.val.length - i.val) (upto es.val.length 8) ∧
      u'.val.length = 8 * m ∧ v'.val.length = 8 * m ∧ Col φ (onLeft R cnt s) es.val m (upto es.val.length 8) i.val here.val u'.val ∧
      Col φ (onRight R cnt s) es.val m (upto es.val.length 8) i.val here.val v'.val ⦄ := by
  have sz := upto_le es.val.length (b := 8) (by norm_num)
  have hN : 0 < es.val.length := by omega
  unfold check.ring.column
  refine spec_bind (ceil_ok _ 8#usize (by simp)) fun size e1 => ?_
  have e1 : size.val = upto es.val.length 8 := by simpa [upto] using e1
  refine spec_bind (sub_ok _ i (by simp; omega)) fun i3 e3 => spec_bind (ceil_ok i3 size (by omega)) fun here e4 => ?_
  have e4 : here.val = upto (es.val.length - i.val) (upto es.val.length 8) := by rw [e4, e3, e1]; simp [upto]
  have h8' : here.val ≤ 8 := e4 ▸ here_le hN
  refine spec_bind (Pₘ := fun r => r.1.val.length = 8 * m ∧ r.2.val.length = 8 * m ∧
    Col φ (onLeft R cnt s) es.val m (upto es.val.length 8) i.val here.val r.1.val ∧
      Col φ (onRight R cnt s) es.val m (upto es.val.length 8) i.val here.val r.2.val) ?_ fun ⟨_, _⟩ h => (spec_ok _).2 ⟨e4, h⟩
  unfold check.ring.column_loop
  refine index_loop _ (fun k (r : Slice (Poly W) × Slice (Poly W)) => r.1.val.length = 8 * m ∧ r.2.val.length = 8 * m ∧
    Col φ (onLeft R cnt s) es.val m (upto es.val.length 8) i.val k r.1.val ∧
      Col φ (onRight R cnt s) es.val m (upto es.val.length 8) i.val k r.2.val) _ _ _ _ (by simp)
    ⟨hu, hv, fun _ h => by simp at h, fun _ h => by simp at h⟩ ?_ ?_
  · rintro k it it' ⟨p, q⟩ hk e ⟨lp, lq, cp, cq⟩
    dsimp only at lp lq cp cq
    simp only [check.ring.column_loop.body, e, bind_tc_ok]
    have lt : k.val * upto es.val.length 8 + i.val < es.val.length := (lt_here (by omega) (by omega)).1 (e4 ▸ hk)
    have b1 : m * k.val + m ≤ 8 * m := by nlinarith
    have b2 : m * (k.val + 1) = m * k.val + m := Nat.mul_succ ..
    refine spec_bind (mul_ok w64' k size (by rw [e1]; omega)) fun i1 f1 => spec_bind (add_ok w64' i1 i (by rw [f1, e1]; omega)) fun i2 f2 => ?_
    refine spec_bind (slice_at es i2 (by rw [f2, f1, e1]; omega)) fun en hen => ?_
    rw [f2, f1, e1] at hen
    obtain ⟨⟨n1, n1'⟩, ⟨n2, n2'⟩, n3, n4, -⟩ := he en hen.mem
    refine fetch s en.left n1 fun t et => ?_
    refine spec_bind (mul_ok w64' M k (by rw [hM]; omega)) fun i3 f3 => spec_bind (add_ok w64' k 1#usize (by simp; omega)) fun i4 f4 => ?_
    have f4 : i4.val = k.val + 1 := by simpa using f4
    refine spec_bind (mul_ok w64' M i4 (by rw [hM, f4]; omega)) fun i5 f5 => ?_
    rw [hM] at f3 f5; rw [f4] at f5
    refine spec_bind (range_lend p i3 i5 (by omega) (by omega)) ?_
    rintro ⟨s1, back⟩ ⟨l1, hb⟩
    have l1 : s1.val.length = m := by omega
    refine spec_bind (planes_spec L t en.group s1 (count := cnt en.left.val) (by omega) (by rw [et, n1', l1]) n3) fun s2 ⟨l2, c2⟩ => ?_
    refine fetch s en.right n2 fun t' et' => ?_
    refine spec_bind (mul_ok w64' M k (by rw [hM]; omega)) fun i6 f6 => spec_bind (add_ok w64' k 1#usize (by simp; omega)) fun i7 f7 => ?_
    have f7 : i7.val = k.val + 1 := by simpa using f7
    refine spec_bind (mul_ok w64' M i7 (by rw [hM, f7]; omega)) fun i8 f8 => ?_
    rw [hM] at f6 f8; rw [f7] at f8
    refine spec_bind (range_lend q i6 i8 (by omega) (by omega)) ?_
    rintro ⟨s4, back'⟩ ⟨l4, hb'⟩
    have l4 : s4.val.length = m := by omega
    refine spec_bind (planes_spec L t' en.group s4 (count := cnt en.right.val) (by omega) (by rw [et', n2', l4]) n4) fun s5 ⟨l5, c5⟩ => ?_
    refine (spec_ok _).2 ⟨_, rfl, ?_, ?_, cp.step hen (l2.trans l1) (by omega) (by rw [← f3]; exact hb s2) fun c hc a ha => ?_,
      cq.step hen (l5.trans l4) (by omega) (by rw [← f6]; exact hb' s5) fun c hc a ha => ?_⟩
    · exact (congrArg List.length (hb s2)).trans ((len_setSlice _ _ _ (by omega)).trans lp)
    · exact (congrArg List.length (hb' s5)).trans ((len_setSlice _ _ _ (by omega)).trans lq)
    · rw [c2 c (by omega) a ha, et]; rfl
    · rw [c5 c (by omega) a ha, et']; rfl
  · rintro it it' ⟨p, q⟩ e h
    simp only [check.ring.column_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, h⟩

omit w64' L in
theorem put_all_spec (t : Slice (Eight W)) (lane : Usize) (a : Slice (Poly W)) (h : t.val.length = a.val.length) :
    check.ring.put_all I t lane a ⦃ r => r.val.length = t.val.length ∧ ∀ l < 8, ∀ i j,
      rd (cell (cell φ l) i) r.val j = if l = lane.val % 8 then rd (cell φ i) a.val j else rd (cell (cell φ l) i) t.val j ⦄ := by
  unfold check.ring.put_all check.ring.put_all_loop
  refine index_loop _ (fun k (r : Slice (Eight W)) => r.val.length = t.val.length ∧ ∀ l < 8, ∀ i j, rd (cell (cell φ l) i) r.val j =
    if l = lane.val % 8 ∧ j < k then rd (cell φ i) a.val j else rd (cell (cell φ l) i) t.val j) _ _ _ _ (by simp) ⟨rfl, by simp⟩ ?_ ?_
  · rintro k it it' r hk e ⟨lr, g⟩
    have hk : k.val < a.val.length := by simpa using hk
    simp only [check.ring.put_all_loop.body, e, bind_tc_ok]
    refine spec_bind (slice_lend r k (by omega)) ?_
    rintro ⟨a1, back⟩ ⟨h1, hb⟩
    refine spec_bind (slice_at a k hk) fun a2 h2 => spec_bind (put_spec (φ := φ) a1 lane a2) fun a3 h3 => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [hb]; simpa using lr, fun l hl i j => ?_⟩
    rw [hb, rd_set]
    by_cases c : j = k.val
    · subst c
      rw [if_pos ⟨rfl, by omega⟩, cell, h3 l hl i, h2.rd]
      have := g l hl i k.val
      rw [h1.rd, if_neg (by omega)] at this
      by_cases d : l = lane.val % 8
      · rw [if_pos d, if_pos ⟨d, by omega⟩]; rfl
      · rw [if_neg d, if_neg (fun x => d x.1), ← this]; rfl
    · rw [if_neg (fun x => c x.1), g l hl i j]
      exact if_congr (by omega) rfl rfl
  · rintro it it' r e ⟨lr, g⟩
    simp only [check.ring.put_all_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lr, fun l hl i j => ?_⟩
    rw [g l hl i j]
    by_cases c : j < a.val.length
    · exact if_congr (by simp [c]) rfl rfl
    · rw [rd_past (l := a.val) (by omega), rd_past (l := t.val) (by omega)]; simp

omit w64' L in
theorem Col.lanes {g es m size run i} {l : List (Poly W)} {t t' : List (Eight W)} (h : Col φ g es m size i 8 l) (h1 : 8 * run ≤ i) (h2 : i < 8 * run + 8)
    (old : ∀ b < 8, 8 * run + b < i → Col (cell φ b) g es m size (8 * run + b) 8 t)
    (e : ∀ b < 8, ∀ a j, rd (cell (cell φ b) a) t' j = if b = i % 8 then rd (cell φ a) l j else rd (cell (cell φ b) a) t j) :
    ∀ b < 8, 8 * run + b < i + 1 → Col (cell φ b) g es m size (8 * run + b) 8 t' := by
  intro b hb hi k hk c hc a ha
  rw [e b hb]
  by_cases d : b = i % 8
  · rw [if_pos d, h k hk c hc a ha, show 8 * run + b = i by omega]
  · rw [if_neg d, old b hb (by omega) k hk c hc a ha]

theorem columns_spec {m : ℕ} (h0 : 0 < m) (h8 : m ≤ 8) (es : Slice check.Entry) (s : store.Store) (cnt : ℕ → ℕ) {nw : ℕ}
    (hl : es.val.length < 2 ^ 40) (he : ∀ e ∈ es.val, Named s m cnt nw e) (M run : Usize) (hM : M.val = m)
    (hr : 8 * run.val < upto es.val.length 8) (u v : Slice (Poly W)) (hu : u.val.length = 8 * m) (hv : v.val.length = 8 * m)
    (p q : Slice (Eight W)) (hp : p.val.length = 8 * m) (hq : q.val.length = 8 * m) :
    check.ring.columns I es s (M, run) u v p q ⦃ u' v' p' q' => u'.val.length = 8 * m ∧ v'.val.length = 8 * m ∧
      p'.val.length = 8 * m ∧ q'.val.length = 8 * m ∧ ∀ b < 8, 8 * run.val + b < upto es.val.length 8 →
        Col (cell φ b) (onLeft R cnt s) es.val m (upto es.val.length 8) (8 * run.val + b) 8 p'.val ∧
        Col (cell φ b) (onRight R cnt s) es.val m (upto es.val.length 8) (8 * run.val + b) 8 q'.val ⦄ := by
  have sz := upto_le es.val.length (b := 8) (by norm_num)
  unfold check.ring.columns
  refine spec_bind (mul_ok w64' 8#usize run (by simp; omega)) fun i e0 => spec_bind (ceil_ok _ 8#usize (by simp)) fun size e1 => ?_
  have e0 : i.val = 8 * run.val := by simpa using e0
  have e1 : size.val = upto es.val.length 8 := by simpa [upto] using e1
  refine spec_bind (add_ok w64' run 1#usize (by simp; omega)) fun i3 e3 => spec_bind (mul_ok w64' 8#usize i3 (by simp at e3 ⊢; omega)) fun i4 e4 => ?_
  refine spec_bind (least_ok size i4) fun stop e5 => ?_
  have e5 : stop.val = min (upto es.val.length 8) (8 * run.val + 8) := by simp at e3 e4; omega
  unfold check.ring.columns_loop
  refine index_loop _ (fun k (r : Slice (Poly W) × Slice (Poly W) × Slice (Eight W) × Slice (Eight W)) => 8 * run.val ≤ k ∧
    r.1.val.length = 8 * m ∧ r.2.1.val.length = 8 * m ∧ r.2.2.1.val.length = 8 * m ∧ r.2.2.2.val.length = 8 * m ∧
    (∀ b < 8, 8 * run.val + b < k → Col (cell φ b) (onLeft R cnt s) es.val m (upto es.val.length 8) (8 * run.val + b) 8 r.2.2.1.val) ∧
    ∀ b < 8, 8 * run.val + b < k → Col (cell φ b) (onRight R cnt s) es.val m (upto es.val.length 8) (8 * run.val + b) 8 r.2.2.2.val)
    _ _ _ _ (by omega) ⟨by omega, hu, hv, hp, hq, fun _ _ h => by omega, fun _ _ h => by omega⟩ ?_ ?_
  · rintro k it it' ⟨u, v, p, q⟩ hk e ⟨k0, lu, lv, lp, lq, cp, cq⟩
    dsimp only at lu lv lp lq cp cq
    simp only [check.ring.columns_loop.body, e, bind_tc_ok]
    refine spec_bind (column_spec w64' L h0 h8 es s cnt hl he M k hM (by omega) u v lu lv) ?_
    rintro ⟨here, u1, v1⟩ ⟨eh, lu1, lv1, cu, cv⟩
    have h8' : here.val ≤ 8 := eh ▸ here_le (by omega)
    have b1 : m * here.val ≤ 8 * m := by nlinarith
    have past : ∀ j, here.val ≤ j → es.val.length ≤ j * upto es.val.length 8 + k.val := fun j hj =>
      Nat.not_lt.1 fun c => absurd ((lt_here (by omega) (by omega)).2 c) (by omega)
    refine spec_bind (mul_ok w64' M here (by rw [hM]; omega)) fun i1 f1 => ?_
    rw [hM] at f1
    refine spec_bind (from_lend u1 i1 (by omega)) ?_
    rintro ⟨s0, back⟩ ⟨l0, hb⟩
    refine spec_bind (zero_spec L) fun a ha => spec_bind (fill_spec s0 a (poly_clone L a)) fun s1 e1' => ?_
    refine spec_bind (mul_ok w64' M here (by rw [hM]; omega)) fun i2 f2 => ?_
    rw [hM] at f2
    refine spec_bind (from_lend v1 i2 (by omega)) ?_
    rintro ⟨s2, back'⟩ ⟨l2, hb'⟩
    refine spec_bind (zero_spec L) fun a' ha' => spec_bind (fill_spec s2 a' (poly_clone L a')) fun s3 e3' => ?_
    have l1 : s1.val.length = 8 * m - m * here.val := by rw [e1', List.length_replicate]; omega
    have l3 : s3.val.length = 8 * m - m * here.val := by rw [e3', List.length_replicate]; omega
    have lx : (back s1).val.length = 8 * m := by rw [hb, len_setSlice _ _ _ (by omega), lu1]
    have ly : (back' s3).val.length = 8 * m := by rw [hb', len_setSlice _ _ _ (by omega), lv1]
    have cx := cu.fill past (t := s1.val) (l' := (back s1).val) (by omega) (by rw [← f1]; exact hb s1) fun i j => by
      rw [e1']; exact rd_replicate (φ := cell φ i) _ (ha i) j
    have cy := cv.fill past (t := s3.val) (l' := (back' s3).val) (by omega) (by rw [← f2]; exact hb' s3) fun i j => by
      rw [e3']; exact rd_replicate (φ := cell φ i) _ (ha' i) j
    refine spec_bind (put_all_spec (φ := φ) p k (back s1) (by omega)) fun p1 ⟨lp1, gp⟩ => ?_
    refine spec_bind (put_all_spec (φ := φ) q k (back' s3) (by omega)) fun q1 ⟨lq1, gq⟩ => ?_
    exact (spec_ok _).2 ⟨_, rfl, by omega, lx, ly, lp1.trans lp, lq1.trans lq, cx.lanes k0 (by omega) cp gp, cy.lanes k0 (by omega) cq gq⟩
  · rintro it it' ⟨u, v, p, q⟩ e ⟨-, lu, lv, lp, lq, cp, cq⟩
    simp only [check.ring.columns_loop.body, e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, lu, lv, lp, lq, fun b hb h => ⟨cp b hb (by omega), cq b hb (by omega)⟩⟩

/-- The weight of entry j, and whether all products at place i are squares. -/
def weightAt (ω : ℕ → R) (es : List check.Entry) (j : ℕ) : R := rd (fun e : check.Entry => ω e.weight.val) es j
def Squares (es : List check.Entry) (size i K : ℕ) : Prop := ∀ k < K, ∀ e, At es (k * size + i) e → e.left = e.right

omit L in
theorem weigh_place_spec (es : Slice check.Entry) (ws : Slice (Poly W)) (hl : es.val.length < 2 ^ 40)
    (he : ∀ e ∈ es.val, e.weight.val < ws.val.length) (i : Usize) (hi : i.val < upto es.val.length 8) (t : Slice (Eight W)) (ht : t.val.length = 8) :
    check.ring.weigh_place I es ws i t ⦃ b r => r.val.length = 8 ∧ (b = true → Squares es.val (upto es.val.length 8) i.val 8) ∧
      ∀ l < 8, ∀ k < 8, rd (ev (cell φ l) x) r.val k = if l = i.val % 8 ∧ k * upto es.val.length 8 + i.val < es.val.length then
        weightAt (rd (ev φ x) ws.val) es.val (k * upto es.val.length 8 + i.val) else rd (ev (cell φ l) x) t.val k ⦄ := by
  have sz := upto_le es.val.length (b := 8) (by norm_num)
  have hN : 0 < es.val.length := by omega
  unfold check.ring.weigh_place
  refine spec_bind (ceil_ok _ 8#usize (by simp)) fun size e1 => ?_
  have e1 : size.val = upto es.val.length 8 := by simpa [upto] using e1
  refine spec_bind (sub_ok _ i (by simp; omega)) fun i3 e3 => spec_bind (ceil_ok i3 size (by omega)) fun here e4 => ?_
  have e4 : here.val = upto (es.val.length - i.val) (upto es.val.length 8) := by rw [e4, e3, e1]; simp [upto]
  have h8' : here.val ≤ 8 := e4 ▸ here_le hN
  have iff (k : ℕ) : k < here.val ↔ k * upto es.val.length 8 + i.val < es.val.length := e4 ▸ lt_here (by omega) (by omega)
  unfold check.ring.weigh_place_loop
  refine index_loop _ (fun K (r : Slice (Eight W) × Bool) => r.1.val.length = 8 ∧ (r.2 = true → Squares es.val (upto es.val.length 8) i.val K) ∧
      ∀ l < 8, ∀ k < 8, rd (ev (cell φ l) x) r.1.val k = if l = i.val % 8 ∧ k < K then
        weightAt (rd (ev φ x) ws.val) es.val (k * upto es.val.length 8 + i.val) else rd (ev (cell φ l) x) t.val k) _ _ _ _ (by simp)
    ⟨ht, fun _ _ h => by simp at h, by simp⟩ ?_ ?_
  · rintro k it it' ⟨r, sq⟩ hk e ⟨lr, g1, g2⟩
    dsimp only at lr g1 g2
    simp only [check.ring.weigh_place_loop.body, e, bind_tc_ok, program.Wire.Insts.CoreCmpPartialEqWire.eq]
    have lt := (iff k.val).1 hk
    refine spec_bind (mul_ok w64' k size (by rw [e1]; omega)) fun i1 f1 => spec_bind (add_ok w64' i1 i (by rw [f1, e1]; omega)) fun i2 f2 => ?_
    refine spec_bind (slice_at es i2 (by rw [f2, f1, e1]; omega)) fun en hen => ?_
    rw [f2, f1, e1] at hen
    refine spec_bind (slice_lend r k (by omega)) ?_
    rintro ⟨a, back⟩ ⟨ha, hb⟩
    refine spec_bind (slice_at ws en.weight (he en hen.mem)) fun a1 h1 => spec_bind (put_ev (φ := φ) (x := x) a i a1) fun a2 h2 => ?_
    refine (spec_ok _).2 ⟨_, rfl, by rw [hb]; simpa using lr, fun b j hj e' he' => ?_, fun l hl j hj => ?_⟩
    · simp only [Bool.and_eq_true, decide_eq_true_eq] at b
      rcases Nat.lt_succ_iff_lt_or_eq.1 hj with c | rfl
      · exact g1 b.1 j c e' he'
      · obtain rfl : en = e' := Option.some.inj (hen.symm.trans he')
        exact b.2
    · dsimp only
      rw [hb, rd_set]
      by_cases c : j = k.val
      · subst c
        rw [if_pos ⟨rfl, by omega⟩, h2 l hl]
        have := g2 l hl k.val hj
        rw [ha.rd, if_neg (by omega)] at this
        by_cases d : l = i.val % 8
        · rw [if_pos d, if_pos ⟨d, by omega⟩, weightAt, hen.rd, h1.rd]
        · rw [if_neg d, if_neg (fun x => d x.1), this]
      · rw [if_neg (fun x => c x.1), g2 l hl j hj]
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨r, sq⟩ e ⟨lr, g1, g2⟩
    simp only [check.ring.weigh_place_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lr, fun b k _ e' he' => g1 b k ((iff k).2 ?_) e' he', fun l hl k hk => ?_⟩
    · exact (List.getElem?_eq_some_iff.1 he').1
    · rw [g2 l hl k hk]; exact if_congr (by rw [iff]) rfl rfl

theorem weigh_run_spec (es : Slice check.Entry) (ws : Slice (Poly W)) (hl : es.val.length < 2 ^ 40)
    (he : ∀ e ∈ es.val, e.weight.val < ws.val.length) (run : Usize) (hr : 8 * run.val < upto es.val.length 8) (t : Slice (Eight W))
    (ht : t.val.length = 8) : check.ring.weigh_run I es ws run t ⦃ b r => r.val.length = 8 ∧ ∀ l < 8,
      (b = true → 8 * run.val + l < upto es.val.length 8 → Squares es.val (upto es.val.length 8) (8 * run.val + l) 8) ∧
      ∀ k < 8, rd (ev (cell φ l) x) r.val k = if 8 * run.val + l < upto es.val.length 8 then
        weightAt (rd (ev φ x) ws.val) es.val (k * upto es.val.length 8 + (8 * run.val + l)) else 0 ⦄ := by
  have sz := upto_le es.val.length (b := 8) (by norm_num)
  unfold check.ring.weigh_run
  refine spec_bind (zero8 L) fun a ha => spec_bind (fill_spec t a (eights_clone L a)) fun t1 et => ?_
  refine spec_bind (mul_ok w64' 8#usize run (by simp; omega)) fun i e0 => spec_bind (ceil_ok _ 8#usize (by simp)) fun size e1 => ?_
  have e0 : i.val = 8 * run.val := by simpa using e0
  have e1 : size.val = upto es.val.length 8 := by simpa [upto] using e1
  refine spec_bind (add_ok w64' run 1#usize (by simp; omega)) fun i3 e3 => spec_bind (mul_ok w64' 8#usize i3 (by simp at e3 ⊢; omega)) fun i4 e4 => ?_
  refine spec_bind (least_ok size i4) fun stop e5 => ?_
  have e5 : stop.val = min (upto es.val.length 8) (8 * run.val + 8) := by simp at e3 e4; omega
  unfold check.ring.weigh_run_loop
  refine index_loop _ (fun K (r : Slice (Eight W) × Bool) => 8 * run.val ≤ K ∧ r.1.val.length = 8 ∧ ∀ l < 8,
      (r.2 = true → 8 * run.val + l < K → Squares es.val (upto es.val.length 8) (8 * run.val + l) 8) ∧
      ∀ k < 8, rd (ev (cell φ l) x) r.1.val k = if 8 * run.val + l < K then
        weightAt (rd (ev φ x) ws.val) es.val (k * upto es.val.length 8 + (8 * run.val + l)) else 0) _ _ _ _ (by omega)
    ⟨by omega, by rw [et]; simpa using ht, fun l hl => ⟨fun _ h => by omega, fun k _ => ?_⟩⟩ ?_ ?_
  · rw [if_neg (by omega), et]; exact rd_replicate _ (ev_zero (ha l hl)) k
  · rintro j it it' ⟨r, sq⟩ hj e ⟨j0, lr, g⟩
    dsimp only at lr g
    simp only [check.ring.weigh_run_loop.body, e, bind_tc_ok]
    refine spec_bind (weigh_place_spec (φ := φ) (x := x) w64' es ws hl he j (by omega) r lr) ?_
    rintro ⟨b, r'⟩ ⟨lr', g1, g2⟩
    refine (spec_ok _).2 ⟨_, rfl, by omega, lr', fun l hl => ⟨fun b' h => ?_, fun k hk => ?_⟩⟩
    · simp only [Bool.and_eq_true] at b'
      rcases Nat.lt_succ_iff_lt_or_eq.1 h with c | c
      · exact (g l hl).1 b'.1 c
      · rw [c]; exact g1 b'.2
    · dsimp only
      rw [g2 l hl k hk, (g l hl).2 k hk]
      by_cases d : l = j.val % 8
      · have d' : 8 * run.val + l = j.val := by omega
        rw [d', if_neg (Nat.lt_irrefl _), if_pos (Nat.lt_succ_self _)]
        split
        · rfl
        · next c => exact (rd_past (by omega)).symm
      · rw [if_neg (fun x => d x.1)]
        exact if_congr (by omega) rfl rfl
  · rintro it it' ⟨r, sq⟩ e ⟨-, lr, g⟩
    simp only [check.ring.weigh_run_loop.body, e, bind_tc_ok]
    refine (spec_ok _).2 ⟨_, rfl, lr, fun l hl => ⟨fun b h => (g l hl).1 b (by omega), fun k hk => ?_⟩⟩
    rw [(g l hl).2 k hk]; exact if_congr (by omega) rfl rfl

end Refine.SeedEngine.Polys.Ring
