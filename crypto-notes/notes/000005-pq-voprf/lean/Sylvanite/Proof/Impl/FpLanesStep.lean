import Sylvanite.Proof.Impl.FpLanesHead
import Sylvanite.Proof.Impl.FpLanesThree
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

/-- The columns below j - 3 are done and the others are as in t. -/
private def Inv (P a b : L32 L) (q : L32 3#usize) (i : ℕ) (t s : L64 L) (j : ℕ) : Prop :=
  ∀ l < 8, ∀ u, l64 s l u = if u + 3 < j then
    col (l64 t l) (l32 b l) (l32 P l) (l32 a l i) (l32 a l (i + 1)) (l32 a l (i + 2))
      (l32 q l 0) (l32 q l 1) (l32 q l 2) u else l64 t l u

private theorem Inv.le {P a b : L32 L} {q i t s j} {K : ℕ} (h : Inv P a b q i t s j)
    (ht : ∀ l < 8, ∀ u, l64 t l u ≤ K) : ∀ l < 8, ∀ u, j ≤ u → l64 s l u ≤ K := fun l hl u hu => by
  rw [h l hl, if_neg (by omega)]; exact ht l hl u

private theorem Inv.next {P a b : L32 L} {q i} {t s r : L64 L} {j : ℕ} (h : Inv P a b q i t s j)
    (hr : ∀ l < 8, ∀ u, l64 r l u = if j ≤ u + 3 ∧ u < j then
      col (l64 s l) (l32 b l) (l32 P l) (l32 a l i) (l32 a l (i + 1)) (l32 a l (i + 2))
        (l32 q l 0) (l32 q l 1) (l32 q l 2) u else l64 s l u) : Inv P a b q i t r (j + 3) := fun l hl u => by
  rw [hr l hl]
  split_ifs with c1 c2 c2
  · unfold col; rw [h l hl (u + 3), if_neg (by omega)]
  · omega
  · rw [h l hl, if_pos (by omega)]
  · rw [h l hl, if_neg (by omega)]

private theorem shift_p_spec (K : ℕ) (P a b : L32 L) (q : L32 3#usize) (i : ℕ) (t : L64 L) (start : Usize)
    (hL : 3 ≤ L.val) (hs : start.val % 3 = 0) (hs' : start.val ≤ L.val)
    (hP : ∀ l < 8, ∀ u, l32 P l u < 2 ^ 29) (hq : ∀ l < 8, ∀ u, l32 q l u < 2 ^ 29)
    (hz : ∀ l < 8, ∀ u < start.val, l32 b l u = 0) (ht : ∀ l < 8, ∀ u, l64 t l u ≤ K)
    (hK : K + 9 * 2 ^ 58 < 2 ^ 64) :
    fp_lanes.shift_p P t q start ⦃ j r => j.val % 3 = 0 ∧ 3 ≤ j.val ∧ j.val ≤ L.val ∧ Inv P a b q i t r j.val ⦄ := by
  unfold fp_lanes.shift_p fp_lanes.shift_p_loop
  apply loop.spec_decr_nat (fun (s : L64 L × Usize) => L.val - s.2.val)
    (fun s => s.2.val % 3 = 0 ∧ 3 ≤ s.2.val ∧ s.2.val ≤ L.val ∧ Inv P a b q i t s.1 s.2.val)
  · rintro ⟨s, j⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp_lanes.shift_p_loop.body
    split
    · have hj : j.val < start.val := by scalar_tac
      step with lanes_three_p_spec K P s j q h2 (by omega) hP hq (h4.le ht) hK as ⟨r, hr⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      rw [hj1]
      refine h4.next fun l hl u => ?_
      rw [hr l hl]
      split_ifs with c
      · unfold col
        rw [hz l hl (u + 3) (by omega), hz l hl (u + 2) (by omega), hz l hl (u + 1) (by omega)]
        simp
      · rfl
    · simp only [WP.spec_ok]
      exact ⟨h1, h2, h3, h4⟩
  · exact ⟨by simp, by simp, by simpa using hL, fun l _ u => by rw [if_neg (by simp)]⟩

private theorem shift8_spec (K : ℕ) (P a b : L32 L) (q : L32 3#usize) (i : Usize) (t s : L64 L) (j : Usize)
    (hL : L.val % 3 = 0) (hi : i.val + 3 ≤ L.val) (hP : ∀ l < 8, ∀ u, l32 P l u < 2 ^ 29)
    (ha : ∀ l < 8, ∀ u, l32 a l u < 2 ^ 29) (hb : ∀ l < 8, ∀ u, l32 b l u < 2 ^ 30)
    (hq : ∀ l < 8, ∀ u, l32 q l u < 2 ^ 29) (ht : ∀ l < 8, ∀ u, l64 t l u ≤ K)
    (hK : K + 9 * 2 ^ 58 < 2 ^ 64) (h1 : j.val % 3 = 0) (h2 : 3 ≤ j.val) (h3 : j.val ≤ L.val)
    (h4 : Inv P a b q i.val t s j.val) :
    fp_lanes.shift P s a i b q j ⦃ r => Inv P a b q i.val t r L.val ⦄ := by
  unfold fp_lanes.shift fp_lanes.shift_loop
  apply loop.spec_decr_nat (fun (s : L64 L × Usize) => L.val - s.2.val)
    (fun s => s.2.val % 3 = 0 ∧ 3 ≤ s.2.val ∧ s.2.val ≤ L.val ∧ Inv P a b q i.val t s.1 s.2.val)
  · rintro ⟨s, j⟩ ⟨h1, h2, h3, h4⟩
    dsimp only at h1 h2 h3 h4 ⊢
    unfold fp_lanes.shift_loop.body
    split
    · have hj : j.val < L.val := by scalar_tac
      step with lanes_three_spec K P s a b i j q hi h2 (by omega) hP ha hb hq (h4.le ht) hK as ⟨r, hr⟩
      step as ⟨j1, hj1⟩
      refine ⟨by omega, by omega, by omega, ?_, by omega⟩
      rw [hj1]
      exact h4.next hr
    · obtain e : j.val = L.val := by scalar_tac
      simp only [WP.spec_ok]
      exact e ▸ h4
  · exact ⟨h1, h2, h3, h4⟩

private theorem col_le {t b P : ℕ → ℕ} {x y z m n o : ℕ}
    (hP : ∀ u, P u < 2 ^ 29) (hx : x < 2 ^ 29) (hy : y < 2 ^ 29) (hz : z < 2 ^ 29) (hm : m < 2 ^ 29)
    (hn : n < 2 ^ 29) (ho : o < 2 ^ 29) (u : ℕ) :
    col t b P x y z m n o u ≤ t (u + 3) + 3 * 2 ^ 58 + 2 ^ 29 * (b (u + 1) + b (u + 2) + b (u + 3)) := by
  have := Nat.mul_le_mul_right (b (u + 3)) hx.le
  have := Nat.mul_le_mul_right (b (u + 2)) hy.le
  have := Nat.mul_le_mul_right (b (u + 1)) hz.le
  have := Nat.mul_le_mul hm.le (hP (u + 3)).le
  have := Nat.mul_le_mul hn.le (hP (u + 2)).le
  have := Nat.mul_le_mul ho.le (hP (u + 1)).le
  unfold col; omega

private theorem val29_first (c : ℕ) {n : ℕ} (h : 0 < n) : val29 (fun u => if u = 0 then c else 0) n = c := by
  obtain ⟨n, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
  rw [val29_succ']; simp [val29]

private theorem three_lt {m n o : ℕ} (hm : m < 2 ^ 29) (hn : n < 2 ^ 29) (ho : o < 2 ^ 29) :
    m + n * 2 ^ 29 + o * 2 ^ 58 < 2 ^ 87 := by omega

private theorem room {K : ℕ} (h : K + 9 * 2 ^ 58 + 2 ^ 36 < 2 ^ 64) : K + 2 ^ 35 + 9 * 2 ^ 58 < 2 ^ 64 := by omega

private theorem col_carry {t t1 b P : ℕ → ℕ} {c : ℕ} (e : ∀ u, t1 u = t u + if u = 3 then c else 0)
    (x y z m n o u : ℕ) : col t1 b P x y z m n o u = col t b P x y z m n o u + if u = 0 then c else 0 := by
  unfold col; rw [e]
  by_cases d : u = 0
  · rw [if_pos (by omega), if_pos d]; ring
  · rw [if_neg (by omega), if_neg d]; ring

theorem lanes_step_spec {c : fp_lanes.Lanes L} (hc : Lanes.WF c p) (K : ℕ) (t : L64 L) (a b : L32 L)
    (i start : Usize) (hi : i.val + 3 ≤ L.val) (hs : start.val % 3 = 0) (hs' : start.val ≤ L.val)
    (ha : ∀ l < 8, ∀ u, l32 a l u < 2 ^ 29) (hb : ∀ l < 8, ∀ u, l32 b l u < 2 ^ 30)
    (hz : ∀ l < 8, ∀ u < start.val, l32 b l u = 0) (ht : ∀ l < 8, ∀ u, l64 t l u ≤ K)
    (hK : K + 9 * 2 ^ 58 + 2 ^ 36 < 2 ^ 64) :
    fp_lanes.step c t a i b start ⦃ r => ∀ l < 8, (∀ u, l64 r l u ≤ if L.val ≤ u + 1 then 0 else l64 t l (u + 3) +
      (3 * 2 ^ 58 + 2 ^ 35) + 2 ^ 29 * (l32 b l (u + 1) + l32 b l (u + 2) + l32 b l (u + 3))) ∧ ∃ M < 2 ^ 87,
      val29 (l64 r l) L.val * 2 ^ 87 = val29 (l64 t l) L.val
        + (l32 a l i.val + l32 a l (i.val + 1) * 2 ^ 29 + l32 a l (i.val + 2) * 2 ^ 58) * val29 (l32 b l) L.val
        + M * p ⦄ := by
  have hL0 : 0 < L.val := by omega
  have hL3 : 3 ≤ L.val := by omega
  unfold fp_lanes.step
  step with lanes_head_spec hc K t a b i _ hi ha hb ht hK as ⟨t1, q, h1⟩
  have hq : ∀ l < 8, ∀ u, l32 q l u < 2 ^ 29 := fun l hl => (h1 l hl).1
  have ht1 : ∀ l < 8, ∀ u, l64 t1 l u ≤ K + 2 ^ 35 := fun l hl u => by
    obtain ⟨-, c0, c1, c2, hc2, -, -, -, e⟩ := h1 l hl
    have := ht l hl u
    rw [e]; split_ifs <;> omega
  step with shift_p_spec (K + 2 ^ 35) c.p a b q i.val t1 start hL3 hs hs' hc.norm hq hz ht1 (room hK)
    as ⟨j, t2, j1, j2, j3, j4⟩
  step with shift8_spec (K + 2 ^ 35) c.p a b q i t1 t2 j hc.ok.three hi hc.norm ha hb hq ht1 (room hK) j1 j2 j3 j4
    as ⟨t3, h3⟩
  apply WP.spec_mono (lanes_tail_spec c.p t3 a b i q hi hc.norm ha hb hq)
  intro r hr l hl
  obtain ⟨-, c0, c1, c2, hc2, e0, e1, e2, e⟩ := h1 l hl
  have key : ∀ u, l64 r l u = col (l64 t1 l) (l32 b l) (l32 c.p l) (l32 a l i.val) (l32 a l (i.val + 1))
      (l32 a l (i.val + 2)) (l32 q l 0) (l32 q l 1) (l32 q l 2) u := fun u => by
    rw [hr l hl]
    split_ifs with d
    · unfold col; rw [l64_of_le t1 l d]
    · rw [h3 l hl, if_pos (by omega)]
  have key2 : ∀ u, l64 r l u = col (l64 t l) (l32 b l) (l32 c.p l) (l32 a l i.val) (l32 a l (i.val + 1))
      (l32 a l (i.val + 2)) (l32 q l 0) (l32 q l 1) (l32 q l 2) u + if u = 0 then c2 else 0 := fun u => by
    rw [key, col_carry e]
  have s := col_sum (N := L.val) (fun _ => l64_of_le t l) (fun _ => l32_of_le b l) (fun _ => l32_of_le c.p l) e0 e1 e2
  have q0 := hq l hl 0; have q1 := hq l hl 1; have q2 := hq l hl 2
  refine ⟨fun u => ?_, l32 q l 0 + l32 q l 1 * 2 ^ 29 + l32 q l 2 * 2 ^ 58, three_lt q0 q1 q2, ?_⟩
  · have := col_le (t := l64 t l) (b := l32 b l) (hc.norm l hl) (ha l hl i.val) (ha l hl (i.val + 1))
      (ha l hl (i.val + 2)) q0 q1 q2 u
    rw [key2]
    split_ifs with d1 d2 d2
    · omega
    · omega
    · unfold col
      rw [l64_of_le t l (by omega), l32_of_le b l (i := u + 1) d2, l32_of_le b l (i := u + 2) (by omega),
        l32_of_le b l (i := u + 3) (by omega), l32_of_le c.p l (i := u + 1) d2, l32_of_le c.p l (i := u + 2) (by omega),
        l32_of_le c.p l (i := u + 3) (by omega)]
      simp
    · omega
  · rw [val29_congr fun u _ => key2 u, val29_add, val29_first c2 hL0, s, hc.eq l hl]

end Sylvanite.Impl
