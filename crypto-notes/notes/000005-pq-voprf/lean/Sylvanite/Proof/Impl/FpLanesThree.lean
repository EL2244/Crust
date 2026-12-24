import Sylvanite.Proof.Impl.FpLanesDefs
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

private theorem getB (a : L32 L) (i l : Usize) (n B : ℕ) (h : ∀ u, l32 a l.val u < B) (hn : i.val = n)
    (hi : i.val < L.val) (hl : l.val < 8) :
    fp_lanes.get32 a i l ⦃ x => x.val = l32 a l.val n ∧ x.val < B ⦄ :=
  WP.spec_mono (get32_spec a i l hi hl) fun _ e => ⟨hn ▸ e, e ▸ h _⟩

private theorem getT (a : L64 L) (i l : Usize) (n : ℕ) (hn : i.val = n) (hi : i.val < L.val) (hl : l.val < 8) :
    fp_lanes.get64 a i l ⦃ x => x.val = l64 a l.val n ⦄ :=
  hn ▸ get64_spec a i l hi hl

private theorem macB (t : U64) (x a : U32) (B : ℕ) (hx : x.val < 2 ^ 29) (ha : a.val < B)
    (h : t.val + 2 ^ 29 * B < 2 ^ 64) :
    fp_lanes.mac t x a ⦃ r => r.val = t.val + x.val * a.val ∧ r.val ≤ t.val + 2 ^ 29 * B ⦄ := by
  unfold fp_lanes.mac
  step with up64 as ⟨i, hi⟩
  step with up64 as ⟨k, hk⟩
  step with mul_spec' i k (2 ^ 29) B (by omega) (by omega) (by omega) as ⟨m, hm, bm⟩
  apply WP.spec_mono (add64 t m (by omega))
  intro r hr
  exact ⟨by rw [hr, hm, hi, hk], by omega⟩

private theorem dot3B (t : U64) (x y z a b c : U32) (B : ℕ) (hx : x.val < 2 ^ 29) (hy : y.val < 2 ^ 29)
    (hz : z.val < 2 ^ 29) (ha : a.val < B) (hb : b.val < B) (hc : c.val < B) (_ : 0 < B)
    (h : t.val + 3 * (2 ^ 29 * B) < 2 ^ 64) :
    fp_lanes.dot3 t x y z a b c ⦃ r => r.val = t.val + x.val * a.val + y.val * b.val + z.val * c.val ∧
      r.val ≤ t.val + 3 * (2 ^ 29 * B) ⦄ := by
  unfold fp_lanes.dot3
  step with macB t x a B hx ha (by omega) as ⟨i, e1, b1⟩
  step with macB i y b B hy hb (by omega) as ⟨k, e2, b2⟩
  apply WP.spec_mono (macB k z c B hz hc (by omega))
  rintro r ⟨e3, b3⟩
  exact ⟨by rw [e3, e2, e1], by omega⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem lanes_three_spec (K : ℕ) (P : L32 L) (t : L64 L) (a b : L32 L) (i j : Usize) (q : L32 3#usize)
    (hi : i.val + 3 ≤ L.val) (h3 : 3 ≤ j.val) (hj : j.val + 3 ≤ L.val) (hP : ∀ l < 8, ∀ u, l32 P l u < 2 ^ 29)
    (ha : ∀ l < 8, ∀ u, l32 a l u < 2 ^ 29) (hb : ∀ l < 8, ∀ u, l32 b l u < 2 ^ 30)
    (hq : ∀ l < 8, ∀ u, l32 q l u < 2 ^ 29) (ht : ∀ l < 8, ∀ u, j.val ≤ u → l64 t l u ≤ K)
    (hK : K + 9 * 2 ^ 58 < 2 ^ 64) :
    fp_lanes.three P t a i b q j ⦃ r => ∀ l < 8, ∀ u, l64 r l u = if j.val ≤ u + 3 ∧ u < j.val then
      col (l64 t l) (l32 b l) (l32 P l) (l32 a l i.val) (l32 a l (i.val + 1)) (l32 a l (i.val + 2))
        (l32 q l 0) (l32 q l 1) (l32 q l 2) u else l64 t l u ⦄ := by
  obtain ⟨k, hk⟩ : ∃ k, j.val = k + 3 := ⟨j.val - 3, by omega⟩
  have hLm : L.val ≤ Usize.max := by scalar_tac
  unfold fp_lanes.three fp_lanes.three_loop
  apply loop.spec_decr_nat (fun (s : L64 L × Usize) => 8 - s.2.val)
    (fun s => s.2.val ≤ 8 ∧ (∀ l, s.2.val ≤ l → ∀ u, l64 s.1 l u = l64 t l u) ∧
      ∀ l < s.2.val, ∀ u, l64 s.1 l u = if j.val ≤ u + 3 ∧ u < j.val then col (l64 t l) (l32 b l) (l32 P l) (l32 a l i.val) (l32 a l (i.val + 1)) (l32 a l (i.val + 2))
        (l32 q l 0) (l32 q l 1) (l32 q l 2) u else l64 t l u)
  · rintro ⟨r, l⟩ ⟨h1, h3', h4⟩
    dsimp only at h1 h3' h4 ⊢
    unfold fp_lanes.three_loop.body
    split
    · have hl : l.val < 8 := by scalar_tac
      step with getB a i l (i.val) _ (ha l.val hl) (by omega) (by omega) hl as ⟨x, ex, bx⟩
      step as ⟨i1, ei1⟩
      step with getB a i1 l (i.val + 1) _ (ha l.val hl) (by omega) (by omega) hl as ⟨y, ey, bly⟩
      step as ⟨i2, ei2⟩
      step with getB a i2 l (i.val + 2) _ (ha l.val hl) (by omega) (by omega) hl as ⟨z, ez, bz⟩
      step with getB q 0#usize l (0) _ (hq l.val hl) (by simp) (by simp) hl as ⟨m, em, bm⟩
      step with getB q 1#usize l (1) _ (hq l.val hl) (by simp) (by simp) hl as ⟨n, en, bn⟩
      step with getB q 2#usize l (2) _ (hq l.val hl) (by simp) (by simp) hl as ⟨o, eo, bo⟩
      step as ⟨j2, ej2⟩
      step with getB b j2 l (k + 1) _ (hb l.val hl) (by omega) (by omega) hl as ⟨b0, eb0, bb0⟩
      step as ⟨j1, ej1⟩
      step with getB b j1 l (k + 2) _ (hb l.val hl) (by omega) (by omega) hl as ⟨b1, eb1, bb1⟩
      step with getB b j l (k + 3) _ (hb l.val hl) (by omega) (by omega) hl as ⟨b2, eb2, bb2⟩
      step as ⟨j4, ej4⟩
      step with getB b j4 l (k + 4) _ (hb l.val hl) (by omega) (by omega) hl as ⟨b3, eb3, bb3⟩
      step as ⟨j5, ej5⟩
      step with getB b j5 l (k + 5) _ (hb l.val hl) (by omega) (by omega) hl as ⟨b4, eb4, bb4⟩
      step with getB P j2 l (k + 1) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p0, ep0, bp0⟩
      step with getB P j1 l (k + 2) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p1, ep1, bp1⟩
      step with getB P j l (k + 3) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p2, ep2, bp2⟩
      step with getB P j4 l (k + 4) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p3, ep3, bp3⟩
      step with getB P j5 l (k + 5) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p4, ep4, bp4⟩
      step with getT r j l (k + 3) (by omega) (by omega) hl as ⟨ta, eta⟩
      rw [h3' l.val le_rfl] at eta
      have bta : ta.val ≤ K := eta ▸ ht l.val hl _ (by omega)
      step as ⟨tb, etb⟩
      subst etb
      step with dot3B tb x y z b2 b1 b0 (2 ^ 30) bx bly bz bb2 bb1 bb0 (by omega) (by omega) as ⟨u0, eu0, bu0⟩
      step with dot3B u0 m n o p2 p1 p0 (2 ^ 29) bm bn bo bp2 bp1 bp0 (by omega) (by omega) as ⟨u, eu, bu⟩
      step with getT r j4 l (k + 4) (by omega) (by omega) hl as ⟨tc, etc⟩
      rw [h3' l.val le_rfl] at etc
      have btc : tc.val ≤ K := etc ▸ ht l.val hl _ (by omega)
      step with dot3B tc x y z b3 b2 b1 (2 ^ 30) bx bly bz bb3 bb2 bb1 (by omega) (by omega) as ⟨v0, ev0, bv0⟩
      step with dot3B v0 m n o p3 p2 p1 (2 ^ 29) bm bn bo bp3 bp2 bp1 (by omega) (by omega) as ⟨v, ev, bv⟩
      step with getT r j5 l (k + 5) (by omega) (by omega) hl as ⟨td, etd⟩
      rw [h3' l.val le_rfl] at etd
      have btd : td.val ≤ K := etd ▸ ht l.val hl _ (by omega)
      step with dot3B td x y z b4 b3 b2 (2 ^ 30) bx bly bz bb4 bb3 bb2 (by omega) (by omega) as ⟨w0, ew0, bw0⟩
      step with dot3B w0 m n o p4 p3 p2 (2 ^ 29) bm bn bo bp4 bp3 bp2 (by omega) (by omega) as ⟨w, ew, bw⟩
      step as ⟨j3, ej3⟩
      step with set64_spec r j3 l u (by omega) hl as ⟨t1, et1⟩
      step with set64_spec t1 j2 l v (by omega) hl as ⟨t2, et2⟩
      step with set64_spec t2 j1 l w (by omega) hl as ⟨t3, et3⟩
      step as ⟨l1, el1⟩
      refine ⟨by omega, fun l' hl' u' => ?_, fun l' hl' u' => ?_, by omega⟩
      · rw [et3, if_neg (by omega), et2, if_neg (by omega), et1, if_neg (by omega)]
        exact h3' l' (by omega) u'
      · by_cases c : l' = l.val
        · subst c
          rw [et3, et2, et1]
          by_cases c2 : u' = k + 2
          · subst c2
            rw [if_pos (by omega), if_pos (by omega)]
            simp only [col, eu, ev, ew, eu0, ev0, ew0, eta, etc, etd, ex, ey, ez, em, en, eo, eb0, eb1, eb2, eb3, eb4, ep0, ep1, ep2, ep3, ep4, Nat.add_assoc, Nat.reduceAdd]; ring
          by_cases c1 : u' = k + 1
          · subst c1
            rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
            simp only [col, eu, ev, ew, eu0, ev0, ew0, eta, etc, etd, ex, ey, ez, em, en, eo, eb0, eb1, eb2, eb3, eb4, ep0, ep1, ep2, ep3, ep4, Nat.add_assoc, Nat.reduceAdd]; ring
          by_cases c0 : u' = k
          · subst c0
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
            simp only [col, eu, ev, ew, eu0, ev0, ew0, eta, etc, etd, ex, ey, ez, em, en, eo, eb0, eb1, eb2, eb3, eb4, ep0, ep1, ep2, ep3, ep4, Nat.add_assoc, Nat.reduceAdd]; ring
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            exact h3' _ le_rfl u'
        · rw [et3, if_neg (by omega), et2, if_neg (by omega), et1, if_neg (by omega)]
          exact h4 l' (by omega) u'
    · have e : l.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      exact e ▸ h4
  · exact ⟨by simp, fun _ _ _ => rfl, fun l hl => by simp at hl⟩

set_option linter.unusedSimpArgs false in
set_option maxHeartbeats 1000000 in
theorem lanes_three_p_spec (K : ℕ) (P : L32 L) (t : L64 L) (j : Usize) (q : L32 3#usize)
    (h3 : 3 ≤ j.val) (hj : j.val + 3 ≤ L.val) (hP : ∀ l < 8, ∀ u, l32 P l u < 2 ^ 29)
    (hq : ∀ l < 8, ∀ u, l32 q l u < 2 ^ 29) (ht : ∀ l < 8, ∀ u, j.val ≤ u → l64 t l u ≤ K)
    (hK : K + 9 * 2 ^ 58 < 2 ^ 64) :
    fp_lanes.three_p P t q j ⦃ r => ∀ l < 8, ∀ u, l64 r l u = if j.val ≤ u + 3 ∧ u < j.val then
      col (l64 t l) (fun _ => 0) (l32 P l) 0 0 0 (l32 q l 0) (l32 q l 1) (l32 q l 2) u else l64 t l u ⦄ := by
  obtain ⟨k, hk⟩ : ∃ k, j.val = k + 3 := ⟨j.val - 3, by omega⟩
  have hLm : L.val ≤ Usize.max := by scalar_tac
  unfold fp_lanes.three_p fp_lanes.three_p_loop
  apply loop.spec_decr_nat (fun (s : L64 L × Usize) => 8 - s.2.val)
    (fun s => s.2.val ≤ 8 ∧ (∀ l, s.2.val ≤ l → ∀ u, l64 s.1 l u = l64 t l u) ∧
      ∀ l < s.2.val, ∀ u, l64 s.1 l u = if j.val ≤ u + 3 ∧ u < j.val then col (l64 t l) (fun _ => 0) (l32 P l) 0 0 0 (l32 q l 0) (l32 q l 1) (l32 q l 2) u else l64 t l u)
  · rintro ⟨r, l⟩ ⟨h1, h3', h4⟩
    dsimp only at h1 h3' h4 ⊢
    unfold fp_lanes.three_p_loop.body
    split
    · have hl : l.val < 8 := by scalar_tac
      step with getB q 0#usize l (0) _ (hq l.val hl) (by simp) (by simp) hl as ⟨m, em, bm⟩
      step with getB q 1#usize l (1) _ (hq l.val hl) (by simp) (by simp) hl as ⟨n, en, bn⟩
      step with getB q 2#usize l (2) _ (hq l.val hl) (by simp) (by simp) hl as ⟨o, eo, bo⟩
      step as ⟨j2, ej2⟩
      step with getB P j2 l (k + 1) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p0, ep0, bp0⟩
      step as ⟨j1, ej1⟩
      step with getB P j1 l (k + 2) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p1, ep1, bp1⟩
      step with getB P j l (k + 3) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p2, ep2, bp2⟩
      step as ⟨j4, ej4⟩
      step with getB P j4 l (k + 4) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p3, ep3, bp3⟩
      step as ⟨j5, ej5⟩
      step with getB P j5 l (k + 5) _ (hP l.val hl) (by omega) (by omega) hl as ⟨p4, ep4, bp4⟩
      step with getT r j l (k + 3) (by omega) (by omega) hl as ⟨ta, eta⟩
      rw [h3' l.val le_rfl] at eta
      have bta : ta.val ≤ K := eta ▸ ht l.val hl _ (by omega)
      step as ⟨tb, etb⟩
      subst etb
      step with dot3B tb m n o p2 p1 p0 (2 ^ 29) bm bn bo bp2 bp1 bp0 (by omega) (by omega) as ⟨u, eu, bu⟩
      step with getT r j4 l (k + 4) (by omega) (by omega) hl as ⟨tc, etc⟩
      rw [h3' l.val le_rfl] at etc
      have btc : tc.val ≤ K := etc ▸ ht l.val hl _ (by omega)
      step with dot3B tc m n o p3 p2 p1 (2 ^ 29) bm bn bo bp3 bp2 bp1 (by omega) (by omega) as ⟨v, ev, bv⟩
      step with getT r j5 l (k + 5) (by omega) (by omega) hl as ⟨td, etd⟩
      rw [h3' l.val le_rfl] at etd
      have btd : td.val ≤ K := etd ▸ ht l.val hl _ (by omega)
      step with dot3B td m n o p4 p3 p2 (2 ^ 29) bm bn bo bp4 bp3 bp2 (by omega) (by omega) as ⟨w, ew, bw⟩
      step as ⟨j3, ej3⟩
      step with set64_spec r j3 l u (by omega) hl as ⟨t1, et1⟩
      step with set64_spec t1 j2 l v (by omega) hl as ⟨t2, et2⟩
      step with set64_spec t2 j1 l w (by omega) hl as ⟨t3, et3⟩
      step as ⟨l1, el1⟩
      refine ⟨by omega, fun l' hl' u' => ?_, fun l' hl' u' => ?_, by omega⟩
      · rw [et3, if_neg (by omega), et2, if_neg (by omega), et1, if_neg (by omega)]
        exact h3' l' (by omega) u'
      · by_cases c : l' = l.val
        · subst c
          rw [et3, et2, et1]
          by_cases c2 : u' = k + 2
          · subst c2
            rw [if_pos (by omega), if_pos (by omega)]
            simp only [col, eu, ev, ew, eta, etc, etd, em, en, eo, ep0, ep1, ep2, ep3, ep4, Nat.add_assoc, Nat.reduceAdd]; ring
          by_cases c1 : u' = k + 1
          · subst c1
            rw [if_neg (by omega), if_pos (by omega), if_pos (by omega)]
            simp only [col, eu, ev, ew, eta, etc, etd, em, en, eo, ep0, ep1, ep2, ep3, ep4, Nat.add_assoc, Nat.reduceAdd]; ring
          by_cases c0 : u' = k
          · subst c0
            rw [if_neg (by omega), if_neg (by omega), if_pos (by omega), if_pos (by omega)]
            simp only [col, eu, ev, ew, eta, etc, etd, em, en, eo, ep0, ep1, ep2, ep3, ep4, Nat.add_assoc, Nat.reduceAdd]; ring
          · rw [if_neg (by omega), if_neg (by omega), if_neg (by omega), if_neg (by omega)]
            exact h3' _ le_rfl u'
        · rw [et3, if_neg (by omega), et2, if_neg (by omega), et1, if_neg (by omega)]
          exact h4 l' (by omega) u'
    · have e : l.val = 8 := by scalar_tac
      simp only [WP.spec_ok]
      exact e ▸ h4
  · exact ⟨by simp, fun _ _ _ => rfl, fun l hl => by simp at hl⟩

end Sylvanite.Impl
