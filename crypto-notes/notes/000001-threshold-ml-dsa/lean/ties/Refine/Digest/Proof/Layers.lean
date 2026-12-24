import Digest.Proof.Transform
import Refine.Digest.Proof.Scalar

/-! # The butterflies and the layers of the two transforms -/

namespace Refine.Digest

open Aeneas Aeneas.Std Aeneas.Std.WP aggregate_digest _root_.Digest _root_.Digest.Transform
open Fips204.Ntt (lens mem_lens brv)

/-- The root of order 512 modulo P. -/
def ψ : ZMod P := 45853124780990
theorem ψ_pow : ψ ^ 256 = -1 := by decide +kernel

/-- The table holds ψ to the power BitRev8(m). -/
theorem zetas_val : ∀ m < 256, ring.ZETAS.val[m]!.val = 45853124780990 ^ brv m % 69201603452929 := by
  unfold ring.ZETAS; decide +kernel
theorem zetas_cast (m : ℕ) (h : m < 256) : (ring.ZETAS.val[m]!.val : ZMod P) = zeta ψ m := by
  rw [zetas_val m h, ← P_val, ZMod.natCast_mod, Nat.cast_pow]; rfl
theorem zetas_range (m : ℕ) (h : m < 256) : 0 < ring.ZETAS.val[m]!.val ∧ ring.ZETAS.val[m]!.val < P := by
  rw [zetas_val m h, P_val]; revert m; decide +kernel

theorem ntt_inner (len start e : Usize) (z : U64) (hz : z.val < P) (w : Words256) (hr : Reduced w) (hl : 1 ≤ len.val) (he : e.val = start.val + len.val)
    (hb : start.val + 2 * len.val ≤ 256) : ring.ntt_loop0_loop0_loop0 { start := start, «end» := e } w len z ⦃ w' => Reduced w' ∧
      ∀ y < 256, fv w' y = if start.val ≤ y ∧ y < e.val then fv w y + z.val * fv w (y + len.val) else
        if e.val ≤ y ∧ y < e.val + len.val then fv w (y - len.val) - z.val * fv w y else fv w y ⦄ := by
  unfold ring.ntt_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun x => e.val - x.1.start.val) (fun x => x.1.«end» = e ∧ start.val ≤ x.1.start.val ∧ x.1.start.val ≤ e.val ∧
    Reduced x.2 ∧ ∀ y < 256, fv x.2 y = if start.val ≤ y ∧ y < x.1.start.val then fv w y + z.val * fv w (y + len.val) else
      if e.val ≤ y ∧ y < x.1.start.val + len.val then fv w (y - len.val) - z.val * fv w y else fv w y)
  · rintro ⟨it, a⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    unfold ring.ntt_loop0_loop0_loop0.body
    step as ⟨o, it1, ho, hn⟩
    rw [h0] at ho hn
    split_ifs at ho with c
    · obtain ⟨rfl, hs⟩ := ho
      dsimp only
      have glo := h4 it.start.val (by omega)
      have ghi := h4 (it.start.val + len.val) (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at glo ghi
      step as ⟨i, ei⟩
      step with read_spec as ⟨x1, e1⟩
      have b1 : x1.val < P := e1 ▸ h3.at (by omega)
      step as ⟨t, t0, t1⟩
      step with read_spec as ⟨x2, e2⟩
      have b2 : x2.val < P := e2 ▸ h3.at (by omega)
      step as ⟨d, d0, d1⟩
      step as ⟨i4, e4⟩
      step as ⟨w1, ew1⟩
      step with read_spec as ⟨x5, e5⟩
      rw [ew1, set_get a i4 d _ (by scalar_tac), if_neg (by omega), ← e2] at e5
      subst e5
      step as ⟨s, s0, s1⟩
      step as ⟨w2, ew2⟩
      have v1 : (x1.val : ZMod P) = fv w (it.start.val + len.val) := by rw [← ghi, e1, ei]; rfl
      have v2 : (x5.val : ZMod P) = fv w it.start.val := by rw [← glo, e2]; rfl
      have hred : Reduced w2 := by rw [ew2, ew1]; exact (h3.set _ _ (by omega) d0).set _ _ (by omega) s0
      have hval (y : ℕ) : fv w2 y = if y = it.start.val then fv w it.start.val + z.val * fv w (it.start.val + len.val) else
          if y = it.start.val + len.val then fv w it.start.val - z.val * fv w (it.start.val + len.val) else fv a y := by
        rw [ew2, fv_set _ _ _ _ (by omega), ew1, fv_set _ _ _ _ (by omega), s1, d1, t1, v1, v2, e4]
      refine ⟨hn, by omega, by omega, hred, fun y hy => ?_, by omega⟩
      rw [hval y, h4 y hy, hs]
      by_cases c1 : y = it.start.val
      · subst c1; simp only [if_true]; rw [if_pos (by omega)]
      by_cases c2 : y = it.start.val + len.val
      · subst c2; rw [if_neg c1, if_pos rfl, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
      rw [if_neg c1, if_neg c2]
      split_ifs <;> first | rfl | omega
    · obtain ⟨rfl, _⟩ := ho
      simp only [spec_ok]
      have : it.start.val = e.val := by omega
      exact ⟨h3, fun y hy => by rw [h4 y hy, this]⟩
  · exact ⟨rfl, le_rfl, by simp only; omega, hr, fun y _ => by simp only; rw [if_neg (by omega), if_neg (by omega)]⟩

theorem intt_inner (len start e : Usize) (z : U64) (hz : z.val < P) (w : Words256) (hr : Reduced w) (hl : 1 ≤ len.val) (he : e.val = start.val + len.val)
    (hb : start.val + 2 * len.val ≤ 256) : ring.intt_loop0_loop0_loop0 { start := start, «end» := e } w len z ⦃ w' => Reduced w' ∧
      ∀ y < 256, fv w' y = if start.val ≤ y ∧ y < e.val then fv w y + fv w (y + len.val) else
        if e.val ≤ y ∧ y < e.val + len.val then z.val * (fv w (y - len.val) - fv w y) else fv w y ⦄ := by
  unfold ring.intt_loop0_loop0_loop0
  apply loop.spec_decr_nat (fun x => e.val - x.1.start.val) (fun x => x.1.«end» = e ∧ start.val ≤ x.1.start.val ∧ x.1.start.val ≤ e.val ∧
    Reduced x.2 ∧ ∀ y < 256, fv x.2 y = if start.val ≤ y ∧ y < x.1.start.val then fv w y + fv w (y + len.val) else
      if e.val ≤ y ∧ y < x.1.start.val + len.val then z.val * (fv w (y - len.val) - fv w y) else fv w y)
  · rintro ⟨it, a⟩ ⟨h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    unfold ring.intt_loop0_loop0_loop0.body
    step as ⟨o, it1, ho, hn⟩
    rw [h0] at ho hn
    split_ifs at ho with c
    · obtain ⟨rfl, hs⟩ := ho
      dsimp only
      have glo := h4 it.start.val (by omega)
      have ghi := h4 (it.start.val + len.val) (by omega)
      rw [if_neg (by omega), if_neg (by omega)] at glo ghi
      step with read_spec as ⟨x2, e2⟩
      have b2 : x2.val < P := e2 ▸ h3.at (by omega)
      step as ⟨i, ei⟩
      step with read_spec as ⟨x1, e1⟩
      have b1 : x1.val < P := e1 ▸ h3.at (by omega)
      step as ⟨s, s0, s1⟩
      step as ⟨w1, ew1⟩
      step as ⟨i3, e3⟩
      step with read_spec as ⟨x5, e5⟩
      rw [ew1, set_get a _ s _ (by scalar_tac), if_neg (by omega), e3, ← ei, ← e1] at e5
      subst e5
      step as ⟨d, d0, d1⟩
      step as ⟨t, t0, t1⟩
      step as ⟨i4, e4⟩
      step as ⟨w2, ew2⟩
      have v1 : (x5.val : ZMod P) = fv w (it.start.val + len.val) := by rw [← ghi, e1, ei]; rfl
      have v2 : (x2.val : ZMod P) = fv w it.start.val := by rw [← glo, e2]; rfl
      have hred : Reduced w2 := by rw [ew2, ew1]; exact (h3.set _ _ (by omega) s0).set _ _ (by omega) t0
      have hval (y : ℕ) : fv w2 y = if y = it.start.val then fv w it.start.val + fv w (it.start.val + len.val) else
          if y = it.start.val + len.val then z.val * (fv w it.start.val - fv w (it.start.val + len.val)) else fv a y := by
        rw [ew2, fv_set _ _ _ _ (by omega), ew1, fv_set _ _ _ _ (by omega), s1, t1, d1, v1, v2, e4]
        split_ifs <;> first | rfl | omega
      refine ⟨hn, by omega, by omega, hred, fun y hy => ?_, by omega⟩
      rw [hval y, h4 y hy, hs]
      by_cases c1 : y = it.start.val
      · subst c1; simp only [if_true]; rw [if_pos (by omega)]
      by_cases c2 : y = it.start.val + len.val
      · subst c2; rw [if_neg c1, if_pos rfl, if_neg (by omega), if_pos (by omega), Nat.add_sub_cancel]
      rw [if_neg c1, if_neg c2]
      split_ifs <;> first | rfl | omega
    · obtain ⟨rfl, _⟩ := ho
      simp only [spec_ok]
      have : it.start.val = e.val := by omega
      exact ⟨h3, fun y hy => by rw [h4 y hy, this]⟩
  · exact ⟨rfl, le_rfl, by simp only; omega, hr, fun y _ => by simp only; rw [if_neg (by omega), if_neg (by omega)]⟩

theorem lens_facts {len : ℕ} (h : len ∈ lens) : 2 * len * (128 / len) = 256 ∧ 256 / len = 2 * (128 / len) ∧ 128 / len ≤ 128 ∧
    1 ≤ 128 / len ∧ 1 ≤ len ∧ len ≤ 128 := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> omega
theorem block_facts {len : ℕ} (h : len ∈ lens) (c : ℕ) (hc : c < 128 / len) : 2 * len * c + 2 * len ≤ 256 ∧
    ∀ y, 2 * len * c ≤ y → y < 2 * len * c + 2 * len → y % (2 * len) = y - 2 * len * c ∧ y / (2 * len) = c := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> exact ⟨by omega, fun y => by omega⟩
theorem half_facts {len : ℕ} (h : len ∈ lens) : 256 / (2 * len) = 128 / len ∧ 2 * len ∈ 256 :: lens ∧
    (len = 1 ∨ len / 2 ∈ lens ∧ 2 * (len / 2) = len ∧ 256 / len = 128 / (len / 2)) := by
  rcases mem_lens h with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;> decide +kernel

theorem ntt_layer (len m : Usize) (w : Words256) (hl : len.val ∈ lens) (hm : m.val + 1 = 128 / len.val) (hr : Reduced w) :
    ring.ntt_loop0_loop0 w m len 0#usize ⦃ r => r.2.val + 1 = 256 / len.val ∧ Reduced r.1 ∧ ∀ y < 256, fv r.1 y = fwd ψ len.val (fv w) y ⦄ := by
  unfold ring.ntt_loop0_loop0
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := lens_facts hl
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val) (fun x => ∃ c, c ≤ 128 / len.val ∧ x.2.2.val = 2 * len.val * c ∧
    x.2.1.val + 1 = 128 / len.val + c ∧ Reduced x.1 ∧ ∀ y < 256, fv x.1 y = if y < x.2.2.val then fwd ψ len.val (fv w) y else fv w y)
  · rintro ⟨a, k, s⟩ ⟨c, h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    unfold ring.ntt_loop0_loop0.body
    by_cases k' : c < 128 / len.val
    · obtain ⟨hc, hi⟩ := block_facts hl c k'
      have hn : 2 * len.val * (c + 1) = s.val + 2 * len.val := by rw [h1]; ring
      rw [← h1] at hc hi
      rw [if_pos (by scalar_tac)]
      step as ⟨k1, ek⟩
      step with read_spec as ⟨z0, ez⟩
      have hz : (z0.val : ZMod P) = zeta ψ (128 / len.val + c) := by rw [ez, zetas_cast _ (by omega)]; congr 1; omega
      step as ⟨e, ee⟩
      apply spec_bind (ntt_inner len s e _ (ez ▸ (zetas_range _ (by omega)).2) a h3 d4 ee hc)
      rintro a1 ⟨r0, r1⟩
      step as ⟨i1, e1⟩
      step as ⟨s1, es⟩
      refine ⟨⟨c + 1, by omega, by omega, by omega, r0, fun y hy => ?_⟩, by omega⟩
      rw [r1 y hy, hz]
      by_cases c1 : y < s.val
      · rw [if_neg (by omega), if_neg (by omega), h4 y hy, if_pos c1, if_pos (by omega)]
      by_cases c2 : y < s.val + 2 * len.val
      · obtain ⟨g1, g2⟩ := hi y (by omega) c2
        rw [if_pos (show y < s1.val by omega), fwd, g1, g2]
        by_cases c3 : y < s.val + len.val
        · rw [if_pos (by omega), if_pos (by omega), h4 y hy, if_neg c1, h4 (y + len.val) (by omega), if_neg (by omega)]
        · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), h4 y hy, if_neg c1, h4 (y - len.val) (by omega), if_neg (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), h4 y hy, if_neg c1, if_neg (by omega)]
    · have e : c = 128 / len.val := by omega
      rw [e, d0] at h1
      rw [if_neg (by scalar_tac)]
      simp only [spec_ok]
      exact ⟨by omega, h3, fun y hy => by rw [h4 y hy, if_pos (by omega)]⟩
  · exact ⟨0, by omega, by simp, by simp only; omega, hr, fun y _ => by simp⟩

theorem intt_layer (len m : Usize) (w : Words256) (hl : len.val ∈ lens) (hm : m.val = 256 / len.val) (hr : Reduced w) :
    ring.intt_loop0_loop0 w m len 0#usize ⦃ r => r.2.val = 128 / len.val ∧ Reduced r.1 ∧ ∀ y < 256, fv r.1 y = Transform.inv ψ len.val (fv w) y ⦄ := by
  unfold ring.intt_loop0_loop0
  obtain ⟨d0, d1, d2, d3, d4, d5⟩ := lens_facts hl
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val) (fun x => ∃ c, c ≤ 128 / len.val ∧ x.2.2.val = 2 * len.val * c ∧
    x.2.1.val + c = 256 / len.val ∧ Reduced x.1 ∧ ∀ y < 256, fv x.1 y = if y < x.2.2.val then Transform.inv ψ len.val (fv w) y else fv w y)
  · rintro ⟨a, k, s⟩ ⟨c, h0, h1, h2, h3, h4⟩
    simp only at h0 h1 h2 h3 h4 ⊢
    unfold ring.intt_loop0_loop0.body
    by_cases k' : c < 128 / len.val
    · obtain ⟨hc, hi⟩ := block_facts hl c k'
      have hn : 2 * len.val * (c + 1) = s.val + 2 * len.val := by rw [h1]; ring
      rw [← h1] at hc hi
      rw [if_pos (by scalar_tac)]
      step as ⟨k1, ek⟩
      step with read_spec as ⟨z0, ez⟩
      have zp := zetas_range k1.val (by omega)
      rw [← ez] at zp
      step as ⟨p, ep⟩
      step as ⟨z, ez'⟩
      have hz : (z.val : ZMod P) = -zeta ψ (256 / len.val - 1 - c) := by
        have h : z.val + z0.val = P := by omega
        have h0 : ((z.val + z0.val : ℕ) : ZMod P) = 0 := by rw [h, ZMod.natCast_self]
        rw [Nat.cast_add, ez, zetas_cast _ (by omega), show k1.val = 256 / len.val - 1 - c by omega] at h0
        exact eq_neg_of_add_eq_zero_left h0
      step as ⟨e, ee⟩
      apply spec_bind (intt_inner len s e _ (by omega) a h3 d4 ee hc)
      rintro a1 ⟨r0, r1⟩
      step as ⟨i1, e1⟩
      step as ⟨s1, es⟩
      refine ⟨⟨c + 1, by omega, by omega, by omega, r0, fun y hy => ?_⟩, by omega⟩
      rw [r1 y hy, hz]
      by_cases c1 : y < s.val
      · rw [if_neg (by omega), if_neg (by omega), h4 y hy, if_pos c1, if_pos (by omega)]
      by_cases c2 : y < s.val + 2 * len.val
      · obtain ⟨g1, g2⟩ := hi y (by omega) c2
        rw [if_pos (show y < s1.val by omega), Transform.inv, g1, g2]
        by_cases c3 : y < s.val + len.val
        · rw [if_pos (by omega), if_pos (by omega), h4 y hy, if_neg c1, h4 (y + len.val) (by omega), if_neg (by omega)]
        · rw [if_neg (by omega), if_pos (by omega), if_neg (by omega), h4 y hy, if_neg c1, h4 (y - len.val) (by omega), if_neg (by omega)]
      · rw [if_neg (by omega), if_neg (by omega), h4 y hy, if_neg c1, if_neg (by omega)]
    · have e : c = 128 / len.val := by omega
      rw [e, d0] at h1
      rw [if_neg (by scalar_tac)]
      simp only [spec_ok]
      exact ⟨by omega, h3, fun y hy => by rw [h4 y hy, if_pos (by omega)]⟩
  · exact ⟨0, by omega, by simp, by simp only; omega, hr, fun y _ => by simp⟩

theorem ntt_layers (w : Words256) (hr : Reduced w) :
    ring.ntt_loop0 w 0#usize 128#usize ⦃ r => Reduced r ∧ ∀ i : Fin 256, fv r i = blockEval ψ 256 (fv w) i ⦄ := by
  unfold ring.ntt_loop0
  apply loop.spec_decr_nat (fun x => x.2.2.val) (fun x => Reduced x.1 ∧
    ((x.2.2.val ∈ lens ∧ x.2.1.val + 1 = 128 / x.2.2.val ∧ ∀ i : Fin 256, blockEval ψ (2 * x.2.2.val) (fv x.1) i = blockEval ψ 256 (fv w) i) ∨
    (x.2.2.val = 0 ∧ ∀ i : Fin 256, fv x.1 i = blockEval ψ 256 (fv w) i)))
  · rintro ⟨b, k, len⟩ ⟨h2, h⟩
    simp only at h h2 ⊢
    unfold ring.ntt_loop0.body
    rcases h with ⟨h0, h1, h3⟩ | ⟨h0, h1⟩
    · obtain ⟨_, _, _, _, hp, _⟩ := lens_facts h0
      obtain ⟨_, _, d2⟩ := half_facts h0
      rw [if_pos (by scalar_tac)]
      apply spec_bind (ntt_layer len k b h0 h1 h2)
      rintro ⟨b1, k1⟩ ⟨r0, r2, r1⟩
      simp only [Std.uncurry_apply_pair] at r0 r1 r2 ⊢
      step as ⟨len1, e1⟩
      have hv (i : Fin 256) : blockEval ψ len.val (fv b1) i = blockEval ψ 256 (fv w) i := by
        rw [blockEval_congr (List.mem_cons_of_mem _ h0) r1 i.isLt, blockEval_fwd ψ_pow h0 _ i.isLt, h3]
      refine ⟨r2, ?_, by omega⟩
      rw [e1]
      rcases d2 with e | ⟨g0, g1, g2⟩
      · exact Or.inr ⟨by omega, fun i => by rw [← hv i, e, blockEval_one]⟩
      · exact Or.inl ⟨g0, by omega, fun i => by rw [g1, hv]⟩
    · rw [if_neg (by scalar_tac)]
      simp only [spec_ok]; exact ⟨h2, h1⟩
  · exact ⟨hr, Or.inl ⟨by simp [lens], by simp, fun i => rfl⟩⟩

theorem intt_layers (w : Words256) (hr : Reduced w) :
    ring.intt_loop0 w 256#usize 1#usize ⦃ r => Reduced r ∧ ∀ i : Fin 256, blockEval ψ 256 (fv r) i = 256 * fv w i ⦄ := by
  unfold ring.intt_loop0
  apply loop.spec_decr_nat (fun x => 256 - x.2.2.val) (fun x => x.2.2.val ∈ 256 :: lens ∧ x.2.1.val = 256 / x.2.2.val ∧ Reduced x.1 ∧
      ∀ i : Fin 256, blockEval ψ x.2.2.val (fv x.1) i = x.2.2.val * fv w i)
  · rintro ⟨b, k, len⟩ ⟨h0, h1, h2, h3⟩
    simp only at h0 h1 h2 h3 ⊢
    unfold ring.intt_loop0.body
    rcases List.mem_cons.1 h0 with e | h0
    · rw [if_neg (by scalar_tac)]
      simp only [spec_ok]
      exact ⟨h2, fun i => by have := h3 i; rw [e] at this; exact this⟩
    · obtain ⟨_, _, _, _, hp, hq⟩ := lens_facts h0
      obtain ⟨d0, d1, _⟩ := half_facts h0
      rw [if_pos (by scalar_tac)]
      apply spec_bind (intt_layer len k b h0 h1 h2)
      rintro ⟨b1, k1⟩ ⟨r0, r2, r1⟩
      simp only [Std.uncurry_apply_pair] at r0 r1 r2 ⊢
      step as ⟨len1, e1⟩
      have e1' : len1.val = 2 * len.val := by omega
      rw [e1']
      refine ⟨d1, by omega, r2, fun i => ?_, by omega⟩
      rw [blockEval_congr d1 r1 i.isLt, blockEval_inv ψ_pow h0 _ i.isLt, h3]; push_cast; ring
  · exact ⟨by simp [lens], by simp, hr, fun i => by simp [blockEval_one]⟩

end Refine.Digest
