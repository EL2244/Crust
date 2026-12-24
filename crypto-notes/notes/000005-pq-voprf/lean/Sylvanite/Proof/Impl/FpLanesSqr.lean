import Sylvanite.Proof.Impl.FpLanesStep
import Sylvanite.Proof.Impl.FpLanesCarry
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

private theorem val29_trunc (a : ℕ → ℕ) {i N : ℕ} (h : i ≤ N) :
    val29 (fun u => if u < i then a u else 0) N = val29 a i := by
  induction N, h using Nat.le_induction with
  | base => exact val29_congr fun u hu => if_pos hu
  | succ n h ih => rw [val29_succ, ih, if_neg (by omega)]; simp

private theorem val29_split {a b : ℕ → ℕ} {i N : ℕ} (h : i + 3 ≤ N)
    (hb : ∀ u, b u = if u < i then 0 else if u < i + 3 then a u else 2 * a u) :
    val29 b N + val29 a i + val29 a (i + 3) = 2 * val29 a N := by
  rw [← val29_trunc a (i := i) (N := N) (by omega), ← val29_trunc a h, ← val29_add, ← val29_add, ← val29_mul]
  refine val29_congr fun u _ => ?_
  rw [hb]; split_ifs <;> omega

private theorem row_idx (a : L32 L) (i : Usize) (hi : i.val < L.val) :
    a.index_usize i ⦃ x => ∀ l : ℕ, (x.val[l]!).val = l32 a l i.val ⦄ := by
  step as ⟨x, hx⟩
  rw [hx, l32, getElem!_pos a.val]

private theorem row_upd (a : L32 L) (i : Usize) (x : Array U32 8#usize) (hi : i.val < L.val) :
    a.update i x ⦃ r => ∀ l u : ℕ, l32 r l u = if u = i.val then (x.val[l]!).val else l32 a l u ⦄ := by
  step as ⟨r, hr⟩
  subst hr
  simp only [l32, Array.set_val_eq]
  rw [get_set' _ _ (by simpa using hi)]; split_ifs <;> rfl

private theorem l64_zero (l u : ℕ) : l64 (Array.repeat L (Array.repeat 8#usize 0#u64)) l u = 0 := by
  by_cases h : u < L.val
  · unfold l64; rw [Array.repeat_val, getElem!_pos (List.replicate _ _) _ (by simpa using h), List.getElem_replicate]
    exact g64_repeat (L := 8#usize) l
  · exact l64_of_le _ _ (by omega)

/-- After s steps, column u has been added to at most (L + 1 - u) / 3 times, and a product of limbs of a has reached it
in the steps s' < s with 6 s' ≤ u + 3 s only. -/
private def Low (L s u x : ℕ) : Prop := x ≤ (L + 1 - u) / 3 * (9 * 2 ^ 58 + 2 ^ 35) ∧
  x ≤ s * (3 * 2 ^ 58 + 2 ^ 35) + min s ((u + 3 * s) / 6 + 1) * (6 * 2 ^ 58)

private theorem Low.le {L s u x : ℕ} (h : Low L s u x) (hL : L ≤ 24) (hs : s ≤ 8) :
    x ≤ (3 * s + 30) * 2 ^ 58 + 8 * 2 ^ 35 := by
  unfold Low at h; omega

private theorem Low.next {L s u x y b : ℕ} (h : Low L s (u + 3) x) (hb : b ≤ if u + 3 < 3 * s then 0 else 3 * 2 ^ 30)
    (hy : y ≤ if L ≤ u + 1 then 0 else x + (3 * 2 ^ 58 + 2 ^ 35) + 2 ^ 29 * b) : Low L (s + 1) u y := by
  unfold Low at *; split_ifs at hb hy <;> omega

theorem lanes_sqr_spec {c : fp_lanes.Lanes L} (hc : Lanes.WF c p) {a : L32 L} {x : ℕ → ZMod p}
    (ha : Rep8 p a x) : fp_lanes.sqr c a ⦃ r => Rep8 p r fun l => x l ^ 2 ⦄ := by
  have h3 := hc.ok.three; have hhi := hc.hi
  have z32 : ∀ l : ℕ, ((Array.repeat 8#usize 0#u32).val[l]!).val = 0 := fun l => g32_repeat (L := 8#usize) l
  have loop (b : L32 L) (hb : ∀ l < 8, ∀ u, l32 b l u = 2 * l32 a l u) :
      fp_lanes.sqr_loop c a (Array.repeat L (Array.repeat 8#usize 0#u64)) b 0#usize ⦃ t => ∀ l < 8,
      (∀ u, l64 t l u ≤ 54 * 2 ^ 58 + 8 * 2 ^ 35) ∧ ∃ M < 2 ^ (29 * L.val),
        val29 (l64 t l) L.val * 2 ^ (29 * L.val) = val29 (l32 a l) L.val * val29 (l32 a l) L.val + M * p ⦄ := by
    unfold fp_lanes.sqr_loop
    apply loop.spec_decr_nat (fun (s : L64 L × L32 L × Usize) => L.val - s.2.2.val)
      (fun s => s.2.2.val % 3 = 0 ∧ s.2.2.val ≤ L.val ∧
        (∀ l < 8, ∀ u, l32 s.2.1 l u = if u < s.2.2.val then 0 else 2 * l32 a l u) ∧
        (∀ l < 8, ∀ u, Low L.val (s.2.2.val / 3) u (l64 s.1 l u)) ∧
        ∀ l < 8, ∃ M < 2 ^ (29 * s.2.2.val), val29 (l64 s.1 l) L.val * 2 ^ (29 * s.2.2.val)
          + val29 (l32 a l) s.2.2.val * val29 (l32 a l) s.2.2.val
          = 2 * val29 (l32 a l) s.2.2.val * val29 (l32 a l) L.val + M * p)
    · rintro ⟨t, b, i⟩ ⟨h1, h2, hb, h4, h5⟩
      dsimp only at h1 h2 hb h4 h5 ⊢
      unfold fp_lanes.sqr_loop.body
      split
      · have hi : i.val < L.val := by scalar_tac
        step with row_idx as ⟨a1, ha1⟩
        step with row_upd as ⟨b1, hb1⟩
        step as ⟨i1, hi1⟩
        step with row_idx as ⟨a2, ha2⟩
        step with row_upd as ⟨b2, hb2⟩
        step as ⟨i2, hi2⟩
        step with row_idx as ⟨a3, ha3⟩
        step with row_upd as ⟨b3, hb3⟩
        have k : ∀ l < 8, ∀ u, l32 b3 l u =
            if u < i.val then 0 else if u < i.val + 3 then l32 a l u else 2 * l32 a l u := by
          intro l hl u
          rw [hb3, hb2, hb1, ha1, ha2, ha3, hb l hl]
          split_ifs <;> first | rfl | omega | (congr 1; omega)
        have kb : ∀ l < 8, ∀ u, l32 b3 l u < 2 ^ 30 := fun l hl u => by
          have := ha.norm l hl u
          rw [k l hl]; split_ifs <;> omega
        have kz : ∀ l < 8, ∀ u < i.val, l32 b3 l u = 0 := fun l hl u hu => by rw [k l hl, if_pos hu]
        step with lanes_step_spec hc (51 * 2 ^ 58 + 8 * 2 ^ 35) t a b3 i i (by omega) h1 h2 ha.norm kb kz
          (fun l hl u => ((h4 l hl u).le hhi (by omega)).trans (by omega)) (by omega) as ⟨t1, ht1⟩
        step with row_upd as ⟨b4, hb4⟩
        step with row_upd as ⟨b5, hb5⟩
        step with row_upd as ⟨b6, hb6⟩
        step as ⟨i', hi'⟩
        have ep : 2 ^ (29 * i'.val) = 2 ^ 87 * 2 ^ (29 * i.val) := by rw [hi']; ring
        refine ⟨by omega, by omega, fun l hl u => ?_, fun l hl u => ?_, fun l hl => ?_, by omega⟩
        · rw [hb6, hb5, hb4, z32, k l hl]
          split_ifs <;> first | rfl | omega
        · rw [show i'.val / 3 = i.val / 3 + 1 by omega]
          refine (h4 l hl (u + 3)).next ?_ ((ht1 l hl).1 u)
          have := kb l hl (u + 1); have := kb l hl (u + 2); have := kb l hl (u + 3)
          split_ifs with d
          · rw [kz l hl _ (by omega), kz l hl _ (by omega), kz l hl _ (by omega)]
          · omega
        · obtain ⟨M, hM, e⟩ := h5 l hl
          obtain ⟨M', hM', e'⟩ := (ht1 l hl).2
          have s := val29_split (N := L.val) (by omega) (k l hl)
          refine ⟨M + M' * 2 ^ (29 * i.val), ?_, ?_⟩
          · rw [ep]; nlinarith [Nat.mul_le_mul_right (2 ^ (29 * i.val)) (show M' + 1 ≤ 2 ^ 87 from hM')]
          · have v : val29 (l32 a l) (i.val + 3) = val29 (l32 a l) i.val + (l32 a l i.val
                + l32 a l (i.val + 1) * 2 ^ 29 + l32 a l (i.val + 2) * 2 ^ 58) * 2 ^ (29 * i.val) := by
              rw [show i.val + 3 = i.val + 2 + 1 from rfl, val29_succ, val29_succ, val29_succ]; ring
            rw [ep, hi']
            rw [v] at s ⊢
            generalize l32 a l i.val + l32 a l (i.val + 1) * 2 ^ 29 + l32 a l (i.val + 2) * 2 ^ 58 = X at *
            generalize 2 ^ (29 * i.val) = B at *
            zify at e e' s ⊢
            linear_combination e + B * e' + X * B * s
      · obtain e' : i.val = L.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [e'] at h4 h5
        intro l hl
        obtain ⟨M, hM, e⟩ := h5 l hl
        exact ⟨fun u => ((h4 l hl u).le hhi (by omega)).trans (by omega), M, hM, by linarith⟩
    · exact ⟨by simp, by simp, fun l hl u => by simpa using hb l hl u, fun l _ u => by simp [Low, l64_zero],
        fun l _ => ⟨0, by simp, by simp [val29, l64_zero]⟩⟩
  unfold fp_lanes.sqr
  step with lanes_twice_spec a ha.norm as ⟨b, hb⟩
  step with loop b hb as ⟨t, ht⟩
  have hp : 0 < p := by have := hc.ok.gt; omega
  have hlt : ∀ l < 8, val29 (l64 t l) L.val < 2 * p := fun l hl => by
    obtain ⟨-, M, hM, e⟩ := ht l hl
    have h1 := Nat.mul_le_mul (ha.lt l hl).le (ha.lt l hl).le
    have h2 := Nat.mul_lt_mul_of_pos_right hM hp
    have h4 := Nat.mul_le_mul_right p hc.ok.lt4
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (29 * L.val)) ?_
    rw [e]; nlinarith
  apply WP.spec_mono (lanes_carry_spec t (fun l hl u => by have := (ht l hl).1 u; omega)
    fun l hl => (hlt l hl).trans_le hc.ok.lt)
  intro r hr
  refine ⟨fun l hl => (hr l hl).1, fun l hl => (hr l hl).2 ▸ hlt l hl, fun l hl => ?_⟩
  obtain ⟨-, M, -, e⟩ := ht l hl
  have := congrArg (Nat.cast : ℕ → ZMod p) e
  push_cast at this
  rw [ha.eq l hl, ZMod.natCast_self, mul_zero, add_zero] at this
  refine hc.ok.cancel (29 * L.val) ?_
  rw [(hr l hl).2, this]; ring

end Sylvanite.Impl
