import Sylvanite.Proof.Impl.FpLanesStep
import Sylvanite.Proof.Impl.FpLanesCarry
open Aeneas Aeneas.Std sylvanite_core

namespace Sylvanite.Impl
variable {L : Usize} {p : ℕ}

private theorem lm_zero (l u : ℕ) : l64 (Array.repeat L (Array.repeat 8#usize 0#u64)) l u = 0 := by
  by_cases h : u < L.val
  · unfold l64
    rw [Array.repeat_val, getElem!_pos (List.replicate _ _) u (by simpa using h), List.getElem_replicate]
    exact g64_repeat (L := 8#usize) l
  · exact l64_of_le _ _ (by omega)

theorem lanes_mul_spec {c : fp_lanes.Lanes L} (hc : Lanes.WF c p) {a b : L32 L} {x y : ℕ → ZMod p}
    (ha : Rep8 p a x) (hb : Rep8 p b y) : fp_lanes.mul c a b ⦃ r => Rep8 p r fun l => x l * y l ⦄ := by
  have h3 := hc.ok.three; have hhi := hc.hi
  have loop : fp_lanes.mul_loop c a b (Array.repeat L (Array.repeat 8#usize 0#u64)) 0#usize ⦃ t => ∀ l < 8,
      (∀ u, l64 t l u ≤ 8 * (6 * 2 ^ 58 + 2 ^ 35)) ∧ ∃ M < 2 ^ (29 * L.val),
        val29 (l64 t l) L.val * 2 ^ (29 * L.val) = val29 (l32 a l) L.val * val29 (l32 b l) L.val + M * p ⦄ := by
    unfold fp_lanes.mul_loop
    apply loop.spec_decr_nat (fun (s : L64 L × Usize) => L.val - s.2.val)
      (fun s => s.2.val % 3 = 0 ∧ s.2.val ≤ L.val ∧ ∀ l < 8,
        (∀ u, l64 s.1 l u ≤ s.2.val / 3 * (6 * 2 ^ 58 + 2 ^ 35)) ∧ ∃ M < 2 ^ (29 * s.2.val),
          val29 (l64 s.1 l) L.val * 2 ^ (29 * s.2.val) = val29 (l32 a l) s.2.val * val29 (l32 b l) L.val + M * p)
    · rintro ⟨t, i⟩ ⟨h1, h2, h4⟩
      dsimp only at h1 h2 h4 ⊢
      unfold fp_lanes.mul_loop.body
      split
      · have hi : i.val < L.val := by scalar_tac
        step with lanes_step_spec hc _ t a b i 0#usize (by omega) (by simp) (by simp) ha.norm
          (fun l hl u => (hb.norm l hl u).trans (by norm_num)) (fun l _ u hu => by simp at hu)
          (fun l hl => (h4 l hl).1) (by omega) as ⟨t', ht'⟩
        step as ⟨i', hi'⟩
        have ep : 2 ^ (29 * i'.val) = 2 ^ 87 * 2 ^ (29 * i.val) := by rw [hi']; ring
        refine ⟨by omega, by omega, fun l hl => ?_, by omega⟩
        obtain ⟨k0, M, hM, e⟩ := h4 l hl
        obtain ⟨k, M', hM', e'⟩ := ht' l hl
        refine ⟨fun u => (k u).trans ?_, M + M' * 2 ^ (29 * i.val), ?_, ?_⟩
        · have := k0 (u + 3); have := hb.norm l hl (u + 1); have := hb.norm l hl (u + 2); have := hb.norm l hl (u + 3)
          split_ifs <;> omega
        · rw [ep]; nlinarith [Nat.mul_le_mul_right (2 ^ (29 * i.val)) (show M' + 1 ≤ 2 ^ 87 from hM')]
        · rw [ep, hi', show i.val + 3 = i.val + 2 + 1 from rfl, val29_succ, val29_succ, val29_succ, pow29_succ,
            show 29 * (i.val + 1 + 1) = 58 + 29 * i.val by ring, pow_add]
          zify at e e' ⊢
          linear_combination e + 2 ^ (29 * i.val) * e'
      · obtain e' : i.val = L.val := by scalar_tac
        simp only [WP.spec_ok]
        rw [e'] at h4
        exact fun l hl => ⟨fun u => ((h4 l hl).1 u).trans (by omega), (h4 l hl).2⟩
    · exact ⟨by simp, by simp, fun l _ => ⟨fun u => by simp [lm_zero], 0, by simp, by simp [val29, lm_zero]⟩⟩
  unfold fp_lanes.mul
  step with loop as ⟨t, ht⟩
  have hlt : ∀ l < 8, val29 (l64 t l) L.val < 2 * p := fun l hl => by
    obtain ⟨-, M, hM, e⟩ := ht l hl
    have h1 : val29 (l32 a l) L.val * val29 (l32 b l) L.val ≤ 2 ^ (29 * L.val) * p :=
      (Nat.mul_le_mul (ha.lt l hl).le (hb.lt l hl).le).trans (by nlinarith [Nat.mul_le_mul_right p hc.ok.lt4])
    have h2 := Nat.mul_lt_mul_of_pos_right hM (show 0 < p by have := hc.ok.gt; omega)
    refine Nat.lt_of_mul_lt_mul_right (a := 2 ^ (29 * L.val)) ?_
    rw [e]; linarith
  have := hc.ok.lt
  apply WP.spec_mono (lanes_carry_spec t (fun l hl u => by have := (ht l hl).1 u; omega)
    fun l hl => (hlt l hl).trans_le this)
  intro r hr
  refine ⟨fun l hl => (hr l hl).1, fun l hl => (hr l hl).2 ▸ hlt l hl, fun l hl => ?_⟩
  obtain ⟨-, M, -, e⟩ := ht l hl
  refine hc.ok.cancel (29 * L.val) ?_
  have e' := congrArg (Nat.cast : ℕ → ZMod p) e
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, ZMod.natCast_self, mul_zero, add_zero,
    ha.eq l hl, hb.eq l hl] at e'
  rw [(hr l hl).2, e']; ring

end Sylvanite.Impl
