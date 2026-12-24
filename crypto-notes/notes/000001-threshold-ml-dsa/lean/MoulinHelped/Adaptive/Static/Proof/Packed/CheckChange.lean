-- Counterpart under static corruption: `MoulinHelped.Proof.Packed.CheckChange`.
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckMove
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckRoots
import MoulinHelped.Adaptive.Static.Proof.Packed.CheckRounds
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
namespace MoulinHelped.Adaptive.Packed.Check
open MoulinHelped.Packed MoulinHelped.Packed.Check
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} {t : Task G} {y : Course} {V U : Dealt}

section
variable (t y V U)
theorem moved_x₀ {s : ℕ} (hs : s < t.slots) : x₀ t (moved t y V U) s = newX t y V U s := by
  have := ch_moved_slot t y V U hs 0 (by norm_num)
  rwa [Nat.mul_zero, if_pos rfl] at this
theorem moved_y₀ {s : ℕ} (hs : s < t.slots) : y₀ t (moved t y V U) s = newY t y V U s := by
  have := ch_moved_slot t y V U hs 1 (by norm_num)
  rwa [Nat.mul_one, if_neg one_ne_zero] at this
theorem moved_x₀' (hk1 : 0 < (plan t).k1) : x₀' t (moved t y V U) = newX' t y V U := by
  have := ch_moved t y V U (2 * (plan t).k1 + 2) (by omega) (by omega)
  rwa [show 8 * (2 * (plan t).k1 + 2) = 16 * (plan t).k1 + 16 by ring, newE, if_neg (by omega), if_pos rfl] at this
theorem moved_y₀' (hk1 : 0 < (plan t).k1) : y₀' t (moved t y V U) = newY' t y V U := by
  have := ch_moved t y V U (2 * (plan t).k1 + 3) (by omega) (by omega)
  rwa [show 8 * (2 * (plan t).k1 + 3) = 16 * (plan t).k1 + 24 by ring, newE, if_neg (by omega), if_neg (by omega),
    if_pos rfl] at this
theorem moved_m2 {e : ℕ} (he : e < 2 * (plan t).k1 - 2) : mask2 t (moved t y V U) e = newM2 t y V U e := by
  have := ch_moved t y V U (4 + e) (by omega) (by omega)
  rwa [show 8 * (4 + e) = 32 + 8 * e by ring, newE, if_pos (by omega), Nat.add_sub_cancel_left] at this
theorem moved_m4 {e : ℕ} (he : e < 2 * (plan t).k2) : mask4 t (moved t y V U) e = newM4 t y V U e := by
  have := ch_moved t y V U (2 * (plan t).k1 + 4 + e) (by omega) (by omega)
  rwa [show 8 * (2 * (plan t).k1 + 4 + e) = 16 * (plan t).k1 + 32 + 8 * e by ring, newE, if_neg (by omega),
    if_neg (by omega), if_neg (by omega), Nat.add_sub_cancel_left] at this
end

variable (ht : Ok t) (hs : Sized t) (hy : Lists t y) (hσ : y.σ ≠ 0) (hw : Chg.w0 (plan t) y.r₂ ≠ 0)
  (hV : Met t V y.l y.l') (hU : Met t U y.l y.l')
include ht hs hy hσ hw hV hU
theorem moved_shows : Shows t y V (moved t y V U) := by
  have F := ht.facts
  have hk1 : 0 < (plan t).k1 := hs.check.2.1.1
  have hT := moved_takes t y V U
  have ho := Takes.off t V U hT
  have s2 (e : ℕ) (he : e < 2 * (plan t).k1 - 2) : sum2 t y (moved t y V U) e = sum2 t y V e := by
    rw [sum2_eq, sum2_eq, h2_off F hy hT, moved_m2 t y V U he, newM2]
    ring
  have s4 (e : ℕ) (he : e < 2 * (plan t).k2) : sum4 t y (moved t y V U) e = sum4 t y V e := by
    have hh : h4 t y (slots t y (moved t y V U)) (c₁' t y (moved t y V U)) (x₀ t (moved t y V U)) (y₀ t (moved t y V U))
        (x₀' t (moved t y V U)) (y₀' t (moved t y V U)) e =
        h4 t y (slots t y U) (c₁' t y U) (newX t y V U) (newY t y V U) (newX' t y V U) (newY' t y V U) e := by
      simp only [h4]
      rw [sum_congr rfl fun s hs => by
        rw [slots, ho.c₁ F hy (mem_range.1 hs), moved_x₀ t y V U (mem_range.1 hs), moved_y₀ t y V U (mem_range.1 hs)],
        ho.c₁' hy, moved_x₀' t y V U hk1, moved_y₀' t y V U hk1]
    rw [sum4_eq, sum4_eq, hh, moved_m4 t y V U he, newM4]
    ring
  have x5 (s : ℕ) (hs : s < t.slots) :
      (c₅ t y (atSlot t (moved t y V U) s) (slotAt s)).x 0 = (c₅ t y (atSlot t V s) (slotAt s)).x 0 := by
    rw [c₅_x, c₅_x, moved_x₀ t y V U hs, slots, ho.c₁ F hy hs, newX]
    field_simp
    ring
  have y5 (s : ℕ) (hs : s < t.slots) :
      (c₅ t y (atSlot t (moved t y V U) s) (slotAt s)).y 0 = (c₅ t y (atSlot t V s) (slotAt s)).y 0 := by
    rw [c₅_y, c₅_y, moved_y₀ t y V U hs, slots, ho.c₁ F hy hs, newY]
    field_simp
    ring
  have x5' : (c₅' t y (moved t y V U)).x 0 = (c₅' t y V).x 0 := by
    rw [c₅'_x, c₅'_x, moved_x₀' t y V U hk1, ho.c₁' hy, newX']
    field_simp
    ring
  have y5' : (c₅' t y (moved t y V U)).y 0 = (c₅' t y V).y 0 := by
    rw [c₅'_y, c₅'_y, moved_y₀' t y V U hk1, ho.c₁' hy, newY']
    field_simp
    ring
  have g1 : gap1 t y (moved t y V U) = gap1 t y V := by
    have hM : Met t (moved t y V U) y.l y.l' := (ho.met F hy).2 hU
    rw [metGap G t ht hs y _ hy hM hσ, metGap G t ht hs y V hy hV hσ]
  have g3 : gap3 t y (moved t y V U) = gap3 t y V := by
    rw [gap3_folded, gap3_folded]
    exact MoulinMajority.Check.Fold.same ((MoulinHelped.Packed.Check.longer_ok _ _).2 hs.check.2.1) (by rw [← gap1_stack, ← gap1_stack, g1])
      (fun m hm => by rw [← sum2_stack, ← sum2_stack]; exact s2 m hm) y.τ₂ y.r₁
  have g5 : gap5 t y (moved t y V U) = gap5 t y V := by
    rw [gap5_folded, gap5_folded]
    exact MoulinMajority.Check.Fold.same ((MoulinHelped.Packed.Check.longer_ok _ _).2 hs.check.2.2.1) (by rw [← gap3_stack, ← gap3_stack, g3])
      (fun m hm => by rw [← sum4_stack, ← sum4_stack]; exact s4 m (by change m < 2 * ((plan t).k2 + 1) - 2 at hm; omega))
      y.τ₄ y.r₂
  have z5 : (c₅' t y (moved t y V U)).z = (c₅' t y V).z := by
    have e := g5
    rw [gap5_z, gap5_z, x5', y5', sum_congr rfl fun s hs => by rw [x5 s (mem_range.1 hs), y5 s (mem_range.1 hs)]] at e
    linear_combination e
  exact ⟨s2, s4, fun s hs => ⟨x5 s hs, y5 s hs⟩, x5', y5', z5⟩
omit hs hσ hV hU in
theorem moved_unique {W : Dealt} (hT : Takes t V U W) (hS : Shows t y V W) : W = moved t y V U := by
  have F := ht.facts
  have hk : 0 < t.slots := by have := F.k2; omega
  have hc := mid_eq (t := t)
  have hc' := count_false' t
  have hM := moved_takes t y V U
  funext b n
  cases b with
  | true =>
    by_cases hf : top t true + 32 ≤ n ∧ n < top t true + 32 + 16 * (plan t).k1 + 16 * (plan t).k2
    · obtain ⟨i, c, hcl, rfl⟩ : ∃ i c, c < 8 ∧ n = top t true + 8 * i + c :=
        ⟨(n - top t true) / 8, (n - top t true) % 8, Nat.mod_lt _ (by norm_num), by omega⟩
      have h1 := val_ch (t := t) W true (8 * i) ⟨c, hcl⟩
      have h2 := val_ch (t := t) (moved t y V U) true (8 * i) ⟨c, hcl⟩
      simp only at h1 h2
      rw [h1, h2, det_E F hy hw hT hS (by omega) (by omega), ch_moved t y V U i (by omega) (by omega)]
    by_cases hcoin : top t true ≤ n ∧ n < top t true + 32
    · have e1 := hT.2.1 (n - top t true) (by omega)
      have e2 := hM.2.1 (n - top t true) (by omega)
      rw [show top t true + (n - top t true) = n by omega] at e1 e2
      rw [e1, e2]
    · rw [hT.1 n (by omega), hM.1 n (by omega)]
  | false =>
    by_cases hf : top t false ≤ n / t.slots ∧ n / t.slots < top t false + 16
    · have hs : n % t.slots < t.slots := Nat.mod_lt _ hk
      obtain ⟨i, c, hi, hcl, hm⟩ : ∃ i c, i < 2 ∧ c < 8 ∧ n / t.slots = top t false + 8 * i + c :=
        ⟨(n / t.slots - top t false) / 8, (n / t.slots - top t false) % 8, by omega, Nat.mod_lt _ (by norm_num), by omega⟩
      have hn : n = t.slots * (top t false + 8 * i + c) + n % t.slots := by rw [← hm]; exact (Nat.div_add_mod n t.slots).symm
      have h1 := val_ch (t := t) (atSlot t W (n % t.slots)) false (8 * i) ⟨c, hcl⟩
      have h2 := val_ch (t := t) (atSlot t (moved t y V U) (n % t.slots)) false (8 * i) ⟨c, hcl⟩
      simp only [atSlot, Bool.false_eq_true, if_false] at h1 h2
      rw [← hn] at h1 h2
      rw [h1, h2, det_slot F hy hw hT hS hs hi, ch_moved_slot t y V U hs i hi]
    · rw [hT.2.2 n (by omega), hM.2.2 n (by omega)]
omit ht hs hy hσ hw hV hU in
theorem moves : Moves := by
  intro G t ht hs y V U hy hσ h22 hV hU
  have hw := w0_ne hs.check.2.2.1 h22
  exact ⟨moved t y V U, ⟨moved_takes t y V U, moved_shows ht hs hy hσ hw hV hU⟩,
    fun W hW => moved_unique ht hy hw hW.1 hW.2⟩
end MoulinHelped.Adaptive.Packed.Check
