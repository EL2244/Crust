-- Counterpart under static corruption: `MoulinMajority.Proof.Packed.CheckMove`.
import MoulinMajority.Adaptive.Static.Proof.Packed.CheckAlike
import MoulinMajority.Adaptive.Static.Proof.Packed.CheckParts
open MoulinMajority.Check
noncomputable section
variable [MoulinMajority.Adaptive.Bad]
namespace MoulinMajority.Adaptive.Packed.Check
open Classical Finset Shared.Games Moulin.Proof
open Moulin.Engine (nth)
open MoulinMajority.Check (Sums)
variable {G : Setup} (t : Task G) (y : Course) (V U : Dealt)

def newX (s : ℕ) : Kp := x₀ t V s + (restX t y (slots t y V s) - restX t y (slots t y U s)) / Chg.w0 (plan t) y.r₂
def newY (s : ℕ) : Kp := y₀ t V s + (restY t y (slots t y V s) - restY t y (slots t y U s)) / Chg.w0 (plan t) y.r₂
def newX' : Kp := x₀' t V + (restX t y (c₁' t y V) - restX t y (c₁' t y U)) / Chg.w0 (plan t) y.r₂
def newY' : Kp := y₀' t V + (restY t y (c₁' t y V) - restY t y (c₁' t y U)) / Chg.w0 (plan t) y.r₂
def newM2 (e : ℕ) : Kp := mask2 t V e + h2 t y U e - h2 t y V e
def newM4 (e : ℕ) : Kp :=
  mask4 t V e + h4 t y (slots t y U) (c₁' t y U) (newX t y V U) (newY t y V U) (newX' t y V U) (newY' t y V U) e -
    h4 t y (slots t y V) (c₁' t y V) (x₀ t V) (y₀ t V) (x₀' t V) (y₀' t V) e
def newE (i : ℕ) : Kp := if i < 2 * (plan t).k1 + 2 then newM2 t y V U (i - 4)
  else if i = 2 * (plan t).k1 + 2 then newX' t y V U else if i = 2 * (plan t).k1 + 3 then newY' t y V U
  else newM4 t y V U (i - (2 * (plan t).k1 + 4))
def moved : Dealt := fun b n => if b then
    (if top t true + 32 ≤ n ∧ n < top t true + 32 + 16 * (plan t).k1 + 16 * (plan t).k2 then
      nth (coords (newE t y V U ((n - top t true) / 8))) ((n - top t true) % 8)
    else if top t true ≤ n ∧ n < top t true + 32 then V true n else U true n)
  else (if top t false ≤ n / t.slots ∧ n / t.slots < top t false + 16 then
      nth (coords (if (n / t.slots - top t false) / 8 = 0 then newX t y V U (n % t.slots) else newY t y V U (n % t.slots)))
        ((n / t.slots - top t false) % 8)
    else U false n)

theorem count_false' : (count t false).1 = top t false + 24 := by
  have h : 24 ≤ (count t false).1 := show 24 ≤ rest t false + start t 11 + 24 by omega
  show (count t false).1 = (count t false).1 - 24 + 24
  omega
theorem Takes.off {V' : Dealt} (h : Takes t V U V') : Off t U V' :=
  ⟨fun n hn => h.1 n fun h' => hn ⟨h'.1, by omega⟩, fun n hn => h.2.2 n fun h' => hn ⟨h'.1, by omega⟩⟩
theorem moved_takes : Takes t V U (moved t y V U) := by
  have hc : (count t true).1 = top t true + 40 + 16 * (plan t).k1 + 16 * (plan t).k2 := count_true
  refine ⟨fun n hn => ?_, fun n hn => ?_, fun n hn => ?_⟩
  · simp only [moved, if_true]
    rw [if_neg (by omega), if_neg (by omega)]
  · simp only [moved, if_true]
    rw [if_neg (by omega), if_pos (by omega)]
  · simp only [moved, Bool.false_eq_true, if_false]
    rw [if_neg (by have := count_false' t; omega)]
theorem ch_moved (i : ℕ) (h4 : 4 ≤ i) (hi : i < 2 * (plan t).k1 + 2 * (plan t).k2 + 4) :
    ch t (moved t y V U) true (8 * i) = newE t y V U i := by
  have e (c : Fin 8) : moved t y V U true (top t true + 8 * i + c) = coords (newE t y V U i) c := by
    have hc := c.2
    simp only [moved, if_true]
    rw [if_pos (by omega), show top t true + 8 * i + ↑c - top t true = 8 * i + c by omega,
      show (8 * i + ↑c) / 8 = i by omega, show (8 * i + ↑c) % 8 = c by omega, nth_fin]
  simp only [ch, e]
  exact ofCoords.apply_symm_apply _
theorem ch_moved_slot {s : ℕ} (hs : s < t.slots) (i : ℕ) (hi : i < 2) :
    ch t (atSlot t (moved t y V U) s) false (8 * i) = if i = 0 then newX t y V U s else newY t y V U s := by
  have hk : 0 < t.slots := by omega
  have e (c : Fin 8) : atSlot t (moved t y V U) s false (top t false + 8 * i + c) =
      coords (if i = 0 then newX t y V U s else newY t y V U s) c := by
    have hc := c.2
    have d1 : (t.slots * (top t false + 8 * i + c) + s) / t.slots = top t false + 8 * i + c := by
      rw [Nat.add_comm, Nat.add_mul_div_left _ _ hk, Nat.div_eq_of_lt hs, zero_add]
    have d2 : (t.slots * (top t false + 8 * i + c) + s) % t.slots = s := by
      rw [Nat.add_comm, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt hs]
    simp only [atSlot, Bool.false_eq_true, if_false, moved]
    rw [d1, d2, if_pos (by omega), show top t false + 8 * i + ↑c - top t false = 8 * i + c by omega,
      show (8 * i + ↑c) / 8 = i by omega, show (8 * i + ↑c) % 8 = c by omega, nth_fin]
  simp only [ch, e]
  exact ofCoords.apply_symm_apply _

variable {t y V U} {W : Dealt} (F : Facts t) (hy : Lists t y) (hw : Chg.w0 (plan t) y.r₂ ≠ 0) (hT : Takes t V U W)
  (hS : Shows t y V W)
include F hy hw hT hS
theorem det_x₀ {s : ℕ} (hs : s < t.slots) : x₀ t W s = newX t y V U s := by
  have e := (hS.2.2.1 s hs).1
  rw [c₅_x, c₅_x, slots, (Takes.off t V U hT).c₁ F hy hs] at e
  rw [newX]
  field_simp
  linear_combination e
theorem det_y₀ {s : ℕ} (hs : s < t.slots) : y₀ t W s = newY t y V U s := by
  have e := (hS.2.2.1 s hs).2
  rw [c₅_y, c₅_y, slots, (Takes.off t V U hT).c₁ F hy hs] at e
  rw [newY]
  field_simp
  linear_combination e
omit F in
theorem det_x₀' : x₀' t W = newX' t y V U := by
  have e := hS.2.2.2.1
  rw [c₅'_x, c₅'_x, (Takes.off t V U hT).c₁' hy] at e
  rw [newX']
  field_simp
  linear_combination e
omit F in
theorem det_y₀' : y₀' t W = newY' t y V U := by
  have e := hS.2.2.2.2.1
  rw [c₅'_y, c₅'_y, (Takes.off t V U hT).c₁' hy] at e
  rw [newY']
  field_simp
  linear_combination e
omit hw hS in
theorem h2_off (e : ℕ) : h2 t y W e = h2 t y U e := by
  have ho := Takes.off t V U hT
  simp only [h2]
  rw [sum_congr rfl fun s hs => by rw [ho.c₁ F hy (mem_range.1 hs)], ho.c₁' hy]
omit hw in
theorem det_m2 {e : ℕ} (he : e < 2 * (plan t).k1 - 2) : mask2 t W e = newM2 t y V U e := by
  have e1 := hS.1 e he
  rw [sum2_eq, sum2_eq, h2_off F hy hT] at e1
  rw [newM2]
  linear_combination -e1
theorem det_m4 {e : ℕ} (he : e < 2 * (plan t).k2) : mask4 t W e = newM4 t y V U e := by
  have ho := Takes.off t V U hT
  have e1 := hS.2.1 e he
  have hh : h4 t y (slots t y W) (c₁' t y W) (x₀ t W) (y₀ t W) (x₀' t W) (y₀' t W) e =
      h4 t y (slots t y U) (c₁' t y U) (newX t y V U) (newY t y V U) (newX' t y V U) (newY' t y V U) e := by
    simp only [h4]
    rw [sum_congr rfl fun s hs => by
      rw [slots, ho.c₁ F hy (mem_range.1 hs), det_x₀ F hy hw hT hS (mem_range.1 hs), det_y₀ F hy hw hT hS (mem_range.1 hs)],
      ho.c₁' hy, det_x₀' hy hw hT hS, det_y₀' hy hw hT hS]
  rw [sum4_eq, sum4_eq, hh] at e1
  rw [newM4]
  linear_combination -e1
theorem det_E {i : ℕ} (h4 : 4 ≤ i) (hi : i < 2 * (plan t).k1 + 2 * (plan t).k2 + 4) : ch t W true (8 * i) = newE t y V U i := by
  unfold newE
  split_ifs with h1 h2 h3
  · rw [show 8 * i = 32 + 8 * (i - 4) by omega]
    exact det_m2 F hy hT hS (by omega)
  · rw [h2, show 8 * (2 * (plan t).k1 + 2) = 16 * (plan t).k1 + 16 by ring]
    exact det_x₀' hy hw hT hS
  · rw [h3, show 8 * (2 * (plan t).k1 + 3) = 16 * (plan t).k1 + 24 by ring]
    exact det_y₀' hy hw hT hS
  · rw [show 8 * i = 16 * (plan t).k1 + 32 + 8 * (i - (2 * (plan t).k1 + 4)) by omega]
    exact det_m4 F hy hw hT hS (by omega)
theorem det_slot {s : ℕ} (hs : s < t.slots) {i : ℕ} (hi : i < 2) :
    ch t (atSlot t W s) false (8 * i) = if i = 0 then newX t y V U s else newY t y V U s := by
  split_ifs with h0
  · rw [h0]; exact det_x₀ F hy hw hT hS hs
  · rw [show i = 1 by omega]; exact det_y₀ F hy hw hT hS hs
end MoulinMajority.Adaptive.Packed.Check
