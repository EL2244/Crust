import Rime.Mldsa87.Masked.Proof.Box.Facts
import Rime.Mldsa87.Masked.Proof.Figures.Cell
import Rime.Mldsa87.Masked.Proof.Figures.Spec
open Common Rime.Constants
noncomputable section
namespace Rime.Mldsa87.MaskedForm.Constants.Cell
open Classical Finset Shared.Games
open Rime.Constants (chance Beside)
open Rime.Mldsa87.MaskedForm.Constants (added)
def Cells : Prop := ∀ A hidden t (off : Wrap 1) y, chance (unif (Vec 8 Fq))
  (fun w => ∃ j, (cells A hidden (openSum t (off + (cellOf w).wrap))).w1 j = y) ≤ .ofReal cell

def hi (w : ℕ) : ℕ := (w + w / 1024) / 8192
theorem hi_lt (x : Fq) : hi x.val < 1024 := by have := val_lt_q x; unfold q at this; unfold hi; omega
theorem high_val (w : Vec 8 Fq) (p) : (cellOf w p).val = hi (w p).val := Nat.mod_eq_of_lt (hi_lt _)
theorem wrap_high (w : Vec 8 Fq) (p) : (High.wrap (t := 1) (cellOf w) p).val = hi (w p).val := by
  rw [wrap_val one_pos, high_val]
theorem hi_close {a b : ℕ} (h : hi a = hi b) : a < b + 8185 := by unfold hi at h; omega
theorem count_hi (S : Finset ℕ) : #{x : Fq | hi x.val ∈ S} ≤ #S * 8185 := by
  refine (card_le_card_of_injOn (t := S ×ˢ range 8185) (fun x => (hi x.val, x.val % 8185)) (fun x hx => ?_)
    fun x _ x' _ e => ?_).trans (by rw [card_product, card_range])
  · rw [mem_coe, mem_filter] at hx
    rw [mem_coe, mem_product, mem_range]
    exact ⟨hx.2, Nat.mod_lt _ (by norm_num)⟩
  · obtain ⟨e1, e2⟩ := Prod.mk.inj e
    have := hi_close e1; have := hi_close e1.symm
    exact ZMod.val_injective _ (by omega)

theorem dec_split (a r : ℕ) : (2048 * a + r) * 8380417 / 2 ^ 11 = r * 8380417 / 2048 + 8380417 * a := by omega
theorem phase_dec (t : ℕ) (x : Wrap 1) (p) : (phase (openSum t x) p).val = 32 * (2 * (x p).val + t) % 65536 := by
  rw [phase, ZMod.val_natCast, openSum, ZMod.val_natCast]
  simp only [q]
  generalize 2 * (x p).val + t = Y
  have hr := Nat.mod_lt Y (show 0 < 2048 by norm_num)
  rw [← Nat.div_add_mod Y 2048]
  generalize Y % 2048 = r at *
  rw [dec_split, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (show r * 8380417 / 2048 < 8380417 by omega),
    Nat.div_eq_of_lt_le (k := 32 * r) (by omega) (by omega)]
  omega
theorem add_val (off : Wrap 1) (w : Vec 8 Fq) (p) :
    ((off + (cellOf w).wrap : Wrap 1) p).val = ((off p).val + hi (w p).val) % 1024 := by
  rw [Pi.add_apply, ZMod.val_add, wrap_high]; rfl
theorem count_beside (o t c y : ℕ) (hy : y < 16) :
    #{h ∈ range 1024 | Beside (32 * (2 * ((o + h) % 1024) + t) + c) y} ≤ 192 := by
  refine (card_le_card_of_injOn (t := range 192)
    (fun h => (32 * (2 * ((o + h) % 1024) + t) + c + 4096 * (17 - y)) % 65536 / 64) (fun h hh => ?_)
    fun h hh h' hh' e => ?_).trans (by rw [card_range])
  · rw [mem_coe, mem_filter, Beside] at hh
    rw [mem_coe, mem_range]
    have := hh.2
    dsimp only
    generalize 32 * (2 * ((o + h) % 1024) + t) + c = n at *
    omega
  · rw [mem_coe, mem_filter, mem_range] at hh hh'
    have := hh.1; have := hh'.1
    dsimp only at e; omega
def fits (t : ℕ) (A : Mat) (off : Wrap 1) (y : Vec 8 (ZMod 16)) (κ : Fin 4096) (p : Fin (8 * 256)) : Finset Fq :=
  {x | hi x.val ∈ {h ∈ range 1024 | Beside (32 * (2 * (((off p).val + h) % 1024) + t) + (added A κ p).val) (y p).val}}
theorem cells_hold : Cells := by
  intro A hidden t off y
  rw [cell, cell_eq]
  refine chance_boxes (ι := Fin (8 * 256)) (α := Fq) (κ := Fin 4096) _ (fits t A off y) 3375104 _
    (Nat.pos_of_ne_zero (pow_ne_zero _ two_ne_zero)) (fun κ p => (count_hi _).trans
      ((Nat.mul_le_mul_right _ (count_beside _ t _ _ (ZMod.val_lt _))).trans (by norm_num))) (fun w hw => ?_) numbers'
  obtain ⟨j, rfl⟩ := hw
  refine ⟨(phases A (openSum t (off + (cellOf w).wrap))).best hidden, fun p => ?_⟩
  have b := w1_beside A hidden (openSum t (off + (cellOf w).wrap)) j p
  rw [ZMod.val_add, phase_dec, add_val] at b
  replace b := (beside_mod _ _).1 ((Nat.mod_add_mod _ 65536 _) ▸ b)
  unfold fits
  rw [mem_filter, mem_filter, mem_range]
  exact ⟨mem_univ _, hi_lt _, b⟩

end Rime.Mldsa87.MaskedForm.Constants.Cell
