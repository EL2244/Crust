import LargeTables.Proof.Join.Blank.Defs
import LargeTables.Proof.Join.Keeps.Facts.Base
import Common.Tools.Coupled
import LargeTables.Proof.Join.Values.Small
import MoulinCores.Proof.Circuits.Bits

/-! # A permutation of the bits of the masks R -/
noncomputable section
namespace LargeTables.Run.Blank
open Common Common.KeyOnly Finset Function Classical SeedEngine LargeTables.Setting Frame Over
open MoulinCores.Circuits (Bit number)
variable {p : Profile} {F : Frame p}

variable (F) in
abbrev Bits := (ρ : Rg) → F.Lifts ρ → F.σ → F.bits.Lane → F.bits.A
/-- The number R in a slot and lane. -/
def numberAt (t : Bits F) (a : Spot F) : ℕ := number fun k => ((t .long (.mask k) a.1 a.2).val : Bit)
/-- The bits with R + Y_i in place of R at the place of D_i. -/
def turned (Y : Bool → ℤ) (t : Bits F) : Bits F
  | .long, .mask k => fun s b => if h : ∃ i, F.maskAt i = (s, b) then
      up F (MoulinCores.Circuits.bitAt ((numberAt t (s, b) + Y h.choose) % 2 ^ 64).toNat k) else t .long (.mask k) s b
  | ρ, l => t ρ l
theorem numberAt_turned (Y : Bool → ℤ) (t : Bits F) {a : Spot F} (h : ∃ i, F.maskAt i = a) :
    (numberAt (turned Y t) a : ℤ) = (numberAt t a + Y h.choose) % 2 ^ 64 := by
  have n0 : 0 ≤ ((numberAt t a : ℤ) + Y h.choose) % 2 ^ 64 := Int.emod_nonneg _ (by norm_num)
  have n1 : ((numberAt t a : ℤ) + Y h.choose) % 2 ^ 64 < 2 ^ 64 := Int.emod_lt_of_pos _ (by norm_num)
  have h' : ∃ i, F.maskAt i = (a.1, a.2) := h
  rw [numberAt]
  simp only [turned, dif_pos h', down_up]
  rw [MoulinCores.Circuits.number_bitAt (by omega)]
  exact Int.toNat_of_nonneg n0
theorem numberAt_mask (Y : Bool → ℤ) (t : Bits F) (i : Bool) : (numberAt (turned Y t) (F.maskAt i) : ℤ) = (numberAt t (F.maskAt i) + Y i) % 2 ^ 64 := by
  have h : ∃ j, F.maskAt j = F.maskAt i := ⟨i, rfl⟩
  rw [numberAt_turned Y t h, F.maskAt.injective h.choose_spec]
theorem turned_turned (Y : Bool → ℤ) (t : Bits F) : turned (-Y) (turned Y t) = t := by
  funext ρ l
  cases ρ with
  | long =>
    cases l with
    | mask k =>
      funext s b
      by_cases h : ∃ i, F.maskAt i = (s, b)
      · have lt : numberAt t (s, b) < 2 ^ 64 := MoulinCores.Circuits.number_lt _
        have e : (((numberAt (turned Y t) (s, b) : ℤ) + (-Y) h.choose) % 2 ^ 64).toNat = numberAt t (s, b) := by
          rw [numberAt_turned Y t h, Pi.neg_apply]; omega
        conv_lhs => rw [turned]
        simp only [dif_pos h, e]
        rw [numberAt, MoulinCores.Circuits.bitAt_number, up_down]
      · simp only [turned, dif_neg h]
    | _ => rfl
  | _ => rfl
/-- The move of the draws, for the shifts sh. -/
def moveBits (Y : Bool → ℤ) (sh : Bits F) : Bits F ≃ Bits F where
  toFun a := turned Y (a + sh) - sh
  invFun a := turned (-Y) (a + sh) - sh
  left_inv a := by simp only [sub_add_cancel, turned_turned, add_sub_cancel_right]
  right_inv a := by
    have := turned_turned (-Y) (a + sh)
    simp only [sub_add_cancel, neg_neg] at this ⊢
    rw [this, add_sub_cancel_right]
theorem coupled_pieces (P : F.setting.Program) (e : Bits F ≃ Bits F) :
    Coupled (fun a a' : F.setting.Vals => a' = (a.1, e a.2)) 1 0 P.pieces P.pieces := fun G G' _ h => by
  simp only [Program.pieces, bind, pure, mean_bind, mean_pure, one_mul, add_zero]
  refine mean_mono _ fun m _ => ?_
  refine le_of_le_of_eq (mean_mono _ fun b _ => h _ _ rfl) ?_
  exact @mean_unif_equiv _ (_) (_) e fun b => G' (fun ρ x => m ρ x, b)

end LargeTables.Run.Blank
