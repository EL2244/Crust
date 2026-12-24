import MoulinMajority.Adaptive.Counted.Witness.Shapes
import MoulinMajority.Adaptive.OnBytes.Counted.Witness.Spec
/-! # The codes are one to one, and their sizes -/
noncomputable section
namespace MoulinMajority.Adaptive.OnBytes.Counted.Witness
open Shared.Games Moulin.Proof Common Cost Cost.Val Cost.Met
open Cost.Data (code)
open MoulinMajority.Counted.Witness (tag coins_size)
open scoped MoulinMajority.Adaptive.Counted
variable {G : Setup}

def rank : Call G → ℕ
  | .committee .. => 2 | .outside .. => 3 | .start .. => 4 | .reply .. => 5 | .abort _ => 6 | .sign .. => 7 | .hedge .. => 8
  | .h _ => 9 | .a _ => 10 | .hash _ => 11 | .g .. => 12 | .prf .. => 13 | .refused .. => 14 | .fall _ => 15
theorem code_rank (z : Call G) : (code z).fst = num (rank z) := by cases z <;> rfl
theorem call_inj : Function.Injective (code : Call G → Val) := fun x y e => by
  have r : rank x = rank y := num.inj ((code_rank x).symm.trans ((congrArg Val.fst e).trans (code_rank y)))
  replace e := congrArg Val.snd e
  cases x <;> cases y <;> first | (simp only [rank] at r; omega) | clear r
  · cases code_inj (α := Bytes) e; rfl
  · cases code_inj (α := Shared.Gauss.Key) e; rfl
  · cases code_inj (α := Bytes) e; rfl
  · cases code_inj (α := Bytes × Bytes × Fin (2 ^ 14)) e; rfl
  · cases code_inj (α := Bytes × Bytes × Bytes × Fin (2 ^ 14)) e; rfl
  · cases code_inj (α := ℕ × Bytes) e; rfl
  · cases code_inj (α := Party G × Bytes × (Bytes ⊕ List Bytes) × Bytes × Bytes × Bytes × Bytes) e; rfl
  · cases code_inj (α := Party G × Bytes) e; rfl
  · cases code_inj (α := ℕ × Bytes × Bytes) e; rfl
  · cases code_inj (α := ℕ) e; rfl
  · cases code_inj (α := ℕ × Bytes) e; rfl
  · cases code_inj (α := Bytes × ℕ) e; rfl
  · cases code_inj (α := ℕ × Party G) e; rfl
  · cases code_inj (α := Party G) e; rfl
theorem reply_inj : ∀ z : Call G, Function.Injective (code : z.Reply → Val)
  | .h _ => Faithful.inj (α := Out) | .a _ => Faithful.inj (α := Mat) | .hash _ => Faithful.inj (α := Dig)
  | .g .. | .prf .. => Faithful.inj (α := Chunk) | .fall _ => Faithful.inj (α := Val)
  | .committee .. | .outside .. | .start .. | .reply .. | .abort _ | .sign .. | .hedge .. | .refused .. => Faithful.inj (α := Option Bytes)
theorem ask_inj : Function.Injective (code : ManyKeys.Ask Unit → Val) := by
  rintro (_ | ⟨_, c⟩) (_ | ⟨_, d⟩) e <;> first | rfl | (cases tag e; done) | exact congrArg _ (code_inj (α := Bytes) (pair.inj e).2)
theorem apart : Apart :=
  ⟨fun _ => ⟨⟨Faithful.inj, call_inj, reply_inj⟩, Faithful.inj, Faithful.inj, Faithful.inj⟩, ⟨Faithful.inj, Faithful.inj, Faithful.inj, Faithful.inj⟩,
    ⟨fun _ _ e => funext fun _ => code_inj (α := Bytes) e, ask_inj,
      fun | .enc _ => Faithful.inj (α := Option (Bytes × MoulinMajority.Coins)) | .dec .. => Faithful.inj (α := Option MoulinMajority.Coins), Faithful.inj⟩,
    Adaptive.Counted.Witness.apart⟩

theorem sizes : Sizes := by
  have row {n} (r : Fin n → Fin 256) : (code r).size = 8 * n + 2 := (bytes_size' _).trans (by rw [List.length_ofFn])
  refine ⟨fun G => ⟨fun pk h => ?_, fun z hz r => ?_⟩, fun i h => (bytes_size' _).trans_le (by omega), fun ct key h => ?_, ?_, Adaptive.Counted.Witness.sizes⟩
  · exact (fun_size' (b := 32770) pk fun j => (bytes_size' _).trans_le (by have := h j; omega)).trans (by omega)
  · cases z with
    | h | hash | g | prf => exact (row r).trans_le (by norm_num)
    | a => exact (mat_size' r).trans (by norm_num)
    | _ => simp [Call.isOra, Call.kind] at hz
  · show Nat.size 1 + 1 + ((code ct).size + (code key).size + 1) + 1 ≤ _
    rw [bytes_size', h, coins_size, Nat.size_one]; norm_num
  · rintro (_ | c)
    · decide
    · show Nat.size 1 + 1 + (code c).size + 1 ≤ _
      rw [coins_size, Nat.size_one]; norm_num
end MoulinMajority.Adaptive.OnBytes.Counted.Witness
