import Rime.Mldsa87.Proof.HashBytes.CodeSpec
import Rime.Mldsa87.Model.Rows
import Mathlib.Tactic.Ring
/-! # Values for the witness: a challenge that passes the filter, and a piece of zeros -/
namespace Rime.Mldsa87.MaskedForm.Tie.Witness
open Common Finset Rime.Lemmas.Sampler

/-- The stream that the toy SHAKE256 gives, in Witness/Run on each input whose length is not 104 bytes. -/
def stream : Encoding.Stream := fun i => .ofNat 256 ((i * i + 1) % 251)
def challenge : Challenge := fun k => (if Nat.testBit 28269567361400756577262037290605141697286374099182061871645318942810194240 k then 1 else 0) -
  if Nat.testBit 441711766657394240722799692403620417009308540082288545345708550126632960 k then 1 else 0
theorem ball_stream : sampleInBall (stream.cut 0 256) = challenge := funext (by decide +kernel)
theorem challenge_passes : admissible challenge = true := by decide +kernel
theorem least_some {α : Type} (f : α → ℤ) (a : α) (l : List α) : (least (a :: l) f).isSome := by
  have (l : List α) (b : α) : (l.foldl (fun b a => some (b.elim a fun b => if f a < f b then a else b)) (some b)).isSome := by
    induction l generalizing b with
    | nil => rfl
    | cons x l ih => exact ih _
  exact this l a
theorem choose_some (hidden t C) : (choose hidden t C fun _ => challenge).isSome := by
  simp only [choose, challenge_passes, List.filter_true]
  exact least_some _ _ _

/-- Blocks of the byte 0x22 give the piece zero. -/
theorem piece_zero : stockPiece (fun _ _ => 0x22) = some 0 := by
  have kept (m : ℕ) : Strings.kept (fun _ _ => 0x22) m = List.replicate 1088 2 := by
    show List.filter _ (List.flatMap _ ((List.range 4).flatMap fun _ => List.ofFn fun _ : Fin 136 => (0x22 : Fin 256))) = _
    decide +kernel
  have get (k : ℕ) : (List.replicate 1088 2).getD (k % 256) 0 = 2 := by
    rw [List.getD_eq_getElem _ _ (by rw [List.length_replicate]; omega), List.getElem_replicate]
  simp only [stockPiece, kept, get, List.length_replicate]
  rw [if_pos fun _ _ => by omega]; rfl
end Rime.Mldsa87.MaskedForm.Tie.Witness
