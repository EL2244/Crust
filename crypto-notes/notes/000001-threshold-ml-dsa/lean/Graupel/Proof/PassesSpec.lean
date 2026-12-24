import Graupel.Statement.Circuit.Program
noncomputable section
namespace Graupel.Proof.Passes
open Mldsa.LawG.VG Graupel.Proof.Noise Graupel.Proof.Noise.Slots
open Graupel.Proof.Rows (tp)

structure Brief (C : Short) : Prop where
  (stream : C.stream 0 = 0) (equal : ∀ f (σ : Emb), ‖σ (C.equal f)‖ ≤ 760 * ‖σ Rows.tp‖ ^ 4)
def Chosen : Prop := ∃ C : Short, C.Fits ∧ Brief C
def bits : Bits := ⟨0x3960000000000000, 0x3800000000000000, 0x3800000000000000, fun _ => 0x3800000000000000⟩
def Passing : Prop := bits.Pass ∧ float 0x3960000000000000 = 2 ^ (-105 : ℤ) ∧ float 0x3800000000000000 = 2 ^ (-127 : ℤ)
def Run : Prop := ∀ C G sw, Brief C → Derives G ∧ Turned G → Rounds G sw →
  ∃ A ws, Made (program C 0) outputs A G ws sw fun _ => bits
end Graupel.Proof.Passes
