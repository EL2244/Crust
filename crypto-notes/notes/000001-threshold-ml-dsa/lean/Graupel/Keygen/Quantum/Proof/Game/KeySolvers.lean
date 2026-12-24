import Graupel.Keygen.Quantum.Proof.Game.Code
import Graupel.Keygen.Quantum.Proof.Game.KeySolversTools
/-! # The solvers in the terms on keys pass calls -/
noncomputable section
namespace Graupel.Keygen.Quantum
open Classical Common Common.Channels Whole Links MoulinUnaided MoulinUnaided.EngineWire
open Keys Claim
variable {T N : ℕ} {C : Finset Party} {R : ℕ} {J : Joint (Program.setup T N C R)} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}
  {Q : ℕ} (L : Limits) (n : ℕ) {K₀ : Type} {κ : Capsule K₀} {σ : Slots} [AddCommGroup Key] [Fintype K₀] [Inhabited K₀] (party : Fin σ.U → Fin N)
  (G : K₀ → Written.Input (OnKem.format J) κ → Key)
attribute [local irreducible] Game.reading Is Layer.comp Solvers.reading Solvers.keys Crossed.real
theorem Game.is_real : Is (Solvers.real loads F Q L n party G) (fun (A : Game.Adversary J loads F Q κ σ) (_ : Unit) => Game.real L n party G A) mark Sum.isLeft 0
    (8960 + 4 * Q) (2 * (1282 + N)) :=
  have := (Game.is_reading (loads := loads) (F := F) (Q := Q) L n).comp (keying (π := J.plan) Sum.isLeft party (OnKem.half party G) J.prf J.flat)
  by unfold Solvers.real Game.real; convert this.mono (w' := 8960 + 4 * Q) (m' := 2 * (1282 + N)) le_rfl (by omega) (by omega)
attribute [local irreducible] Game.real rooted toRuns toErrors Links.toHash Drawer.reader toCca toPrfOfSlots Crossed.network Crossed.toSession
  Crossed.toStored Crossed.judged Crossed.apart Crossed.toClash Solvers.real Solvers.toClash
theorem Claim.keySolvers : KeySolvers := by
  intro T N C R J loads E F Q L n K₀ κ σ _ _ _ party G Φ
  have y := Game.is_real (loads := loads) (F := F) (Q := Q) L n party G
  have d := Game.is_reading (J := J) (loads := loads) (F := F) (Q := Q)
    (RX := Crossed.Asks.Ans J.plan κ σ (Written.Sender (OnKem.format J) κ) Key) L n
  have e := d.comp (networking Sum.isLeft party J.prf J.flat)
  dsimp only
  refine ⟨⟨?_, ?_, ?_, ?_⟩, fun a => ?_, ?_, ?_, ?_, ?_⟩
  · exact (y.comp rooting).mono le_rfl (by omega) (by omega)
  · exact (y.comp running).mono le_rfl (by omega) (by omega)
  · exact ((y.comp reader).comp erring).mono le_rfl (by omega) (by omega)
  · exact ((y.comp reader).comp colliding).mono le_rfl (by omega) (by omega)
  · exact (e.comp (cca Sum.isLeft _ a)).mono le_rfl (by omega) (by omega)
  · exact (e.comp (slots Sum.isLeft _)).mono le_rfl (by omega) (by omega)
  · refine (d.comp (session Sum.isLeft party (OnKem.half party G) J.prf J.flat)).mono le_rfl ?_ ?_ <;> omega
  · refine (d.comp (storing Sum.isLeft party (OnKem.half party G) J.flat)).mono le_rfl ?_ ?_ <;> omega
  · unfold Solvers.finder
    refine (d.comp (clashing Sum.isLeft party (OnKem.half party G) J.flat _ _)).mono le_rfl ?_ ?_ <;> omega
end Graupel.Keygen.Quantum
