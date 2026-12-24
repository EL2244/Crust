import MoulinTables.Statement.Two.Engine.Layered
import MoulinTables.Witness.Engine.Layered

/-! # Layer keys, pads, seeds and draws that meet the premises, in two rounds

A pad, and a seed with the draws of a garbler, are read from a stream as one number, modulo the number of values. This reading is not the sampler of the specification. -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine Opened Opened.Witness Layer.Witness _root_.MoulinTables.Two.Run.Frame
open MoulinTables.Run.Witness (card_bytes long_near)

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
instance (l : Two.Wire.Label p) : Fintype (l.Msg F.R) := match l with | .commit _ | .list _ | .step _ => inferInstance
/-- **The premises on layers can be met** on each build that meets `AsSpecified`, under each pair of chains that fit: keys of 32 bytes, 48 fresh bytes, seeds of 64, noise
from 516,096 bytes, and `δ = 2^-300`. -/
theorem layers_exist (V : Build (F.setting C C')) (h : AsSpecified V) {d : Chains} (fit : ChainsFit d) : ∃ L : Layers V,
    Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512 ∧ Nat.card L.Streams = 2 ^ (8 * 516096) ∧
      L.Near (drawn p.row.n d) (1 / 2 ^ 300) := by
  obtain ⟨x, hx⟩ := h.layer
  obtain ⟨f, e⟩ := drawn_bytes p.row.n fit
  let T := (Fin 64 → Fin 256) × Two.Wire.Own F.R
  refine ⟨{
    label := x, Raw := fun l => Fin (2 ^ (Nat.clog 2 (Fintype.card (l.Msg F.R)) + 300)), pad := fun l => modulo (l.Msg F.R) _
    Fresh := Fin 48 → Fin 256, First := Fin (2 ^ (Nat.clog 2 (Fintype.card T) + 300)), Seed := Fin 64 → Fin 256, Streams := Fin 516096 → Fin 256
    short := fun v => (modulo T _ v).1, draws := fun v => (modulo T _ v).2, noise := f },
    hx, card_bytes 48, card_bytes 64, card_bytes _, fun l => ?_, long_near T, fun a => ?_⟩
  · cases l <;> exact long_near _
  · exact (statDist_eq_zero.2 (e a)).trans_le (by positivity)

end MoulinTables.Two.Run.Witness
