import MoulinTables.Statement.Two.Engine.Digested
import MoulinTables.Witness.Two.Engine.Layered
import MoulinTables.Witness.Engine.Digested

/-! # One stream for all pads, and a list whose kits have other names, in two rounds -/
noncomputable section
namespace MoulinTables.Two.Run.Witness
open Common Finset Function Classical SeedEngine Opened Opened.Witness Layer.Witness _root_.MoulinTables.Two.Run.Frame
open MoulinTables.Run.Witness (longer_near)

variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f}
/-- **The premises on layers and digests can be met together,** at the sizes of `layers_exist`, with one type of streams for all pads. A pad is read as one number modulo the number
of values, which is not the sampler of the specification. -/
theorem digests_exist (V : Build (F.setting C C')) (h : AsSpecified V) {d : Chains} (fit : ChainsFit d) : ∃ L : Layers V, Nonempty (Digests L) ∧
    Nat.card L.Secret = 2 ^ 256 ∧ Nat.card L.Fresh = 2 ^ 384 ∧ Nat.card L.Seed = 2 ^ 512 ∧ L.Near (drawn p.row.n d) (1 / 2 ^ 300) := by
  obtain ⟨L, a, b, c, -, e⟩ := layers_exist V h fit
  let T₁ := Vec 5 Fq × Vec 6 Fq × Two.Wire.Rows F.R; let T₂ := F.R.K × F.R.K; let T₃ := (p.Party → F.R.K) × (Fin 16 → Two.Wire.Body F.R)
  let n := Fintype.card T₁ + Fintype.card T₂ + Fintype.card T₃
  refine ⟨{ L with Raw := fun _ => Fin (2 ^ (Nat.clog 2 n + 300)), raw := fun _ => inferInstance, raw' := fun _ => inferInstance, pad := fun l => modulo (l.Msg F.R) _ },
    ⟨⟨Fin (2 ^ (Nat.clog 2 n + 300)), fun _ => .refl _⟩⟩, a, b, c, fun l => ?_, e.2⟩
  cases l
  exacts [longer_near T₁ (by omega), longer_near T₂ (by omega), longer_near T₃ (by omega)]

/-- **Control: kits with names of their own.** Two lists that differ in the name of a kit alone have one digest. So the translator tests `Paired`, which one of them fails. -/
theorem unpaired (S : Finset p.Party) (msg : Bytes) (w : Moulin.Digits) : let l : Listing p := ⟨S, msg, 0, [⟨0, w, 0⟩]⟩; let l' : Listing p := ⟨S, msg, 0, [⟨0, w, 1⟩]⟩
    l ≠ l' ∧ F.ofList l = F.ofList l' ∧ Paired l ∧ ¬ Paired l' :=
  ⟨by simp, rfl, ⟨by simp, by simp⟩, fun e => by simpa using e.2⟩

end MoulinTables.Two.Run.Witness
