import Refine.Frazil.Statement.Coordinator
import Refine.Frazil.Statement.Party
/-! # The draws end on rich streams

The functions of the specification that draw until a string fits give a value if each stream of the two hash functions holds a fitting string
after each place. -/
noncomputable section
namespace Refine.Frazil
open Aeneas Aeneas.Std Rust frazil Refine.SeedEngine

/-- After each place there is a string under q, one under the bound for P and one under the bound for each small modulus, and the stream
holds 1,280 half-bytes under 9. -/
def RichTape (t : Tape) : Prop := (∀ i, (belowQ t i).isSome ∧ (Large.belowP t i).isSome ∧ ∀ m, 2 ≤ m → m < 2 ^ 31 → (belowM m t i).isSome) ∧
  ∃ n, 1280 ≤ (halves t n).length
def Rich : Prop := ∀ key label x, RichTape (prf key label x) ∧ RichTape (oracle label x)

/-- **On rich streams** Commit, each message to a holder and each round of the coordinator have a value. Some stream is rich. -/
def Ends : Prop := RichTape (fun _ => 0) ∧ (Rich → ∀ aes (s : list.Signer) (g : key.Group),
  (Served s.share.group.profile → ∀ made fresh, (Holder.committed aes s made fresh).isSome) ∧
  (∀ (m : Holder.Memory) A b w, (m.sign aes s A b w).isSome) ∧
  (Served g.profile → ∀ (b : Desk.Board) answers, Desk.FitBoard g.profile b → (b.round g answers).isSome))

end Refine.Frazil
