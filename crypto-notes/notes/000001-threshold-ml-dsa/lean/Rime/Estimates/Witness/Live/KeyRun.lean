import Rime.Estimates.Model.Entries
import Rime.Estimates.Model.Functions
import Rime.Estimates.Proof.Rest
import Rime.Witness.Live.Base
import Rime.Witness.Live.KeyZero
noncomputable section
namespace Rime.Estimates.Live
open Classical Finset Function Shared.Games Shared.GamesRime Common Rime.Live
variable {y : Toy}
def honest (y : Toy) : List (Party y.G) := (parties y.G).filter (Honest ·)
def vk0 (y : Toy) (i : Party y.G) : Option y.G.W.identity.VK := if Honest i then some (toySeed y.n i) else none
variable {cd : Dig → Party y.G → Key → Coin}
theorem mem_honest {i : Party y.G} : i ∈ honest y ↔ Honest i := by simp [honest, mem_parties]
theorem goes_one {Z Q σ : Type} {V : Z → Type} {R : Q → Type} {g : (z : Z) → V z} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    {s s' s'' x r l} (e : ev g (h x s) = (r, s')) (t : Goes g h s' l s'') : Goes g h s (⟨x, r⟩ :: l) s'' :=
  .cons (e ▸ ev_mem g _) t
def Calm (cd : Dig → Party y.G → Key → Coin) : Prop := ∀ i, Honest i → cd 0 i 0 = 0
end Rime.Estimates.Live
