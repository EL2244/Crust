import Refine.GlazeLasting.Statement.Grown
import Refine.GlazeLasting.Statement.Model
/-! # An honest pair of trees -/
namespace Refine.GlazeLasting.Trees
open Common (Bytes)
open GlazeJoined (cut)

/-- **An honest holder passes.** On k roots, with the string of each choice, the message of the grower passes the holder's test. At 31 trees the holder's
digits and paths are those that the claim on keys takes. -/
def Honest : Prop := ∀ (N : Names) (b k : ℕ) (roots choices : Bytes) (strings : List (List Bytes)) (chosen : List Bytes) tags keys, 0 < b → choices.length = b * k →
  (∀ c < k, ∀ l < b, chosen[b * c + l]! = (strings[b * c + l]!)[choice b c choices l]!) → let m := grown.grow N b (cut 32 k roots) strings
  grown.Passes N b m choices chosen ∧
    (k = 31 → Model.Punctures ⟨N, b, roots, tags⟩ ⟨N, b, grown.digits b choices, grown.paths N b m choices chosen, keys⟩)
end Refine.GlazeLasting.Trees
