import SeedEngine.Statement.Secrecy
import SeedEngine.Statement.Plain

/-! # The engine on seeds: programs that shield lasting values

Two ways to meet the premise `Program.Shields` of `Hides`, for programs in which only loose places read lasting wires. -/
noncomputable section
namespace SeedEngine
open Finset Function Classical Common

namespace Setting.Program
variable {G : Setting} [G.Chosen] (P : G.Program)

/-- Kept and open places read no lasting wire. A program that is not sealed has this by its shape. -/
def LooseOnly : Prop := ∀ p S φ, (P.role p = .kept S φ ∨ ∃ how, P.role p = .opened S φ how) → φ.All (P.Placed False)

/-- Outputs with an address read no mask of a loose place. They agree in whole runs that differ in matched pieces only and agree
at covered places. -/
def LooseFree (M : G.Matching) : Prop := ∀ h h' x named r, P.Values h → M.Alike h h' → h.las = h'.las → P.depth ≤ r →
  (∀ p, P.Opens p .covered → P.run h x named r p = P.run h' x named r p) →
    ∀ s o u, P.out s o = some u → u.tag.isSome →
      P.wire u.wire none h (P.run h x named r) = P.wire u.wire none h' (P.run h' x named r)
end Setting.Program
open Setting

/-- **Masks of loose places stay out of addresses.** Let masks cancel, let only loose places read lasting wires, and let outputs
with an address read no mask of a loose place. Then the program shields lasting values. -/
def LooseShields : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (P : G.Program) (M : G.Matching), P.Shape X → P.Cancels M →
  (P.Sealed → P.LooseOnly) → P.LooseFree M → P.Shields M

/-- **Wired programs.** Let only loose places read lasting wires, and let outputs with an address be built with no mask of a loose
place. Then the program shields lasting values under the natural matching. -/
def WiredShields : Prop := ∀ (G : Setting) [G.Chosen] (X : G.Profile) (P : G.Program) (L : G.Layout) gap, P.Shape X → P.Wired L →
  (P.Sealed → P.LooseOnly) →
  (∀ s o u, P.out s o = some u → u.tag.isSome → P.Built L P.pub (fun _ => True) (fun _ => False) u.wire) →
    P.Shields (P.natural L gap)

end SeedEngine
