import Cost.Proof.Mat
import Moulin.Counted.ShapeRec
open Common
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
namespace Cost
open Classical Shared.Games Shared.GamesMoulin Cost.Val
open Cost.Data (code)
variable {α β : Type} {E : Library} {v : Val} {c c' : Code} {m n : ℕ}

abbrev dig' : Rep Dig := sized 514
abbrev bytes32 : Rep (Fin 32 → Fin 256) := sized 258
abbrev out256' : Rep Out := sized 2050
abbrev pad (b : ℕ) : Rep (Pad b) := table (sized (wd (2 ^ b)))
abbrev w1vec : Rep (Vec 6 (ZMod 16)) := table (sized (wd 16))
abbrev t1vec : Rep (Vec 6 (Fin 1024)) := table (sized (wd 1024))
abbrev ball' : Rep (Fin 256 → ℤ) := table (sized 5)
abbrev pkey : Rep PK := via' Core.pkParts (both bytes32 (both mat t1vec))
theorem Ev.useAs' {x : α} {e : β} {r r₀ : Rep α} {r' : Rep β} (h : Ev E v x r c m) (s : Sub r r₀)
    (g : ∀ w, r₀ x w → Ev E w e r' c' n) : Ev E v e r' (.comp c' c) (m + n + 1) := h.comp fun w p => g w (s.out _ _ p)
theorem Made.under' {p : Prop} {s : ℕ} {P : Code → Prop} (h : Fact p → Made s P) (hs : 0 < s := by positivity) :
    Made s fun c => Fact p → P c := by
  by_cases e : p
  · obtain ⟨c, h1, h2⟩ := h ⟨e⟩; exact ⟨c, fun _ => h1, h2⟩
  · exact ⟨.id, fun f => absurd f.out e, hs⟩
end Cost
