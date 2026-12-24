import Refine.RimeOpen.Statement.Framed
import Refine.RimeOpen.Proof.GameBound
import Refine.RimeOpen.Proof.LoadModel
import Rime.Proof.HashBytes.Read
import Rime.Proof.HashBytes.OrderSize
import Rime.Proof.HashBytes.Table
/-! # The player's calls of SHAKE256 show the heads and the key's name -/
noncomputable section
namespace Rime.Tie.OpenTie.Code.Frames
attribute [local instance] plainForm
open Classical Aeneas Aeneas.Std Rust rime Common Rime.Encoding
variable {φ : Fns} {ℓ : Line} {κ : Caps (rowOf ℓ).n} {α : Type} (hℓ : ℓ ∈ lines)
include hℓ
theorem sound : (coding φ κ).Sound := Whole.sounds.1 ℓ hℓ _ _ wired.1 rfl
/-- What the player reads from its call at y on the tables g. -/
def seen (g : Tables φ κ) (y : Bytes) : Dig := (Whole.stream (Whole.shown (coding φ κ) false y (g (.inr (.o y))))).cut 0 64
theorem shown_reads {z : Ora (T φ κ)} (good : Whole.Good (coding φ κ) z) (hz : ∀ rho, z ≠ .a rho) (o : B (coding φ κ).L) :
    (coding φ κ).reading (Whole.stream (Whole.shown (coding φ κ) false ((coding φ κ).code z) o)) z = (coding φ κ).reading (Whole.stream o) z := by
  rw [Whole.shown, if_neg (by simp), good.resolve_left fun ⟨rho, e⟩ => hz rho e]
  exact (sound hℓ).fill z _ _ hz
theorem seen_head (g : Tables φ κ) (gid l step q) : (seen g (Host.named gid l step q)).bytes = Host.head g.oracles gid l step q := by
  have bare : ¬ Whole.Headed (Host.named gid l step q) := by
    have l : (padded "rime/keygen/reply").length = 64 := by decide
    rintro ⟨s, hs, e⟩
    rw [Host.named, frame_eq, List.take_append_of_le_length l.ge, ← l, List.take_length] at e
    revert s; decide +kernel
  have := shown_reads hℓ (Whole.good_bare (C := coding φ κ) (sound hℓ) bare) nofun (g (.inr (.o (Host.named gid l step q))))
  exact congrArg B.bytes (funext fun i : Fin 64 => congrFun this ⟨i, by omega⟩)
theorem seen_point (g : Tables φ κ) {x : Point (G φ κ)} (hx : Whole.Small x) : (coding φ κ).reading
    (Whole.stream (Whole.shown (coding φ κ) false (input (wire φ κ) x) (g (.inr (.o (input (wire φ κ) x)))))) (.h x) = hk g.oracles x :=
  shown_reads hℓ (Whole.good_small (C := coding φ κ) (sound hℓ)
    ⟨wired.1, wired.2.1, (by decide : ∀ ℓ ∈ lines, ℓ.n ≤ 5) ℓ hℓ, show "rime/open-65/".length ≤ 16 by decide⟩ hx) nofun _
theorem seen_name (g : Tables φ κ) {p : Description (G φ κ)} (hp : Names p) {b y} (hy : IsRecord p b y) :
    seen g (input (wire φ κ) (.group (seen g (input (wire φ κ) (.description p))) y.view
      (seen g (input (wire φ κ) (.publicValues y.publicValues))))) = gidAt g.oracles p y := by
  rw [show seen g (input (wire φ κ) (.description p)) = _ from seen_point hℓ g (x := .description p) hp.1,
    show seen g (input (wire φ κ) (.publicValues y.publicValues)) = _ from seen_point hℓ g (x := .publicValues _) fun j => (hy.1 j).1]
  exact seen_point hℓ g (x := .group ..) trivial
end Rime.Tie.OpenTie.Code.Frames
