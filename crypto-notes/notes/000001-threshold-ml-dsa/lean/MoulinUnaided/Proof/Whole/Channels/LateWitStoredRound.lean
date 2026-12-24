import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPath
import MoulinUnaided.Proof.Whole.Channels.LateWitStoredPlan
noncomputable section
namespace Moulin.Proof.Late.Wit
open Classical Finset Function MoulinUnaided.Join
open Moulin.Engine (Common Point Val)
open MoulinUnaided.Engine.Witness.Walk
open MoulinUnaided.Whole.LatticeCommit (ComKeys Bits)
open MoulinUnaided.Whole.DigestLayer (later)
open MoulinUnaided.Box hiding Held
variable {G : Setup} {k : Kit G} {ρ₀ : ℕ} {K : ComKeys (E G)} {dr : MoulinUnaided.Whole.Pairwise.Drawn k.N}
  {OK : (y : (W G).K.Z) → (W G).K.V y}
  {OG : Point (E G) → Val (E G)} {s : Engine.Crs (E G)} {cs : List (Common (E G))} {L : Seen G} {X : Board k} {z : (W G).K.σ}

variable (k ρ₀ cs) in
def Echoed (L : Seen G) (X : Board k) (l : Party G → List ℕ) : Prop :=
  ∀ i ∈ G.on ρ₀, ∀ e ∈ later (task (G := G) ρ₀) i L.length, ⟨i, .inr e, after k ρ₀ cs L, l i⟩ ∈ X.b.sent
variable (k ρ₀ cs) in
def Titled (L : Seen G) (X : Board k) : Prop := ∀ L', L' <:+ L → L'.length = 7 → ∀ j ∈ G.on ρ₀,
  (j, (stack k idle).made [task ρ₀] 0 L', after k ρ₀ cs L') ∈ X.b.names
theorem later_old {i j : Party G} (hi : i ∈ G.on ρ₀) (hj : j ∈ G.on ρ₀) (n) :
    later (task (G := G) ρ₀) i n = later (task (G := G) ρ₀) j n := by
  unfold later
  rw [if_neg (not_not.2 (show i ∈ (task (G := G) ρ₀).old from hi)), if_neg (not_not.2 (show j ∈ (task (G := G) ρ₀).old from hj))]
theorem echoed_none {l} (h : L.length = 0 ∨ L.length = 1 ∨ L.length = 4) : Echoed k ρ₀ cs L X l := fun i hi e he => by
  unfold later at he
  rw [if_neg (not_not.2 (show i ∈ (task (G := G) ρ₀).old from hi))] at he
  rcases h with h | h | h <;> rw [h] at he <;> cases he
variable (K dr OK OG s) in
abbrev Goes (z : (W G).K.σ) (X : Board k) (z' : (W G).K.σ) (X' : Board k) : Prop :=
  Steps (top OK OG k) (pack K dr s z X) (pack K dr s z' X')
end Moulin.Proof.Late.Wit
