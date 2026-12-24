import Seed.OwnKeys.Statement.Scheme
/-! # Salted keys: a search for a failure of decapsulation gains nothing from the choice of keys

Deciding readers can disagree only on an honestly sealed message with a slot that decapsulation misses. Here the
sender and all parties are corrupt. They fix the digests of their releases, then a uniform salt opens, and they win
with a release that meets its digest and an input of expand whose coins fail under the salted key. Calls are
classical, and the game has one view. The factor for several views is left to proofs/seed-forms-steps.md (Proposition 9), and the source of the salt to
proofs/own-key-timelock.md (after Theorem 4). -/
noncomputable section
namespace Seed.OwnKeys.Search
open Classical Common

inductive Call (N : ℕ) (V W : Type)
  | commit (a : Fin N → W) | announce (y : Fin N × W) | seed (y : W × Fin N × W) | expand (y : V)
variable {N : ℕ} {V W L Sd EK DK C : Type}
abbrev Call.Reply (Sd : Type) : Call N V W → Type
  | .commit _ => W | .announce _ => W | .seed _ => Sd | .expand _ => (Fin N → V) × (Fin N → W)
variable [Fintype V] [Fintype W] [Fintype Sd] [Nonempty V] [Nonempty W] [Nonempty Sd]
  (k : Kem Sd W EK DK C W)
/-- The salt and the three oracles. -/
abbrev Draws (N : ℕ) (V W Sd : Type) :=
  W × (Fin N × W → W) × (W × Fin N × W → Sd) × (V → (Fin N → V) × (Fin N → W))
instance : Fintype (Draws N V W Sd) := .ofFinite _
/-- The chance of a win. The state holds the first digests that were committed. -/
def win (𝒜 : Prog (Call N V W) (Call.Reply Sd) (Fin N × W × V)) : ℝ :=
  chance (fun (d : Draws N V W Sd) u (s : Option (Fin N → W)) => match u with
      | .commit a => (d.1, s <|> some a)
      | .announce y => (d.2.1 y, s) | .seed y => (d.2.2.1 y, s) | .expand y => (d.2.2.2 y, s)) none 𝒜
    fun o d s => ∃ a ∈ s, d.2.1 (o.1, o.2.1) = a o.1 ∧
      let key := k.keygen (d.2.2.1 (d.1, o.1, o.2.1)); let c := k.encaps key.1 ((d.2.2.2 o.2.2).2 o.1)
      k.decaps key.2 c.1 ≠ c.2
/-- With q calls of the oracles, the search pays the failure rate once for each party and call of expand. -/
def Bound : Prop := ∀ (𝒜 : Prog (Call N V W) (Call.Reply Sd) (Fin N × W × V)) (q : ℕ),
  𝒜.Calls (fun u => !(u matches .commit _)) q → win k 𝒜 ≤ N * (q + 1) * k.fails + (q + 1) ^ 2 / Fintype.card W
end Seed.OwnKeys.Search
