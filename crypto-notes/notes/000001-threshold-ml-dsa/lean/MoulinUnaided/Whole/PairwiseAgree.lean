import MoulinUnaided.Whole.Game
/-! # Stored pairwise keys agree -/
noncomputable section
namespace MoulinUnaided.Whole.Real.Ring
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.Pairwise (Kinds)
open MoulinUnaided.Whole.Pairwise.OnHosts (Hosts Notes Vault)
open Common (Game)
open Moulin.Proof.Box (X)
variable {G : Setup} {α ι L : Type}

def Agree {N : Hosts (eng G)} {T : Kinds} (u : Notes N T) (v : Vault N T) (key : StoredShare) : Prop :=
  let no : T.Sid ⊕ ℕ := .inr key.run
  ∀ a ∈ G.on key.home \ G.C, (u.rings (no, a)).isSome ∧ ∀ b ∈ (G.on key.home \ G.C).erase a,
    v.key (u.key no a b) = v.key (u.key no b a) ∧ ∃ y, v.keys[u.key no a b]? = some (false, y)
variable {l : Places} {k : Kit G} {last : α → State G → X Bool}
def inner (t : (game l k last).σ) : State G :=
  (ProtocolView.post _ _ (t.2.2.2.2.1.2.lines 0).2).2.2.2.w.1
def Apart (t : (game l k last).σ) : Prop := ∃ y ∈ (inner t).stored, ¬ Agree t.2.2.1 t.2.2.2.2.2 y.2
def ringed (d : Draws.Marking ι L (game l k last)) (g : (Fin 512 → ZMod 2) → ℕ × L × PMF ℕ → ℕ) :=
  (Layer.comp { d.layer with last := fun a t => (· || decide (Apart t)) <$> d.last a t } (Draws.number ι L)).comp
    (Draws.keying g ι true)
def Rings : Prop := ∀ (G : Setup) (α ι L : Type) l (k : Kit G) (last : α → State G → X Bool)
  (d : Draws.Marking ι L (game l k last)) g A, G.Ok → k.Ok → Game.chance (ringed d g) A ≤ (d.seeded g).chance A
end MoulinUnaided.Whole.Real.Ring
