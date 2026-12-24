import Moulin.Proof.Engine.Inner
import MoulinUnaided.Whole.Crs
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open _root_.Common (Layer Gains Nothing)
open MoulinUnaided.Whole.LatticeCommit (ComKey Reply p)
open MoulinUnaided.Whole.Relaxed (keeping)
open MoulinUnaided.Whole.SeedLayer (place lower Taking pulled)
open MoulinUnaided.Whole.KeyStore (Store)
variable {G : Setup} {F : Face G} {α β κ : Type}

def HitOn (ρ : Rules G) (bad : ℕ → Points G → Set Coin) (S : Moulin.Engine.Task G → Crs G) (w : World G) (d : Digest G) : Prop :=
  ∃ r ∈ d.1.to, ∃ g ∈ w.fours.lookup d, g ∈ bad r (w.points ρ (S d.1) d)
def Hit (ρ : Rules G) (bad : ℕ → Points G → Set Coin) (S : Moulin.Engine.Task G → Crs G) (w : World G) : Prop := ∃ d, HitOn ρ bad S w d
def Book.closer {ι : Type} (u : Book G ι) (d : Digest G) : Option (Fin 256) :=
  (u.notes.sent.find? fun y => y.1.2 = (.four, d)).map fun y => place (d.1.kind matches .hand ..) y.1.1
def HitAt (ρ : Rules G) (bad : ℕ → Points G → Set Coin) (x : Fin 256) (u : Book G (Slot G)) (S : Moulin.Engine.Task G → Crs G) (w : World G) :
    Prop := ∃ d, HitOn ρ bad S w d ∧ u.closer d = some x
variable (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G)
def boxedOn (k : κ → M (Store D G)) : Layer (Store D G × F.I) (SeedLayer.lower F (Slot G) (Store D G)).R α κ Nothing Bool :=
  ⟨Store D G × K.σ, K.Z, K.V, K.ν, fun i => Hop.lower (pulled K Store.ring (k i)).init,
    fun x s => Hop.lower ((pulled K Store.ring (pure s.1)).answer x s), fun a s => Hop.lower (K.last a s.2)⟩
def bottom (E : Book G (Slot G) → (Moulin.Engine.Task G → Crs G) → World G → Prop) (k : κ → M (Store D G)) :
    Layer F.I (Reply (F := upper F)) α κ Nothing Bool :=
  { (plain D name gate ρ.nb).comp ((Engine.Shared.simulator (F := Relaxed.coordinator (SeedLayer.lower F (Slot G) (Store D G))) (naming D G) ρ).comp
      ((keeping (SeedLayer.lower F (Slot G) (Store D G)) α).comp (boxedOn D K k))) with
    last := fun _ t => pure (decide (E t.1.2.1 ((naming D G).str t.2.1.1.1) t.2.1.2)) }
def swapped (x : Fin 256) (y : ComKey) : M (Store D G) := (fun s : Store D G => { s with
  fixed := (Function.update s.fixed.1 x y, Function.update s.fixed.2 x 0) }) <$> withTrapdoors D
variable (bad : ℕ → Points G → Set Coin) (A : F.I → Prog (Act (upper F)) Reply α)
def hitting : ℝ := Game.chance (bottom D name gate K ρ (fun _ => Hit ρ bad) fun _ : Unit => withTrapdoors D) A
def four (δ : ℝ) (v : Gains) (M : ℕ) : ℝ :=
  (∑ x ∈ D, learning 64 p 6 142 ((bottom D name gate K ρ (HitAt ρ bad x) (swapped D x)).run A) + 256 / 2 ^ 431) +
  256 * (√(G.R * δ + ρ.nb / 2 ^ 257 + G.R ^ 2 / 2 ^ 512 + max 0 (v.freshE 1 (M + 2) G.R (1 / 2 ^ 512))) +
    max 0 (v.freshX 1 (M + 2) G.R (1 / 2 ^ 512))) ^ 2
end MoulinUnaided.Whole.CrsLayer
