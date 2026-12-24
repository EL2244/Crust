import Moulin.Proof.Majority.Roster.FlatTwoLine
import MoulinUnaided.Proof.Shared.KeySteps
import MoulinUnaided.Whole.ConsistentLines
open _root_.Common Moulin.Engine Moulin.Proof.Box MoulinUnaided.Whole.KeyStore MoulinUnaided.Whole.Parts MoulinUnaided.Whole.SeedLayer
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer
open Classical Finset
open _root_.Common (Layer Game Nothing)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.SeedLayer (Taking)
open MoulinUnaided.Whole.Lines.Key (pattern)
variable {G : Setup} {F : Face G} {β : Type}

def Missed (ρ : Rules G) (bad : ℕ → Points G → Set Coin) (L : List ℕ) (S : Moulin.Engine.Task G → Crs G) (w : World G) : Prop :=
  ∃ r c a, w.passed.reverse[r]? = some c ∧ w.runs[c]? = some a ∧ r ∉ L ∧
    HitOn ρ bad S w (Digest.near (a.dg.1, a.dg.2.drop (a.dg.2.length - 2)))
def missing (D : Finset (Fin 256)) (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F (Unit × List ℕ)) (ρ : Rules G) (bad : ℕ → Points G → Set Coin)
    (A : F.I → Prog (Act (upper F)) Reply (Unit × List ℕ)) : ℝ :=
  Game.chance { bottom D name gate K ρ (fun _ _ _ => False) (fun _ : Unit => withTrapdoors D) with
    last := fun a t => pure (decide (Missed ρ bad a.2 ((naming D G).str t.2.1.1.1) t.2.1.2)) } A
def Clear (z : Fin 128) (p : Prog (Act (upper F)) Reply β) : Prop := Marking.Only
  (fun x => ∀ j n, x = .move (.start j ⟨.make n⟩) → (honest (G.on n)).head? = some j → z.castLE (by decide) ∉ pattern G n) p
def RarePair : Prop := ∀ G F D name gate K ρ (o : F.Q → Bool) (B : F.I → Prog (Act (upper F)) Reply Unit) z (v : Gains) M,
  let A := (watch F z).run B
  G.Ok → ρ.Ok → Narrow K →
  (∀ k : Store D G, (pulled K Store.ring (pure k)).IdealRules ρ.lay) →
  K.ideal.Profile (o ·.1) (fun _ => false) (fun _ => 1) → v.Bounds (marks o) A → Sends (marks o) A M → (∀ i, Clear z (B i)) →
  ∀ (bad : ℕ → Points G → Set Coin) (δ : ℝ), 0 ≤ δ → (∀ r y, (unif Coin).toOuterMeasure (bad r y) ≤ .ofReal δ) →
  missing D name gate K ρ bad A ≤ four D name gate K ρ bad A δ v M
end MoulinUnaided.Whole.CrsLayer
namespace MoulinUnaided.Whole.Lines.KeyPairs
open Classical MoulinUnaided.Box MoulinUnaided.Join
open MoulinUnaided.Whole.CrsLayer (missing Clear)
def Caught : Prop := ∀ (G : Box.Setup) D nb (last : Unit × List ℕ → State G → X Bool) (A : Parts.Inner G (Unit × List ℕ)), G.Ok →
  Parts.chance D (fun (b : (Unit × List ℕ) × List ℕ) _ => pure (decide (∃ r ∈ b.2, r ∉ b.1.2))) (tallied (boxedOf D nb A)) ≤
    missing D DigestLayer.sidOf (fun no => (recOf no).run) (ProtocolLayer.bound false last) (rules G nb)
      Maj.veils A
def Cleared : Prop := ∀ (G : Box.Setup) l nb (last : Unit → State G → X Bool) idle x z B, G.Ok → Idle x idle →
  Clear z ((apart l nb last idle x z).run B ())
end MoulinUnaided.Whole.Lines.KeyPairs
