import MoulinUnaided.Proof.Shared.RarePlan
import MoulinUnaided.Proof.Whole.Flat.KeyPairPlan
open _root_.Common Moulin.Engine MoulinUnaided.Whole.KeyStore
noncomputable section
namespace MoulinUnaided.Whole.CrsLayer.Fourth
open Classical
open scoped ENNReal
open _root_.Common (avg)
open Common.Hop (val)
open MoulinUnaided.Whole.SeedLayer (Taking start)
open MoulinUnaided.Whole.LatticeCommit (Reply)
open MoulinUnaided.Whole.KeyStore (Store)
variable {G : Setup} {F : Face G} {α : Type} {D : Finset (Fin 256)}

abbrev Told (G : Setup) (α : Type) := α → Book G (Slot G) → (Moulin.Engine.Task G → Crs G) → World G → Prop
variable (name : Digest G → Piece) (gate : ℕ → ℕ) (K : Taking F α) (ρ : Rules G) (k : Supply D G) (π : Trapdoor (naming D G).N)
  (A : F.I → Prog (Act (upper F)) Reply α)
def atTold (E : Told G α) : ℝ≥0∞ := start K fun i w T =>
  val (plainH name K ρ k π) (fun r z => if E r.1 r.2 (strs k) z.1.1.1 then 1 else 0)
    ((A i).serve (CrsLayer.layer (X := Store D G) D name gate ρ.nb pledges) .empty) (first K k w T, fun _ => none)
def LawsTold : Prop := ∀ (G : Setup) (F : Face G) (α : Type) D name gate (K : Taking F α) ρ A (E : Told G α),
  ENNReal.ofReal (Game.chance { bottom D name gate K ρ (fun _ _ _ => False) (fun _ : Unit => withTrapdoors D) with
    last := fun a t => pure (decide (E a t.1.2.1 ((naming D G).str t.2.1.1.1) t.2.1.2)) } A) =
    avg (deals (withTrapdoors D)) fun y => atTold name gate K ρ y.1 y.2 A E
def around (z : Fin 128) : Finset (Fin 256) := insert (z.castLE (by decide)) (Finset.univ.filter (128 ≤ ·.val))
def PartsWatch : Prop := ∀ (G : Setup) (F : Face G) D name gate (K : Taking F (Unit × List ℕ)) ρ (k : Supply D G) π
  (B : F.I → Prog (Act (upper F)) Reply Unit) z bad, G.Ok → ρ.Ok →
  atTold name gate K ρ k π ((watch F z).run B) (fun a _ S w => Missed ρ bad a.2 S w) ≤
    ∑ x ∈ around z, atPlain name gate K ρ k π ((watch F z).run B) (HitAt ρ bad x)

end MoulinUnaided.Whole.CrsLayer.Fourth
