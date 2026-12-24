import MoulinUnaided.Proof.Whole.Committees.PathSpec
noncomputable section
namespace MoulinUnaided.Whole.Committees.Wit
open Classical Finset Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (Task Layout Body Piece)
open MoulinUnaided.Whole.Pairwise (Given Wide)
open MoulinUnaided.Whole.Pairwise.OnHosts (Host Slot Drawn)
open MoulinUnaided.Whole.DigestLayer (Turn)
open MoulinUnaided.Whole.DigestLayer.Lines (Cross)
variable {G : Setup} (s : Split G) (k : Kit G)

abbrev idle : Bool → State G → Moulin.Proof.Box.X Bool := fun _ _ => pure false
abbrev Said := Answer k idle
variable {s k}
def body : Said k → Body (eng G) | some ((some (.inl y), _), _) => y.1.1 | _ => {}
def aux : Said k → List ℕ | some ((some (.inl y), _), _) => y.2 | _ => []
def nonce (y : Said k) : Piece := y.elim 0 fun y => y.1.2.runs.getLast?.elim 0 (·.nonce)
structure Flight (G : Setup) where (body : Party G → Body (eng G)) (aux : Party G → List ℕ) (given : Party G → Given (eng G))
def mingled (y : Party G → Said k) (e : Given (eng G)) (j : Party G) : Given (eng G) :=
  ⟨e.pk, fun i => if i ∈ G.C then e.ct i else (y i).elim [] (·.2.ct j), e.seed,
    fun i => if i ∈ G.C then e.tags i else (y i).elim 0 (·.2.tags j), fun i => if i ∈ G.C then e.seals i else (y i).elim 0 (·.2.seals j)⟩
variable (k)
def Primed (d : Pairwise.OnHosts.Drawn k.N) (b : Bytes) (r : Committee) : Prop := Room k ∧ 1 ≤ G.R ∧ Passes k d.pk b r ∧
  r.size ≤ k.nb ∧ r.size ≤ k.N.cap ∧ (∀ x, k.K.ct (d.table x).1 ∧ k.K.dec (d.sk x.1) (d.table x).1 = (d.table x).2) ∧ ∃ c, k.K.ct c
end MoulinUnaided.Whole.Committees.Wit
