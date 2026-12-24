import Indifferentiability.Model
/-! Distinguishers that measure, and choose each query from the outcomes so far; oracles that see only the query. -/
open Finset Matrix Classical
open QueryEngine (pm UniM)
noncomputable section
namespace SpongeIndiff

/-- A plan on the registers A: stop, make the query q, or apply the instrument with Kraus operators K and go on by its outcome. -/
inductive Plan (A Q : Type) [Fintype A]
  | stop
  | ask (q : Q) (next : Plan A Q)
  | act (n : ℕ) (K : Fin n → Matrix A A ℂ) (u : ∑ i, (K i)ᴴ * K i = 1) (next : Fin n → Plan A Q)
section general
variable {A B Q Ω : Type} [Fintype A] [Fintype B] [Fintype Ω]
/-- The cost of the dearest run. -/
def Plan.cost (c : Q → ℕ) : Plan A Q → ℕ
  | .stop => 0
  | .ask q p => c q + p.cost c
  | .act _ _ _ p => univ.sup fun i => (p i).cost c
/-- The final state of A, summed over the outcomes, when the oracle ω is uniform and B is traced out. -/
def Plan.state (O : Ω → Q → Matrix (A × B) (A × B) ℂ) : Plan A Q → (Ω → A × B → ℂ) → Matrix A A ℂ
  | .stop, φ => dens φ
  | .ask q p, φ => p.state O fun ω => O ω q *ᵥ φ ω
  | .act _ K _ p, φ => ∑ i, (p i).state O fun ω => lft (K i) *ᵥ φ ω
/-- The plan that makes a list of queries, each followed by a unitary. -/
def Plan.ofList : (l : List (Q × Matrix A A ℂ)) → (∀ s ∈ l, UniM s.2) → Plan A Q
  | [], _ => .stop
  | s :: l, u => .ask s.1 (.act 1 (fun _ => s.2) (by simpa using (u s (.head _)).1) fun _ => ofList l fun s h => u s (.tail _ h))
/-- S q on the output register Z and the memory M, when the work space W names the address q. -/
def atAddr {W Z Y M : Type} (ad : W → Q) (S : Q → Matrix (Z × M) (Z × M) ℂ) : Matrix ((W × Z × Y) × M) ((W × Z × Y) × M) ℂ :=
  of fun x' x => if x'.1.1 = x.1.1 ∧ x'.1.2.2 = x.1.2.2 then S (ad x.1.1) (x'.1.2.1, x'.2) (x.1.2.1, x.2) else 0
end general

variable {R C W Ω M : Type} [AddCommGroup R] [Fintype R] [DecidableEq R] [AddCommGroup C] [Fintype C] [DecidableEq C]
  [Fintype W] [Fintype Ω] [Fintype M] {ℓ : ℕ} [NeZero ℓ]
/-- The final state from the start state i, when construction queries go to f ω and primitive queries to S ω, whose memory starts in m. -/
def world (p : Plan (Regs W R C ℓ) (Query W R C ℓ)) (i : Regs W R C ℓ → ℂ) (f : Ω → Str R ℓ → R)
    (S : Ω → Addr R C → Matrix ((R × C) × M) ((R × C) × M) ℂ) (m : M) : Matrix (Regs W R C ℓ) (Regs W R C ℓ) ℂ :=
  p.state (fun ω q => q.mat (f ω) fun ad => atAddr ad (S ω)) fun _ x => if x.2 = m then i x.1 else 0
/-- The permutation as an oracle with no memory. -/
def perm (π : Equiv.Perm (R × C)) (q : Addr R C) : Matrix ((R × C) × Unit) ((R × C) × Unit) ℂ := pm fun x => (x.1 + ans π q, x.2)
/-- One query to F: add F at the string that the tables name, if any, to the last register. -/
def query {K O : Type} [Fintype K] [Fintype O] (F : Str R ℓ → R) (name : K → O → Option (Str R ℓ)) :
    Matrix ((R × C) × K × O × R) ((R × C) × K × O × R) ℂ :=
  pm fun x => (x.1, x.2.1, x.2.2.1, x.2.2.2 + ((name x.2.1 x.2.2.1).map F).getD 0)

end SpongeIndiff
