import MoulinMajority.Counted.Proof.Programs.Plan
open Cost
noncomputable section
namespace MoulinMajority.Counted.Programs
open Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority
open Moulin.Proof.Box (X)
variable {G : Setup} (k : Kit G)
def CoreCut {α : Type} (last : α → State G → X Bool) (r : ℕ → _root_.Cost.Rep α) (s : ℕ) (p : Prices4) (e : Price) : Prop :=
  Each k false s fun M E β π δ φ N u => ∃ S,
    CertTo' E δ M Beneath.isOra N (core last) (beneathPort β (p.at π φ) false) (asking (secPort β φ) (oraPort β φ.move)) S
      hostKeys (r β) hostKeys (sized 2) (e.at π φ) (fun _ => e.at π φ + u) fun _ => u
def WireTwo (s q n : ℕ) (p p' : Price) : Prop := Each k false s fun M E β π δ φ N u => ∀ (α : Type) (r : _root_.Cost.Rep α), ∃ S,
  CertTo' E δ M ByteMove.isOra N (wire k α) (realPort β ⟨max (p.at π φ) (p'.at π φ) + q * β * β, 0, 0, 0⟩) (atop E (vaultPort β φ)) S
    hostKeys r hostKeys r ((n + π) * (G.n + 1)) (fun _ => u + 16) fun _ => u
end MoulinMajority.Counted.Programs
