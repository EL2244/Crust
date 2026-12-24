import MoulinMajority.Counted.Proof.Coordinator.StageLayer
import MoulinMajority.Counted.Proof.Programs.TopNone
open Cost MoulinMajority.Approvals
noncomputable section
namespace MoulinMajority.Counted.Cheaters
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common MoulinMajority.Counted.Programs
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (X)
open MoulinMajority.OnBytes (Play Question Aim End tested)
variable {G : Setup} {α I' Q' α' : Type} (z : ℕ → Search G) (k : Kit G)

def noDuty : (x : Approvals.Call G) → Approvals.Reply x | .inl _ => none | .inr x => noReal x
def noPlay : (x : Play G) → x.Reply | .inl x => noDuty x | .inr _ => none
@[reducible] def gateBy (f : LayerOutput G (End G) → α) : Layer (Party G → Bytes) (Approvals.Reply (G := G)) (End G) (Party G → Bytes) (ByteMove.Reply (G := G)) α :=
  { approvalLayer k fun o : End G => tested o.1 with last := fun a s => f <$> (approvalLayer k fun o : End G => tested o.1).last a s }

def Tidy (w : Wires G) (l : List (Party G × KeyInfo)) : Prop := ByteMove.Matches w l ∧ (l.map (·.1)).Nodup ∧ ∀ y ∈ l, y.1 ∈ G.members y.2.committee
@[reducible] def probeL (α : Type) : Layer (Party G → Bytes) (ByteMove.Reply (G := G)) α (Party G → Bytes) (Vault.Reply (G := G)) (α × Bool) :=
  { wire k α with last := fun o s => .ask (.inl .look) fun y => if Tidy s y.2 then (o, ·) <$> ByteMove.probe s else pure (o, true) }
abbrev moves (M : ℕ) : ℕ := 2 ^ 8 * (M + 2)

def HubCert (c : ℕ) (p : Price) (s q : ℕ) : Prop := ∀ n < 2 ^ 256, Each k false c fun M E β π δ φ N u =>
  ∀ z b ψ [Searches E z b ψ], b + 2 ^ 30 ≤ β → ∃ S,
  CertTo' E δ M Play.isOra N (Coordinator.staged k n) (playPort z b N ⟨p.at π φ + s * G.n + q * ψ, 0, 0, 0⟩) (atop E (dutyPort β φ)) S
    hostKeys (sized b) hostKeys (ended b N) (2 ^ 12) (fun _ => u + 2 ^ 12) fun _ => u
def told (K : ℕ → ℕ → _root_.Cost.Rep (Approvals.Hosts G)) (b β N N' : ℕ) : _root_.Cost.Rep (LayerOutput G (End G)) :=
  _root_.Cost.both (ended b N) (_root_.Cost.both (_root_.Cost.both (sized 2) (sized β)) fun d w => ∃ j ≤ N', K β j d w)
def GateCert (K : ℕ → ℕ → _root_.Cost.Rep (Approvals.Hosts G)) (c : ℕ) (p : Prices4) (e : Price) : Prop := Each k false c fun M E β π δ φ N' u =>
  ∀ b N, b + 2 ^ 30 ≤ β → ∃ S,
  CertTo' E δ M isOra N' (gateBy k id) (dutyPort β (p.at π φ)) (atop E (wiredPort β φ)) S
    hostKeys (ended b N) hostKeys (told K b β N N') 64 (fun _ => e.at π φ + u) fun _ => u
def ProbeCert (s q m : ℕ) (p p' e : Price) : Prop := Each k false s fun M E β π δ φ N u => ∀ (α : Type) (r : _root_.Cost.Rep α), ∃ S,
  CertTo' E δ M ByteMove.isOra N (probeL k α) (realPort β ⟨max (p.at π φ) (p'.at π φ) + q * β * β, 0, 0, 0⟩) (atop E (vaultPort β φ)) S
    hostKeys r hostKeys (_root_.Cost.both r (sized 2)) ((m + π) * (G.n + 1)) (fun _ => e.at π φ + u) fun _ => u
end MoulinMajority.Counted.Cheaters
