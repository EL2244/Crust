-- Counterpart under static corruption: `MoulinMajority.Counted.Proof.Programs.Plan`.
import Cost.Proof.Join
import Moulin.Counted.Limit
import MoulinMajority.Adaptive.Counted.Proof.Code.Port
open Cost MoulinMajority.IdealSigner
noncomputable section
namespace MoulinMajority.Adaptive.Code
attribute [local instance] Bad.none
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof MoulinMajority Cost.Val Common
open Cost.Data (code)
open Common (Layer Nothing)
open Moulin.Proof.Box (Ora Output X)
variable {G : Setup} {I Q α I' Q' α' Z Z' : Type} {R : Q → Type} {R' : Q' → Type} {V : Z → Type} {V' : Z' → Type}

def masked : (x : Move G) → GameState G → x.Reply → x.Reply
  | .abort c, z, .disclosed keys d => .disclosed (fun j => if ∃ a ∈ z.1.runs[c]?, j ∈ seats a.transcript.task then keys j else 0) d
  | _, _, y => y

variable (k : Kit G)
def Each (gauss : Bool) (s : ℕ) (claim : Reduction → (E : Library) → (β π : ℕ) → ENNReal → Fees → (N u : ℕ) → Prop) : Prop :=
  ∃ M : Reduction, M.size ≤ s ∧ ∀ (E : Library) (β π : ℕ) [Lends E G k β π] (δ : ENNReal), (gauss → Gauss E δ π) →
    ∀ φ N u, N < 2 ^ 290 → claim M E β π δ φ N u
open MoulinMajority.Reduction
def OneCert (s : ℕ) (p : Prices4) (e : Price) : Prop := ∀ κ < G.maxKeys, Each k true s fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Call.isOra N (oneKey G.caps κ) (boxPort β (p.at π φ)) (atop E (boxPort β φ)) S any (output β) any (output β)
    (e.at π φ) (fun _ => e.at π φ + u) fun _ => u
def CoreOfCert (s : ℕ) (p : Prices4) (e : Price) : Prop := Each k true s fun M E β π δ φ N u => ∃ S,
  CertTo' E δ M Call.isOra N (keyFree G.caps) (boxPort β (p.at π φ)) (asking (askPort β φ) (oraPort β φ.ora)) S any (output β)
    (fun A w => w = code A) (claimed β) (e.at π φ) (fun _ => e.at π φ + u) (fun _ => u) ∧
  ∀ j c x t, S j c x t → t.fst = code (rhoOf x.2.1, x.1)
end MoulinMajority.Adaptive.Code
