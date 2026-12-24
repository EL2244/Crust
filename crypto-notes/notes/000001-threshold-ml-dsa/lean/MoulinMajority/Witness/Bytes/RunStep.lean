import Common.Hops.Proof.Eval
import Common.Hops.Proof.LawVia
import Common.Tools.Prog
import Shared.Gauss.Hints.HintRing
import Moulin.Model.Window.Defs
import MoulinMajority.Model.Task
open Common.Hop
noncomputable section
namespace MoulinMajority.OnBytes.Witness
open Classical Shared.Games Common
open Common (Game)
variable {I Q α β γ : Type} {R : Q → Type}

def Step (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (x : Q) (s : Γ.σ) (r : R x) (s' : Γ.σ) : Prop :=
  (r, s') ∈ (fixed g (raise (Γ.host x s))).support
def Goes (Γ : Game I R α) (g : (z : Γ.Z) → Γ.V z) (s : Γ.σ) (p : Prog Q R β) (a : β) (σ : Γ.σ) : Prop :=
  (a, σ) ∈ (fixed g (raise (p.serve Γ.host s))).support

variable {Γ : Game I R α} {g : (z : Γ.Z) → Γ.V z}

theorem goes_ret (s : Γ.σ) (a : β) : Goes Γ g s (.ret a) a s := (PMF.mem_support_pure_iff _ _).2 rfl
theorem goes_ask {s s' σ : Γ.σ} {x : Q} {k : R x → Prog Q R β} {r : R x} {a : β} (h₁ : Step Γ g x s r s')
    (h₂ : Goes Γ g s' (k r) a σ) : Goes Γ g s (.ask x k) a σ := by
  unfold Goes
  rw [show (Prog.ask x k).serve Γ.host s = Γ.host x s >>= fun y => (k y.1).serve Γ.host y.2 from rfl, raise_bind,
    fixed_bind, PMF.mem_support_bind_iff]
  exact ⟨(r, s'), h₁, h₂⟩
end MoulinMajority.OnBytes.Witness
