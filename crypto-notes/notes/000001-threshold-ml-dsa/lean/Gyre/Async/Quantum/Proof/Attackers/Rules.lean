import Gyre.Async.Quantum.Proof.Attackers.Tools
import Common.OracleGames.Statement.TellBoth
import Quantum.Statement.Looks
open Common.HashChain
noncomputable section
namespace Common
open Classical
variable {Q X α : Type} {R : Q → Type} {Y : X → Type} {o k : Q → Bool}
theorem Hide.ResistsOn.alike {β : X → X} {D D' : Hide.Player R Y α} (h : Alike D D') {μ x e : ℝ}
    (r : Hide.ResistsOn β D μ x e) : Hide.ResistsOn β D' μ x e := fun Z V C out ok st hid => by
  rw [← Hide.Alike.chance_eq C h, ← Hide.Alike.chance_eq C h]; exact r Z V C out ok st hid
theorem Hide.Returns.alike {β : X → X} {D D' : Hide.Player R Y α} (h : Alike D D') {μ x e : ℝ}
    (r : Hide.Returns β D μ x e) : Hide.Returns β D' μ x e := fun Z V C out ok st hid => by
  rw [← Hide.Alike.chance_eq C h, ← Hide.Alike.chance_eq C h]; exact r Z V C out ok st hid
theorem Link.chance_alike {W X Y T : Type} [Fintype Y] [Nonempty Y] (Γ : Game W X Y T)
    (H : W → Relay R fun _ : Probe X => Y) {p p' : Prog Q R α} (h : Alike p p') :
    chance Γ (fun w => (fun _ => ()) <$> (H w).run p) = chance Γ fun w => (fun _ => ()) <$> (H w).run p' := by
  unfold chance
  exact congrArg (fun m : PMF Bool => (m true).toReal) (Alike.lazy_eq (Alike.bind_right _ fun w =>
    Alike.bind_left (Alike.serve_left (Alike.fmap (Alike.run (H w) h) _) _ _) _) _ _)
theorem HashChain.Resists.alike {p p' : Prog Q R α} (h : Alike p p') {z n m e} (r : Resists o k p z n m e) :
    Resists o k p' z n m e := fun W X Y T _ _ Γ H ok fit => by
  rw [← Link.chance_alike Γ H h]
  exact r W X Y T Γ H ok fun w => ⟨(Alike.fits h).2 (fit w).1, (Alike.fits h).2 (fit w).2.1, (fit w).2.2⟩
end Common

namespace Quantum
open Classical Common
variable {I Q α : Type} {R : Q → Type} {o k : Q → Bool} {A : Attacker I Q R α} {p : I → Prog Q R α} {j q d h : ℕ}
theorem outer_nonneg (q d : ℕ) (μ : ℝ) : 0 ≤ outer q d μ := by unfold outer; positivity
theorem inner_nonneg (h : ℕ) {μ : ℝ} (hμ : 0 ≤ μ) : 0 ≤ inner h μ := by unfold inner; positivity
theorem link_nonneg (z ε c δ n m) : 0 ≤ chainBound z ε c δ n m := sq_nonneg _

theorem HideOn.stems (r : HideOn) {stem : Q → Q} (a : A.Meets o (Stems o stem · [] 1) q d h)
    (hp : ∀ i, Alike (p i) (A.shadow i)) (i : I) (μ : ℝ) :
    Hide.ResistsOn stem (Hide.playerLaw o (p i)) μ (outer q d μ) (inner h μ) ∧
    Hide.Returns stem (Hide.playerLaw o (p i)) μ (outer q d μ) (inner h μ) := by
  have key := r Q α R (A.at i) o stem 1 q d h μ (a.at i)
  simp only [Nat.cast_one, one_mul] at key
  exact ⟨Hide.ResistsOn.alike ((hp i).symm.playerLaw o) fun Z V C out ok st hid => key Z V C out ok st hid true,
    Hide.Returns.alike ((hp i).symm.playerLaw o) fun Z V C out ok st hid => key Z V C out ok st hid false⟩
theorem HashChainLooks.«at» (r : HashChainLooks) (a : A.Meets o (Marked o k) q d h) (hp : ∀ i, Alike (p i) (A.shadow i)) (i : I)
    (z : Sizes) (n m : ℕ) {ε : ℝ} (hε : 0 ≤ ε) (hz : ∀ r < z.R, z.ε r ≤ ε) :
    Resists o k (p i) z n m (min (chainBound z ε (q + h) (d + h) n m) (chainBound z ε q d (n + h) (m + h))) :=
  Resists.alike (hp i).symm (r Q α R (A.at i) o k q d h z n m ε
    ((a.mono (fun _ hx => (Bool.and_eq_true_iff.1 hx).1) (fun _ => id) le_rfl le_rfl le_rfl).at i) hε hz)

end Quantum
