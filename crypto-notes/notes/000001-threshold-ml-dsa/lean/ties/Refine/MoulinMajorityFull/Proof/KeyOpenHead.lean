import Refine.MoulinMajorityFull.Proof.Game.Field
import MoulinMajority.Model.Online
open Common
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
variable {G : Setup} (t : MoulinMajority.Task G) (i : Party G)

def keygenHead (rid : Dig) (no of : ℕ) : PostCommit G (KeyInfo × (OutputShares → Vals)) := do
  let (r, _) ← exchange { body := fun o =>
    { sum := cut (1301, 1301) (((1, -1) : Twin) • (weightIn t.dealers.toFinset i • movedValues o - o .wideMask) + o .pad) } }
  let dq (k : ℕ) : ℤ := (r.sum k).1.valMinAbs
  let ω : Omega := (fun v l => (v l).1) (← openChecked t i (· .seedCoin))
  let A ← ask (.matrix (rhoOf ω)); let g ← ask (.weights rid ω)
  let (Tz, y) ← openBatched t i (1536, 0) (publicVectorShares A) fun o => cat (2, 0) (o .testBits) (rowsOn g (movedValues o))
  require ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c < 1536, (Tz c).1.val < 2 ^ 20 * q)
  require (∀ l : Fin 21, ((((y (2 + l)).1 - (r.sum (1280 + l)).1).valMinAbs - weigh g (dq ·) l : ℤ) : Fq) =
    (y l).2 + (rowsOn g r.sum l).2)
  pure (⟨no, of, t.committee, rhoOf ω, reduced fun c => (Tz c).1⟩, fun o =>
    cut (2944, 1280) fun k => ((o .key k).1, (o .tieMask k).2 + dq k + (r.sum k).2))

omit t i in
theorem flow_bind_assoc {O Q : Type} {R : Q → Type} {β γ δ : Type} (p : PartySteps G O Q R β) (f : β → PartySteps G O Q R γ)
    (h : γ → PartySteps G O Q R δ) : (p >>= f) >>= h = p >>= fun a => f a >>= h := by
  show (p.bind f).bind h = p.bind fun a => (f a).bind h
  induction p with
  | done b => rfl
  | fail => rfl
  | send m k ih => simp only [PartySteps.bind, ih]
  | ask x k ih => simp only [PartySteps.bind, ih]
omit t i in
theorem flow_pure_bind {O Q : Type} {R : Q → Type} {β γ : Type} (b : β) (f : β → PartySteps G O Q R γ) :
    (pure b : PartySteps G O Q R β) >>= f = f b := rfl

theorem keygen_eq (rid : Dig) (no of : ℕ) :
    keygenFinish t i rid no of = keygenHead t i rid no of >>= fun p => storing t.parties p.1 p.2 := by
  unfold keygenFinish keygenHead
  simp only [flow_bind_assoc, flow_pure_bind]
end Refine.MoulinMajorityFull
