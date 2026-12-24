import Refine.MoulinMajorityFull.Proof.KeyOpenHead
import Refine.MoulinMajorityFull.Proof.KeyOpenRun
import Refine.MoulinMajorityFull.Proof.OpenHalf
open Common Moulin.Proof MoulinMajority.Check
noncomputable section
namespace Refine.MoulinMajorityFull
open Classical Finset Shared.Games Moulin.Proof MoulinMajority
open Moulin.Engine (nth)
variable {G : Setup} (t : MoulinMajority.Task G) (i : Party G)

def omegaSent : Outgoing G OutputShares :=
  { body := fun o => { entry := fun _ => if i ∈ t.parties then o .seedCoin else 0 }, echo := t.parties, lists := i ∈ t.parties }

def keygenAfterOmega (rid : Dig) (no of : ℕ) (r : Broadcast G) (v : Vals) : PostCommit G (KeyInfo × (OutputShares → Vals)) := do
  let dq (k : ℕ) : ℤ := (r.sum k).1.valMinAbs
  let ω : Omega := (fun v l => (v l).1) v
  let A ← ask (.matrix (rhoOf ω)); let g ← ask (.weights rid ω)
  let (Tz, y) ← openBatched t i (1536, 0) (publicVectorShares A) fun o => cat (2, 0) (o .testBits) (rowsOn g (movedValues o))
  require ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c : ℕ, c < 1536 → (Tz c).1.val < 2 ^ 20 * q)
  require (∀ l : Fin 21, ((((y (2 + l)).1 - (r.sum (1280 + l)).1).valMinAbs - weigh g (dq ·) l : ℤ) : Fq) =
    (y l).2 + (rowsOn g r.sum l).2)
  pure (⟨no, of, t.committee, rhoOf ω, Moulin.Proof.reduced fun c => (Tz c).1⟩, fun o =>
    cut (2944, 1280) fun k => ((o .key k).1, (o .tieMask k).2 + dq k + (r.sum k).2))

theorem keygenHead_eq (rid : Dig) (no of : ℕ) : keygenHead t i rid no of =
    .send (sent24 t i) fun r _ => .send (omegaSent t i) fun _ l =>
      (fitted t.parties t.f l >>= fun co => pure (co 0)) >>= fun v => keygenAfterOmega t i rid no of r v := rfl

theorem spread_eq (n : ℕ × ℕ) (x more : OutputShares → Vals) (step : Step) : openBatched t i n x more step =
    spreadHead t n x step >>= fun own => (listing i t.parties t.parties (fun o => cat (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (own 0) (more o)) >>=
      fun l => fitted t.parties t.f l) >>= fun c =>
        pure (cut n fun k => c (k % (t.f + 1)) (k / (t.f + 1)), skip (ceilDiv n.1 (t.f + 1), ceilDiv n.2 (t.f + 1)) (c 0)) := rfl

def keygenTz (no of : ℕ) (r : Broadcast G) (ω : Omega) (A : Mat) (g : Weights) : PostCommit G (KeyInfo × (OutputShares → Vals)) := do
  let dq (k : ℕ) : ℤ := (r.sum k).1.valMinAbs
  let (Tz, y) ← openBatched t i (1536, 0) (publicVectorShares A) fun o => cat (2, 0) (o .testBits) (rowsOn g (movedValues o))
  require ((y 0).1 = 1 ∧ (y 1).1 = 1 ∧ ∀ c : ℕ, c < 1536 → (Tz c).1.val < 2 ^ 20 * q)
  require (∀ l : Fin 21, ((((y (2 + l)).1 - (r.sum (1280 + l)).1).valMinAbs - weigh g (dq ·) l : ℤ) : Fq) =
    (y l).2 + (rowsOn g r.sum l).2)
  pure (⟨no, of, t.committee, rhoOf ω, Moulin.Proof.reduced fun c => (Tz c).1⟩, fun o =>
    cut (2944, 1280) fun k => ((o .key k).1, (o .tieMask k).2 + dq k + (r.sum k).2))

end Refine.MoulinMajorityFull
