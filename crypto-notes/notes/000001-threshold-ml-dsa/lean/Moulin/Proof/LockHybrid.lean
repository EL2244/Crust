import Moulin.Statement.Locks
import Moulin.Proof.Parallel
/-! # Conditional release with locks: the hybrid game

The proof passes through a hybrid game. It answers round 2 and the locks as the ideal game does, from a uniform `u` and
the outcome, but it keeps the real seed and the real stream, and shows the response as `z + G(ks)`. The first step
compares it with the real game, one attempt at a time, at `P^-3` each (`Moulin.Proof.LockRelease`). The second compares it with
the ideal game: the two differ only when `hide` meets a seed that has not shown, `P^-6` a call (`Moulin.Proof.LockSeeds`). -/
noncomputable section
namespace Moulin.Locks
open Classical Common Finset Function Moulin.Proof
variable (ρ : Row) {m : ℕ} (p : Fin m)

/-- The phases of one attempt in the real and the hybrid game, on one type. -/
inductive Mix (m : ℕ)
  | startR | startH
  | real (S : Shares m)
  | hyb (v : Fp) (cel : Fin 120) (C : Shares m) (u : F)
  | done

/-- The locks of the hybrid game: on a clean reply to a passing attempt, lock `l` shows the seed and the other is
uniform; otherwise both are uniform. -/
def hybLocks (C : Shares m) (v' : Fp) (δ₂ : F) (ks : F × F) : Option (Fin 2) → PMF (Fin 2 → Fin (2 * m) → F)
  | some l => (unif (Fin (2 * m) → F)).map fun W l' => if l' = l then place p ks - C.lock ρ v' δ₂ l else W
  | none => unif _

/-- Both games, once the seed is drawn. -/
def mixAt : (x : Call m) → Seed → Mix m → PMF (x.Reply × (Option Seed × Mix m))
  | .second v cel C, s, .startR => (unif (Keys m)).map fun K =>
      (some (total v cel K - C).second, (some s, .real (total v cel K - C)))
  | .second v cel C, s, .startH => (unif F).map fun u => (some (u - C.second), (some s, .hyb v cel C u))
  | .third v' δ₂ z, s, .real S => s.read.map fun r =>
      (some (fun l => S.lock ρ v' δ₂ l + place p s.ks, z + r.1), (some r.2, .done))
  | .third v' δ₂ z, s, .hyb v cel C u => s.read.bind fun r =>
      (hybLocks ρ p C v' δ₂ s.ks (if v' = v ∧ δ₂ = u then outcome ρ v cel else none)).map fun L =>
        (some (L, z + r.1), (some r.2, .done))
  | .hide k, s, t => if k = s.ks then s.read.map fun r => (some r.1, (some r.2, t)) else .pure (none, (some s, t))
  | .second .., s, t => .pure (none, (some s, t))
  | .third .., s, t => .pure (none, (some s, t))
def mix (x : Call m) (σ : Option Seed × Mix m) : PMF (x.Reply × (Option Seed × Mix m)) :=
  (Seed.get σ.1).bind fun s => mixAt ρ p x s σ.2

/-- The real game's phases inside `Mix`. -/
def ofReal : Option Seed × Phase (Shares m) → Option Seed × Mix m
  | (o, .start) => (o, .startR) | (o, .sent S) => (o, .real S) | (o, .done) => (o, .done)

end Moulin.Locks
