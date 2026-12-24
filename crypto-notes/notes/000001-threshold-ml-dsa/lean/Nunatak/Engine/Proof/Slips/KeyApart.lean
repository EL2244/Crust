import Nunatak.Engine.Proof.Slips.Key
/-! # A first slip of another kind, with private tables

The chance that the first slip is of a kind other than key may be bounded in the engine over the host with private tables, in
which the forger cannot reach the calls under hidden keys. The step costs the chance that a key is met. -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (Fpr : PairKey → Sid → Seed F M)
  (a : Rho × Mat) (sk : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
/-- **A first slip of a kind other than key** is at most as likely as with private tables, plus the chance that a key is met,
for a run with at most `n` joins, adoptions and dealer's answers and `m` calls of the digest and the MAC. -/
theorem first_apart {k : SlipKind} (hk : k ≠ .key) {α : Type}
    (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α) {n m : ℕ}
    (hn : p.Calls FAsk.isRequest n) (hm : p.Calls FAsk.isKey m) :
    mean (lawWith (engHost H E c Fpr a sk piece keys) p runStart) (fun r => ind (r.2.1.1.slips.head? = some k)) ≤
      mean (lawWith (apartHost H E c Fpr a sk piece keys) p apartStart) (fun r => ind (r.2.1.1.slips.head? = some k)) +
        (5 * n * (5 * n + m) : ℕ) / 2 ^ 256 := by
  refine (tied_start H E c Fpr a sk piece keys p _ (fun r => ind (r.2.1.1.slips.head? = some k))
    fun r r' e => ind_mono fun h => ?_).trans ?_
  · rw [e.2.1.slips]
    obtain ⟨tl, h⟩ := List.head?_eq_some_iff.1 h
    simp [h, hk]
  rw [← mean_lawWith_serve (keyHost c Fpr keys) (labelledEngine H E c a sk piece) p _ _
    fun r => ind (r.1.2.1.slips.head? = some k)]
  refine (lazy_apart _ _ _ (run_small H E c Fpr a sk piece keys p hn hm) fun r => r.2.1.slips.head? = some k).trans (le_of_eq ?_)
  rw [mean_lawWith_serve]
  rfl
end Nunatak.Engine.Slips
