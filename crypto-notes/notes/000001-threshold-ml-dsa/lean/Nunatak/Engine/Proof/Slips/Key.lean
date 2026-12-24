import Nunatak.Engine.Proof.Slips.KeyCount
/-! # The chance that the first slip is of kind key

A key slip of the engine with random seeds means that a key is met in the host that keeps the keys (`tied_engine`). That host
lists or notes at most five keys for each join, adoption and dealer's answer, and one for each call of the digest or the MAC by
the forger (`run_small`). So `lazy_met` bounds the chance by the forger's budget. -/
noncomputable section
namespace Nunatak.Engine.Slips
open Classical Function Common Nunatak.Protocol Nunatak.Engine.Bound
open scoped ENNReal
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac}

variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) (c : Corruption) (Fpr : PairKey → Sid → Seed F M)
  (a : Rho × Mat) (sk : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
/-- A run of the engine with random seeds and a run of the engine over the host that keeps the keys end in related states. -/
theorem tied_start {α : Type} (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α) :
    Below (fun r r' => r.1 = r'.1 ∧ Notes r.2.1.1 r'.2.1.1 r'.2.2 ∧ Tie r.2.1.2 r.2.2 r'.2.1.2 r'.2.2)
      (lawWith (engHost H E c Fpr a sk piece keys) p runStart)
      (lawWith (under (keyHost c Fpr keys) (labelledEngine H E c a sk piece)) p
        ((RState.init F M, (⟨[], [], [], []⟩, 0)), LSt.init)) :=
  below_run (h := engHost H E c Fpr a sk piece keys) (h' := under (keyHost c Fpr keys) (labelledEngine H E c a sk piece))
    (s := runStart) (t := ((RState.init F M, (⟨[], [], [], []⟩, 0)), LSt.init))
    (Rel := fun u u' => Notes u.1.1 u'.1.1 u'.2 ∧ Tie u.1.2 u.2 u'.1.2 u'.2)
    (fun x u u' e => Below.map (tied_engine e.1 e.2 x)) p
    ⟨⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, fun _ h => by simp [runStart, RState.init] at h,
      fun h => by simp [runStart, RState.init] at h⟩,
      ⟨rfl, rfl, fun _ h => by simp [LSt.init] at h, List.Subperm.refl _, rfl⟩⟩
/-- In one run of the forger's second stage, with at most `n` joins, adoptions and dealer's answers and `m` calls of the digest and
the MAC, a key slip comes with chance at most `5 n (5 n + m) / 2^256`. -/
theorem run_key {α : Type} (p : Prog (FAsk F M (Wp H E)) (Two (Two (Wp H E).R (Call.Reply F M)) (RAsk.Reply F M)) α) {n m : ℕ}
    (hn : p.Calls FAsk.isRequest n) (hm : p.Calls FAsk.isKey m) :
    mean (lawWith (engHost H E c Fpr a sk piece keys) p runStart) (fun r => ind (SlipKind.key ∈ r.2.1.1.slips)) ≤
      (5 * n * (5 * n + m) : ℕ) / 2 ^ 256 := by
  have tie := tied_start H E c Fpr a sk piece keys p
  refine (tie _ (fun r => ind (Met r.2.2.fk r.2.2.hid)) fun r r' e => ind_mono e.2.1.met).trans ?_
  rw [← mean_lawWith_serve (keyHost c Fpr keys) (labelledEngine H E c a sk piece) p _ _ fun r => ind (Met r.2.fk r.2.hid)]
  exact lazy_met _ _ _ (run_small H E c Fpr a sk piece keys p hn hm)

/-- **The first slip is of kind key** with chance at most its term of the bound. -/
theorem firstSlip_key : FirstSlip .key := by
  intro _ H E F M Fpr c B b hb
  show (Wp H E).Pr _ ≤ _
  rw [pr_slipGame]
  have le : outer H E c Fpr (fun z => z.slips.head? = some .key) B ≤
      (5 * b.requests * (5 * b.requests + b.keys) : ℕ) / 2 ^ 256 := by
    refine mean_le _ fun a _ => mean_le _ fun s _ => mean_le _ fun y _ => ?_
    obtain ⟨-, -, -, hm, -, -, -, -, -, hn⟩ := hb y.2.2
    exact le_trans (mean_mono _ fun r _ => ind_mono fun h => List.mem_of_mem_head? h) (run_key H E c Fpr a s _ _ _ hn hm)
  refine (ENNReal.toReal_mono (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)) le).trans (le_of_eq ?_)
  simp only [ENNReal.toReal_div, ENNReal.toReal_natCast, ENNReal.toReal_pow, ENNReal.toReal_ofNat, kindBound, keyTerm]
  push_cast
  ring
end Nunatak.Engine.Slips
