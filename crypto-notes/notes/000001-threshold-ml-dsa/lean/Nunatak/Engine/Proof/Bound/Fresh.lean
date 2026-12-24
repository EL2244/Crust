import Nunatak.Engine.Proof.Bound.FreshStep
import Nunatak.Engine.Proof.Bound.Game
import Nunatak.Engine.Proof.Bound.Budget
/-! # Fresh bytes: the first kind of slip

Each start or join draws 32 fresh bytes, which meet the own bytes of one of the `m` runs so far with chance at most
`m / 2^256`. With at most `R` runs on each path, a slip of kind fresh comes with chance at most `R (R - 1) / 2^257`, by a
potential that counts twice the pairs of runs still to come. -/
noncomputable section
namespace Nunatak.Engine.Bound
open Classical Finset Function Common Nunatak.Protocol Nunatak.Engine
open scoped ENNReal

/-- Twice the pairs of runs to come, with `m` runs now and `n` still to come: `2 n m + n (n - 1)`. -/
def pairs (n m : ℕ) : ℕ := 2 * n * m + n * (n - 1)
theorem pairs_step (k m : ℕ) : 2 * m + pairs k (m + 1) = pairs (k + 1) m := by
  unfold pairs
  cases k with
  | zero => simp
  | succ j => simp only [Nat.add_sub_cancel]; ring
theorem pairs_mono {n n' m m' : ℕ} (hn : n' ≤ n) (hm : m' ≤ m) : pairs n' m' ≤ pairs n m := by
  unfold pairs; gcongr

theorem card_B32 : (Fintype.card B32 : ℝ≥0∞) = 2 ^ 256 := by simp [B32]; norm_num

section
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable {F : Field₂} {M : EtaMac} [EarlyRule] (H : Bytes → Out) (expandA : Rho → Mat) (c : Corruption)
  (Fpr : PairKey → Sid → Seed F M)

/-- The potential of fresh bytes: a slip of kind fresh so far, and twice the pairs of runs to come over `2^257`. -/
def freshPot (n : ℕ) (st : RunSt F M) : ℝ≥0∞ :=
  ind (SlipKind.fresh ∈ st.1.1.slips) + (pairs n st.1.1.runs.length : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 257

theorem freshPot_mono {n n' : ℕ} (hn : n' ≤ n) (st st' : RunSt F M) (hk : FreshKeeps st.1.1 st'.1.1) :
    freshPot n' st' ≤ freshPot n st := by
  unfold freshPot
  gcongr
  · exact ind_mono hk.1
  · exact pairs_mono hn hk.2

theorem mean_own (z : RState F M) :
    mean (unif B32) (fun nb => ind (∃ r ∈ z.runs, r.own = nb)) ≤ (z.runs.length : ℝ≥0∞) / 2 ^ 256 := by
  have hS : ({nb | ∃ r ∈ z.runs, r.own = nb} : Set B32).encard ≤ z.runs.length := by
    have e : ({nb | ∃ r ∈ z.runs, r.own = nb} : Set B32) = ↑((z.runs.map (·.own)).toFinset) := by
      ext nb; simp
    rw [e, Set.encard_coe_eq_coe_finsetCard]
    exact_mod_cast (List.toFinset_card_le _).trans (List.length_map ..).le
  have := mean_unif_set _ _ hS
  rw [card_B32] at this
  exact this

theorem freshPot_step (a : Rho × Mat) (s : Pair) (piece : Party → ModPair) (keys : Party → PairKey)
    (x : FAsk F M (Wp H expandA)) (st : RunSt F M) (n : ℕ) (hn : (FAsk.isRun x).toNat ≤ n) :
    mean (engHost H expandA c Fpr a s piece keys x st) (fun r => freshPot (n - (FAsk.isRun x).toNat) r.2) ≤
      freshPot n st := by
  unfold engHost under
  rw [mean_map]
  rcases hx : FAsk.isRun x with _ | _
  · refine mean_le _ fun r hr => ?_
    have := lawWith_leaves (engine_freshKeeps _ a.2 c piece x hx st.1.1 st.1.2) st.2 r hr
    exact freshPot_mono (by simp) st _ this
  · obtain ⟨g, dg, d, K, e, hK⟩ := engine_run (Hook.random (Wp H expandA) c a s piece Fpr keys) a.2 c piece x hx
      st.1.1 st.1.2
    rw [hx] at hn
    simp only [Bool.toNat_true] at hn ⊢
    rw [e]
    split_ifs with hg
    · rw [mean_lawWith_sample_seq]
      obtain ⟨k, rfl⟩ : ∃ k, n = k + 1 := ⟨n - 1, by omega⟩
      simp only [Nat.add_sub_cancel]
      calc _ ≤ mean (unif B32) (fun nb => ind (SlipKind.fresh ∈ st.1.1.slips) + ind (∃ r ∈ st.1.1.runs, r.own = nb) +
              (pairs k (st.1.1.runs.length + 1) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 257) := by
            refine mean_mono _ fun nb _ => mean_le _ fun r hr => ?_
            have hd := lawWith_leaves (hK nb) st.2 r hr
            unfold freshPot
            refine add_le_add ?_ (ENNReal.div_le_div_right (by exact_mod_cast pairs_mono le_rfl hd.2) _)
            exact (ind_mono hd.1).trans (ind_or_le _ _)
        _ ≤ ind (SlipKind.fresh ∈ st.1.1.slips) + (st.1.1.runs.length : ℝ≥0∞) / 2 ^ 256 +
              (pairs k (st.1.1.runs.length + 1) : ℝ≥0∞) / (2 : ℝ≥0∞) ^ 257 := by
            rw [mean_add, mean_add, mean_const, mean_const]
            gcongr
            exact mean_own _
        _ = freshPot (k + 1) st := by
            unfold freshPot
            rw [← pairs_step, Nat.cast_add, ENNReal.add_div, add_assoc]
            congr 2
            rw [show (2 : ℝ≥0∞) ^ 257 = 2 * 2 ^ 256 from by rw [pow_succ, mul_comm], Nat.cast_mul, Nat.cast_ofNat,
              ENNReal.mul_div_mul_left _ _ (by norm_num) (by norm_num)]
    · rw [lawWith_pure, mean_pure]
      exact freshPot_mono (by omega) st _ (FreshKeeps.refl _)
theorem freshPot_start (n : ℕ) : freshPot n (runStart : RunSt F M) ≤ (n : ℝ≥0∞) ^ 2 / (2 : ℝ≥0∞) ^ 257 := by
  unfold freshPot runStart
  simp only [RState.init, List.not_mem_nil, ind_neg, not_false_eq_true, zero_add, List.length_nil]
  refine ENNReal.div_le_div_right ?_ _
  unfold pairs
  norm_cast
  simp only [mul_zero, zero_add, sq]
  exact Nat.mul_le_mul_left _ (Nat.sub_le _ _)
end

/-- **Fresh bytes**: the first slip is of kind fresh with chance at most `R² / 2^257` for `R` runs. -/
theorem firstFresh : FirstSlip .fresh := by
  intro _ H expandA F M Fpr c B b hB
  show (Wp H expandA).Pr (slipGame (Wp H expandA) c Fpr B .fresh) ≤ kindBound F b .fresh
  rw [pr_slipGame]
  have key : outer H expandA c Fpr (fun z => z.slips.head? = some .fresh) B ≤
      (b.runs : ℝ≥0∞) ^ 2 / (2 : ℝ≥0∞) ^ 257 := by
    unfold outer
    refine mean_le _ fun a _ => mean_le _ fun s _ => mean_le _ fun y _ => ?_
    unfold inner
    refine (mean_lawWith_le_budget _ FAsk.isRun (fun _ => True) freshPot
      (fun st : RunSt F M => ind (st.1.1.slips.head? = some .fresh)) (fun n st _ => ?_) (fun _ _ _ _ _ => trivial)
      (fun x st n _ hn => freshPot_step H expandA c Fpr a s _ y.2.1 x st n hn)
      (B.rest y.2.2) ((hB y.2.2).1.law) trivial).trans (freshPot_start _)
    exact (ind_mono fun e => List.mem_of_mem_head? e).trans le_self_add
  have hne : (b.runs : ℝ≥0∞) ^ 2 / (2 : ℝ≥0∞) ^ 257 ≠ ⊤ :=
    ENNReal.div_ne_top (by simp) (by simp)
  refine (ENNReal.toReal_mono hne key).trans (le_of_eq ?_)
  simp [kindBound, ENNReal.toReal_div, ENNReal.toReal_pow]
end Nunatak.Engine.Bound
