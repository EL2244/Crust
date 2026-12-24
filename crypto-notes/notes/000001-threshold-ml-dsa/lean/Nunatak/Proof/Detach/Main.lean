import Nunatak.Proof.Detach.Local
import Nunatak.Proof.StrongPlan
/-! # The first phase: each attempt detached from the later attempts on its nonce

For each τ, the games at depths τ and τ + 1 differ only at attempts whose previous attempt on the nonce is τ. On runs in
which attempt τ is opened they agree (`opened_eq`). On the other runs attempt τ reads its masks only through `A m_J - m'_J`,
so each game there is its distinguisher on a true sample (`real_erase`). On a uniform sample the two distinguishers agree,
since attempt τ then shows a view that is uniform whatever the nonce's hidden piece (`Hides`), which is therefore drawn
afresh as well by the next attempt as by none (`defer_eq`). So each hop costs exactly the difference of the two MLWE
advantages, and the hops telescope. -/
noncomputable section
namespace Nunatak.Detach
open Classical Finset Function Common Cut
open LowerBounds.Exact (law fixedHash)
open scoped BigOperators ENNReal

/-- The stop at attempt τ. -/
def stopAt (τ j : ℕ) : Bool := decide (j = τ)

section Hop
variable (H : Bytes → Out) (A : Mat) (s : Pair) (pk : PK) (strong : Bool) (p : Run) (τ : ℕ)

/-- A run's chance of a win under a kernel. -/
def runVal (k : Kern) : ℝ≥0∞ :=
  mean (lawWith (Cut.host false (Gyre.Online.muOf H pk) k) p St.empty) (Cut.wins H pk strong)
/-- A run's chance of a win on a run that has stopped. -/
def stoppedVal (k : Kern) : ℝ≥0∞ := mean (lawWith (Cut.host false (Gyre.Online.muOf H pk) k) p St.empty) fun r =>
  valid H pk r.1 * ind ((if strong then (r.1.1, some r.1.2) ∉ r.2.log else r.1.1 ∉ r.2.log.map Prod.fst) ∧
    r.2.stopped = true)

/-- The win at the end, as a function of the forgery, the log and the flag. -/
def winsF (o : Bytes × Sig) (l : Log) (st : Bool) : ℝ≥0∞ :=
  valid H pk o * ind ((if strong then (o.1, some o.2) ∉ l else o.1 ∉ l.map Prod.fst) ∧ st = false)
theorem wins_eq : Cut.wins H pk strong = fun r => winsF H pk strong r.1 r.2.log r.2.stopped := rfl
theorem winsF_true (o : Bytes × Sig) (l : Log) : winsF H pk strong o l true = 0 := by simp [winsF]

theorem gK_withStops (d : ℕ) (stop stop' : ℕ → Bool) : withStops stop (gK H A s d stop') = gK H A s d stop := by
  funext j J X prev P msg mu
  simp only [withStops, gK, PMF.map_bind, PMF.map_comp]
  rfl

theorem gK_stops (d : ℕ) : KStops τ (gK H A s d (stopAt τ)) := by
  intro j J X prev P msg mu g hg
  simp only [gK, PMF.mem_support_bind_iff, PMF.mem_support_map_iff] at hg
  obtain ⟨X', -, p', -, rfl⟩ := hg
  rfl

theorem erase_erase (k : Kern) : Kern.erase (Kern.erase k) = Kern.erase k := by
  funext j J X prev P msg mu
  simp only [Kern.erase, PMF.map_comp]
  congr 1; funext g
  simp only [Function.comp, Gives.erase]
  split_ifs <;> simp_all

theorem pK_indep (d : ℕ) (b b' : Vec 6 Fq) (j : ℕ) (J : Piece) (X : Piece → NoncePiece) (prev : Option ℕ)
    (P : Piece → AttemptPiece) (msg mu : Bytes) (hj : j ≠ τ) :
    pK H A s d τ b j J X prev P msg mu = pK H A s d τ b' j J X prev P msg mu := by
  simp only [pK, hj, if_false]

/-- The mean over a sample of the runs with that sample at attempt τ is the run with the sample drawn there. -/
theorem mean_runVal (d : ℕ) (ν : PMF (Vec 6 Fq)) :
    mean ν (fun b => runVal H pk strong p (pK H A s d τ b)) =
      runVal H pk strong p (Kern.mix ν fun b => pK H A s d τ b) := by
  unfold runVal
  rw [← mix_run false _ ν _ τ (fun b b' j J X prev P msg mu hj => pK_indep H A s τ d b b' j J X prev P msg mu hj) p,
    mean_bind]

/-- **The game at depth `d` splits** into its distinguisher on a true sample and the runs in which τ is opened. -/
theorem game_split (d : ℕ) : runVal H pk strong p (gK H A s d fun _ => false) =
    mean (maskKey.map (Common.image A)) (fun b => runVal H pk strong p (pK H A s d τ b)) +
      stoppedVal H pk strong p (gK H A s d (stopAt τ)) := by
  have h1 : runVal H pk strong p (gK H A s d fun _ => false) =
      mean (lawWith (Cut.host false (Gyre.Online.muOf H pk) (gK H A s d (stopAt τ))) p St.empty)
        (fun r => Cut.wins H pk strong (r.1, unstop r.2)) := by
    unfold runVal
    rw [← gK_withStops H A s d (fun _ => false) (stopAt τ), unstop_mean, gK_withStops]
  rw [h1, mean_runVal, stoppedVal]
  rw [show (fun r : (Bytes × Sig) × St => Cut.wins H pk strong (r.1, unstop r.2)) = fun r =>
      Cut.wins H pk strong r + valid H pk r.1 * ind ((if strong then (r.1.1, some r.1.2) ∉ r.2.log
        else r.1.1 ∉ r.2.log.map Prod.fst) ∧ r.2.stopped = true) from funext fun r => by
    cases h : r.2.stopped <;> simp [Cut.wins, unstop, h]]
  rw [mean_add]
  refine congrArg (· + _) ?_
  unfold runVal
  rw [wins_eq]
  exact erase_eq _ (real_erase H A s d τ).symm _ (winsF_true H pk strong) p

/-- **Runs in which τ is opened** do not tell depth τ from depth τ + 1. -/
theorem stopped_eq : stoppedVal H pk strong p (gK H A s τ (stopAt τ)) = stoppedVal H pk strong p (gK H A s (τ + 1) (stopAt τ)) := by
  refine opened_eq _ (gK_stops H A s τ τ) (gK_stops H A s τ (τ + 1)) (fun j J X prev P msg mu hp => ?_)
    (fun r hr => by simp [hr]) p
  have e : below τ prev = below (τ + 1) prev := by
    rcases prev with _ | q
    · rfl
    · have : q ≠ τ := fun h => hp (by rw [h])
      simp only [below, Option.elim_some, decide_eq_decide]; omega
  simp only [gK, fresh, freshIf, e]

/-- **On a uniform sample** the distinguishers at depths τ and τ + 1 agree. -/
theorem uniform_eq (hH : Hides) (d : ℕ) (hd : d = τ ∨ d = τ + 1) :
    mean (unif (Vec 6 Fq)) (fun b => runVal H pk strong p (pK H A s d τ b)) =
      runVal H pk strong p (uK H A s τ (star τ)) := by
  rw [mean_runVal]
  unfold runVal
  rw [wins_eq, erase_eq _ (erase_erase _).symm _ (winsF_true H pk strong) p, uniform_erase hH]
  exact defer_eq _ (uK_K1 H A s hd) (uK_K2 H A s τ d) (uK_K3 H A s τ) _ p
end Hop

section Top
variable (H : Bytes → Out) (expandA : Rho → Mat) (B : Forger (.plain H expandA))

/-- The chance of a win, over the matrix and the key, as a function of both. -/
def avg (F : Rho × Mat → Pair → ℝ≥0∞) : ℝ≥0∞ :=
  mean (law ((World.plain H expandA).matrix : Gyre.Online.Closed (Rho × Mat))) fun a => mean Stock.key fun s => F a s

theorem law_avg' {β : Type} (ν : PMF β) (Q : Rho × Mat → β → Gyre.Online.Closed Prop) :
    law (((World.plain H expandA).matrix : Gyre.Online.Closed (Rho × Mat)) >>= fun a =>
      (sample ν : Gyre.Online.Closed β) >>= fun b => Q a b) True =
      mean (law ((World.plain H expandA).matrix : Gyre.Online.Closed (Rho × Mat))) fun a =>
        mean ν fun b => law (Q a b) True := by
  rw [← mean_ind_true]
  erw [Gyre.Online.law_bind, mean_bind]
  refine congrArg _ (funext fun a => ?_)
  erw [Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]
  exact congrArg _ (funext fun s => mean_ind_true _)

theorem law_avg (Q : Rho × Mat → Pair → Gyre.Online.Closed Prop) :
    law (((World.plain H expandA).matrix : Gyre.Online.Closed (Rho × Mat)) >>= fun a =>
      (sample Stock.key : Gyre.Online.Closed Pair) >>= fun s => Q a s) True = avg H expandA fun a s => law (Q a s) True := by
  rw [← mean_ind_true]
  erw [Gyre.Online.law_bind, mean_bind]
  refine congrArg _ (funext fun a => ?_)
  erw [Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]
  exact congrArg _ (funext fun s => mean_ind_true _)

theorem avg_add (F G : Rho × Mat → Pair → ℝ≥0∞) : avg H expandA (fun a s => F a s + G a s) =
    avg H expandA F + avg H expandA G := by
  simp only [avg, mean_add]

theorem avg_le_one (F : Rho × Mat → Pair → ℝ≥0∞) (h : ∀ a s, F a s ≤ 1) : avg H expandA F ≤ 1 :=
  mean_le_one _ fun a => mean_le_one _ fun s => h a s

theorem runVal_le_one (pk : PK) (strong : Bool) (p : Run) (k : Kern) : runVal H pk strong p k ≤ 1 :=
  mean_le_one _ fun _ => mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _)

/-- The game at depth `d`, over the matrix and the key. -/
def gameAt (strong : Bool) (d : ℕ) : ℝ≥0∞ := avg H expandA fun a s =>
  runVal H (PK.of a (image a.2 s)) strong (B (a, image a.2 s)) (gK H a.2 s d fun _ => false)
/-- The distinguisher at depth `d` with its sample at attempt τ drawn from `ν a`. -/
def testAt (strong : Bool) (d τ : ℕ) (ν : Rho × Mat → PMF (Vec 6 Fq)) : ℝ≥0∞ := avg H expandA fun a s =>
  mean (ν a) fun b => runVal H (PK.of a (image a.2 s)) strong (B (a, image a.2 s)) (pK H a.2 s d τ b)

theorem pr_detached (d : ℕ) : (World.plain H expandA).Pr (detachedGame (.plain H expandA) d B) =
    (gameAt H expandA B false d).toReal := by
  refine congrArg ENNReal.toReal ((law_avg H expandA _).trans ?_)
  refine congrArg _ (funext fun a => funext fun s => ?_)
  exact (play_cut H expandA false B a s _).trans (by rw [kern_detached]; rfl)

theorem pr_detachedStrong (d : ℕ) : (World.plain H expandA).Pr (detachedStrong (.plain H expandA) d B) =
    (gameAt H expandA B true d).toReal := by
  refine congrArg ENNReal.toReal ((law_avg H expandA _).trans ?_)
  refine congrArg _ (funext fun a => funext fun s => ?_)
  exact (play_cut H expandA true B a s _).trans (by rw [kern_detached]; rfl)

theorem pr_game (strong : Bool) : (World.plain H expandA).Pr (game (.plain H expandA) strong B) =
    (gameAt H expandA B strong 0).toReal := by
  refine congrArg ENNReal.toReal ((law_avg H expandA _).trans ?_)
  refine congrArg _ (funext fun a => funext fun s => ?_)
  exact (play_cut H expandA strong B a s _).trans (by rw [kern_true]; rfl)

/-- The advantage of a distinguisher that runs the game with its sample at attempt τ. -/
theorem mlwe_of (strong : Bool) (d τ : ℕ) (D : (World.plain H expandA).Distinguisher (Vec 6 Fq))
    (hD0 : ∀ a b, D a b = (do
      let s ← sample Stock.key
      play (.plain H expandA) strong B a s (probeAnswer (.plain H expandA) d a s b τ))) :
    (World.plain H expandA).mlwe maskKey D = (testAt H expandA B strong d τ fun a => maskKey.map (Common.image a.2)).toReal -
      (testAt H expandA B strong d τ fun _ => unif (Vec 6 Fq)).toReal := by
  unfold World.mlwe lwe
  have hD (a : Rho × Mat) (b : Vec 6 Fq) : law (D a b) True =
      mean Stock.key fun s => runVal H (PK.of a (image a.2 s)) strong (B (a, image a.2 s)) (pK H a.2 s d τ b) := by
    rw [hD0, ← mean_ind_true]
    erw [Gyre.Online.law_bind, Gyre.Online.law_sample, mean_bind]
    refine congrArg _ (funext fun s => ?_)
    rw [mean_ind_true]
    exact (play_cut H expandA strong B a s _).trans (by rw [kern_probe]; rfl)
  have hR : law (((World.plain H expandA).matrix : Gyre.Online.Closed (Rho × Mat)) >>= fun a =>
      (sample maskKey : Gyre.Online.Closed Pair) >>= fun s' => (D a (Common.image a.2 s') : Gyre.Online.Closed Prop)) True =
      testAt H expandA B strong d τ fun a => maskKey.map (Common.image a.2) := by
    refine (law_avg' H expandA maskKey fun a s' => D a (Common.image a.2 s')).trans ?_
    unfold testAt avg
    refine congrArg _ (funext fun a => ?_)
    simp only [hD]
    rw [mean_comm]
    exact congrArg _ (funext fun s => (mean_map maskKey (Common.image a.2) fun b =>
      runVal H (PK.of a (image a.2 s)) strong (B (a, image a.2 s)) (pK H a.2 s d τ b)).symm)
  have hU : law (((World.plain H expandA).matrix : Gyre.Online.Closed (Rho × Mat)) >>= fun a =>
      (sample (unif (Vec 6 Fq)) : Gyre.Online.Closed (Vec 6 Fq)) >>= fun b => (D a b : Gyre.Online.Closed Prop)) True =
      testAt H expandA B strong d τ fun _ => unif (Vec 6 Fq) := by
    refine (law_avg' H expandA (unif (Vec 6 Fq)) fun a b => D a b).trans ?_
    unfold testAt avg
    refine congrArg _ (funext fun a => ?_)
    simp only [hD]
    rw [mean_comm]
  exact congrArg₂ (fun x y : ℝ≥0∞ => x.toReal - y.toReal) hR hU

/-- **One hop**: the games at depths τ and τ + 1 differ by the difference of the advantages of their distinguishers. -/
theorem hop (hH : Hides) (strong : Bool) (τ : ℕ) :
    (gameAt H expandA B strong τ).toReal - (gameAt H expandA B strong (τ + 1)).toReal =
      ((testAt H expandA B strong τ τ fun a => maskKey.map (Common.image a.2)).toReal -
        (testAt H expandA B strong τ τ fun _ => unif (Vec 6 Fq)).toReal) -
      ((testAt H expandA B strong (τ + 1) τ fun a => maskKey.map (Common.image a.2)).toReal -
        (testAt H expandA B strong (τ + 1) τ fun _ => unif (Vec 6 Fq)).toReal) := by
  set Z : ℕ → ℝ≥0∞ := fun d => avg H expandA fun a s =>
    stoppedVal H (PK.of a (image a.2 s)) strong (B (a, image a.2 s)) (gK H a.2 s d (stopAt τ))
  have split (d : ℕ) : gameAt H expandA B strong d =
      testAt H expandA B strong d τ (fun a => maskKey.map (Common.image a.2)) + Z d := by
    unfold gameAt testAt
    rw [← avg_add]
    exact congrArg _ (funext fun a => funext fun s => game_split H a.2 s _ strong _ τ d)
  have hZ : Z τ = Z (τ + 1) := by
    simp only [Z]
    exact congrArg (avg H expandA) (funext fun a => funext fun s => stopped_eq H a.2 s _ strong _ τ)
  have hU : testAt H expandA B strong τ τ (fun _ => unif (Vec 6 Fq)) =
      testAt H expandA B strong (τ + 1) τ (fun _ => unif (Vec 6 Fq)) := by
    unfold testAt
    refine congrArg _ (funext fun a => funext fun s => ?_)
    exact (uniform_eq H a.2 s _ strong (B (a, image a.2 s)) τ hH τ (Or.inl rfl)).trans
      (uniform_eq H a.2 s _ strong (B (a, image a.2 s)) τ hH (τ + 1) (Or.inr rfl)).symm
  have fin (d : ℕ) : testAt H expandA B strong d τ (fun a => maskKey.map (Common.image a.2)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ _ _ fun a s => mean_le_one _ fun b => runVal_le_one _ _ _ _ _)
  have finZ (d : ℕ) : Z d ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (avg_le_one _ _ _ fun a s =>
    mean_le_one _ fun _ => mul_le_one' (PMF.coe_le_one _ _) (ind_le_one _))
  rw [split τ, split (τ + 1), ENNReal.toReal_add (fin τ) (finZ τ), ENNReal.toReal_add (fin (τ + 1)) (finZ (τ + 1)), hZ, hU]
  ring

/-- **The first phase**, for every function in place of the hash and of ExpandA, with equality. -/
theorem detach_phase (hH : Hides) : DetachPhase := by
  intro H expandA N B _
  dsimp only
  rw [pr_game, pr_detached]
  have e (τ : ℕ) := (mlwe_of H expandA B false τ τ (detachTest (.plain H expandA) false B τ)
    fun a b => detachTest_eq H expandA false B τ a b).symm
  have e' (τ : ℕ) := (mlwe_of H expandA B false (τ + 1) τ (detachTest (.plain H expandA) true B τ)
    fun a b => detachTest_eq H expandA true B τ a b).symm
  have := Finset.sum_range_sub' (fun d => (gameAt H expandA B false d).toReal) N
  simp only [hop H expandA B hH, e, e'] at this
  linarith

/-- **The first phase, strong form.** -/
theorem strong_detach_phase (hH : Hides) : StrongDetachPhase := by
  intro H expandA N B _
  dsimp only
  rw [pr_game, pr_detachedStrong]
  have e (τ : ℕ) := (mlwe_of H expandA B true τ τ (strongDetachTest (.plain H expandA) false B τ)
    fun a b => rfl).symm
  have e' (τ : ℕ) := (mlwe_of H expandA B true (τ + 1) τ (strongDetachTest (.plain H expandA) true B τ)
    fun a b => rfl).symm
  have := Finset.sum_range_sub' (fun d => (gameAt H expandA B true d).toReal) N
  simp only [hop H expandA B hH, e, e'] at this
  linarith
end Top
end Nunatak.Detach

namespace Nunatak
/-- **The first phase** (`DetachPhase`) holds given `Hides`. -/
theorem detachPhase_of (hH : Hides) : DetachPhase := Detach.detach_phase hH
/-- **The first phase, strong form** (`StrongDetachPhase`), holds given `Hides`. -/
theorem strongDetachPhase_of (hH : Hides) : StrongDetachPhase := Detach.strong_detach_phase hH
end Nunatak
