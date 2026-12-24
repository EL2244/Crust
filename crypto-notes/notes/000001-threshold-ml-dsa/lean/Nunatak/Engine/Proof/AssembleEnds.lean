import Nunatak.Engine.Proof.Games
import Nunatak.Engine.Proof.Hosts.Engine
/-! # The core of the simulation from agreement on live runs

In a world with a fixed hash and a fixed ExpandA, the real game with random seeds and the simulator's game share their first
stage, and the second stage of each is one run of the forger under one host. So the core of the simulation follows from the
agreement of the two hosts on live runs: a win in the real game is a win with no slip or a slip, a win with no slip has one
chance under both hosts, and it is a win of the simulator. -/
noncomputable section
namespace Nunatak.Engine.Assemble
open Classical Function Common Nunatak.Protocol LowerBounds.Exact
open scoped ENNReal

section Plain
variable {Q σ α : Type} {R : Q → Type}
/-- A program served by programs with no calls is a run under their laws. -/
theorem law_serve (k : (x : Q) → σ → Plain (R x × σ)) (p : Prog Q R α) (u : σ) :
    law (p.serve k u) = lawWith (fun x u => law (k x u)) p u := by
  induction p generalizing u with
  | ret a => exact law_ret _
  | draw q f ih => exact (law_draw q _).trans (congrArg _ (funext fun b => ih b u))
  | ask x f ih => exact (law_bind (k x u) _).trans (congrArg _ (funext fun r => ih r.1 r.2))
/-- A program with no calls leaves the state of any host as it was. -/
theorem lawWith_plain (h : (x : Q) → σ → PMF (R x × σ)) (k : (e : Empty) → Prog Q R Unit) (p : Plain α) (u : σ) :
    lawWith h (p.via k) u = (law p).map (·, u) := by
  induction p with
  | ret a => rw [law_ret, PMF.pure_map]; rfl
  | draw q f ih => rw [law_draw, PMF.map_bind]; exact congrArg _ (funext ih)
  | ask e f => exact e.elim
end Plain

section Games
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000
variable [EarlyRule] (H : Bytes → Out) (E : Rho → Mat) {F : Field₂} {M : EtaMac} (Fpr : PairKey → Sid → Seed F M)
  (c : Corruption) (strong : Bool) (B : Forger F M (EW H E))

/-- The mean of `g` over the first stage: the matrix, the stock key and what the forger names. -/
def firstStage (g : Rho × Mat → Pair → (Party → ModPair) × (Party → PairKey) × B.σ → ℝ≥0∞) : ℝ≥0∞ :=
  mean (law (EW H E).matrix) fun a => mean Stock.key fun s => mean (law (B.first (a, image a.2 s))) fun y => g a s y
/-- The forgery is new: its message is not in the log, or in the strong game the pair is not. -/
def Fresh (r : Bytes × Sig) (l : Log) : Prop := if strong then (r.1, some r.2) ∉ l else r.1 ∉ l.map Prod.fst
/-- The chance that the verifier accepts a new forgery, or that `b` holds. -/
def winOr (a : Rho × Mat) (s : Pair) (r : Bytes × Sig) (l : Log) (b : Prop) : ℝ≥0∞ :=
  mean (law (accepts (EW H E).hash 55 (.of a (image a.2 s)) r.1 r.2)) fun ok => ind ((ok ∧ Fresh strong r l) ∨ b)

theorem firstStage_mono {g g' : Rho × Mat → Pair → (Party → ModPair) × (Party → PairKey) × B.σ → ℝ≥0∞}
    (h : ∀ a s y, g a s y ≤ g' a s y) : firstStage H E B g ≤ firstStage H E B g' :=
  mean_mono _ fun a _ => mean_mono _ fun s _ => mean_mono _ fun y _ => h a s y
theorem firstStage_add (g g' : Rho × Mat → Pair → (Party → ModPair) × (Party → PairKey) × B.σ → ℝ≥0∞) :
    firstStage H E B (fun a s y => g a s y + g' a s y) = firstStage H E B g + firstStage H E B g' := by
  simp only [firstStage, mean_add]

/-- The real game with random seeds, as its first stage and one run under `hostRandom`. -/
theorem law_randGame (bad : Bool) : law (randGame (EW H E) c Fpr strong bad B) True =
    firstStage H E B fun a s y => mean (lawWith (hostRandom H E Fpr c a s y.1 y.2.1) (B.rest y.2.2) startRandom) fun r =>
      if bad then ind (Bad r.2.1.1) else winOr H E strong a s r.1 r.2.1.2.proto.log (Bad r.2.1.1) := by
  rw [← mean_ind_true]
  unfold randGame aside
  refine ((congrArg (mean · ind) (law_map _ _)).trans (mean_map _ _ _)).trans ?_
  refine (congrArg (mean · _) (law_serve (keeps (ν F M)) _ _)).trans ?_
  change mean (lawWith (oracles H E) _ _) _ = _
  rw [mean_lawWith_seq]
  refine (congrArg (mean · _) (lawWith_plain _ _ _ _)).trans ((mean_map _ _ _).trans ?_)
  refine mean_congr _ fun a _ => ?_
  refine (mean_lawWith_sample_seq _ _ _ _ _).trans (mean_congr _ fun s _ => ?_)
  rw [mean_lawWith_seq]
  refine (congrArg (mean · _) (lawWith_plain _ _ _ _)).trans ((mean_map _ _ _).trans ?_)
  refine mean_congr _ fun y _ => ?_
  obtain ⟨named, keys, x⟩ := y
  show mean (lawWith _ (Prog.serve _ _ _ >>= _) _) _ = _
  rw [mean_lawWith_seq, mean_lawWith_serve, engine_eq_engineWith]
  refine mean_congr _ fun r _ => ?_
  obtain ⟨⟨m, σ⟩, ⟨z, st⟩, T⟩ := r
  cases bad
  · refine (congrArg (mean · _) (lawWith_plain _ _ _ _)).trans ((mean_map _ _ _).trans ?_)
    refine (congrArg (mean · _) (law_bind _ _)).trans ((mean_bind _ _ _).trans ?_)
    refine mean_congr _ fun ok _ => ?_
    refine (congrArg (mean · _) (law_pure _)).trans (mean_pure _ _)
  · exact mean_lawWith_pure _ _ _ _

/-- The simulator's game, as the same first stage and one run under `hostPlanted`. -/
theorem law_simGame : law (Protocol.game (EW H E) M strong c (sim (EW H E) c Fpr B)) True =
    firstStage H E B fun a s y => mean (lawWith (hostPlanted H E Fpr c a s y.1 y.2.1) (B.rest y.2.2) startPlanted) fun r =>
      winOr H E strong a s r.1 r.2.2.log False := by
  rw [← mean_ind_true]
  unfold Protocol.game
  refine (congrArg (mean · _) (law_bind _ _)).trans ((mean_bind _ _ _).trans (mean_congr _ fun a _ => ?_))
  refine (congrArg (mean · _) (law_sample_bind _ _)).trans ((mean_bind _ _ _).trans (mean_congr _ fun s _ => ?_))
  refine (congrArg (mean · _) (law_bind _ _)).trans ((mean_bind _ _ _).trans ?_)
  refine (congrArg (mean · _) (law_bind (B.first (a, image a.2 s)) _)).trans
    ((mean_bind _ _ _).trans (mean_congr _ fun y _ => ?_))
  obtain ⟨named, keys, x⟩ := y
  refine (congrArg (mean · _) (law_pure _)).trans ((mean_pure _ _).trans ?_)
  refine (congrArg (mean · _) (law_bind _ _)).trans ((mean_bind _ _ _).trans ?_)
  refine (congrArg (mean · _) (law_serve _ _ _)).trans ?_
  change mean (lawWith (idealParties H E c a s named) (Prog.serve _ _ _ >>= _) _) _ = _
  rw [mean_lawWith_seq, mean_lawWith_serve, engine_eq_engineWith]
  refine mean_congr _ fun r _ => ?_
  obtain ⟨⟨m, σ⟩, ⟨z, ss⟩, st⟩ := r
  refine (mean_lawWith_pure _ _ _ _).trans ?_
  refine (congrArg (mean · _) (law_bind _ _)).trans ((mean_bind _ _ _).trans ?_)
  refine mean_congr _ fun ok _ => ?_
  refine ((congrArg (mean · _) (law_pure _)).trans (mean_pure _ _)).trans (ind_congr ?_)
  exact (or_iff_left not_false).symm
end Games

/-- **The core of the simulation**, from the agreement of the real engine with random seeds and the engine over the planted
hook on live runs. -/
theorem core_of (live : LiveAgree) : Core := by
  intro _ H E F M Fpr strong c B
  refine toReal_le_add (PMF.apply_ne_top _ _) (PMF.apply_ne_top _ _) ?_
  show law (randGame (EW H E) c Fpr strong false B) True ≤
    law (Protocol.game (EW H E) M strong c (sim (EW H E) c Fpr B)) True + law (randGame (EW H E) c Fpr strong true B) True
  rw [law_randGame, law_randGame, law_simGame, ← firstStage_add]
  refine firstStage_mono H E B fun a s y => ?_
  let f : (Bytes × Sig) × Log × ℕ → ℝ≥0∞ := fun r => if r.2.2 = 0 then winOr H E strong a s r.1 r.2.1 False else 0
  have e := live H E F M Fpr c a s y.1 y.2.1 _ (B.rest y.2.2) f fun _ _ n hn => if_neg hn.ne'
  refine le_trans (mean_mono _ (g' := fun r => f (r.1, seenRandom r.2) + ind (Bad r.2.1.1)) fun r _ => ?_) ?_
  · by_cases hb : Bad r.2.1.1
    · exact le_add_left ((mean_ind_le_one _ _).trans (ind_pos hb).ge)
    · have h0 : (seenRandom r.2).2 = 0 := List.length_eq_zero_iff.2 (not_not.1 hb)
      refine le_add_right (le_of_eq ?_)
      show winOr H E strong a s r.1 r.2.1.2.proto.log (Bad r.2.1.1) = if (seenRandom r.2).2 = 0 then _ else 0
      rw [if_pos h0, eq_false hb]
      rfl
  · rw [mean_add, e]
    refine add_le_add (mean_mono _ fun r _ => ?_) le_rfl
    show (if (seenPlanted r.2).2 = 0 then _ else 0) ≤ _
    split
    · exact le_rfl
    · exact zero_le
end Nunatak.Engine.Assemble
