import Ml87.Glaze.Centred.Game.Proof.Honest.Laws
import Ml87.Glaze.Centred.Game.Proof.Keys
-- A copy of `Glaze.Centred.Game.Proof.Honest.Plain` at the constants of ML-DSA-87.
/-! # The honest run: a pool has the distribution of the plain experiment -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest
open Finset hiding image pi

/-! ## Products in another order -/
section Products
variable {ι κ μ α β : Type} [Fintype ι] [Fintype κ] [Fintype μ]
theorem pi_swap (p : ι → κ → PMF β) : (pi fun i => pi fun k => p i k) = (pi fun k => pi fun i => p i k).map fun y i k => y k i := by
  ext z
  refine .trans ?_ (map_equiv_apply _ (Equiv.piComm fun (_ : κ) (_ : ι) => β) z).symm
  simp only [pi_apply]
  exact prod_comm
theorem pi_pairs (e : ι × κ ≃ μ) (p : μ → PMF β) : (pi fun i => pi fun k => p (e (i, k))) = (pi p).map fun y i k => y (e (i, k)) := by
  ext z
  refine .trans ?_ (map_equiv_apply _ ((e.symm.arrowCongr (.refl β)).trans (Equiv.curry ι κ β)) z).symm
  simp only [pi_apply]
  rw [← e.prod_comp, Fintype.prod_prod_type]
  simp [uncurry]
/-- Tries in turn until one gives a value are independent tries, of which the first value counts. -/
theorem each_first {n : ℕ} (p : Fin (n + 1) → PMF (Option β)) : (each (n + 1) p).map (fun t => (List.ofFn t).findSome? id) =
    (p 0).bind fun o => o.elim ((each n fun i => p i.succ).map fun t => (List.ofFn t).findSome? id) fun a => .pure (some a) := by
  rw [each_succ_pmf, PMF.map_bind]
  refine congrArg _ (funext fun o => ?_)
  rw [PMF.map_comp]
  cases o with
  | none => exact congrArg (PMF.map · _) (funext fun t => by simp [List.ofFn_succ])
  | some a => exact (congrArg (PMF.map · _) (funext fun t => by simp [List.ofFn_succ])).trans (PMF.map_const _ (some a))
end Products

variable {Γ : Setting} (g : Table Γ) (J : Job Γ) (P : Plan Γ)
/-- Nonces and scores of one attempt, for given entries `e`, twists `ω` and coin `E`. It gives `none` if the attempt is void or misses the window. -/
def attemptWith (S : Finset (Party Γ.ρ)) (B : Order Γ) (k : Public) (d : Deal Γ.ρ) (m : Bytes) (e : S → Listed) (ω : Party Γ.ρ → Twist Γ.R) (E : Score) :
    PMF (Option (Option Sig)) :=
  (pi fun i : S => committed (Γ.row B.row) k.1.2 (Γ.Δ.rest d S i) (e i) (ω i)).bind fun y =>
    (pickAt g.H B.rules k m (∑ i, cellsAt B.rules.ten (image k.1.2 (y i).2))).elim (.pure none) fun p =>
      (pi fun i : S => scored (Γ.row B.row) (Γ.Δ.rest d S i) (e i).1.κ (y i).1.2 p.c).map fun θ =>
        if (Γ.row B.row).InWindow (E + (∑ i, θ i : ℤ)) then some (if ∀ i, (e i).1.Proves (Γ.row B.row) (ω i) p.c (y i).1.1 (θ i) then
          combine k 0 p (modq (∑ i, (y i).2.1) + scale p.c (modq d.secret.1)) else none) else none
/-- Attempt `n` of a plan. It reads the shares only as their sum. -/
def attemptAt (n : ℕ) : PMF (Option (Option Sig)) :=
  attemptWith g J.S J.B P.k P.d (mu g J P) (P.e · n) (P.ω n) (∑ j ∈ J.S, P.u n j)

/-- In a block the first attempt that passes decides. -/
theorem blockLaw_eq (b : ℕ) :
    blockLaw g J P b = (each J.B.K fun n => attemptAt g J P (J.B.number b n)).map fun u => ((List.ofFn u).findSome? id).join := by
  let c (y : J.S → Drawn) := pickAt g.H J.B.rules P.k (mu g J P) (∑ i, cellsAt J.B.rules.ten (image P.k.1.2 (y i).2))
  have one (n : ℕ) : attemptAt g J P n = (pi fun i : J.S => committed (Γ.row J.B.row) P.k.1.2 (Γ.Δ.rest P.d J.S i) (P.e i n) (P.ω n i)).bind fun y =>
      (pi fun i : J.S => (c y).elim (pure 0) fun p => scored (Γ.row J.B.row) (Γ.Δ.rest P.d J.S i) (P.e i n).1.κ (y i).1.2 p.c).map fun θ =>
        if (Γ.row J.B.row).InWindow (∑ j ∈ J.S, P.u n j + (∑ i, θ i : ℤ)) then (c y).map (finish J P n y θ) else none := by
    refine congrArg _ (funext fun y => ?_)
    change (c y).elim _ _ = _
    cases c y with
    | none => simp only [Option.elim_none, Option.map_none, ite_self]; exact (PMF.map_const _ none).symm
    | some p => rfl
  simp only [one, blockLaw, nonces, scores, ← pi_eq_each, pi_bind, pi_map, PMF.map_bind, PMF.map_comp]
  rw [pi_swap, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  rw [Function.comp, pi_swap, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun θ => ?_)
  simp only [Function.comp_def, verdict, List.ofFn_eq_map, List.findSome?_map, id]
  rw [← Option.bind_id_eq_join, ← Function.id_comp (fun a : Fin J.B.K × Pick => finish ..), ← Option.bind_map, List.map_findSome?]
  congr 2
  funext n
  rw [Function.comp, apply_ite (Option.map _), Option.map_map]
  rfl
/-- Blocks in turn are independent blocks, of which the first signature counts. -/
theorem blocksLaw_ofFn {n : ℕ} (f : Fin n → ℕ) :
    blocksLaw g J P (List.ofFn f) = (each n fun b => blockLaw g J P (f b)).map fun t => (List.ofFn t).findSome? id := by
  induction n with
  | zero => exact (PMF.pure_map (fun t : Fin 0 → Option Sig => (List.ofFn t).findSome? id) Fin.elim0).symm
  | succ n ih => rw [each_first, List.ofFn_succ, blocksLaw, ih]
/-- The blocks of a plan, from independent attempts. -/
theorem blocksLaw_eq : blocksLaw g J P (List.range J.B.blocks) = (each J.B.blocks fun b => each J.B.K fun n => attemptAt g J P (J.B.number b n)).map
    fun t => (List.ofFn t).findSome? fun u => ((List.ofFn u).findSome? id).join := by
  rw [← List.map_coe_finRange_eq_range, ← List.ofFn_eq_map, blocksLaw_ofFn]
  simp only [blockLaw_eq, ← pi_eq_each, pi_map, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun t => ?_)
  simp only [Function.comp_def, List.ofFn_eq_map, List.findSome?_map, id]

/-- The plain attempt under a table: entries, twists, coin, and then nonces and scores. -/
theorem fixed_plainAttempt (S : Finset (Party Γ.ρ)) (B : Order Γ) (k : Public) (d : Deal Γ.ρ) (m : Bytes) (δ : ℤ) : fixed g (plainAttempt S B k d m δ) =
    (pi fun i : S => listed (Γ.Δ.shape B.row (Γ.Δ.rest d S i))).bind fun e => (tossed Γ.ρ Γ.R).bind fun ω => (Γ.row B.row).coin.bind fun E =>
      (attemptWith g S B k d m e ω (E.1 + δ : ℤ)).map (∀ i, (e i).1.Fits, ·) := by
  simp only [plainAttempt, attemptWith, indep_eq_pi, PMF.map_bind]
  refine congrArg _ (funext fun e => congrArg _ (funext fun ω => congrArg _ (funext fun E => congrArg _ (funext fun y => ?_))))
  refine (Witness.fixed_bind g (steered ..) _).trans ?_
  erw [(reads_fixed g).steered (H := g.H) (fun _ => rfl), PMF.pure_bind]
  cases pickAt g.H B.rules k m (∑ i, cellsAt B.rules.ten (image k.1.2 (y i).2)) with
  | none => exact (PMF.pure_map (∀ i, (e i).1.Fits, ·) none).symm
  | some p =>
    simp only [Option.elim_some, PMF.map_comp, Int.cast_add]
    rfl
theorem numbered_number {β : Type} {B : Order Γ} (x : Fin B.size → β) (b : Fin B.blocks) (n : Fin B.K) :
    numbered x (B.number b n) = some (x (finProdFinEquiv (b, n))) := by
  have : B.number b n = (finProdFinEquiv (b, n)).1 := by simp [Order.number, add_comm, mul_comm]
  simp only [numbered, this, Fin.is_lt, dif_pos]
/-- A pool whose shares have the distribution `U` in each attempt. -/
def poolLawWith (U : PMF (Party Γ.ρ → Score)) (k : Public) (d : Deal Γ.ρ) (K : Party Γ.ρ → Party Γ.ρ → B32) (t : Dig)
    (ω₀ : Party Γ.ρ → Twist Γ.R) : PMF (Option Sig) := (entries J d).bind fun e => if ∀ i n, (e i n).1.Fits then
    (each _ fun _ => tossed Γ.ρ Γ.R).bind fun ω => (each _ fun _ => U).bind fun u =>
      blocksLaw g J (planOf J k d K t e ω ω₀ u) (List.range J.B.blocks)
  else .pure none
/-- The shares of the members sum to the coin plus `δ`. -/
def SumsTo (U : PMF (Party Γ.ρ → Score)) (δ : ℤ) : Prop :=
  U.map (fun u => ∑ l ∈ J.S, u l) = (Γ.row J.B.row).coin.map fun E => ((E.1 + δ : ℤ) : Score)
theorem sumsTo_sharing (some : J.S.Nonempty) : SumsTo J (sharing J.S J.B.row) 0 := by simpa only [SumsTo, add_zero] using sharing_eq some _
/-- **A pool is `B` blocks of independent plain attempts.** -/
theorem poolLawWith_eq {U δ} (sum : SumsTo J U δ) (k d K t ω₀) : poolLawWith g J U k d K t ω₀ =
    (each J.B.blocks fun _ => each J.B.K fun _ => fixed g (plainAttempt J.S J.B k d (muAt g.H k.pk J.M) δ)).map fun t =>
      if ∀ b n, (t b n).1 then (List.ofFn t).findSome? fun u => ((List.ofFn u).findSome? (·.2)).join else none := by
  have shares {β : Type} (f : Score → PMF β) : ((Γ.row J.B.row).coin.bind fun E => f (E.1 + δ : ℤ)) = U.bind fun u => f (∑ l ∈ J.S, u l) :=
    (PMF.bind_map _ (fun E : ℤ × Bool => ((E.1 + δ : ℤ) : Score)) f).symm.trans (sum ▸ PMF.bind_map ..)
  have at_ (e ω u) (b : Fin J.B.blocks) (n : Fin J.B.K) : attemptAt g J (planOf J k d K t e ω ω₀ u) (J.B.number b n) = attemptWith g J.S J.B k d (muAt g.H k.pk J.M)
      (e · (finProdFinEquiv (b, n))) (ω (finProdFinEquiv (b, n))) (∑ j ∈ J.S, u (finProdFinEquiv (b, n)) j) := by
    simp only [attemptAt, planOf, numbered_number, Option.getD_some, mu, coe_mem, dif_pos]
  have const {β : Type} (q : PMF β) := pi_pairs (finProdFinEquiv (m := J.B.blocks) (n := J.B.K)) fun _ => q
  simp only [poolLawWith, entries, blocksLaw_eq, at_, ← pi_eq_each]
  rw [const, pi_swap, PMF.bind_map, fixed_plainAttempt]
  simp only [fun e ω (f : Option (Option Sig) → Prop × Option (Option Sig)) =>
    shares fun E => (attemptWith g J.S J.B k d (muAt g.H k.pk J.M) e ω E).map f, pi_bind, pi_map, PMF.map_bind, PMF.map_comp]
  refine congrArg _ (funext fun e => ?_)
  have fits : (∀ b n (i : J.S), (e (finProdFinEquiv (b, n)) i).1.Fits) ↔ ∀ i m, (e m i).1.Fits :=
    ⟨fun h i m => by simpa only [Prod.mk.eta, Equiv.apply_symm_apply] using h (finProdFinEquiv.symm m).1 (finProdFinEquiv.symm m).2 i,
      fun h _ _ i => h i _⟩
  simp only [Function.comp_def, fits]
  split_ifs
  · refine congrArg _ (funext fun ω => congrArg _ (funext fun u => ?_))
    rw [pi_pairs finProdFinEquiv fun m => attemptWith g J.S J.B k d (muAt g.H k.pk J.M) (e m) (ω m) (∑ j ∈ J.S, u m j), PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    simp only [Function.comp_def, List.ofFn_eq_map, List.findSome?_map, id]
  · simp only [← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]
theorem poolLaw_eq (some : J.S.Nonempty) (k d K t ω₀) : poolLaw g J k d K t ω₀ =
    (each J.B.blocks fun _ => each J.B.K fun _ => fixed g (plainAttempt J.S J.B k d (muAt g.H k.pk J.M))).map fun t =>
      if ∀ b n, (t b n).1 then (List.ofFn t).findSome? fun u => ((List.ofFn u).findSome? (·.2)).join else none :=
  poolLawWith_eq g J (sumsTo_sharing J some) k d K t ω₀
/-- The plain experiment under a table: the key, and then a pool. -/
theorem fixed_plain_with {U δ} (sum : SumsTo J U δ) (K : Party Γ.ρ → Party Γ.ρ → B32) (t : Dig) (ω₀ : Party Γ.ρ → Twist Γ.R) :
    fixed g (J.plain δ) = (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d =>
      (poolLawWith g J U (a, image a.2 d.secret) d K t ω₀).map ((a, image a.2 d.secret), ·) := by
  simp only [poolLawWith_eq g J sum, PMF.map_comp]
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => ?_))
  refine (Witness.fixed_bind g (digest ..) _).trans ?_
  erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, Witness.fixed_bind, fixed_each]
  exact congrArg (PMF.bind · _) (congrArg (each J.B.blocks) (funext fun _ => fixed_each ..))
theorem fixed_plain (some : J.S.Nonempty) (K : Party Γ.ρ → Party Γ.ρ → B32) (t : Dig) (ω₀ : Party Γ.ρ → Twist Γ.R) : fixed g J.plain =
    (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d =>
      (poolLaw g J (a, image a.2 d.secret) d K t ω₀).map ((a, image a.2 d.secret), ·) :=
  fixed_plain_with g J (sumsTo_sharing J some) K t ω₀

end Glaze.Game.Run
