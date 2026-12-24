import Ml87.Glaze.Centred.Game.Proof.Honest.Plain
import Ml87.Glaze.Groups.Proof.Honest.Laws
-- A copy of `Ml87.Glaze.Joined.Proof.Honest.Plain` for keys on small groups.
/-! # The honest run of the joined form: the blocks have the distribution of the plain experiment -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {α β : Type} (g : Table Γ) (J : Job Γ) (P : Plan Γ)

theorem called_map {K : ℕ} (f : Fin K → Option (ℤ × α)) (φ : α → β) : called (fun n => (f n).map (Prod.map id φ)) = (called f).map φ := by
  have e (l : List (ℤ × α)) : (l.map (Prod.map id φ)).argmin (·.1) = (l.argmin (·.1)).map (Prod.map id φ) := by
    induction l using List.reverseRecOn with
    | nil => rfl
    | append_singleton l a ih =>
      rw [List.map_append, List.map_singleton, List.argmin_concat, List.argmin_concat, ih]
      cases l.argmin (·.1) with
      | none => rfl
      | some c => simp only [Option.map_some, Prod.map_fst, id]; split_ifs <;> rfl
  rw [called, ← List.map_filterMap, e, called, Option.map_map, Option.map_map]; rfl
theorem pi_at {ι : Type} [Fintype ι] (p : ι → PMF α) (j : ι) (f : α → β) : (pi p).map (fun t => f (t j)) = (p j).map f := by
  rw [← indep_eq_pi, indep_update p j]
  simp only [PMF.map_bind, PMF.map_comp, Function.comp_def, update_self, PMF.bind_const]
/-- Nonces, scores and tests of one attempt, for given entries `e`, twists `w`, coin `E` and tests `T`. -/
def attemptWith (S : Finset (Party Γ.ρ)) (B : Order Γ) (k : Public) (d : Deal Γ.ρ) (m : Bytes) (T : S → PMF Bool) (e : S → Item) (w : Party Γ.ρ → Twist Γ.R) (E : Score) :
    PMF (Option (ℤ × Option Sig)) :=
  (pi fun i : S => committed B.line k.1.2 (Γ.Δ.rest d S i) (e i) (w i)).bind fun y =>
    (pickAt g.H B.rules k m (∑ i, cells (image k.1.2 (y i).2))).elim (.pure none) fun p =>
      (pi fun i : S => scored B.line (Γ.Δ.rest d S i) (e i).1.κ (y i).1.2 p.c).bind fun θ => (pi T).map fun t =>
        if B.line.InWindow (E + (∑ i, θ i : ℤ)) then some (p.cost, if ∀ i, (e i).1.Proves B.line (w i) p.c (y i).1.1 (θ i) ∧ t i then
          combine k 0 p (modp (∑ i, (y i).2.1) + scale p.c (modp d.secret.1)) else none) else none
/-- Attempt `n` of block `b` of a plan. It reads the shares only as their sum. -/
def attemptAt (b n : ℕ) : PMF (Option (ℤ × Option Sig)) := attemptWith g J.S J.B P.k P.d (mu g J P) (P.test · (J.B.number b n)) (P.e · (J.B.number b n))
  (fun i => (P.ω b i).at n) (∑ j ∈ J.S, P.u (J.B.number b n) j)

/-- In a block the called attempt decides. -/
theorem blockLaw_eq (ok : P.checked) (b : ℕ) : blockLaw g J P b = (each J.B.K fun n => attemptAt g J P b n).map fun u => (called u).join := by
  let c (y : J.S → Drawn) := pickAt g.H J.B.rules P.k (mu g J P) (∑ i, cells (image P.k.1.2 (y i).2))
  have one (n : ℕ) : attemptAt g J P b n = let m := J.B.number b n
      (pi fun i : J.S => committed J.B.line P.k.1.2 (Γ.Δ.rest P.d J.S i) (P.e i m) ((P.ω b i).at n)).bind fun y =>
      (pi fun i : J.S => (kept g ((c y).elim 0 (·.seed))).elim (pure 0) fun p => scored J.B.line (Γ.Δ.rest P.d J.S i) (P.e i m).1.κ (y i).1.2 p.2).bind fun θ =>
        (pi fun i : J.S => P.test i m).map fun t =>
        if J.B.line.InWindow (∑ j ∈ J.S, P.u m j + (∑ i, θ i : ℤ)) then (c y).map fun p => (p.cost, finish J P b n y θ p t) else none := by
    refine congrArg _ (funext fun y => ?_)
    change (c y).elim _ _ = _
    cases e : c y with
    | none => simp only [Option.elim_none, Option.map_none, ite_self, ← PMF.bind_pure_comp, Function.comp_def, PMF.bind_const]
    | some p => simp only [Option.elim_some, kept_pick e, Option.map_some, finish, ok, and_true]
  simp only [one, blockLaw, nonces, scores, ← pi_eq_each, pi_bind, pi_map, PMF.map_bind, PMF.map_comp]
  rw [pi_swap, PMF.bind_map]
  refine congrArg _ (funext fun y => ?_)
  rw [Function.comp, pi_swap, PMF.bind_map]
  refine congrArg _ (funext fun θ => ?_)
  have e (t : Fin J.B.K → J.S → Bool) : called (fun n : Fin J.B.K => if J.B.line.InWindow (∑ j ∈ J.S, P.u (J.B.number b n) j + (∑ i, θ n i : ℤ)) then
      (c (y n)).map fun p => (p.cost, finish J P b n (y n) (θ n) p (t n)) else none) =
      (callOf g J P b (fun i n => y n i) fun i n => θ n i).map fun x => finish J P b x.1 (y x.1) (θ x.1) x.2 (t x.1) := by
    rw [callOf, ← called_map]
    refine congrArg called (funext fun n => ?_)
    rw [apply_ite (Option.map _), Option.map_map]
    rfl
  simp only [Function.comp_def, e]
  cases callOf g J P b (fun i n => y n i) fun i n => θ n i with
  | none => exact (PMF.map_const _ none).symm
  | some x => exact (pi_at (fun n : Fin J.B.K => pi fun i : J.S => P.test i (J.B.number b n)) x.1 _).symm
/-- Blocks in turn are independent blocks, of which the first signature counts. -/
theorem blocksLaw_ofFn {n : ℕ} (f : Fin n → ℕ) :
    blocksLaw g J P (List.ofFn f) = (each n fun b => blockLaw g J P (f b)).map fun t => (List.ofFn t).findSome? id := by
  induction n with
  | zero => exact (PMF.pure_map (fun t : Fin 0 → Option Sig => (List.ofFn t).findSome? id) Fin.elim0).symm
  | succ n ih => rw [each_first, List.ofFn_succ, blocksLaw, ih]

variable (k : Public) (d : Deal Γ.ρ) (τ : Party Γ.ρ → Testing)
/-- The place of attempt `n` of block `b` in the pool. -/
abbrev place (b : Fin J.B.blocks) (n : Fin J.B.K) : Fin J.B.size := finProdFinEquiv (b, n)
theorem number_place (b : Fin J.B.blocks) (n : Fin J.B.K) : J.B.number b n = place J b n := by simp [Order.number, add_comm, mul_comm]
/-- The blocks, for given entries, tosses and coins. -/
def tail (e : Entries J) (ω : Spins J) (E : Fin J.B.size → Score) : PMF (Option Sig) :=
  (each J.B.blocks fun b => each J.B.K fun n => attemptWith g J.S J.B k d (muAt g.H k.pk J.M) (fun i => (τ i (e i (place J b n)).1.a).map (·.isSome))
    (e · (place J b n)) (fun i => (ω b i).at n) (E (place J b n))).map fun t => (List.ofFn t).findSome? fun u => (called u).join
theorem blocksLaw_tail (K t e ω u ℓ) : blocksLaw g J (planOf J k d K t τ e ω u ℓ) (List.range J.B.blocks) = tail g J k d τ e ω fun n => ∑ j ∈ J.S, u n j := by
  rw [← List.map_coe_finRange_eq_range, ← List.ofFn_eq_map, blocksLaw_ofFn]
  simp only [blockLaw_eq g J (planOf J k d K t τ e ω u ℓ) trivial, tail, ← pi_eq_each, pi_map, PMF.map_comp]
  simp only [attemptAt, planOf, number_place, padWith_coe, mu, coe_mem, dif_pos]
  refine congrArg (PMF.map · _) (funext fun t => ?_)
  simp only [Function.comp_def, List.ofFn_eq_map, List.findSome?_map, id]
theorem fixed_draw (l : PMF α) (f : α → (world Γ).Prog β) : fixed g (sample l >>= f : (world Γ).Prog β) = l.bind fun a => fixed g (f a) := .trans rfl rfl
/-- The plain attempt under a table. -/
theorem fixed_plainAttempt (S : Finset (Party Γ.ρ)) (B : Order Γ) (m : Bytes) (δ : ℤ) (w) : fixed g (plainAttempt S B k d m τ δ w) =
    (pi fun i : S => listed (Γ.Δ.shape B.row (Γ.Δ.rest d S i))).bind fun e => B.line.coin.bind fun E =>
      attemptWith g S B k d m (fun i => (τ i (e i).1.a).map (·.isSome)) e w (E.1 + δ : ℤ) := by
  simp only [plainAttempt, attemptWith, indep_eq_pi, fixed_draw]
  refine congrArg _ (funext fun e => congrArg _ (funext fun E => congrArg _ (funext fun y => ?_)))
  refine (Witness.fixed_bind g (steered ..) _).trans ((congrArg (PMF.bind · _) (reads_steered (reads_fixed g) (H := g.H) (fun _ => rfl) ..)).trans ?_)
  rw [PMF.pure_bind]
  cases pickAt g.H B.rules k m (∑ i, cells (image k.1.2 (y i).2)) with
  | none => rfl
  | some p =>
    simp only [Option.elim_some, pi_map, PMF.map_comp, Int.cast_add, Function.comp_def, Option.isSome_iff_ne_none]
    rfl
/-- The result of a pool: entries, tosses, coins with `δ` added, and the blocks. -/
def poolLaw (δ : ℤ) : PMF (Option Sig) := (entries J d).bind fun e => (each _ fun _ => spun _ Γ.R J.B.K).bind fun ω =>
  (each _ fun _ => J.B.line.coin.map fun E => ((E.1 + δ : ℤ) : Score)).bind (tail g J k d τ e ω)
/-- **The plain blocks under a table.** -/
theorem fixed_blocks (δ : ℤ) : fixed g (J.blocks k d τ δ) = poolLaw g J k d τ δ := by
  have const {β : Type} (q : PMF β) := pi_pairs (finProdFinEquiv (m := J.B.blocks) (n := J.B.K)) fun _ => q
  refine (Witness.fixed_bind g (digest ..) _).trans ?_
  erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, Witness.fixed_bind, fixed_each]
  have one (b : Fin J.B.blocks) : fixed g (sample (spun (Party Γ.ρ) Γ.R J.B.K) >>= fun ω =>
      called <$> each J.B.K fun n => plainAttempt J.S J.B k d (muAt g.H k.pk J.M) τ δ fun i => (ω i).at n) = (spun _ Γ.R J.B.K).bind fun ω =>
      (each J.B.K fun n => fixed g (plainAttempt J.S J.B k d (muAt g.H k.pk J.M) τ δ fun i => (ω i).at n)).map called :=
    congrArg _ (funext fun ω => (Witness.fixed_map ..).trans (congrArg _ (fixed_each ..)))
  erw [funext one]
  simp only [fixed_plainAttempt, poolLaw, entries, tail, ← pi_eq_each, pi_bind, pi_map, const, PMF.bind_map, PMF.bind_bind, Function.comp_def]
  rw [PMF.bind_comm]
  conv_rhs => rw [pi_swap, PMF.bind_map]
  refine congrArg _ (funext fun e => congrArg _ (funext fun ω => congrArg _ (funext fun E => congrArg _ (funext fun t => congrArg PMF.pure ?_))))
  simp only [Function.comp_def, List.ofFn_eq_map, List.findSome?_map]
/-- The plain experiment under a table: the key, and then a pool. -/
theorem fixed_plain (δ : ℤ) : fixed g (J.plain τ δ) = (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d =>
    (poolLaw g J (a, image a.2 d.secret) d τ δ).map ((a, image a.2 d.secret), ·) :=
  congrArg _ (funext fun _ => congrArg _ (funext fun _ => (Witness.fixed_map ..).trans (congrArg _ (fixed_blocks ..))))

end Glaze.Game.Joined.Run
