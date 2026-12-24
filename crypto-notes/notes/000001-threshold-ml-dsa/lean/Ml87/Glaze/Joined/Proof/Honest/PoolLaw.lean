import Ml87.Glaze.Centred.Game.Proof.Honest.PoolOracles
import Ml87.Glaze.Joined.Proof.Honest.Plain
import Ml87.Glaze.Joined.Proof.Honest.PoolSteps
-- A copy of `Glaze.Joined.Proof.Honest.PoolLaw` at the constants of ML-DSA-87.
/-! # The honest run over session and board: the result under a table, and the step to random oracles -/
noncomputable section
namespace Glaze.Game.Joined.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest Glaze.Game.Run
open Finset hiding image pi
variable {Γ : Setting} {α β : Type} (J : Job Γ) (k : Public) (d : Deal Γ.ρ) (τ : Party Γ.ρ → Testing) (trust : Bool) (D : Score)

/-- What a member draws at List: entries, the mask of its tie, nodes and secret. -/
abbrev Draw := (Fin J.B.size → Item) × Four × ((Fin J.B.blocks → Seed) × Seed) × B32
instance : Nonempty (Draw J) := ⟨default, 0, 0, 0⟩
def draws (i : Party Γ.ρ) : PMF (Draw J) := (each _ fun _ => listed (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))).bind fun e =>
  (Common.unif Four).bind fun ν => (Common.unif _).bind fun r => (Common.unif B32).map fun s => (e, ν, r, s)
abbrev Values := Fin J.B.quartets → Quartet
def coinAt (x : Values J) (n : ℕ) : Score := (padWith 0 x (n / 4)).1 (Fin.ofNat _ n)
/-- The key blocks are in range, and the final check passes. -/
def Passing (lam : Columns) : Prop := (∀ i ∈ J.S, Short (Γ.Δ.shape J.B.row (Γ.Δ.rest d J.S i))) ∧ (trust ∨ D • ∑ p, lam p = 0)
/-- The result for the values `x`, the draws `a`, the columns and the tosses. -/
def lastLaw (g : Table Γ) (x : Values J) (a : J.S → Draw J) (lam : Columns) (ω : Spins J) : PMF (Option Sig) :=
  if Passing J d trust D lam then tail g J k d τ (fun i => (a i).1) ω fun n => coinAt J x n + D else .pure none
variable (g : Table₂ Γ)
def lineOf (i : Party Γ.ρ) (a : Draw J) : Listed := ⟨List.ofFn a.2.2.1.1, a.2.2.1.2, g.G (.tossCommit J.id i a.2.2.2)⟩
/-- The seed of the toss, and the tosses of the blocks. -/
def seedAt (a : J.S → Draw J) : Dig := g.G (.toss (trOf g k) J.B.sn J.id (fun l => if h : l ∈ J.S then some (lineOf J g l (a ⟨l, h⟩)) else none)
  fun l => if h : l ∈ J.S then some (a ⟨l, h⟩).2.2.2 else none)
def spinsAt (seed : Dig) : Spins J := fun b i => (g.G (.turn seed i b), padWith 0 fun k : Fin J.B.K => g.G (.shifts seed i (J.B.number b k)))
def afterDraws (x : Values J) (a : J.S → Draw J) : PMF (Option Sig) :=
  lastLaw J k d τ trust D (lower g) x a (g.G (.link (seedAt J k g a))) (spinsAt J g (seedAt J k g a))
/-- Key and result, where `F` gives the result for values and draws. -/
def runWith (F : Public → Deal Γ.ρ → Values J → (J.S → Draw J) → PMF (Option Sig)) : PMF (Public × Option Sig) :=
  (Common.unif (Rho × Mat)).bind fun a => (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => ((each _ fun _ => J.B.line.quartet).bind fun x =>
    (pi fun i : J.S => draws J d i).bind (F (a, image a.2 d.secret) d x)).map ((a, image a.2 d.secret), ·)

/-! ## The same draws with no parties, as programs -/
def attemptCode (S : Finset (Party Γ.ρ)) (B : Order Γ) (m : Bytes) (T : S → PMF Bool) (e : S → Item) (w : Party Γ.ρ → Twist Γ.R) (E : Score) :
    (world Γ).Prog (Option (ℤ × Option Sig)) := do
  let y ← sample (pi fun i : S => committed B.line k.1.2 (Γ.Δ.rest d S i) (e i) (w i))
  let p ← steered B.rules (world Γ).hash k m (∑ i, cells (image k.1.2 (y i).2))
  sample (p.elim (.pure none) fun p => (pi fun i : S => scored B.line (Γ.Δ.rest d S i) (e i).1.κ (y i).1.2 p.c).bind fun θ => (pi T).map fun t =>
    if B.line.InWindow (E + (∑ i, θ i : ℤ)) then some (p.cost, if ∀ i, (e i).1.Proves B.line (w i) p.c (y i).1.1 (θ i) ∧ t i then
      combine k 0 p (modp (∑ i, (y i).2.1) + scale p.c (modp d.secret.1)) else none) else none)
theorem fixed_attemptCode (g : Table Γ) (S B m T e w E) : fixed g (attemptCode k d S B m T e w E) = attemptWith g S B k d m T e w E := by
  rw [attemptCode, fixed_draw]
  refine congrArg _ (funext fun y => ?_)
  refine (Witness.fixed_bind g (steered ..) _).trans ((congrArg (PMF.bind · _) (reads_steered (reads_fixed g) (H := g.H) (fun _ => rfl) ..)).trans ?_)
  rw [PMF.pure_bind]
  exact PMF.bind_pure _
def lastCode (x : Values J) (a : J.S → Draw J) (lam : Columns) (ω : Spins J) : (world Γ).Prog (Option Sig) :=
  if Passing J d trust D lam then do
    let m ← digest (world Γ).hash k.pk J.M
    (fun t => (List.ofFn t).findSome? fun u => (called u).join) <$> each J.B.blocks fun b => each J.B.K fun n =>
      attemptCode k d J.S J.B m (fun i => (τ i ((a i).1 (place J b n)).1.a).map (·.isSome)) (fun i => (a i).1 (place J b n)) (fun i => (ω b i).at n) (coinAt J x (place J b n) + D)
  else pure none
theorem fixed_lastCode (g : Table Γ) (x a lam ω) : fixed g (lastCode J k d τ trust D x a lam ω) = lastLaw J k d τ trust D g x a lam ω := by
  rw [lastCode, lastLaw]
  split_ifs
  · refine (Witness.fixed_bind g (digest ..) _).trans ?_
    erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, Witness.fixed_map, fixed_each]
    exact congrArg (PMF.map _) (congrArg (each J.B.blocks) (funext fun _ => (fixed_each ..).trans (congrArg (each _) (funext fun _ => fixed_attemptCode ..))))
  · rfl
/-- The oracles over the check among the oracles of the pool. -/
def into : Bytes ⊕ Ora Γ → Bytes ⊕ Ora Γ ⊕ Ora₂ Γ := Sum.map id .inl
def back : (y : Bytes ⊕ Ora Γ) → Hashes₂ Γ (into y) → Hashes Γ y | .inl _, v => v | .inr _, v => v
abbrev Code₂ (Γ : Setting) := Prog (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ)
def lifted (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : Code₂ Γ α := p.via fun y => back y <$> call (R := Hashes₂ Γ) (into y)
theorem fixed_lifted (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : fixed g (lifted p) = fixed (lower g) p :=
  (fixed_renamed into back g p).trans (congrArg (fixed · p) (funext fun y => by cases y <;> rfl))
theorem only_lifted {P : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Prop} (h : ∀ y, P (into y)) (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : Only P (lifted p) :=
  only_via (only_all p) fun y _ => ⟨h y, fun _ => trivial⟩
def askPool (z : Ora₂ Γ) : Code₂ Γ z.Ans := call (R := Hashes₂ Γ) (.inr (.inr z))
def seedCode (a : J.S → Draw J) : Code₂ Γ Dig := do
  let tr ← call (R := Hashes₂ Γ) (.inl k.pk.encode)
  let lines ← each _ fun l => if h : l ∈ J.S then (fun c : Dig => some (⟨List.ofFn (a ⟨l, h⟩).2.2.1.1, (a ⟨l, h⟩).2.2.1.2, c⟩ : Listed)) <$>
    askPool (.tossCommit J.id l (a ⟨l, h⟩).2.2.2) else pure none
  askPool (.toss (Common.take 64 tr) J.B.sn J.id lines fun l => if h : l ∈ J.S then some (a ⟨l, h⟩).2.2.2 else none)
theorem fixed_seedCode (a) : fixed g (seedCode J k a) = .pure (seedAt J k g a) := by
  have r := reads_fixed g
  refine r.bind (a := (lower g).H k.pk.encode) rfl (r.bind (r.each fun l => ?_) rfl)
  split_ifs
  exacts [rfl, rfl]
/-- The calls that the seed of the toss decides: 0 for columns, 1 for rotations and 2 for shifts. -/
def Tossing (n : ℕ) : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Prop
  | .inr (.inr (.link _)) => n = 0 | .inr (.inr (.turn ..)) => n = 1 | .inr (.inr (.shifts ..)) => n = 2 | _ => False
theorem only_seedCode (a) : Only (¬ ∃ n, Tossing n ·) (seedCode J k a) := by
  refine ⟨fun h => h.choose_spec, fun _ => only_bind (p := each _ _) (only_loop fun l => ?_) fun _ => ⟨fun h => h.choose_spec, fun _ => trivial⟩⟩
  split_ifs
  exacts [⟨fun h => h.choose_spec, fun _ => trivial⟩, trivial]
abbrev Turns := Fin (J.B.blocks * Γ.ρ.N) → Turn Γ.R
abbrev Moved := Fin (J.B.size * Γ.ρ.N) → Shifts
def spinsOf (w : Turns J) (v : Moved J) : Spins J := fun b i => (w (finProdFinEquiv (b, i)), padWith 0 fun k => v (finProdFinEquiv (place J b k, i)))
def turnPoint (seed : Dig) (m : Fin (J.B.blocks * Γ.ρ.N)) : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ := .inr (.inr (.turn seed (finProdFinEquiv.symm m).2 (finProdFinEquiv.symm m).1))
def shiftPoint (seed : Dig) (m : Fin (J.B.size * Γ.ρ.N)) : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ := .inr (.inr (.shifts seed (finProdFinEquiv.symm m).2 (finProdFinEquiv.symm m).1))
def turnBack (seed m) (v : Hashes₂ Γ (turnPoint J seed m)) : Turn Γ.R := v
def shiftBack (seed m) (v : Hashes₂ Γ (shiftPoint J seed m)) : Shifts := v
/-- The calls of the toss, and then `f`. -/
def tossCalls (f : Columns → Spins J → Code₂ Γ α) (seed : Dig) : Code₂ Γ α := .ask (.inr (.inr (.link seed))) fun lam =>
  (each _ fun m => turnBack J seed m <$> call (R := Hashes₂ Γ) (turnPoint J seed m)) >>= fun w =>
  (each _ fun m => shiftBack J seed m <$> call (R := Hashes₂ Γ) (shiftPoint J seed m)) >>= fun v => f lam (spinsOf J w v)
def tossDraws (f : Columns → Spins J → Code₂ Γ α) (_ : Dig) : Code₂ Γ α := .draw (Common.unif Columns) fun lam => .draw (each _ fun _ => spun _ Γ.R J.B.K) (f lam)
theorem fixed_tossCalls (f : Columns → Spins J → Code₂ Γ α) (seed) : fixed g (tossCalls J f seed) = fixed g (f (g.G (.link seed)) (spinsAt J g seed)) := by
  obtain ⟨w, hw⟩ : ∃ w : Fin J.B.blocks × Party Γ.ρ → Turn Γ.R, ∀ x, w x = g.G (.turn seed x.2 x.1) := ⟨_, fun _ => rfl⟩
  obtain ⟨v, hv⟩ : ∃ v : Fin J.B.size × Party Γ.ρ → Shifts, ∀ x, v x = g.G (.shifts seed x.2 x.1) := ⟨_, fun _ => rfl⟩
  rw [tossCalls, fixed, Witness.fixed_bind, (reads_fixed g).each (v := fun m => w (finProdFinEquiv.symm m)) fun _ => by rw [hw]; rfl, PMF.pure_bind, Witness.fixed_bind,
    (reads_fixed g).each (v := fun m => v (finProdFinEquiv.symm m)) fun _ => by rw [hv]; rfl, PMF.pure_bind]
  refine congrArg (fun ω => fixed g (f _ ω)) (funext₂ fun b i => ?_)
  simp only [spinsOf, spinsAt, Equiv.symm_apply_apply, hw, hv]
  exact congrArg (fun v => (_, padWith 0 v)) (funext fun k => by rw [number_place])
theorem spins_law : (each _ fun _ => spun (Party Γ.ρ) Γ.R J.B.K) = (each _ fun _ => turning Γ.R).bind fun w => (each _ fun _ => Common.unif Shifts).map (spinsOf J w) := by
  have one : spinning Γ.R J.B.K = (turning Γ.R).bind fun w => (pi fun _ : Fin J.B.K => Common.unif Shifts).map fun v => (w, padWith 0 v) := by
    rw [pi_eq_each, ← unif_pi]; rfl
  simp only [← pi_eq_each, spun, indep_eq_pi, one, pi_bind, pi_map]
  rw [pi_pairs finProdFinEquiv fun _ => turning Γ.R, PMF.bind_map]
  refine congrArg _ (funext fun w => ?_)
  simp only [Function.comp, pi_swap fun (_ : Party Γ.ρ) (_ : Fin J.B.K) => Common.unif Shifts, pi_map, PMF.map_comp]
  rw [pi_pairs finProdFinEquiv fun _ => pi fun _ : Party Γ.ρ => Common.unif Shifts, pi_pairs finProdFinEquiv fun _ => Common.unif Shifts, PMF.map_comp, PMF.map_comp]
  rfl
def laws : (y : Bytes ⊕ Ora Γ) → PMF (Hashes Γ y) | .inl _ => Common.unif Out | .inr z => z.law
def laws₂ : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → PMF (Hashes₂ Γ y) | .inl _ => Common.unif Out | .inr (.inl z) => z.law | .inr (.inr z) => z.law
/-- The calls of the toss are draws. -/
theorem lazy_tossCalls {f : Columns → Spins J → Code₂ Γ α} (hf : ∀ n lam ω, Only (¬ Tossing n ·) (f lam ω)) (seed) {T} (hT : ∀ z, (∃ n, Tossing n z) → T z = none) :
    lazy laws₂ (tossCalls J f seed) T = lazy laws₂ (tossDraws J f seed) T := by
  have turns : Only (¬ Tossing 0 ·) (each _ fun m => turnBack J seed m <$> call (R := Hashes₂ Γ) (turnPoint J seed m)) := only_loop fun _ => ⟨one_ne_zero ∘ Eq.symm, fun _ => trivial⟩
  have moves {n} (h : n ≠ 2) : Only (¬ Tossing n ·) (each _ fun m => shiftBack J seed m <$> call (R := Hashes₂ Γ) (shiftPoint J seed m)) := only_loop fun _ => ⟨h, fun _ => trivial⟩
  rw [tossCalls, tossDraws, lazy, lazy, hT (.inr (.inr (.link seed))) ⟨0, rfl⟩]
  refine congrArg (PMF.bind (Common.unif Columns)) (funext fun lam => ?_)
  refine (lazy_agree _ (P := (¬ Tossing 0 ·)) (T' := T) (only_bind turns fun _ => only_bind (moves (by omega)) fun _ => hf ..)
    fun z hz => @update_of_ne _ _ (_) _ _ (fun e => hz (by subst e; rfl)) _ _).trans ?_
  rw [lazy_fresh _ (P := Tossing 1) (z := turnPoint J seed) (fun m m' e => ?_) _ (fun _ => rfl) (fun _ => only_bind (moves (by omega)) fun _ => hf ..) fun _ => hT _ ⟨1, rfl⟩,
    lazy, spins_law, PMF.bind_bind]
  · refine congrArg₂ PMF.bind (congrArg (each _) (funext fun _ => PMF.map_id _)) (funext fun w => ?_)
    rw [lazy_fresh _ (P := Tossing 2) (z := shiftPoint J seed) (fun m m' e => ?_) _ (fun _ => rfl) (fun _ => hf ..) fun _ => hT _ ⟨2, rfl⟩, PMF.bind_map]
    · exact congrArg (PMF.bind · _) (congrArg (each _) (funext fun _ => PMF.map_id _))
    simp only [shiftPoint, Sum.inr.injEq, Ora₂.shifts.injEq, true_and] at e
    exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext e.2) e.1)
  simp only [turnPoint, Sum.inr.injEq, Ora₂.turn.injEq, true_and] at e
  exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext e.2) e.1)
theorem fixed_keyed (x a lam ω) : fixed g (lifted ((k, ·) <$> lastCode J k d τ trust D x a lam ω)) = (lastLaw J k d τ trust D (lower g) x a lam ω).map (k, ·) :=
  (fixed_lifted g _).trans ((Witness.fixed_map (lower g) _ _).trans (congrArg (PMF.map _) (fixed_lastCode ..)))
/-- The whole run, where `toss` gives columns and tosses for a seed. -/
def runCode (toss : (Columns → Spins J → Code₂ Γ (Public × Option Sig)) → Dig → Code₂ Γ (Public × Option Sig)) : Code₂ Γ (Public × Option Sig) :=
  .draw (Common.unif (Rho × Mat)) fun a => .draw (given (deal Γ.ρ) Γ.Δ.pass) fun d => .draw (each _ fun _ => J.B.line.quartet) fun x => .draw (pi fun i : J.S => draws J d i) fun y =>
    let k : Public := (a, image a.2 d.secret)
    seedCode J k y >>= toss fun lam ω => lifted ((k, ·) <$> lastCode J k d τ trust D x y lam ω)
theorem fixed_called : fixed g (runCode J τ trust D (tossCalls J)) = runWith J fun k d => afterDraws J k d τ trust D g := by
  simp only [runCode, runWith, fixed, Witness.fixed_bind, fixed_seedCode, PMF.pure_bind, PMF.map_bind, fixed_tossCalls, fixed_keyed, afterDraws]
theorem fixed_drawn : fixed g (runCode J τ trust D (tossDraws J)) = runWith J fun k d x a => (Common.unif Columns).bind fun lam =>
    (each _ fun _ => spun _ Γ.R J.B.K).bind (lastLaw J k d τ trust D (lower g) x a lam) := by
  simp only [runCode, runWith, tossDraws, fixed, Witness.fixed_bind, fixed_seedCode, PMF.pure_bind, PMF.map_bind, fixed_keyed]
theorem env₂ : (world₂ Γ).env = .random laws₂ := congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
/-- **From tables to random oracles.** -/
theorem law_drawn (p : (world₂ Γ).Prog (Public × Option Sig)) (h : ∀ g : Table₂ Γ, fixed g p = runWith J fun k d => afterDraws J k d τ trust D g) :
    lazy laws₂ p (fun _ => none) = lazy laws₂ (runCode J τ trust D (tossDraws J)) fun _ => none := by
  refine (lazy_congr_fixed laws₂ fun g => (h g).trans (fixed_called J τ trust D g).symm).trans ?_
  simp only [runCode, lazy]
  exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun x => congrArg (PMF.bind _) (funext fun y =>
    lazy_after _ (only_seedCode J _ y) (fun seed T hT => lazy_tossCalls J (fun _ _ _ => only_lifted (fun y => by cases y <;> exact id) _) seed hT) fun _ _ => rfl))))

/-! ## A pool that passes -/
theorem pi_inj {ι κ : Type} [Fintype ι] [Fintype κ] {f : ι → κ} (inj : Injective f) (p : κ → PMF α) : (pi p).map (fun y i => y (f i)) = pi fun i => p (f i) := by
  have e : (pi fun i => p (f i)) = (pi fun j : Set.range f => p j).map fun y i => y ⟨f i, i, rfl⟩ := PMF.ext fun z => by
    refine .trans ?_ (map_equiv_apply _ ((Equiv.ofInjective f inj).symm.arrowCongr (.refl α)) z).symm
    simp only [pi_apply]
    exact Fintype.prod_equiv (Equiv.ofInjective f inj) _ _ fun i => by simp
  rw [e, ← indep_eq_pi, indep_again p p (· ∈ Set.range f) fun _ _ => rfl, PMF.map_bind]
  simp only [PMF.map_comp, Function.comp_def, Set.mem_range_self, dif_pos, PMF.bind_const, indep_eq_pi]
/-- The coins of the quartets are independent coins. -/
theorem coins_law : (each _ fun _ => J.B.line.quartet).map (fun (x : Values J) (n : Fin J.B.size) => coinAt J x n) = each _ fun _ => J.B.line.coin.map fun E => (E.1 : Score) := by
  have one : J.B.line.quartet.map (·.1) = pi fun _ : Fin 4 => J.B.line.coin.map fun E => (E.1 : Score) := by
    change PMF.map _ (PMF.bind _ fun _ => PMF.bind _ fun _ => PMF.pure _) = _
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_const, PMF.bind_pure, pi_eq_each]
  let f (n : Fin J.B.size) : Fin J.B.quartets × Fin 4 := (⟨n / 4, quartet_lt n.2⟩, Fin.ofNat _ n)
  have inj : Injective f := fun a b e => Fin.ext (by simp only [f, Prod.mk.injEq, Fin.ext_iff, Fin.val_ofNat] at e; omega)
  rw [← pi_eq_each, ← pi_eq_each, ← pi_inj inj fun _ => J.B.line.coin.map fun E => (E.1 : Score),
    show (fun (x : Values J) (n : Fin J.B.size) => coinAt J x n) = (fun y n => y (f n).1 (f n).2) ∘ fun x q => (x q).1 from
      funext₂ fun x n => by simp only [coinAt, padWith, quartet_lt n.2, dif_pos, f, Function.comp], ← PMF.map_comp, ← pi_map]
  simp only [one]
  rw [pi_pairs (Equiv.refl _) fun _ => J.B.line.coin.map fun E => (E.1 : Score), PMF.map_comp]
  rfl
theorem lazy_lifted (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : lazy laws₂ (lifted p) (fun _ => none) = lazy laws p fun _ => none := by
  have law (y : Bytes ⊕ Ora Γ) : laws y = (laws₂ (into y)).map (back y) := by
    cases y
    · exact (PMF.map_id (Common.unif Out)).symm
    · exact (PMF.map_id (Ora.law _)).symm
  exact lazy_renamed laws (e := into) (Sum.map_injective.2 ⟨injective_id, Sum.inl_injective⟩) back law p fun _ => none
/-- **A pool that always passes is the plain experiment.** -/
theorem law_passing (δ : ℤ) (pass : ∀ d ∈ (given (deal Γ.ρ) Γ.Δ.pass).support, ∀ lam, Passing J d trust δ lam) (p : (world₂ Γ).Prog (Public × Option Sig))
    (h : ∀ g : Table₂ Γ, fixed g p = runWith J fun k d => afterDraws J k d τ trust δ g) : (world₂ Γ).env.law p = (world Γ).env.law (J.plain τ δ) := by
  have e : (world Γ).env = .random laws := congrArg Env.random (funext fun | .inl _ => rfl | .inr _ => rfl)
  rw [e, env₂]
  refine (Env.law_random laws₂ p).trans (.trans ?_ (Env.law_random laws (J.plain τ δ)).symm)
  refine (law_drawn J τ trust δ p h).trans ((lazy_congr_fixed laws₂ fun g => ?_).trans (lazy_lifted _))
  refine (fixed_drawn ..).trans (.trans ?_ ((fixed_lifted g _).trans (fixed_plain (lower g) J τ δ)).symm)
  rw [runWith]
  refine congrArg _ (funext fun a => Witness.bind_congr_support _ _ _ fun d hd => ?_)
  congr 1
  have first : entries J d = (pi fun i : J.S => draws J d i).map fun y i => (y i).1 := by
    rw [← pi_map]
    simp only [entries, draws, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_const, PMF.bind_pure]
  have coins : (each _ fun _ => J.B.line.coin.map fun E => ((E.1 + δ : ℤ) : Score)) =
      (each _ fun _ => J.B.line.quartet).map fun (x : Values J) (n : Fin J.B.size) => coinAt J x n + δ := by
    rw [← Function.comp_def (fun (y : Fin J.B.size → Score) n => y n + δ), ← PMF.map_comp, coins_law, ← pi_eq_each, ← pi_eq_each, ← pi_map _ fun _ (y : Score) => y + δ]
    simp only [PMF.map_comp, Function.comp_def, Int.cast_add]
  unfold lastLaw
  simp only [poolLaw, first, coins, pass d hd, if_true, PMF.bind_const, PMF.bind_map, Function.comp_def]
  rw [PMF.bind_comm]
  exact congrArg _ (funext fun y => PMF.bind_comm ..)

end Glaze.Game.Joined.Run
