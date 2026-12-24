import Ml87.Glaze.Centred.Game.Proof.Honest.PoolLaw
-- A copy of `Glaze.Centred.Game.Proof.Honest.PoolOracles` at the constants of ML-DSA-87.
/-! # The honest run with the pool: from tables to random oracles -/
noncomputable section
namespace Glaze.Game.Run
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Subgaussian MeasureTheory Function Classical JointTest
open Finset hiding image pi

/-! ## Random oracles -/
section Lazy
variable {Z Z' α β : Type} {V : Z → Type} {V' : Z' → Type} (ν : (z : Z) → PMF (V z)) {P : Z → Prop}
theorem only_all (p : Prog Z V α) : Only (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact fun b _ => ih b
  | ask x k ih => exact ⟨trivial, ih⟩
theorem only_loop {n : ℕ} {f : Fin n → Prog Z V β} (h : ∀ i, Only P (f i)) : Only P (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => exact only_bind (h 0) fun _ => only_bind (ih fun i => h i.succ) fun _ => trivial
theorem fixed_renamed (e : Z → Z') (φ : ∀ z, V' (e z) → V z) (g : (z : Z') → V' z) (p : Prog Z V α) :
    fixed g (p.via fun z => φ z <$> call (e z)) = fixed (fun z => φ z (g (e z))) p := by
  induction p with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext ih)
  | ask z k ih => exact ih _
/-- Calls under other names, with answers read through a map. -/
theorem lazy_renamed {ν' : (z : Z') → PMF (V' z)} {e : Z → Z'} (inj : Injective e) (φ : ∀ z, V' (e z) → V z)
    (law : ∀ z, ν z = (ν' (e z)).map (φ z)) (p : Prog Z V α) (T : (z : Z') → Option (V' z)) :
    lazy ν' (p.via fun z => φ z <$> call (e z)) T = lazy ν p fun z => (T (e z)).map (φ z) := by
  induction p generalizing T with
  | ret a => rfl
  | draw l k ih => exact congrArg l.bind (funext fun b => ih b T)
  | ask z k ih =>
    change lazy ν' (.ask (e z) fun v => (k (φ z v)).via _) T = _
    cases h : T (e z) with
    | some v => simp only [lazy, h, Option.map_some, ih]
    | none =>
      simp only [lazy, h, Option.map_none, ih, law z, PMF.bind_map, Function.comp_def]
      refine congrArg _ (funext fun v => congrArg _ (funext fun y => ?_))
      by_cases c : y = z
      · subst c; simp
      · rw [update_of_ne c, update_of_ne fun f => c (inj f)]
/-- Programs that agree under each table agree under random oracles. The answers may range over any types. -/
theorem lazy_congr_fixed {p q : Prog Z V α} (h : ∀ g, fixed g p = fixed g q) : lazy ν p (fun _ => none) = lazy ν q fun _ => none := by
  let ν' (z : Z) : PMF (ν z).support := (ν z).bindOnSupport fun a ha => .pure ⟨a, ha⟩
  have law (z : Z) : ν z = (ν' (id z)).map Subtype.val := by
    simp only [ν', id, PMF.map, ← PMF.bindOnSupport_eq_bind, PMF.bindOnSupport_bindOnSupport, PMF.pure_bindOnSupport, Function.comp,
      PMF.bindOnSupport_pure]
  have : ∀ z, Countable (ν z).support := fun z => (ν z).support_countable.to_subtype
  let : ∀ z, MeasurableSpace (ν z).support := fun _ => ⊤
  have : ∀ z, DiscreteMeasurableSpace (ν z).support := fun _ => ⟨fun _ => trivial⟩
  have e (p : Prog Z V α) := lazy_renamed ν (V' := fun z => (ν z).support) injective_id (fun _ => Subtype.val) law p fun _ => none
  refine (e p).symm.trans (.trans (PMF.ext fun a => ?_) (e q))
  simp only [Witness.lazy_eq_lintegral, fixed_renamed, h]
/-- A program reads the table only where it calls. -/
theorem lazy_agree {p : Prog Z V α} (hp : Only P p) {T T' : (z : Z) → Option (V z)} (e : ∀ z, P z → T z = T' z) :
    lazy ν p T = lazy ν p T' := by
  induction p generalizing T T' with
  | ret a => rfl
  | draw l k ih => exact Witness.bind_congr_support _ _ _ fun b hb => ih b (hp b hb) e
  | ask x k ih =>
    simp only [lazy, ← e x hp.1]
    cases T x with
    | some v => exact ih v (hp.2 v) e
    | none =>
      refine congrArg (ν x).bind (funext fun v => ih v (hp.2 v) fun z hz => ?_)
      by_cases c : z = x
      · subst c; simp
      · rw [update_of_ne c, update_of_ne c, e z hz]
/-- A first part that calls no point of `P` leaves these points empty. -/
theorem lazy_after {p : Prog Z V β} (hp : Only (¬ P ·) p) {f f' : β → Prog Z V α}
    (e : ∀ a T, (∀ z, P z → T z = none) → lazy ν (f a) T = lazy ν (f' a) T) {T : (z : Z) → Option (V z)} (hT : ∀ z, P z → T z = none) :
    lazy ν (p >>= f) T = lazy ν (p >>= f') T := by
  induction p generalizing T with
  | ret a => exact e a T hT
  | draw l k ih => exact Witness.bind_congr_support _ _ _ fun b hb => ih b (hp b hb) hT
  | ask x k ih =>
    simp only [Prog.ask_seq, lazy]
    cases T x with
    | some v => exact ih v (hp.2 v) hT
    | none =>
      exact congrArg (ν x).bind (funext fun v => ih v (hp.2 v) fun z hz => (update_of_ne (fun c : z = x => hp.1 (c ▸ hz)) ..).trans (hT z hz))
/-- Calls at distinct empty points that are not read again are draws. -/
theorem lazy_fresh {n : ℕ} {z : Fin n → Z} (inj : Injective z) (φ : ∀ i, V (z i) → β) (mem : ∀ i, P (z i)) {k : (Fin n → β) → Prog Z V α}
    (hk : ∀ v, Only (¬ P ·) (k v)) {T : (z : Z) → Option (V z)} (hT : ∀ i, T (z i) = none) :
    lazy ν ((each n fun i => φ i <$> call (z i)) >>= k) T = (each n fun i => (ν (z i)).map (φ i)).bind fun v => lazy ν (k v) T := by
  induction n generalizing T with
  | zero => exact (PMF.pure_bind _ fun v => lazy ν (k v) T).symm
  | succ n ih =>
    rw [each_succ, bind_assoc, each_succ_pmf, PMF.bind_bind, PMF.bind_map]
    change lazy ν (.ask (z 0) fun v => (each n (fun i => φ i.succ <$> call (z i.succ)) >>= fun w => pure (Fin.cons (φ 0 v) w)) >>= k) T = _
    simp only [lazy, hT 0, bind_assoc, pure_bind]
    refine congrArg _ (funext fun v => ?_)
    rw [ih (z := fun i => z i.succ) (inj.comp (Fin.succ_injective n)) (fun i => φ i.succ) (fun i => mem _) (fun _ => hk _) fun i =>
      (update_of_ne (inj.ne (Fin.succ_ne_zero i)) ..).trans (hT _), Function.comp, PMF.bind_map]
    exact congrArg _ (funext fun w => lazy_agree ν (hk _) fun y hy => update_of_ne (fun c : y = z 0 => hy (c ▸ mem 0)) ..)
end Lazy

/-! ## The same draws with no parties, as programs -/
variable {Γ : Setting} (J : Job Γ)
def attemptCode (S : Finset (Party Γ.ρ)) (B : Order Γ) (k : Public) (d : Deal Γ.ρ) (m : Bytes) (e : S → Listed) (ω : Party Γ.ρ → Twist Γ.R) (E : Score) :
    (world Γ).Prog (Option (Option Sig)) := do
  let y ← sample (pi fun i : S => committed (Γ.row B.row) k.1.2 (Γ.Δ.rest d S i) (e i) (ω i))
  let p ← steered B.rules (world Γ).hash k m (∑ i, cellsAt B.rules.ten (image k.1.2 (y i).2))
  sample (p.elim (.pure none) fun p => (pi fun i : S => scored (Γ.row B.row) (Γ.Δ.rest d S i) (e i).1.κ (y i).1.2 p.c).map fun θ =>
    if (Γ.row B.row).InWindow (E + (∑ i, θ i : ℤ)) then some (if ∀ i, (e i).1.Proves (Γ.row B.row) (ω i) p.c (y i).1.1 (θ i) then
      combine k 0 p (modq (∑ i, (y i).2.1) + scale p.c (modq d.secret.1)) else none) else none)
theorem fixed_attemptCode (g : Table Γ) (S B k d m e ω E) : fixed g (attemptCode S B k d m e ω E) = attemptWith g S B k d m e ω E := by
  refine congrArg (PMF.bind _) (funext fun y => (Witness.fixed_bind g (steered ..) _).trans ?_)
  erw [(reads_fixed g).steered (H := g.H) (fun _ => rfl), PMF.pure_bind]
  exact PMF.bind_pure _
abbrev Entries := J.S → Fin J.B.size → Listed
abbrev Twists := Fin J.B.size → Party Γ.ρ → Twist Γ.R
variable (k : Public) (d : Deal Γ.ρ)
def tailCode (e : Entries J) (ω : Twists J) (E : Fin J.B.size → Score) : (world Γ).Prog (Option Sig) :=
  if ∀ i n, (e i n).1.Fits then do
    let m ← digest (world Γ).hash k.pk J.M
    (fun t => (List.ofFn t).findSome? fun u => ((List.ofFn u).findSome? id).join) <$> each J.B.blocks fun b => each J.B.K fun n =>
      attemptCode J.S J.B k d m (e · (finProdFinEquiv (b, n))) (ω (finProdFinEquiv (b, n))) (E (finProdFinEquiv (b, n)))
  else pure none
theorem fixed_tailCode (g : Table Γ) (e ω E) :
    fixed g (tailCode J k d e ω E) = if ∀ i n, (e i n).1.Fits then tail J k d g e ω E else .pure none := by
  rw [tailCode]
  split_ifs
  · refine (Witness.fixed_bind g (digest ..) _).trans ?_
    erw [(reads_fixed g).digest (H := g.H) (fun _ => rfl), PMF.pure_bind, Witness.fixed_map, fixed_each]
    exact congrArg (PMF.map _) (congrArg (each J.B.blocks) (funext fun _ => (fixed_each ..).trans (congrArg (each _) (funext fun _ =>
      fixed_attemptCode ..))))
  · rfl
/-- The oracles over the check among the oracles of the pool. -/
def into : Bytes ⊕ Ora Γ → Bytes ⊕ Ora Γ ⊕ Ora₂ Γ := Sum.map id .inl
def back : (y : Bytes ⊕ Ora Γ) → Hashes₂ Γ (into y) → Hashes Γ y | .inl _, v => v | .inr _, v => v
abbrev Code₂ (Γ : Setting) := Prog (Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) (Hashes₂ Γ)
def lifted {α : Type} (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : Code₂ Γ α := p.via fun y => back y <$> call (R := Hashes₂ Γ) (into y)
theorem fixed_lifted {α : Type} (g : Table₂ Γ) (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : fixed g (lifted p) = fixed g.low p :=
  (fixed_renamed into back g p).trans (congrArg (fixed · p) (funext fun y => by cases y <;> rfl))
def Tossing : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ → Prop | .inr (.inr (.tossOut ..)) => True | _ => False
theorem only_lifted {α : Type} (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : Only (¬ Tossing ·) (lifted p) :=
  only_via (only_all p) fun y _ => ⟨by cases y <;> exact id, fun _ => trivial⟩
def lineCode (a : J.S → Draw J) (l : Party Γ.ρ) : Code₂ Γ (Option (Dig × Dig × B32)) :=
  if h : l ∈ J.S then (fun c : Dig => some ((a ⟨l, h⟩).2.1, c, (a ⟨l, h⟩).2.2.1)) <$>
    call (R := Hashes₂ Γ) (.inr (.inr (.tossCommit J.id l (a ⟨l, h⟩).2.2.1))) else pure none
def seedCode (a : J.S → Draw J) : Code₂ Γ Dig := do
  let tr ← call (R := Hashes₂ Γ) (.inl k.pk.encode)
  call (R := Hashes₂ Γ) (.inr (.inr (.toss (take 64 tr) J.B.sn J.id (← each _ (lineCode J a)))))
theorem fixed_seedCode (g : Table₂ Γ) (a) : fixed g (seedCode J k a) = .pure (seedAt J k g a) := by
  have r := reads_fixed g
  refine r.bind (a := g.low.H k.pk.encode) rfl (r.bind (r.each fun l => ?_) rfl)
  rw [lineCode]
  split_ifs
  exacts [rfl, rfl]
theorem only_seedCode (a) : Only (¬ Tossing ·) (seedCode J k a) := by
  refine ⟨id, fun _ => only_bind (p := each _ (lineCode J a)) (only_loop fun l => ?_) fun _ => ⟨id, fun _ => trivial⟩⟩
  rw [lineCode]
  split_ifs
  exacts [⟨id, fun _ => trivial⟩, trivial]
abbrev Tosses := Fin (J.B.size * Γ.ρ.N) → Twist Γ.R
def lastCode (δ : ℤ) (x : Fin J.B.size → Coin) (y : J.S → Draw J) (w : Tosses J) : Code₂ Γ (Public × Option Sig) :=
  lifted ((k, ·) <$> tailCode J k d (fun i => (y i).1) (fun n i => w (finProdFinEquiv (n, i))) fun n => (x n).1 + δ)
theorem fixed_lastCode (g : Table₂ Γ) (δ x y w) : fixed g (lastCode J k d δ x y w) = (if ∀ i n, ((y i).1 n).1.Fits then
    tail J k d g.low (fun i => (y i).1) (fun n i => w (finProdFinEquiv (n, i))) fun n => (x n).1 + δ else .pure none).map (k, ·) :=
  (fixed_lifted g _).trans ((Witness.fixed_map g.low _ _).trans (congrArg (PMF.map _) (fixed_tailCode J k d g.low ..)))
/-- The whole run, where `toss` gives the twists for a seed. -/
def runCode (δ : ℤ) (toss : Dig → Code₂ Γ (Tosses J)) : Code₂ Γ (Public × Option Sig) :=
  .draw (Common.unif (Rho × Mat)) fun a => .draw (given (deal Γ.ρ) Γ.Δ.pass) fun d => .draw (each _ fun _ => (Γ.row J.B.row).values) fun x =>
    .draw (pi fun i : J.S => draws J d i) fun y =>
      seedCode J (a, image a.2 d.secret) y >>= fun seed => toss seed >>= lastCode J (a, image a.2 d.secret) d δ x y
def tossPoint (seed : Dig) (m : Fin (J.B.size * Γ.ρ.N)) : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ :=
  .inr (.inr (.tossOut seed (finProdFinEquiv.symm m).2 (finProdFinEquiv.symm m).1))
def tossCalls (seed : Dig) : Code₂ Γ (Tosses J) :=
  each _ fun m => (fun v : Hashes₂ Γ (tossPoint J seed m) => (v : Twist Γ.R)) <$> call (R := Hashes₂ Γ) (tossPoint J seed m)
theorem fixed_runCode (g : Table₂ Γ) (δ toss) : fixed g (runCode J δ toss) = (Common.unif (Rho × Mat)).bind fun a =>
    (given (deal Γ.ρ) Γ.Δ.pass).bind fun d => ((each _ fun _ => (Γ.row J.B.row).values).bind fun x => (pi fun i : J.S => draws J d i).bind fun y =>
      (fixed g (toss (seedAt J (a, image a.2 d.secret) g y))).bind fun w => if ∀ i n, ((y i).1 n).1.Fits then
        tail J (a, image a.2 d.secret) d g.low (fun i => (y i).1) (fun n i => w (finProdFinEquiv (n, i))) fun n => (x n).1 + δ
      else .pure none).map ((a, image a.2 d.secret), ·) := by
  simp only [runCode, fixed, Witness.fixed_bind, fixed_seedCode, PMF.pure_bind, PMF.map_bind, fixed_lastCode]
theorem fixed_called (g : Table₂ Γ) (δ : ℤ) : fixed g (runCode J δ (tossCalls J)) = runAt J g δ := by
  obtain ⟨f, hf⟩ : ∃ f : Dig → Fin J.B.size × Party Γ.ρ → Twist Γ.R, ∀ s x, f s x = g.G (.tossOut s x.2 x.1) := ⟨_, fun _ _ => rfl⟩
  have e (seed) : fixed g (tossCalls J seed) = .pure fun m => f seed (finProdFinEquiv.symm m) :=
    (reads_fixed g).each fun _ => by rw [hf]; rfl
  simp only [fixed_runCode, e, PMF.pure_bind, Equiv.symm_apply_apply]
  simp only [hf]
  rfl
theorem fixed_drawn (some : J.S.Nonempty) (g : Table₂ Γ) (δ : ℤ) :
    fixed g (runCode J δ fun _ => sample (each _ fun _ => Γ.R.twist)) = fixed g (lifted (J.plain δ)) := by
  obtain ⟨j, hj⟩ := some
  obtain ⟨w₀, -⟩ := Γ.R.twist.support_nonempty
  have sum : SumsTo J ((Γ.row J.B.row).values.map fun x => Pi.single j (x.1 + δ)) δ := by
    simp only [SumsTo, PMF.map_comp, Function.comp_def, sum_pi_single', hj, if_true, Int.cast_add]
    change PMF.map _ (PMF.bind _ fun E => PMF.bind _ fun μ => PMF.bind _ fun Δ => PMF.pure _) = _
    simp only [PMF.map_bind, PMF.pure_map, PMF.bind_const]
    rfl
  refine (fixed_runCode ..).trans (.trans ?_ ((fixed_lifted g _).trans (fixed_plain_with g.low J sum 0 0 fun _ => w₀)).symm)
  refine congrArg _ (funext fun a => congrArg _ (funext fun d => congrArg (PMF.map _) ?_))
  have first : entries J d = (pi fun i : J.S => draws J d i).map fun y i => (y i).1 := by
    rw [← pi_map]
    simp only [entries, draws, PMF.map, PMF.bind_bind, Function.comp_def, PMF.pure_bind, PMF.bind_const, PMF.bind_pure]
  have toss : (each _ fun _ : Fin J.B.size => tossed Γ.ρ Γ.R) =
      (each _ fun _ => Γ.R.twist).map fun w n i => w (finProdFinEquiv (n, i)) := by
    simp only [← pi_eq_each, tossed, indep_eq_pi]
    exact pi_pairs finProdFinEquiv fun _ => Γ.R.twist
  rw [poolLawWith, first, toss, PMF.bind_map, PMF.bind_comm]
  refine congrArg _ (funext fun y => ?_)
  simp only [Function.comp_def, blocksLaw_tail, ← pi_eq_each (fun _ => PMF.map _ _), pi_map, PMF.bind_map, sum_pi_single', hj, if_true,
    pi_eq_each]
  split_ifs
  · exact PMF.bind_comm .. |>.trans (congrArg (PMF.bind · _) (PMF.bind_pure _))
  · simp only [PMF.bind_const]
def laws : (y : Bytes ⊕ Ora Γ) → PMF (Hashes Γ y) | .inl _ => Common.unif Out | .inr z => z.law
def laws₂ : (y : Bytes ⊕ Ora Γ ⊕ Ora₂ Γ) → PMF (Hashes₂ Γ y) | .inl _ => Common.unif Out | .inr (.inl z) => z.law | .inr (.inr z) => z.law
theorem lazy_tossed (δ x y) {T} (hT : ∀ z, Tossing z → T z = none) :
    lazy laws₂ (seedCode J k y >>= fun seed => tossCalls J seed >>= lastCode J k d δ x y) T =
      lazy laws₂ (seedCode J k y >>= fun _ => sample (each _ fun _ => Γ.R.twist) >>= lastCode J k d δ x y) T := by
  refine lazy_after _ (only_seedCode J _ y) (fun seed T hT => ?_) hT
  refine (lazy_fresh _ (P := Tossing) (z := tossPoint J seed) (fun m m' e => ?_) _ (fun _ => trivial) (fun _ => only_lifted _)
    fun _ => hT _ trivial).trans (congrArg (PMF.bind · _) (congrArg (each _) (funext fun _ => PMF.map_id _)))
  simp only [tossPoint, Sum.inr.injEq, Ora₂.tossOut.injEq, true_and] at e
  exact finProdFinEquiv.symm.injective (Prod.ext (Fin.ext e.2) e.1)
theorem lazy_called (δ : ℤ) : lazy laws₂ (runCode J δ (tossCalls J)) (fun _ => none) =
    lazy laws₂ (runCode J δ fun _ => sample (each _ fun _ => Γ.R.twist)) fun _ => none := by
  simp only [runCode, lazy]
  exact congrArg (PMF.bind _) (funext fun a => congrArg (PMF.bind _) (funext fun d => congrArg (PMF.bind _) (funext fun x =>
    congrArg (PMF.bind _) (funext fun y => lazy_tossed J _ d δ x y fun _ _ => rfl))))
theorem lazy_lifted {α : Type} (p : Prog (Bytes ⊕ Ora Γ) (Hashes Γ) α) : lazy laws₂ (lifted p) (fun _ => none) = lazy laws p fun _ => none := by
  have law (y : Bytes ⊕ Ora Γ) : laws y = (laws₂ (into y)).map (back y) := by
    cases y
    · exact (PMF.map_id (Common.unif Out)).symm
    · exact (PMF.map_id (Ora.law _)).symm
  exact lazy_renamed laws (e := into) (Sum.map_injective.2 ⟨injective_id, Sum.inl_injective⟩) back law p fun _ => none
/-- **From tables to random oracles.** -/
theorem law_of_runAt (some : J.S.Nonempty) (δ : ℤ) (p : (world₂ Γ).Prog (Public × Option Sig))
    (h : ∀ g : Table₂ Γ, fixed g p = runAt J g δ) : (world₂ Γ).env.law p = (world Γ).env.law (J.plain δ) := by
  have e : (world Γ).env = .random laws := congrArg Env.random (funext fun | .inl _ => rfl | .inr _ => rfl)
  have e₂ : (world₂ Γ).env = .random laws₂ := congrArg Env.random (funext fun | .inl _ => rfl | .inr (.inl _) => rfl | .inr (.inr _) => rfl)
  rw [e, e₂]
  refine (Env.law_random laws₂ p).trans (.trans ?_ (Env.law_random laws (J.plain δ)).symm)
  exact (lazy_congr_fixed laws₂ fun g => (h g).trans (fixed_called J g δ).symm).trans ((lazy_called J δ).trans
    ((lazy_congr_fixed laws₂ (fixed_drawn J some · δ)).trans (lazy_lifted _)))

end Glaze.Game.Run
