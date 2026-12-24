import Sylvanite.Proof.Defs.Lemmas.Math.Ind.Tie
import Sylvanite.Spec.Ind.Claims
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Final.ClientSym
import Sylvanite.Proof.Math.Final.Average
import Sylvanite.Proof.Math.Final.ClientCanon
import Sylvanite.Proof.Math.Final.TransferRefine
import Sylvanite.Proof.Math.Sponge.Emul
/-!
Tools for ties. `flat` runs a classical program over honest parties; `realH` and `idealH` are the two
worlds of `Tied` as honest parties; `Tied.of_steps` is the step-wise rule.
-/
open ENNReal
namespace Sylvanite.Ind
open Final Final.Model Final.Scheme Final.Cl Privacy
open Sylvanite.Comp hiding pure
variable {Q : Type} {R : Q → Type} {Leak D G G' α β σ σ' : Type} {RG : G → Type} {RG' : G' → Type}
  {M M' : Model Q R} [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)]

@[simp] theorem classical_bind (c : (rom Q R).Adv G RG α) (f : α → (rom Q R).Adv G RG β) :
    classical M (c >>= f) = classical M c >>= fun a => classical M (f a) := subst_bind ..
@[simp] theorem classical_map (f : α → β) (c : (rom Q R).Adv G RG α) :
    classical M (f <$> c) = f <$> classical M c := subst_map ..
@[simp] theorem classical_call (q : G) : classical M (call q : (rom Q R).Adv G RG _) = call q :=
  subst_ask ..
@[simp] theorem classical_hon (c : Comp Q R α) :
    classical M (alone (hon c) : (rom Q R).Adv G RG α) = alone (hon c) := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query (R := SumR (SumR M.RE R) RG) (.inl (.inr q))) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)
theorem classical_mapM {ι} (f : ι → (rom Q R).Adv G RG α) (l : List ι) :
    classical M (l.mapM f) = l.mapM fun i => classical M (f i) := by
  induction l with
  | nil => rfl
  | cons a l ih => simp only [List.mapM_cons, classical_bind, ih, classical_pure']

theorem pass_classical (X : Emul M M') (c : (rom Q R).Adv G RG α) :
    X.Pass (classical M c) (classical M' c) := by
  induction c with
  | pure a => exact .pure a
  | query q k ih =>
    rcases q with (e | q) | q
    exacts [e.elim, (Emul.Pass.hon (ask q)).bind ih, (Emul.Pass.call q).bind ih]
  | sample p k ih => exact (Emul.Pass.coin p).bind ih

/-- A classical program over the honest parties `h`. -/
def flat (h : ∀ q, σ → Comp Q R (RG q × σ)) (c : (rom Q R).Adv G RG α) (s : σ) : Comp Q R (α × σ) :=
  c.sim (fun
    | .inl (.inl e), _ => e.elim
    | .inl (.inr q), s => (·, s) <$> ask q
    | .inr q, s => h q s) s

section
variable (h : ∀ q, σ → Comp Q R (RG q × σ))
@[simp] theorem flat_pure (a : α) (s) : flat h (.pure a) s = .pure (a, s) := rfl
@[simp] theorem flat_pure' (a : α) (s) : flat h (pure a) s = pure (a, s) := rfl
@[simp] theorem flat_bind (c : (rom Q R).Adv G RG α) (f : α → (rom Q R).Adv G RG β) (s) :
    flat h (c >>= f) s = flat h c s >>= fun o => flat h (f o.1) o.2 := sim_bind ..
@[simp] theorem flat_map (f : α → β) (c : (rom Q R).Adv G RG α) (s) :
    flat h (f <$> c) s = (fun o => (f o.1, o.2)) <$> flat h c s := sim_map ..
@[simp] theorem flat_call (q : G) (s) : flat h (call q) s = h q s := sim_ask ..
@[simp] theorem flat_coin (p : PMF α) (s) : flat h (coin p) s = (·, s) <$> coin p := rfl
@[simp] theorem flat_hon (c : Comp Q R α) (s) : flat h (alone (hon c)) s = (·, s) <$> c := by
  induction c with
  | pure a => rfl
  | query q k ih => exact congrArg (Comp.query q) (funext ih)
  | sample p k ih => exact congrArg (Comp.sample p) (funext ih)

theorem serve_classical (c : (rom Q R).Adv G RG α) (s) :
    serve h (classical M c) s = hon (flat h c s) := by
  induction c generalizing s with
  | pure a => rfl
  | query q k ih =>
    rcases q with (e | q) | q
    · exact e.elim
    · exact congrArg (Comp.query (R := SumR M.RE R) (.inr q)) (funext fun r => ih r s)
    · show serve h (call q >>= fun r => classical M (k r)) s = hon (h q s >>= fun o => flat h (k o.1) o.2)
      simp only [serve_bind, serve_call, ih, hon_bind]
  | sample p k ih => exact congrArg (Comp.sample p) (funext fun b => ih b s)

/-- The classical challenger `k` over `h`. -/
def stack (k : ∀ q, σ' → (rom Q R).Adv G RG (RG' q × σ')) (q : G') (s : σ' × σ) :
    Comp Q R (RG' q × σ' × σ) := (fun o => (o.1.1, o.1.2, o.2)) <$> flat h (k q s.1) s.2

theorem serve_stack (k : ∀ q, σ' → (rom Q R).Adv G RG (RG' q × σ')) {k'}
    (e : ∀ q s, k' q s = classical M (k q s)) (A : M.Adv G' RG' α) (s' s) :
    Prod.fst <$> serve h (Prod.fst <$> wrap k' A s') s = Prod.fst <$> serve (stack h k) A (s', s) := by
  rw [serve_map, serve_wrap_of _ h (stack h k), Functor.map_map, Functor.map_map]
  intro q s; rw [e, serve_classical, stack, hon_map]
end

/-! ### The two worlds -/

theorem eager_classical (q s) :
    eager (M := M) (D := D) (Leak := Leak) q s = classical M (eager q s) := by
  rcases q with l | ⟨k, t, xs⟩ | ⟨j, r⟩ <;> simp only [eager, classical_map, classical_call, classical_bind]
  congr 1; funext ⟨l, o⟩
  cases o
  · rfl
  · simp only [Option.elim, classical_map, classical_mapM, classical_call]

variable {F : Face} {Λ : Leakage F}

theorem real_classical (K : Machine (rom Q R) G RG F) (leak : ∀ m, K.Sh → K.St → Λ.L m) (q s) :
    (K.on M).real leak q s = classical M (K.real leak q s) := by
  obtain ⟨s, h⟩ := s
  rcases q with ⟨n, m, i⟩ | _ | _ | _ <;> simp only [Machine.real, classical_map, classical_pure']
  split_ifs <;> simp only [classical_map, classical_pure']

theorem ideal_classical {B : Abstract Λ} (Y : Simulator (rom Q R) G RG B) (q s) :
    (Y.on M).ideal q s = classical M (Y.ideal q s) := by
  obtain ⟨s, h⟩ := s
  rcases q with ⟨n, m, i⟩ | _ | _ | _ <;> simp only [Simulator.ideal, classical_map, classical_pure']
  split_ifs <;> simp only [classical_map, classical_pure']

variable {S : Scheme Q R Leak} (X : S.ClientSim) (e : Bool)

/-- The state of `eager` and of `core`. -/
abbrev Back := (Refs × List (Bytes × Bytes × List Bytes)) × Blinded S.CK X.St

/-- The OPRF that the clients call in the left world of `Tied`. -/
noncomputable def back (lim : ℕ∞ := ⊤) : ∀ q : Cli (List Bytes), Back X → Comp Q R (q.Ans Leak × Back X) :=
  stack (core X e lim) eager

theorem withCore_over (lim) (A : Env M Leak α) :
    withCore X e lim (overCore A) = M.run (Prod.fst <$> serve (back X e lim) A (([], []), {})) :=
  congrArg _ (serve_stack _ _ eager_classical A _ _)

variable (K : Machine (rom Q R) (Cli (List Bytes)) (Cli.Ans Leak) F) (leak : ∀ m, K.Sh → K.St → Λ.L m)
  {B : Abstract Λ} (Y : Simulator (rom Q R) (Core X.Dev) (Core.Ans Leak) B)

abbrev RealSt := ((ℕ → K.St) × K.Sh) × Back X
abbrev IdealSt := ((ℕ → B.A) × Y.σ) × Blinded S.CK X.St
abbrev real₀ : RealSt X K := ((fun _ => K.blank, K.init), ([], []), {})
abbrev ideal₀ : IdealSt X Y := ((fun _ => B.blank, Y.init), {})

noncomputable def realH : ∀ q : Obs Λ, RealSt X K → Comp Q R (q.Ans × RealSt X K) :=
  stack (back X e) (K.real leak)
noncomputable def idealH : ∀ q : Obs Λ, IdealSt X Y → Comp Q R (q.Ans × IdealSt X Y) :=
  stack (core X e ⊤) Y.ideal

theorem withCore_real (A : M.Adv (Obs Λ) (Obs.Ans Λ) α) :
    withCore X e ⊤ (overCore ((K.on M).play leak A)) =
      M.run (Prod.fst <$> serve (realH X e K leak) A (real₀ X K)) :=
  (withCore_over ..).trans (congrArg _ (serve_stack _ _ (real_classical K leak) A _ _))

theorem withCore_ideal (A : M.Adv (Obs Λ) (Obs.Ans Λ) α) : withCore X e ⊤ ((Y.on M).play A) =
    M.run (Prod.fst <$> serve (idealH X e Y) A (ideal₀ X Y)) :=
  congrArg _ (serve_stack _ _ (ideal_classical Y) A _ _)

/-! ### Values -/

/-- The answer of `core` to `value` under `H`. -/
noncomputable def valueAt (H : ∀ q, R q) (keys : List (Bytes × S.CK)) (ref t : Bytes) (d : X.Dev)
    (x : Bytes) : Bytes := (keys.lookup ref).elim [] fun ck => fnAt X H ck d t x

variable {X e} {H : ∀ q, R q}

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- Once a reference has a key, its values stay. -/
theorem valueAt_append {keys : List (Bytes × S.CK)} {ref} (h : ref ∈ keys.map Prod.fst) (l) :
    valueAt X H (keys ++ l) ref = valueAt X H keys ref := by
  obtain ⟨b, hb, -⟩ := lookup_of_mem h
  funext t d x; rw [valueAt, valueAt, lookup_append_of hb, hb]

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem eval_value (hX : SimLaws X H) (lim ref t d x c) : Gives H (core X e lim (.value ref t d x) c)
    (valueAt X H c.keys ref t d x, c) := by
  simp only [core, valueAt]
  cases c.keys.lookup ref with
  | none => rfl
  | some ck =>
    have := hX.det ck d t x
    simp only [Gives, eval_map, Option.elim, fnAt, dif_pos this, this.choose_spec, PMF.pure_map]

theorem eval_values {ι} (hX : SimLaws X H) (lim) (c) (f : ι → Bytes × Bytes × X.Dev × Bytes) (l : List ι) :
    Gives H (flat (core X e lim) (l.mapM fun i => call (RG := Core.Ans Leak)
      (.value (f i).1 (f i).2.1 (f i).2.2.1 (f i).2.2.2)) c)
      (l.map fun i => valueAt X H c.keys (f i).1 (f i).2.1 (f i).2.2.1 (f i).2.2.2, c) := by
  induction l with
  | nil => rfl
  | cons a l ih =>
    simp only [List.mapM_cons, flat_bind, flat_call, Gives, eval_bind, eval_value hX, PMF.pure_bind, ih]
    rfl

theorem back_load (lim l) (s : Back X) : back X e lim (.load l) s =
    (fun o => (o.1, (s.1.1 ++ [o.1.2], s.1.2), o.2)) <$> core X e lim (.load l) s.2 := by
  simp only [back, stack, eager, flat_map, flat_call, Functor.map_map]

theorem back_start (lim k t xs) (s : Back X) : back X e lim (.start k t xs) s =
    (fun o => (o.1, (s.1.1, s.1.2 ++ [((s.1.1.getD k none).getD [], t, xs)]), o.2)) <$>
      core X e lim (.start (s.1.1.getD k none) t (xs.map List.length)) s.2 := by
  simp only [back, stack, eager, flat_map, flat_call, Functor.map_map]

/-- The outputs of session `a` for the deviations `ds`. -/
noncomputable def outputsAt (X : S.ClientSim) (H : ∀ q, R q) (keys : List (Bytes × S.CK))
    (a : Bytes × Bytes × List Bytes) (ds : List X.Dev) : List Bytes :=
  (a.2.2.zip ds).map fun xd => valueAt X H keys a.1 a.2.1 xd.2 xd.1

theorem eval_back_finish (hX : SimLaws X H) (lim j r) (s : Back X) :
    (back X e lim (.finish j r) s).eval H = ((core X e lim (.finish j r) s.2).eval H).map fun o =>
      ((o.1.1, o.1.2.map (outputsAt X H o.2.keys (s.1.2.getD j default))), s.1, o.2) := by
  simp only [back, stack, eager, flat_bind, flat_call, eval_map, eval_bind, PMF.map_bind]
  rw [← PMF.bind_pure_comp]
  congr 1; funext ⟨⟨l, o⟩, c⟩
  cases o with
  | none => exact PMF.pure_map ..
  | some ds =>
    have := eval_values (e := e) hX lim c (fun xd : Bytes × X.Dev =>
      ((s.1.2.getD j default).1, (s.1.2.getD j default).2.1, xd.2, xd.1)) ((s.1.2.getD j default).2.2.zip ds)
    simp only [Option.elim, flat_map, eval_map, show Comp.eval H _ = _ from this, PMF.pure_map]
    rfl

/-! ### The rule -/

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem serve_close (hM : M.Fixed H) {h : ∀ q, σ → Comp Q R (RG q × σ)} {h' : ∀ q, σ' → Comp Q R (RG q × σ')}
    {w : G → ℕ} {ε : ℝ≥0∞} (Φ : ℕ → σ → σ' → Prop)
    (step : ∀ q m s t, Φ (w q + m) s t → Lift (fun o o' => o.1 = o'.1 ∧ Φ m o.2 o'.2) (w q * ε)
      ((h q s).eval H) ((h' q t).eval H)) {A : M.Adv G RG α} {m} (hA : Calls A w m) {s t} (hs : Φ m s t) :
    Close (m * ε) (M.run (Prod.fst <$> serve h A s)) (M.run (Prod.fst <$> serve h' A t)) := by
  rw [run_map', run_map', serve_eq_drive, serve_eq_drive]
  refine (run_lift_of (Ψ := fun o o' => o.1 = o'.1) fun u => ?_).close fun _ _ x => x
  rw [run_drive, run_drive]
  refine Lift.map_iff ((run_lift_idx (fun m (x : σ × M.σ) (y : σ' × M.σ) => Φ m x.1 y.1 ∧ x.2 = y.2) ?_
    hA hA ⟨hs, rfl⟩).mono (fun _ _ x => x.1) le_rfl)
  rintro (q | q) m ⟨s, u⟩ ⟨t, _⟩ ⟨a, rfl⟩
  · exact Lift.of_map _ _ _ (fun c _ => ⟨rfl, by simpa using a, rfl⟩) _
  · simp only [exec, hM.hon, PMF.map_comp]
    exact Lift.map_iff ((step q m s t a).mono (fun _ _ x => ⟨x.1, x.2, rfl⟩) le_rfl)

variable {K leak Y} {w : F.In → ℕ}

/-- `Φ H m` relates the worlds when inputs of weight `m` remain. Each query keeps it and shows the
same, except with probability `ε` times its weight. -/
theorem Tied.of_lift {ε : ℝ≥0∞} (Φ : (∀ q, R q) → ℕ → RealSt X K → IdealSt X Y → Prop)
    (init : ∀ H m, Φ H m (real₀ X K) (ideal₀ X Y))
    (step : ∀ H q m s t, Φ H (Obs.weight w q + m) s t → Lift (fun o o' => o.1 = o'.1 ∧ Φ H m o.2 o'.2)
      (Obs.weight w q * ε) ((realH X e K leak q s).eval H) ((idealH X e Y q t).eval H)) :
    Tied X e K leak Y w (· * ε) := fun H A m hA => by
  rw [withCore_real, withCore_ideal]
  exact adv_le_of_close (serve_close Fixed.fixed (Φ H) (step H) hA (init H m))

/-- The same, by kind of query and on the programs of the machine and of the simulator. -/
theorem Tied.of_steps {ε : ℝ≥0∞} (Φ : (∀ q, R q) → ℕ → RealSt X K → IdealSt X Y → Prop)
    (init : ∀ H m, Φ H m (real₀ X K) (ideal₀ X Y))
    (sees : ∀ H r s h c a y d, Φ H r ((s, h), c) ((a, y), d) → ∀ n m, leak m h (s n) = B.get m (a n))
    (tell : ∀ H r s h c a y d, Φ H r ((s, h), c) ((a, y), d) → ∀ n u, Φ H r
      ((Function.update s n (K.tell u (s n)), h), c) ((Function.update a n (B.tell u (a n)), y), d))
    (ask : ∀ H r s h c a y d, Φ H r ((s, h), c) ((a, y), d) → ∀ x,
      Lift (fun o o' => o.1.1 = o'.1.1 ∧ Φ H r ((s, o.1.2), o.2) ((a, o'.1.2), o'.2)) 0
        ((flat (back X e) (K.ask x h) c).eval H) ((flat (core X e ⊤) (Y.ask x y) d).eval H))
    (step : ∀ H r s h c a y d n m i, Φ H (w i + r) ((s, h), c) ((a, y), d) → Λ.admits m i (B.get m (a n)) →
      Lift (fun o o' => o.1.1 = o'.1.1.1 ∧ Φ H r ((Function.update s n o.1.2.1, o.1.2.2), o.2)
          ((Function.update a n (B.put m o'.1.2.1 (a n)), o'.1.2.2), o'.2)) (w i * ε)
        ((flat (back X e) (K.step i (s n) h) c).eval H)
        ((flat (core X e ⊤) (Y.step m i (B.get m (a n)) y) d).eval H))
    (less : ∀ H r r' s t, Φ H (r' + r) s t → Φ H r s t) :
    Tied X e K leak Y w (· * ε) := by
  refine .of_lift Φ init ?_
  rintro H (⟨n, m, i⟩ | ⟨n, u⟩ | x | ⟨n, m⟩) r ⟨⟨s, h⟩, c⟩ ⟨⟨a, y⟩, d⟩ p <;>
    simp only [realH, idealH, stack, Machine.real, Simulator.ideal, Obs.weight] at p ⊢
  · rw [sees H _ s h c a y d p]
    split_ifs with g
    · simp only [flat_map, eval_map, PMF.map_comp]
      exact Lift.map_iff ((step H r s h c a y d n m i p g).mono (fun _ _ x => ⟨congrArg some x.1, x.2⟩) le_rfl)
    · rw [flat_pure', eval_map, eval_map]
      exact Lift.map_iff (Lift.pure (by exact ⟨rfl, less H r _ _ _ p⟩) _)
  · rw [eval_map, eval_map]
    exact Lift.map_iff (Lift.pure (by exact ⟨trivial, tell H r s h c a y d (less H r _ _ _ p) n u⟩) _)
  · simp only [flat_map, eval_map, PMF.map_comp]
    exact Lift.map_iff ((ask H r s h c a y d (less H r _ _ _ p) x).mono (fun _ _ x => x) zero_le)
  · rw [eval_map, eval_map]
    exact Lift.map_iff (Lift.pure (by exact ⟨sees H _ s h c a y d p n m, less H r _ _ _ p⟩) _)

/-- Without error. -/
theorem Tied.exactly (Φ : (∀ q, R q) → RealSt X K → IdealSt X Y → Prop)
    (init : ∀ H, Φ H (real₀ X K) (ideal₀ X Y))
    (sees : ∀ H s h c a y d, Φ H ((s, h), c) ((a, y), d) → ∀ n m, leak m h (s n) = B.get m (a n))
    (tell : ∀ H s h c a y d, Φ H ((s, h), c) ((a, y), d) → ∀ n u, Φ H
      ((Function.update s n (K.tell u (s n)), h), c) ((Function.update a n (B.tell u (a n)), y), d))
    (ask : ∀ H s h c a y d, Φ H ((s, h), c) ((a, y), d) → ∀ x,
      Lift (fun o o' => o.1.1 = o'.1.1 ∧ Φ H ((s, o.1.2), o.2) ((a, o'.1.2), o'.2)) 0
        ((flat (back X e) (K.ask x h) c).eval H) ((flat (core X e ⊤) (Y.ask x y) d).eval H))
    (step : ∀ H s h c a y d n m i, Φ H ((s, h), c) ((a, y), d) → Λ.admits m i (B.get m (a n)) →
      Lift (fun o o' => o.1.1 = o'.1.1.1 ∧ Φ H ((Function.update s n o.1.2.1, o.1.2.2), o.2)
          ((Function.update a n (B.put m o'.1.2.1 (a n)), o'.1.2.2), o'.2)) 0
        ((flat (back X e) (K.step i (s n) h) c).eval H)
        ((flat (core X e ⊤) (Y.step m i (B.get m (a n)) y) d).eval H)) :
    Tied X e K leak Y (fun _ => 0) fun _ => 0 := by
  simpa using Tied.of_steps (w := fun _ => 0) (ε := 0) (fun H _ => Φ H) (fun H _ => init H)
    (fun H _ => sees H) (fun H _ => tell H) (fun H _ => ask H) (fun H _ => by simpa using step H)
    fun _ _ _ _ _ p => p

/-! ### From fixed functions to models that average over them -/

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
/-- The classical adversary that answers its own operations. -/
def own {τ} (H : ∀ q, R q) (x : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) : Emul M (fixed H) :=
  ⟨τ, t, fun q s => coin (x q s)⟩

omit [DecidableEq Q] [∀ q, Fintype (R q)] [∀ q, Nonempty (R q)] in
theorem at_own {τ} (x : ∀ x : M.E, τ → PMF (M.RE x × τ)) (t : τ) (c : M.Prog α) :
    (M.at H x t).run c = (fixed H).run ((own H x t).prog c) := by
  rw [at_run, Emul.prog, run_map', run_def]
  refine Eq.trans ?_ (congrArg _ (PMF.pure_bind ..)).symm
  erw [run_sim]
  rw [PMF.map_comp, PMF.map_comp]
  refine Lift.eq_of (run_lift_zero (h := (M.at H x t).step) (h' := compose (own H x t).onProg (fixed H).step)
    (fun (a : τ) (b : τ × Unit) => a = b.1) ?_ c (s := t) (t := (t, ())) rfl) fun _ _ h => h.1
  rintro (q | q) s ⟨_, u⟩ rfl
  · simp only [compose, Emul.onProg, own, run_coin, PMF.map_comp]
    exact Lift.map_right (Lift.refl _ fun _ _ => ⟨rfl, rfl⟩)
  · simp only [compose, Emul.onProg, run_map, Fixed.fixed.hon, eval_ask, PMF.pure_map]
    exact Lift.pure ⟨rfl, rfl⟩

theorem Tied.model {δ ok} (h : Tied X e K leak Y w δ) (hM : M.Pointwise ok)
    {A : M.Adv (Obs Λ) (Obs.Ans Λ) Bool} {m} (hA : Calls A (Obs.weight w) m) :
    gap (withCore X e ⊤ (overCore ((K.on M).play leak A)) true) (withCore X e ⊤ ((Y.on M).play A) true) ≤ δ m := by
  rw [withCore_real, withCore_ideal]
  have := fun H τ (x : ∀ x : M.E, τ → PMF (M.RE x × τ)) t => h H ((own H x t).adv A) m (Emul.calls _ hA)
  simp only [withCore_real, withCore_ideal, ← Emul.prog_serve_fst, ← at_own] at this
  refine sup_le (tsub_le_iff_left.2 ?_) (tsub_le_iff_left.2 ?_) <;> refine (hM.true_le (a := 1)
    fun H _ τ x t => ?_).trans_eq (congrArg (· + δ m) (one_mul _)) <;> rw [one_mul]
  · exact tsub_le_iff_left.1 (le_sup_left.trans (this H τ x t))
  · exact tsub_le_iff_left.1 (le_sup_right.trans (this H τ x t))

end Sylvanite.Ind
