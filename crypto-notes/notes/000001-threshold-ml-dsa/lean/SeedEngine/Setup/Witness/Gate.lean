import SeedEngine.Setup.Witness.Serves
import SeedEngine.Keyed.Witness.Honest
/-! # The code between set-up and engine: a control on its test, and a batch that passes on stored keys -/
noncomputable section
namespace SeedEngine.Setup.Witness.Gating
open Finset Classical Common Function
open _root_.SeedEngine.Setup.Setting _root_.SeedEngine.Setup.Proof Setup.Proof.Feed Setup.Proof.Stored Serving
open SeedEngine.Setting (KCall Has hiddenKeys partly runOn exposed)
open scoped ENNReal

section Variants
variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (X : E.Profile) (F : P.Dg → K.Fn)
  {B α : Type} {RB : B → Type} (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets)

variable (K P B RB) in
/-- Code between the levels. -/
abbrev Between := (c : (B ⊕ P.Look) ⊕ Top K P) → Gate E P →
  Prog ((B ⊕ P.Look) ⊕ Down K P) (Two (Two RB Look.Ans) Down.Ans) (Two (Two RB Look.Ans) Top.Ans c × Gate E P)

/-- The engine on stored keys, with other code between the levels. -/
def aboveWith (V : Between K P B RB) (A : Joint K P B RB α) : Prog (B ⊕ P.Look) (Two RB Look.Ans) α :=
  aside (SeedEngine.Setting.Hash.law E) ((·.1.1) <$> (A.serve V ⟨none, fun _ => none, fun _ => False⟩).serve (onRuns T X F)
    (.first (Classical.arbitrary _)))
/-- The environment that names keys, with the same code. -/
def beneathWith (V : Between K P B RB) (A : Joint K P B RB α) : K.Holder α := do
  let s ← sample S.first
  aside (Draw.law P) ((·.1.1) <$> (A.serve V ⟨none, fun _ => none, fun _ => False⟩).serve (onNames T F opens S C)
    ((s, ⟨fun _ => none, fun _ => none, fun _ => False, fun _ => none⟩), Classical.arbitrary _))

/-- **No test on keys that were read.** The code forgets under which names the environment has read keys. -/
def loose : Between K P B RB := fun c t => gate₀ T c { t with shown := fun _ => False }

theorem mean_aboveWith (V : Between K P B RB) (p : Joint K P B RB α) (φ : α → ℝ≥0∞) :
    mean ((idealWith opens S).law (aboveWith T X F V p)) φ = mean S.first fun s => mean (tables (Draw.Ans P)) fun u =>
      mean (lawWith (Common.under (midL X opens S (fun s => value T F (seen u s)) u) V) p (start S s)) fun r => φ r.1 := by
  rw [mean_ideal]
  refine mean_congr _ fun s _ => mean_congr _ fun u _ => ?_
  rw [aboveWith, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, onRuns_eq]; rfl
theorem mean_beneathWith (F₀ : K.Fn) (V : Between K P B RB) (p : Joint K P B RB α) (g) (φ : α → ℝ≥0∞) :
    mean (runOn X C F₀ g (beneathWith T F opens S C V p)) φ = mean S.first fun s => mean (tables (Draw.Ans P)) fun u =>
      mean (lawWith (Common.under (midR T X F F₀ opens S C u g) V) p (embT S (Classical.arbitrary _) none (start S s))) fun r => φ r.1 := by
  rw [runOn, Env.mean_law]
  refine (mean_pure ..).trans ?_
  show mean (lawWith (ro (hashLaw E)) _ fun _ => none) (fun r : α × Hashes E => φ r.1) = _
  rw [lawWith_via, exposed, mean_lawWith_map, mean_lawWith_serve, beneathWith, mean_lawWith_sample_seq]
  refine mean_congr _ fun s _ => ?_
  rw [law_eq, aside_tables]
  refine mean_congr _ fun u _ => ?_
  rw [lawWith_via, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]; rfl
end Variants

/-- The claim `Feeds` for other code between the levels. -/
def FeedsWith (V : ∀ {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting}, Serves E K P →
    ∀ {B : Type} {RB : B → Type}, Between K P B RB) : Prop :=
  ∀ (E : SeedEngine.Setting) [E.Chosen] (K : E.Keying) (P : Setting) (T : Serves E K P) (X : E.Profile) (F : K.Fn)
  (B : Type) (RB : B → Type) (opens : B → Option (P.Id × P.H × P.Terms)) (S : P.Simulator B RB) (C : Finset E.Sets),
  (∀ U ∈ C, E.corrupt ⊆ U.1) → ∀ (α : Type) (A : Joint K P B RB α),
  (idealWith opens S).law (aboveWith T X (fun _ => F) (V T) A) =
    partly X C F (honestPairs E) (beneathWith T (fun _ => F) opens S C (V T) A)

/-- For the true code it is the claim of the theorem. -/
theorem feedsWith_gate : FeedsWith (fun T => gate₀ T) ↔ Feeds := Iff.rfl

/-! ## Messages that the ideal step takes at once -/
section Told
variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} {σ α : Type}

theorem low_direct (u : Draws P) (c : Direct P) (s : P.Func) :
    low Sum.getLeft? (passes P) u (.inl c) ((), s) = .pure ((), (), Promise.next (direct c) s) := by
  rcases c with c | _ | _ <;> exact PMF.pure_map _ _

/-- The messages of a list, from an environment of both levels. -/
def tell (l : List (Direct P)) : Joint K P (Direct P) (fun _ => Unit) Unit := (tellAll l).via fun c => .ask (.inl (.inl c)) .ret

omit [E.Chosen] in
theorem tell_all {h : (c : (Direct P ⊕ P.Look) ⊕ Top K P) → σ → PMF (Two (Two (fun _ => Unit) Look.Ans) Top.Ans c × σ)} (e : P.Func → σ)
    (he : ∀ c s, h (.inl (.inl c)) (e s) = .pure ((), e (Promise.next (direct c) s))) (l : List (Direct P))
    (k : Joint K P (Direct P) (fun _ => Unit) α) (s : P.Func) :
    lawWith h (do tell l; k) (e s) = lawWith h k (e (l.foldl (fun s c => Promise.next (direct c) s) s)) := by
  induction l generalizing s with
  | nil => rfl
  | cons c l ih => exact (congrArg (PMF.bind · _) (he c s)).trans ((PMF.pure_bind ..).trans (ih _))
theorem ask_pure {Q : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {x s a s'} (e : h x s = .pure (a, s'))
    (k : R x → Prog Q R α) : lawWith h (.ask x k) s = lawWith h (k a) s' := by rw [lawWith, e, PMF.pure_bind]
end Told

/-! ## The control -/
section Control
variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {P : Setting} (T : Serves E K P) (X : E.Profile) (F : K.Fn)
  (l : List (Direct P)) (i : E.H) (m : P.Id) (U : E.Sets) (x : K.Other)

/-- After messages that let a holder store, the environment reads its result, has it admit this run, and reads a stream of a seed. The
event is that this stream is the one that the result foretells. -/
def foretell : Joint K P (Direct P) (fun _ => Unit) Prop := do
  tell l
  .ask (.inl (.inr (.result m))) fun r : Option P.Result => .ask (.inr (.admit i m)) fun _ =>
    .ask (.inr (.stream i (.inl U) x)) fun v : Option (K.Out x) =>
      .ret (∃ a ∈ r, ∃ κ ∈ a.keys (T.set (.inl U)), v = some (F (T.key κ) (.inr (.inl U, x))))

variable {l i m U} {τ : P.Terms} {n : P.Dg} {k : P.S → P.K} {t : P.Streams}
  (ke : (l.foldl (fun s c => Promise.next (direct c) s) (Promise.first P).1).kept m = some (⟨T.same i, τ, n⟩, k, t))
  (fit : T.fits τ) (has : i ∉ U.1) (all : E.corrupt ⊆ U.1)
include fit has all

theorem made_seed (hid) : (Promise.made ⟨T.same i, τ, n⟩ k hid).keys (T.set (.inl U)) = some (hid (T.set (.inl U))) := by
  have a : T.same i ∈ P.members τ (T.set (.inl U)) := by rw [T.has τ fit]; exact mem_map_of_mem _ (mem_filter.2 ⟨mem_univ _, has⟩)
  have b : Hidden τ (T.set (.inl U)) := fun j hj c => by
    rw [T.has τ fit, mem_map] at hj
    obtain ⟨j, hj, rfl⟩ := hj
    exact (mem_filter.1 hj).2 (all ((T.corrupt j).1 c))
  exact (if_pos a).trans (congrArg some (if_pos b))

include ke
/-- What the run shows, below any code that answers looks, the admission and the stream in this way. -/
theorem foretell_run {σ : Type} {h} (e e' : P.Func → σ) (u : Draws P) (w : K.Out x)
    (told : ∀ c s, h (.inl (.inl c)) (e s) = .pure ((), e (Promise.next (direct c) s)))
    (look : ∀ s c, h (.inl (.inr c)) (e s) = .pure (seen u s c, e s))
    (fix : ∀ s, seen u s (.result m) = some (Promise.made ⟨T.same i, τ, n⟩ k (u (.inl n))) → h (.inr (.fix n)) (e s) = .pure ((), e' s) ∧
      h (.inr (.stream i m (.inl U) x)) (e' s) = .pure (w, e' s)) :
    mean (lawWith (Common.under h (loose T)) (foretell T F l i m U x) (⟨none, fun _ => none, fun _ => False⟩, e (Promise.first P).1))
      (fun r => ind r.1) = ind (w = F (T.key (u (.inl n) (T.set (.inl U)))) (.inr (.inl U, x))) := by
  let t₀ : Gate E P := ⟨none, fun _ => none, fun _ => False⟩
  let t₁ := admitted t₀ i m n
  refine (congrArg (mean · _) (tell_all (h := Common.under h (loose T)) (fun s => (t₀, e s))
    (fun c s => (gate_message T t₀ c).trans (by rw [told, PMF.pure_map])) _ _ _)).trans ?_
  generalize List.foldl _ _ _ = s at ke
  have r : seen u s (.result m) = some (Promise.made ⟨T.same i, τ, n⟩ k (u (.inl n))) := by simp only [seen, ke]; rfl
  have a : Common.under h (loose T) (.inl (.inr (.result m))) (t₀, e s) =
      .pure (some (Promise.made ⟨T.same i, τ, n⟩ k (u (.inl n))), showing t₀ n, e s) :=
    (gate_look T t₀ (look s) _).trans (by simp only [looked, r, Option.elim]; rw [if_neg nofun]; rfl)
  have b : Common.under h (loose T) (.inr (.admit i m)) (showing t₀ n, e s) = .pure ((), t₁, e' s) :=
    (gate_admit T t₀ (look s) _ _).trans (by
      rw [r, Option.elim, if_pos ⟨rfl, fit, .inr ⟨rfl, id⟩⟩]; exact (congrArg _ (fix s r).1).trans (PMF.pure_map _ _))
  have c : Common.under h (loose T) (.inr (.stream i (.inl U) x)) (t₁, e' s) = .pure (some w, t₁, e' s) :=
    (gate_stream T t₁ _ _ _).trans (by
      simp only [t₁, admitted, update_self, Option.elim, if_pos (show Has i (.inl U) from has)]
      exact (congrArg _ (fix s r).2).trans (PMF.pure_map _ _))
  refine (congrArg (mean · _) ((ask_pure a _).trans ((ask_pure b _).trans (ask_pure c _)))).trans ((mean_pure ..).trans (ind_congr ?_))
  simp only [Option.mem_def, Option.some.injEq, exists_eq_left', made_seed T fit has all]

/-- **With no test, the stream is surely foretold** over the ideal step. -/
theorem foretell_real : (idealWith Sum.getLeft? (passes P)).law (aboveWith T X (fun _ => F) (loose T) (foretell T F l i m U x)) True = 1 := by
  rw [← mean_ind_true, mean_aboveWith]
  refine (mean_pure ..).trans ((mean_congr _ fun u _ => ?_).trans (mean_const _ 1))
  let x₀ : E.Real := .first (Classical.arbitrary _)
  refine (foretell_run T F x ke fit has all (fun s => (x₀, fun _ => none, (), s))
    (fun s => ({ x₀ with known := some fun _ => x₀.hid }, fun _ => none, (), s)) u _
    (fun c s => (midL_low ..).trans (by rw [low_direct, PMF.pure_map])) (fun s c => lookedL ..) fun s r => ⟨rfl, ?_⟩).trans (ind_pos rfl)
  refine (midL_stream ..).trans (congrArg (fun v => PMF.pure (v, _)) ?_)
  simp only [value, SeedEngine.Setting.Keying.keyOf, r, Option.elim, made_seed T fit has all, Option.getD_some]

/-- **On uniform hidden keys it is foretold by chance alone,** if the stream fixes the key. -/
theorem foretell_ideal {C : Finset E.Sets} (hU : U ∈ C) (inj : Injective fun κ => F κ (.inr (.inl U, x))) :
    partly X C F (honestPairs E) (beneathWith T (fun _ => F) Sum.getLeft? (passes P) C (loose T) (foretell T F l i m U x)) True =
      (Fintype.card K.Key : ℝ≥0∞)⁻¹ := by
  have hid : (.inl U : E.KeyName) ∈ hiddenKeys C := by simpa [hiddenKeys] using hU
  have np : (.inl U : E.KeyName) ∉ honestPairs E := by simp [honestPairs]
  let x₀ : E.Real := .first (Classical.arbitrary _)
  have run (g : K.Streams) : mean (runOn X C F g (beneathWith T (fun _ => F) Sum.getLeft? (passes P) C (loose T)
      (foretell T F l i m U x))) ind = mean (tables (Draw.Ans P)) fun u =>
        ind (g (.inr (.inl U, x)) = F (T.key (u (.inl n) (T.set (.inl U)))) (.inr (.inl U, x))) := by
    rw [mean_beneathWith]
    refine (mean_pure ..).trans (mean_congr _ fun u _ => ?_)
    exact foretell_run T F x ke fit has all (fun s => emb (passes P) (Classical.arbitrary _) none (x₀, fun _ => none, (), s))
      (fun s => emb (passes P) (named T (fun _ => F) u n s) (some (named T (fun _ => F) u n s))
        ({ x₀ with known := some fun _ => x₀.hid }, fun _ => none, (), s)) u _
      (fun c s => (midR_low ..).trans (by rw [low_direct, PMF.pure_map])) (fun s c => lookedR ..) fun s _ =>
        ⟨midR_fix .., (midR_stream ..).trans (congrArg (fun v => PMF.pure (v, _)) (if_pos hid))⟩
  rw [← mean_ind_true, partly, mean_bind]
  simp only [mean_bind, run]
  rw [mean_comm]
  refine (mean_congr _ fun r _ => (mean_comm ..).trans ((mean_congr _ fun u _ => ?_).trans (mean_const _ _))).trans (mean_const _ _)
  rw [unif_tables (V := fun _ : E.KeyName => K.Key), tables, mean_update (.inl U)]
  refine (mean_congr _ fun v _ => (mean_congr _ fun κ _ => ind_congr ?_).trans (mean_const _ _)).trans
    ((mean_ind_eq _ (T.key (u (.inl n) (T.set (.inl U))))).trans (unif_apply _))
  rw [if_neg (show K.keyOf (.inr (.inl U, x)) ∉ _ from np)]
  exact inj.eq_iff.trans (by rw [show K.keyOf (.inr (.inl U, x)) = .inl U from rfl]; simp)

theorem fails_of (X : E.Profile) {C : Finset E.Sets} (hU : U ∈ C) (hC : ∀ U ∈ C, E.corrupt ⊆ U.1)
    (inj : Injective fun κ => F κ (.inr (.inl U, x))) (two : Fintype.card K.Key ≠ 1) : ¬ FeedsWith fun T => loose T := fun h => by
  have := (foretell_real T X F x ke fit has all).symm.trans
    ((congrArg (· True) (h E K P T X F _ _ Sum.getLeft? (passes P) C hC _ _)).trans (foretell_ideal T X F x ke fit has all hU inj))
  rw [eq_comm, ENNReal.inv_eq_one, Nat.cast_eq_one] at this
  exact two this
end Control

open SeedEngine.Witness (Small.G)
open Keyed.Witness (bitKeying)

/-- A keyed function whose streams under labels of other steps are the key. -/
def showsKey (G : SeedEngine.Setting) : (bitKeying G).Fn := fun κ l =>
  match l with
  | .inl _ => Classical.arbitrary _
  | .inr _ => κ

/-- **Control: the test on keys that were read is needed.** The claim fails for the code that forgets these names, on four holders with one
corrupt. -/
theorem needs_test : ¬ FeedsWith fun T => loose T := by
  have has : (1 : Fin 4) ∉ Small.G.plus.1 := by show (1 : Fin 4) ∉ ({0} : Finset (Fin 4)); decide
  obtain ⟨t⟩ : Nonempty four.Streams := ⟨fun _ _ y => Classical.choice (four.out' y)⟩
  let X := SeedEngine.Witness.Small.profile fun _ => SeedEngine.Witness.Small.inputProgram
  refine fails_of fourServes (showsKey _) () (i := (1 : Fin 4)) (U := Small.G.plus) (entered 0 0 t) trivial has Subset.rfl X
    (mem_singleton_self _) four_premises.within (fun _ _ => id) ?_
  rw [(Keyed.Witness.bits_meet Small.G X).2]
  exact (Nat.one_lt_two_pow (by decide)).ne'

/-! ## An honest batch on stored keys -/
section Batch
open SeedEngine.Setting (engine dress Real.first)
open SeedEngine.Keyed (answering)
open Keyed.Proof
variable {E : SeedEngine.Setting} [E.Chosen] {K : E.Keying} {X : E.Profile} {α : Type}

/-- Calls of the engine, without the call that names streams. -/
def unfixed : (c : E.Call) → Prog E.Call (SeedEngine.Setting.Call.Ans E) c.Ans
  | .fix _ => pure ()
  | c => call c

theorem serve_unfixed (A : Prog E.Call (SeedEngine.Setting.Call.Ans E) α) {s : E.Real} (hs : s.known.isSome) :
    (A.via unfixed).serve (engine X) s = A.serve (engine X) s := by
  have keep (c : E.Call) (s : E.Real) (h : s.known.isSome) : Common.Leaves (fun r => r.2.known.isSome) (engine X c s) :=
    Ends.mono (stepped_engine c s) fun _ ⟨_, e⟩ => e.known h
  have e := serve_abs_inv (I := fun s : E.Real => s.known.isSome) id (h := engine X)
    (h' := fun c s => (unfixed c).serve (engine X) s) (fun c s h => ?_) keep A hs
  · rw [serve_via]; exact e.symm.trans (id_map _)
  · refine (id_map _).trans ?_
    cases c with
    | fix k =>
      obtain ⟨u, hu⟩ := Option.isSome_iff_exists.1 h
      simp only [unfixed, engine, id, hu, Option.getD_some, serve_pure]
      rw [← hu]
    | _ => exact (serve_call _ _ _).symm

/-- The plan passes on any hidden streams, if the named values agree with those of the plan at all known keys. -/
theorem passes_named (ok : E.Ok) (hX : X.Shaped) (N : E.Matching) (p : E.Plan) (good : p.prog.Good N X) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (Q : E.Program) (hQ : K.Alike X Q) (F : K.Fn) (k k' : K.Named)
    (hk : p.known = SeedEngine.Setting.Answers.table fun u => K.read Q u (k.at F (.inl u)))
    (same : ∀ u : E.Use, u.key ∉ hiddenKeys {E.plus} → k'.at F (.inl u) = k.at F (.inl u)) (g : K.Streams) :
    mean (runOn X {E.plus} F g (.ask (.fix k') fun _ => (p.run X).via fun c => .ask (.run c) .ret))
      (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ p.prog.nodeChance := by
  let A : K.Holder _ := .ask (.fix k') fun _ => (p.run X).via fun c => .ask (.run c) .ret
  let g₀ : K.Streams := fun l => match l with
    | .inl u => k.at F (.inl u)
    | .inr y => g (.inr y)
  let h : E.Table := SeedEngine.Setting.Answers.table fun u => K.read Q u (g (.inl u))
  let t (Q : E.Program) : E.Table := SeedEngine.Setting.Answers.table fun u => K.read Q u (k.at F (.inl u))
  have e : (exposed X {E.plus} F A).via (answering g) = Prod.fst <$> (p.run X).serve (engine X) (.first h) := by
    have named : A.via (dress {E.plus} F g₀) = .ask (.fix t) fun _ => (p.run X).via unfixed := by
      refine congrArg₂ (fun t (f : Unit → Prog E.Call (SeedEngine.Setting.Call.Ans E) _) =>
        Prog.ask (R := SeedEngine.Setting.Call.Ans E) (.fix t) f)        ?_ (funext fun _ => ?_)
      · refine funext fun Q => congrArg SeedEngine.Setting.Answers.table (funext fun u => congrArg _ ?_)
        split_ifs with c
        exacts [rfl, same u c]
      · refine (via_via ..).trans (congrArg (fun f => (p.run X).via f) (funext fun c => ?_))
        cases c <;> rfl
    have eq : veiled X {E.plus} F g A = veiled X {E.plus} F g₀ A := by
      have r : routeV {E.plus} F g = routeV {E.plus} F g₀ := by
        funext κ c
        rcases c with z | ⟨j, Q, u⟩
        · rfl
        · simp only [routeV]; split_ifs <;> rfl
      have o : openedV X {E.plus} F g = openedV X {E.plus} F g₀ := by
        funext c s
        cases c with
        | run c => cases c <;> simp only [openedV, r]
        | _ => rfl
      rw [veiled, veiled, o]
    rw [exposed_veiled (mem_singleton_self _) F (g := g) fun _ _ => rfl, eq,
      veiled_tables hX F g₀ h _ fun P' u ⟨x, y, hy, e⟩ _ => by rw [entries_table, ← e, hQ x y hy], named]
    refine (congrArg _ (serve_unfixed (p.run X) (s := { Real.first h with known := some t }) rfl)).trans ?_
    obtain ⟨f, hf⟩ : ∃ f, p.run X = .ask (.fix fun _ => p.known) f := ⟨_, rfl⟩
    rw [hf]
    exact Keyed.Witness.serve_known hX (k := t) (k' := fun _ => p.known)
      (fun P ⟨x, y, hy, e⟩ => by rw [hk, ← e]; simp only [t, hQ x y hy]) h (f ())
      (s := { Real.first h with known := some t }) ((Inv.first h).dressed h fun _ => rfl) rfl
  rw [runOn, e, Env.law_serve, Env.mean_law]
  refine (mean_map _ _ _).le.trans ((mean_pure _ _).le.trans (le_trans ?_ (SeedEngine.Proof.Honest.passes E ok X N p good fits h)))
  refine mean_ind_mono _ fun r _ h k => h fun j hj => ?_
  obtain ⟨-, -, g, y, -, out⟩ := k.resolve_right (no _ _)
  rw [out j hj]
  rfl

variable {P : Setting} (T : Serves E K P) (F : K.Fn) (run : E.H → P.Id)

/-- The holders of a list admit their runs in turn. -/
def admitAll : List E.H → Joint K P (Direct P) (fun _ => Unit) Unit
  | [] => pure ()
  | j :: l => .ask (.inr (.admit j (run j))) fun _ => admitAll l

/-- Messages to the ideal step, admissions, and then the batch of a plan. -/
def batch (l : List (Direct P)) (hs : List E.H) (p : E.Plan) (X : E.Profile) :
    Joint K P (Direct P) (fun _ => Unit) (E.Dg × E.Replies × (E.H → Option E.Result)) := do
  tell l
  admitAll run hs
  (p.run X).via fun c => .ask (.inr (.run c)) .ret

theorem naming_known (one : ∀ U : E.Sets, E.corrupt ⊆ U.1 → U = E.plus) (n v hid hid') (u : E.Use) (h : u.key ∉ hiddenKeys {E.plus}) :
    (Setting.naming T (fun _ => F) n v hid).at F (.inl u) = (Setting.naming T (fun _ => F) n v hid').at F (.inl u) := by
  have : Setting.naming T (fun _ => F) n v hid u.key = Setting.naming T (fun _ => F) n v hid' u.key := by
    generalize u.key = a at h
    rcases a with U | a | B
    · have c : ¬ ∀ j, Has j (setName (.inl U)) → j ∉ E.corrupt := fun c =>
        h (by simpa [hiddenKeys] using one U fun j hj => by_contra fun k => c j k hj)
      simp only [Setting.naming, if_neg c]
    · rfl
    · simp only [Setting.naming]
      split_ifs with f c
      · exact absurd (by simpa [hiddenKeys, f] using disjoint_left.2 fun j hj => c j ⟨hj, f⟩) h
      · rfl
      · rfl
  unfold SeedEngine.Setting.Keying.Named.at
  rw [show K.keyOf (.inl u) = u.key from rfl, this]

/-- **An honest batch passes on stored keys.** Let messages to the ideal step make all honest holders store under one name, on terms that fit,
and let them admit their runs. Let `C⁺` be the only set of `f` holders that holds all corrupt ones, and let the plan play the corrupt holders on
the named keys. If all programs read alike and no replies of honest code are refused, all honest targets get a result, but for the chance that the
coin of a level meets a node. -/
theorem batch_passes (ok : E.Ok) (hX : X.Shaped) (N : E.Matching) (p : E.Plan) (good : p.prog.Good N X) (fits : p.Fits X)
    (no : ∀ t a, ¬ p.Refused t a) (Q : E.Program) (hQ : K.Alike X Q) (one : ∀ U : E.Sets, E.corrupt ⊆ U.1 → U = E.plus)
    {l : List (Direct P)} {j₀ hs τ n v} (fit : T.fits τ) (all : ∀ j ∉ E.corrupt, j ∈ j₀ :: hs)
    (ke : ∀ j ∈ j₀ :: hs, (l.foldl (fun s c => Promise.next (direct c) s) (Promise.first P).1).kept (run j) = some (⟨T.same j, τ, n⟩, v))
    (hk : p.known = SeedEngine.Setting.Answers.table fun u => K.read Q u ((Setting.naming T (fun _ => F) n v 0).at F (.inl u))) :
    mean ((idealWith Sum.getLeft? (passes P)).law (above T X (fun _ => F) (batch run l (j₀ :: hs) p X)))
      (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) ≤ p.prog.nodeChance := by
  rw [feeds E K P T X F _ _ _ _ {E.plus} (fun U hU => mem_singleton.1 hU ▸ ok.within), partly, mean_bind]
  refine mean_le _ fun κ _ => (mean_bind ..).trans_le (mean_le _ fun r _ => ?_)
  generalize (fun l => if K.keyOf l ∈ honestPairs E then r l else F (κ (K.keyOf l)) l) = g
  rw [mean_runOn]
  refine (mean_pure ..).trans_le (mean_le _ fun u _ => ?_)
  let H := hostR T X (fun _ => F) F Sum.getLeft? (passes P) {E.plus} u g
  let x₀ : E.Real := .first (Classical.arbitrary _)
  let t₀ : Gate E P := ⟨none, fun _ => none, fun _ => False⟩
  refine (congrArg (mean · _) (tell_all (h := H) (fun s => embT (passes P) (Classical.arbitrary _) none (t₀, x₀, fun _ => none, (), s))
    (fun c s => (gate_message T t₀ c).trans (by rw [midR_low, low_direct, PMF.pure_map, PMF.pure_map]; rfl)) _ _ _)).trans_le ?_
  generalize List.foldl _ _ _ = s at ke
  let k' := named T (fun _ => F) u n s
  let st (t : Gate E P) (y : (E.Real × Option K.Named) × Hashes E) := embT (passes P) k' y.1.2 (t, y.1.1, y.2, (), s)
  let y₁ : (E.Real × Option K.Named) × Hashes E := (({ x₀ with known := some fun _ => x₀.hid }, some k'), fun _ => none)
  have admit (t : Gate E P) (N o x) (j) (hj : j ∈ j₀ :: hs) (c : t.name = some n ∨ t.name = none ∧ ¬ t.shown n) :
      H (.inr (.admit j (run j))) (embT (passes P) N o (t, x, fun _ => none, (), s)) = .pure ((),
        embT (passes P) k' (some (o.getD k')) (admitted t j (run j) n, { x with known := some fun _ => x.hid }, fun _ => none, (), s)) := by
    refine (gate_admit T t (lookedR T X _ F _ _ _ u g N o _) _ _).trans ?_
    simp only [seen, ke j hj, Option.map_some, Option.elim]
    rw [if_pos ⟨rfl, fit, c⟩, midR_fix, PMF.pure_map]; rfl
  have more (q : List E.H) (hq : ∀ j ∈ q, j ∈ j₀ :: hs) (t : Gate E P) (ht : t.name = some n) {β : Type}
      (f : Joint K P (Direct P) (fun _ => Unit) β) : ∃ t' : Gate E P, (∀ j, (t.runs j).isSome ∨ j ∈ q → (t'.runs j).isSome) ∧
        lawWith H (do admitAll run q; f) (st t y₁) = lawWith H f (st t' y₁) := by
    induction q generalizing t with
    | nil => exact ⟨t, fun j h => h.elim id nofun, rfl⟩
    | cons j q ih =>
      obtain ⟨t', a, b⟩ := ih (fun i hi => hq i (List.mem_cons_of_mem _ hi)) (admitted t j (run j) n) rfl
      refine ⟨t', fun i h => a i ?_, (ask_pure (admit t _ _ _ j (hq j List.mem_cons_self) (.inl ht)) _).trans b⟩
      by_cases c : i = j
      · exact .inl (by simp [admitted, c])
      · exact h.imp (by simp [admitted, c]) fun h => (List.mem_cons.1 h).resolve_left c
  obtain ⟨t, a, b⟩ := more hs (fun _ => List.mem_cons_of_mem _) (admitted t₀ j₀ (run j₀) n) rfl
    ((p.run X).via fun c => .ask (.inr (.run c)) .ret)
  refine (congrArg (mean · _) ((ask_pure (admit t₀ _ _ _ j₀ List.mem_cons_self (.inr ⟨rfl, id⟩)) _).trans b)).trans_le ?_
  have step (c : E.Call) (y) : (keyedOn X F {E.plus} g (.run c) y).map (fun r => (r.1, st t r.2)) = H (.inr (.run c)) (st t y) := by
    by_cases d : ∀ i, c = .draw i → (t.runs i).isSome
    · refine Eq.trans ?_ (gate_run T t c d).symm
      rw [midR_pass, PMF.map_comp]; rfl
    · push Not at d
      obtain ⟨i, rfl, d⟩ := d
      have hi : i ∈ E.corrupt := by_contra fun c => d (a i ((List.mem_cons.1 (all i c)).imp_left fun e => by simp [admitted, e]))
      refine Eq.trans ?_ (gate_shut T t i d).symm
      simp only [keyedOn, Common.under, SeedEngine.Setting.opened, SeedEngine.Setting.asks, SeedEngine.Setting.hashOnly, engine,
        hi, not_true, false_and, if_false, via_pure, map_pure, lawWith_pure, PMF.pure_map]
      rfl
  rw [lawWith_via]
  simp only [lawWith_one]
  rw [← lawWith_abs (st t) (h := fun c => keyedOn X F {E.plus} g (.run c)) step, mean_map]
  refine le_of_eq_of_le ?_ (passes_named ok hX N p good fits no Q hQ F _ k' hk (fun w hw => ?_) g)
  · rw [runOn, Env.mean_law]
    refine Eq.symm ((mean_pure ..).trans ?_)
    show mean (lawWith (ro (hashLaw E)) _ fun _ => none) (fun r : _ × Hashes E => _) = _
    rw [lawWith_via, exposed, mean_lawWith_map, mean_lawWith_serve]
    refine congrArg (mean · _) ((ask_pure (s' := y₁) (PMF.pure_map _ _) _).trans ((lawWith_via ..).trans ?_))
    simp only [lawWith_one]; rfl
  · rw [show k' = Setting.naming T (fun _ => F) n v (u (.inl n)) by
      simp only [k', named, (Stored.kept_iff.1 (ke j₀ List.mem_cons_self)).2.2.1, Option.getD_some]]
    exact naming_known T F one n v _ _ w hw
end Batch

/-- The three honest holders start, join one name and store, with any named values. -/
def enterAll (n : four.Dg) (k : four.S → four.K) (t : four.Streams) : List (Direct four) :=
  enter n k t ++ [.inr (.store (2 : Fin 4) k t), .inr (.store (3 : Fin 4) k t)]

theorem next_store {P : Setting} {s : P.Func} {m n i τ k t} (a : s.opened m = some (i, τ)) (b : s.name m = some n)
    (d : ∀ j ∈ P.holders τ, j ∉ P.corrupt → ∃ m', s.opened m' = some (j, τ) ∧ s.name m' = some n) :
    Promise.next (direct (.inr (.store m k t))) s =
      { s with stored := update s.stored m True, named := update s.named n (some ((s.named n).getD (k, t))) } := by
  simp only [direct, Promise.next, a, b, if_pos d]

theorem entered_all (n k t) : ∀ j ∈ [(1 : Fin 4), 2, 3],
    ((enterAll n k t).foldl (fun s c => Promise.next (direct c) s) (Promise.first four).1).kept j = some (⟨j, (), n⟩, k, t) := by
  have c (j : Fin 4) (h : j ≠ 0) : j ∉ four.corrupt := notMem_singleton.2 h
  have store {s : four.Func} (m : Fin 4) (a : ∀ j ≠ (0 : Fin 4), s.opened j = some (j, ()) ∧ s.name j = some n) (hm : m ≠ 0) :=
    next_store (k := k) (t := t) (a m hm).1 (a m hm).2 fun j _ h => ⟨j, a j (notMem_singleton.1 h)⟩
  simp only [enterAll, enter, List.cons_append, List.nil_append, List.foldl]
  rw [next_start rfl (c 1 (by decide)) (mem_univ _), next_start (by simp) (c 2 (by decide)) (mem_univ _),
    next_start (by simp) (c 3 (by decide)) (mem_univ _),
    next_join (P := four) (m := (1 : Fin 4)) (i := (1 : Fin 4)) (τ := ()) rfl (by simp),
    next_join (P := four) (m := (2 : Fin 4)) (i := (2 : Fin 4)) (τ := ()) (by simp) (by simp),
    next_join (P := four) (m := (3 : Fin 4)) (i := (3 : Fin 4)) (τ := ()) (by simp) (by simp),
    store 1 _ (by decide), store 2 _ (by decide), store 3 _ (by decide)]
  · intro j hj
    rw [Promise.kept_iff]
    fin_cases j <;> simp at hj ⊢
  iterate 3 intro j hj; fin_cases j <;> simp at hj ⊢
  all_goals
    refine fun m i τ h => ⟨rfl, fun e => ?_⟩
    simp only [update_apply] at h
    split_ifs at h <;> simp_all

/-- **On four holders with one corrupt, a batch with one input always passes on stored keys,** for each keyed function to strings of bits and
all values that the adversary of the set-up names. The set-up is the ideal step. -/
theorem four_passes (F : (bitKeying Small.G).Fn) (n k t) (x : Fin 4 → SeedEngine.Witness.Small.Z) :
    let X := SeedEngine.Witness.Small.profile fun _ => SeedEngine.Witness.Small.inputProgram
    let p := SeedEngine.Witness.Small.plan (SeedEngine.Setting.Answers.table fun u => (bitKeying _).read
      SeedEngine.Witness.Small.inputProgram u ((Setting.naming fourServes (fun _ => F) n (k, t) 0).at F (.inl u))) x
    mean ((idealWith Sum.getLeft? (passes four)).law (above fourServes X (fun _ => F) (batch id (enterAll n k t) [(1 : Fin 4), 2, 3] p X)))
      (fun r => ind (¬ ∀ j, p.Honest j → (r.2.2 j).isSome)) = 0 := by
  intro X p
  refine le_antisymm ((batch_passes fourServes F id SeedEngine.Witness.Small.ok (fun _ y h => ?_) _ p SeedEngine.Witness.Small.input_good
    (SeedEngine.Witness.Small.plan_fits _ x) (SeedEngine.Witness.Small.not_refused _ x) _ (fun _ _ _ => rfl) (fun U hU => ?_)
    (τ := ()) trivial (fun j hj => ?_) (entered_all n k t) rfl).trans (le_of_eq ?_)) zero_le
  · obtain rfl := Option.some.inj h
    exact SeedEngine.Witness.Small.input_good.shape
  · exact Subtype.ext (eq_of_subset_of_card_le hU (U.2.trans Small.G.plus.2.symm).le).symm
  · have : j ≠ 0 := notMem_singleton.1 hj
    fin_cases j <;> simp at this ⊢
  · simp [SeedEngine.Setting.Program.nodeChance, p, SeedEngine.Witness.Small.plan, SeedEngine.Witness.Small.inputProgram]

end SeedEngine.Setup.Witness.Gating
