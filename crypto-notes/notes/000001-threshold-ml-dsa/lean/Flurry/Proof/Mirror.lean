import Flurry.Proof.BaseStep
import Common.Prog
import Common.Oracle
import Common.Basic
import Common.MLDSA
import Common.Laws
/-! # Two codes whose states differ by a map

The left code runs against a game h with the state τ, and the right code at fixed oracles. The map φ gives the right
code's state from the left code's state and the game's. -/
noncomputable section
open Common
namespace Flurry.Mirror
open Classical Finset Function
open scoped ENNReal
variable {G : Setting} {Q Z σ σ' τ α β : Type} {R : Q → Type} {V : Z → Type}
variable (h : Kernel R τ) (g : (z : Z) → V z) (φ : σ → τ → σ')

/-- The run of p from s and F, read through φ, has the distribution of p' from the image. -/
def At (s : σ) (F : τ) (p : StateT σ (Prog Q R) α) (p' : StateT σ' (Prog Z V) α) : Prop :=
  (run h (p s) F).map (fun r => (r.1.1, φ r.1.2 r.2)) = Common.fixed g (p' (φ s F))
/-- The same for acts, from each state. -/
def All (p : Act σ R α) (p' : Act σ' V α) : Prop := ∀ s F, At h g φ s F p.run p'.run
/-- q leaves the game's state, and has the distribution of q'. -/
def Quiet (F : τ) (q : Prog Q R α) (q' : Prog Z V α) : Prop := run h q F = (Common.fixed g q').map (·, F)
variable {h g φ} {s : σ} {F : τ}
theorem At.bindS {p : StateT σ (Prog Q R) α} {p' : StateT σ' (Prog Z V) α} {f : α → StateT σ (Prog Q R) β}
    {f' : α → StateT σ' (Prog Z V) β} (hp : At h g φ s F p p') (hf : ∀ a s F, At h g φ s F (f a) (f' a)) :
    At h g φ s F (p >>= f) (p' >>= f') := by
  unfold At at *
  show (run h (p s >>= fun r => f r.1 r.2) F).map _ = Common.fixed g (p' (φ s F) >>= fun r => f' r.1 r.2)
  rw [run_bind, fx_bind, ← hp, PMF.map_bind, PMF.bind_map]
  exact congrArg _ (funext fun r => hf _ _ _)
theorem At.pureS (a : α) : At h g φ s F (pure a) (pure a) := PMF.pure_map _ _
theorem At.bind {p : Act σ R α} {p' : Act σ' V α} {f : α → Act σ R β} {f' : α → Act σ' V β}
    (hp : At h g φ s F p.run p'.run) (hf : ∀ a, All h g φ (f a) (f' a)) : At h g φ s F (p >>= f).run (p' >>= f').run := by
  unfold At at *
  rw [act_run_bind, act_run_bind, run_bind, fx_bind, ← hp, PMF.map_bind, PMF.bind_map]
  refine congrArg _ (funext fun r => ?_)
  rcases r with ⟨⟨_ | a, s'⟩, F'⟩
  · exact PMF.pure_map _ _
  · exact hf a s' F'
theorem All.bind {p : Act σ R α} {p' : Act σ' V α} {f : α → Act σ R β} {f' : α → Act σ' V β} (hp : All h g φ p p')
    (hf : ∀ a, All h g φ (f a) (f' a)) : All h g φ (p >>= f) (p' >>= f') := fun s F => (hp s F).bind hf
theorem At.after {p : Act σ R α} {p' : Act σ' V α} {f : α → Act σ R β} {f' : α → Act σ' V β} (hp : All h g φ p p')
    (hf : ∀ a, All h g φ (f a) (f' a)) : At h g φ s F (p >>= f).run (p' >>= f').run := hp.bind hf s F
theorem All.need (o : Option α) : All h g φ (need o) (need o) := fun _ _ => PMF.pure_map _ _
theorem All.pure (a : α) : All h g φ (pure a) (pure a) := fun _ _ => PMF.pure_map _ _
theorem All.test (p : Prop) : All h g φ (test p) (test p) := .need _
theorem All.map {p : Act σ R α} {p' : Act σ' V α} (hp : All h g φ p p') (e : α → β) : All h g φ (e <$> p) (e <$> p') := by
  rw [map_eq_pure_bind, map_eq_pure_bind]; exact hp.bind fun _ => .pure _
theorem All.ite (c : Prop) [Decidable c] {p q : Act σ R α} {p' q' : Act σ' V α} (hp : All h g φ p p') (hq : All h g φ q q') :
    All h g φ (if c then p else q) (if c then p' else q') := by split_ifs <;> assumption
theorem All.each {n : ℕ} {f : Fin n → Act σ R α} {f' : Fin n → Act σ' V α} (hf : ∀ i, All h g φ (f i) (f' i)) :
    All h g φ (each n f) (each n f') := by
  induction n with
  | zero => exact .pure _
  | succ n ih => exact (hf 0).bind fun _ => (ih fun i => hf i.succ).bind fun _ => .pure _
theorem All.modify {e : σ → σ} {e' : σ' → σ'} (he : ∀ s F, φ (e s) F = e' (φ s F)) :
    All h g φ (modify e : Act σ R PUnit) (modify e') := fun s F => by
  unfold At; rw [modify_run, modify_run, run_pure, PMF.pure_map, he]; rfl
theorem At.set {a : σ} {a' : σ'} (he : φ a F = a') : At h g φ s F (set a : Act σ R PUnit).run (set a' : Act σ' V PUnit).run := by
  unfold At; rw [set_run, set_run, run_pure, PMF.pure_map, he]; rfl
theorem All.get {f : σ → Act σ R β} {f' : σ' → Act σ' V β} (hf : ∀ s F, At h g φ s F (f s).run (f' (φ s F)).run) :
    All h g φ (get >>= f) (get >>= f') := fun s F => by
  unfold At; rw [act_run_bind, act_run_bind, get_run, get_run, pure_bind, pure_bind]; exact hf s F
theorem At.up {q : Prog Q R α} {q' : Prog Z V α} (hq : Quiet h g F q q') {f : α → Act σ R β} {f' : α → Act σ' V β}
    (hf : ∀ a, At h g φ s F (f a).run (f' a).run) : At h g φ s F (up q >>= f).run (up q' >>= f').run := by
  unfold At Quiet at *
  rw [act_run_bind, act_run_bind, up_run, up_run, bind_map_left, bind_map_left, run_bind, fx_bind, hq, PMF.bind_map,
    PMF.map_bind]
  exact congrArg _ (funext hf)
theorem All.up {q : Prog Q R α} {q' : Prog Z V α} (hq : ∀ F, Quiet h g F q q') : All h g φ (up q) (up q') := fun s F => by
  have := At.up (φ := φ) (s := s) (hq F) (f := Pure.pure) (f' := Pure.pure) fun a => All.pure a s F
  rwa [bind_pure, bind_pure] at this
theorem All.lift {p : StateT σ (Prog Q R) α} {p' : StateT σ' (Prog Z V) α} (hp : ∀ s F, At h g φ s F p p') :
    All h g φ (liftM p) (liftM p') := fun s F => by
  have := hp s F
  unfold At at *
  rw [lift_run, lift_run, run_map, fx_map, ← this, PMF.map_comp, PMF.map_comp]; rfl
theorem All.act {p : σ → Prog Q R (α × σ)} {p' : σ' → Prog Z V (α × σ')} (hp : ∀ s F, At h g φ s F p p') :
    All h g φ (act p) (act p') := fun s F => by
  have := hp s F
  unfold At at *
  rw [act_act_run, act_act_run, run_map, fx_map, ← this, PMF.map_comp, PMF.map_comp]; rfl
theorem Quiet.sample (p : PMF α) : Quiet h g F (sample p) (sample p) := by unfold Quiet; rw [run_sample, fx_sample]
theorem Quiet.pure (a : α) : Quiet h g F (pure a) (pure a) := (PMF.pure_map (·, F) a).symm
theorem Quiet.bind {q : Prog Q R α} {q' : Prog Z V α} {f : α → Prog Q R β} {f' : α → Prog Z V β} (hq : Quiet h g F q q')
    (hf : ∀ a, Quiet h g F (f a) (f' a)) : Quiet h g F (q >>= f) (q' >>= f') := by
  unfold Quiet at *
  rw [run_bind, fx_bind, hq, PMF.bind_map, PMF.map_bind]; exact congrArg _ (funext hf)
theorem All.sample (p : PMF α) : All h g φ (Flurry.up (sample p)) (Flurry.up (sample p)) := .up fun _ => .sample p

variable (h g φ) (c : Code G σ R) (c' : Code G σ' V)
/-- The hashes and the log agree. -/
structure Hashes : Prop where
  onH : ∀ x s F, Quiet h g F (c.g x s) (c'.g x (φ s F))
  onF : ∀ y s F, Quiet h g F (c.h y s) (c'.h y (φ s F))
  note : ∀ x d s F, φ (c.note x d s) F = c'.note x d (φ s F)
/-- All parts but Open agree. -/
structure Hooks : Prop extends Hashes h g φ c c' where
  offer : ∀ m grp i, All h g φ (c.offer m grp i) (c'.offer m grp i)
  keep : ∀ m κ k r w s, All h g φ (c.keep m κ k r w s) (c'.keep m κ k r w s)
  enter : ∀ m κ k r w s v, All h g φ (c.enter m κ k r w s v) (c'.enter m κ k r w s v)
  commit : ∀ m k, All h g φ (c.commit m k) (c'.commit m k)
  reveal : ∀ m τ k a ct, All h g φ (c.reveal m τ k a ct) (c'.reveal m τ k a ct)
  answer : ∀ m τ k a ct w e β, All h g φ (c.answer m τ k a ct w e β) (c'.answer m τ k a ct w e β)
  give : ∀ m k j x, All h g φ (c.give m k j x) (c'.give m k j x)
  take : ∀ m k j x tag, All h g φ (c.take m k j x tag) (c'.take m k j x tag)
def Opens : Prop := ∀ m o k, All h g φ (c.open m o k) (c'.open m o k)
variable {h g φ c c'}
theorem Hashes.H (e : Hashes h g φ c c') (x : GIn G) : All h g φ (c.callG x) (c'.callG x) := fun s F => by
  show (run h (_ <$> c.g x s) F).map _ = Common.fixed g (_ <$> c'.g x _)
  rw [run_map, e.onH, fx_map, PMF.map_comp, PMF.map_comp]
  refine congrArg (PMF.map · _) (funext fun v => ?_)
  show (some v, φ ((mark x v).elim s _) F) = (some v, (mark x v).elim (φ s F) _)
  cases mark x v with
  | none => rfl
  | some d => exact congrArg _ (e.note ..)
theorem Hashes.fips (e : Hashes h g φ c c') (y : Bytes) (s F) : At h g φ s F (c.callH y) (c'.callH y) := by
  show (run h (_ <$> c.h y s) F).map _ = Common.fixed g (_ <$> c'.h y _)
  rw [run_map, e.onF, fx_map, PMF.map_comp, PMF.map_comp]
  exact congrArg (PMF.map · _) (funext fun v => congrArg _ (e.note ..))
theorem Hashes.pads (e : Hashes h g φ c c') (S st sd d) : All h g φ (c.pads S st sd d) (c'.pads S st sd d) :=
  .each fun _ => .ite _ ((e.H _).bind fun _ => (All.test _).bind fun _ => .pure _) (.pure _)
theorem Hooks.guard (e : Hooks h g φ c c') : Hooks h g φ (guard c) (guard c') :=
  { e with
    toHashes := ⟨e.onH, e.onF, e.note⟩
    enter := fun _ _ _ _ _ _ _ => (All.test _).bind fun _ => (e.enter _ _ _ _ _ _ _).bind fun _ => (All.test _).bind fun _ => .pure _
    reveal := fun _ _ _ _ _ => (All.test _).bind fun _ => e.reveal _ _ _ _ _
    take := fun _ _ _ _ _ => (e.take _ _ _ _ _).bind fun _ => .pure _ }
theorem Opens.guard (e : Opens h g φ c c') : Opens h g φ (guard c) (guard c') :=
  fun _ _ _ => (All.test _).bind fun _ => e _ _ _
def IsOpen : Call G → Prop | .open .. => True | _ => False
theorem Hooks.inner (e : Hooks h g φ c c') (rho A m) (x : Call G) (o : IsOpen x → Opens h g φ c c') :
    All h g φ (inner c rho A m x) (inner c' rho A m x) := by
  cases x with
  | g x =>
    intro s F
    show (run h (_ <$> c.g x s) F).map _ = Common.fixed g (_ <$> c'.g x _)
    rw [run_map, e.onH, fx_map, PMF.map_comp, PMF.map_comp]; rfl
  | h y =>
    intro s F
    show (run h (_ <$> c.h y s) F).map _ = Common.fixed g (_ <$> c'.h y _)
    rw [run_map, e.onF, fx_map, PMF.map_comp, PMF.map_comp]; rfl
  | name i p => exact .pure _
  | peek => exact .pure _
  | offer grp i => exact (All.test _).bind fun _ => (e.offer _ _ _).bind fun _ => .pure _
  | «open» o' k sum =>
    exact (All.need _).bind fun _ => (All.test _).bind fun _ => (e.H _).bind fun _ => (o trivial _ _ _).bind fun _ => .pure _
  | finish κ sp sum =>
    refine (All.need _).bind fun k => ?_
    cases k.done with
    | none => exact (e.pads _ _ _ _).bind fun _ => ((e.H _).map _).bind fun _ => (e.keep _ _ _ _ _ _).bind fun _ => .pure _
    | some d => exact .pure _
  | agree κ j => exact (All.need _).bind fun _ => (All.test _).bind fun _ => (e.give _ _ _ _).bind fun _ => .pure _
  | vouch κ => exact (All.need _).bind fun _ => (All.need _).bind fun _ => (All.test _).bind fun _ => .pure _
  | check κ tag =>
    exact (All.need _).bind fun _ => (All.need _).bind fun _ => (All.test _).bind fun _ =>
      (All.each fun _ => .ite _ (e.take _ _ _ _ _) (.pure _)).bind fun _ => (All.test _).bind fun _ => .pure _
  | commit κ => exact (All.need _).bind fun _ => (e.commit _ _).bind fun _ => .pure _
  | reveal κ τ salt S L sum msg =>
    exact (All.need _).bind fun _ => (All.need _).bind fun _ => (All.need _).bind fun _ => (All.test _).bind fun _ =>
      (All.lift fun s F => (e.fips _ s F).bindS fun _ s F => (e.fips _ s F).bindS fun _ _ _ => .pureS _).bind fun _ =>
      (e.reveal _ _ _ _ _).bind fun _ => .pure _
  | answer τ sd =>
    exact (All.need _).bind fun _ => (All.need _).bind fun _ => (All.need _).bind fun _ => (e.pads _ _ _ _).bind fun _ =>
      ((e.H _).map _).bind fun _ => (All.lift (e.fips _)).bind fun _ => (All.lift (e.fips _)).bind fun _ =>
      (e.H _).bind fun _ => (e.answer _ _ _ _ _ _ _ _).bind fun _ => .pure _
  | enter grp i r ds sum v =>
    exact (All.test _).bind fun _ => ((e.H _).map _).bind fun _ => (e.enter _ _ _ _ _ _ _).bind fun _ => .pure _
  | give κ j nu γ => exact (All.need _).bind fun _ => (All.test _).bind fun _ => (e.give _ _ _ _).bind fun _ => .pure _
  | take κ J γ tag =>
    exact (All.need _).bind fun _ => (All.need _).bind fun _ =>
      (All.each fun _ => .ite _ (e.take _ _ _ _ _) (.pure _)).bind fun _ => .pure _
/-- φ beside the public state. -/
def beside (φ : σ → τ → σ') (s : Mem G × σ) (F : τ) : Mem G × σ' := (s.1, φ s.2 F)
theorem Hooks.step (e : Hooks h g φ c c') (rho A) (x : Call G) (o : IsOpen x → Opens h g φ c c') :
    All h g (beside φ) (step c rho A x) (step c' rho A x) := by
  rintro ⟨m, s⟩ F
  have := e.inner rho A m x o s F
  unfold At at *
  rw [beside, step_run, step_run, run_map, fx_map, ← this, PMF.map_comp, PMF.map_comp]; rfl
/-- The verdict and the values that the last check reads. -/
def verdict (c : Code G σ R) (A : Mat) (rho : Rho) (f : Forgery G) : StateT σ (Prog Q R) (Prop × Read) := do
  let ok ← verify c.callH f.pk f.msg f.sig; let x ← recompute c.callH f.pk f.msg f.sig
  pure (ok ∧ f.r.pk = f.pk.encode ∧ (f.pk.rho = rho → f.pk.A = A), x)
theorem reading_eq (c : Code G σ R) (A : Mat) (W : Forgery G → Prop → Read → Mem G → σ → α) (rho f s) :
    reading c A W rho f s = (fun y => (W f y.1.1 y.1.2, y.2)) <$> verdict c A rho f s := by
  have : reading c A W rho f = (fun y => W f y.1 y.2) <$> verdict c A rho f := by
    simp only [reading, verdict, _root_.map_bind, LawfulApplicative.map_pure]
  rw [this]; exact StateT.run_map ..
theorem Hashes.verdict (e : Hashes h g φ c c') (A rho f s F) : At h g φ s F (verdict c A rho f) (verdict c' A rho f) := by
  have re : ∀ s F, At h g φ s F (recompute c.callH f.pk f.msg f.sig) (recompute c'.callH f.pk f.msg f.sig) := fun s F =>
    ((e.fips _ s F).bindS fun _ s F => (e.fips _ s F).bindS fun _ _ _ => .pureS _).bindS fun _ s F =>
      (e.fips _ s F).bindS fun _ _ _ => .pureS _
  exact ((re s F).bindS fun _ s F => (e.fips _ s F).bindS fun _ _ _ => .pureS _).bindS fun _ s F =>
    (re s F).bindS fun _ _ _ => .pureS _
theorem serve {X : Type} {Y : X → Type} {a : (x : X) → σ → Prog Q R (Y x × σ)} {a' : (x : X) → σ' → Prog Z V (Y x × σ')}
    (e : ∀ x s F, At h g φ s F (a x) (a' x)) (p : Prog X Y α) (s F) : At h g φ s F (p.serve a) (p.serve a') := by
  induction p generalizing s F with
  | ret r => exact At.pureS r
  | draw q k ih =>
    show (run h (.draw q _) F).map _ = Common.fixed g (.draw q _)
    rw [run_draw, fx_draw, PMF.map_bind]; exact congrArg _ (funext fun b => ih b s F)
  | ask x k ih => exact (e x s F).bindS (f := fun r => (k r).serve a) (f' := fun r => (k r).serve a') ih
/-- The two games have one distribution, if the last tests agree. -/
theorem play (e : Hooks h g φ c c') (o : Opens h g φ c c') (A : Mat) {W : Forgery G → Prop → Read → Mem G → σ → α}
    {W' : Forgery G → Prop → Read → Mem G → σ' → α} (w : ∀ f ok x m s F, W f ok x m s = W' f ok x m (φ s F))
    (𝒜 : Attacker G) (s F) : (run h (play c A s 𝒜 (reading c A W)) F).map Prod.fst =
      Common.fixed g (Flurry.play c' A (φ s F) 𝒜 (reading c' A W')) := by
  simp only [Flurry.play, run_bind, fx_bind, run_sample, fx_sample, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun rho => ?_)
  have := serve (fun x => e.step rho A x fun _ => o) (𝒜 rho A) (Mem.empty, s) F
  unfold At at this
  rw [show ((Mem.empty : Mem G), φ s F) = beside φ (Mem.empty, s) F from rfl, ← this, PMF.bind_map]
  simp only [Function.comp_def, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  have v := e.verdict A rho r.1.1 r.1.2.2 r.2
  unfold At at v
  simp only [reading_eq, run_map, fx_map, PMF.bind_map, beside, ← v, Function.comp_def, run_pure, fx_pure, PMF.pure_map]
  exact congrArg _ (funext fun y => congrArg _ (w ..))
end Flurry.Mirror
