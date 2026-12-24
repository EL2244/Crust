import Refine.Graupel.Proof.Value
import Refine.Graupel.Statement.Game
import Common.Tools.Law
import Common.Threshold.Proof.Fixed
/-! # A step of the model at a fixed table

Under fixed oracles a step of the model draws at most one seed, at B1, and its law is the law of that seed mapped by
the step's value. -/
noncomputable section
namespace Refine.Graupel
open Classical Common Function _root_.Graupel

section Draws
variable {Q α β : Type} {R : Q → Type}
theorem noDraw_pure (a : α) : NoDraw (pure a : Prog Q R α) := trivial
theorem noDraw_call (x : Q) : NoDraw (call x : Prog Q R (R x)) := fun _ => trivial
theorem noDraw_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) : NoDraw (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw _ _ _ => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)
theorem noDraw_map {p : Prog Q R α} (f : α → β) (hp : NoDraw p) : NoDraw (f <$> p) := noDraw_bind hp fun _ => trivial
theorem noDraw_ite {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : NoDraw p) (hq : NoDraw q) :
    NoDraw (if c then p else q) := by split <;> assumption
theorem noDraw_each : ∀ (n : ℕ) {f : Fin n → Prog Q R α}, (∀ i, NoDraw (f i)) → NoDraw (each n f)
  | 0, _, _ => trivial
  | n + 1, f, h => noDraw_bind (h 0) fun _ => noDraw_bind (noDraw_each n fun i => h i.succ) fun _ => trivial
theorem noDraw_mapM {f : α → Prog Q R β} (hf : ∀ a, NoDraw (f a)) : ∀ l : List α, NoDraw (l.mapM f)
  | [] => trivial
  | a :: l => by
    rw [List.mapM_cons]; exact noDraw_bind (hf a) fun _ => noDraw_bind (noDraw_mapM hf l) fun _ => trivial

/-- The program draws at most once, a seed, and nothing after it. -/
def AtMostSeed : Prog Q R α → Prop
  | .ret _ => True
  | .draw (β := β) p k => ∃ h : β = Seed, (h ▸ p : PMF Seed) = unif Seed ∧ ∀ b, NoDraw (k b)
  | .ask _ k => ∀ v, AtMostSeed (k v)
theorem NoDraw.atMost {p : Prog Q R α} (h : NoDraw p) : AtMostSeed p := by
  induction p with
  | ret _ => trivial
  | draw _ _ _ => exact h.elim
  | ask x k ih => exact fun v => ih v (h v)
theorem atMost_seed {f : Seed → Prog Q R α} (hf : ∀ s, NoDraw (f s)) : AtMostSeed (sample (unif Seed) >>= f) :=
  ⟨rfl, rfl, hf⟩
theorem atMost_bind {p : Prog Q R α} {f : α → Prog Q R β} (hp : NoDraw p) (hf : ∀ a, AtMostSeed (f a)) :
    AtMostSeed (p >>= f) := by
  induction p with
  | ret a => exact hf a
  | draw _ _ _ => exact hp.elim
  | ask x k ih => exact fun v => ih v (hp v)
theorem atMost_ite {c : Prop} [Decidable c] {p q : Prog Q R α} (hp : AtMostSeed p) (hq : AtMostSeed q) :
    AtMostSeed (if c then p else q) := by split <;> assumption
end Draws

theorem value_noDraw {Q α : Type} {R : Q → Type} (g : (x : Q) → R x) {p : Prog Q R α} (hp : NoDraw p) (s s' : Seed) :
    value g s p = value g s' p := by
  induction p with
  | ret a => rfl
  | draw _ _ _ => exact hp.elim
  | ask x k ih => exact ih (g x) (hp (g x))

variable {E : Evaluator} (O : Table') (F : Primitives E) (K : Party → Key)
theorem fixed_via_noDraw {α : Type} {p : Code E α} (hp : NoDraw p) :
    Common.fixed O (p.via (primitives F K)) = .pure (value (answers O F K) 0 p) := by
  induction p with
  | ret a => rfl
  | draw _ _ _ => exact hp.elim
  | ask x k ih =>
    cases x with
    | oracle z => exact ih (O z) (hp _)
    | hash y => exact ih (F.hash y) (hp _)
    | prf j y => exact ih (F.prf (K j) y) (hp _)

/-- Under fixed oracles a program that draws at most a seed has the law of its value at a uniform seed. -/
theorem fixed_via_atMost {α : Type} {p : Code E α} (hp : AtMostSeed p) :
    Common.fixed O (p.via (primitives F K)) = (unif Seed).map fun s => value (answers O F K) s p := by
  induction p with
  | ret a => exact (PMF.map_const _ _).symm
  | draw d k ih =>
    obtain ⟨h, hd, hk⟩ := hp
    subst h
    simp only at hd
    subst hd
    show (unif Seed).bind (fun b => Common.fixed O ((k b).via (primitives F K))) = _
    rw [PMF.map]
    congr 1; funext s
    rw [fixed_via_noDraw O F K (hk s)]
    refine congrArg PMF.pure ((value_noDraw _ (hk s) 0 s).trans ?_)
    simp [value]
  | ask x k ih =>
    cases x with
    | oracle z => exact ih (O z) (hp _)
    | hash y => exact ih (F.hash y) (hp _)
    | prf j y => exact ih (F.prf (K j) y) (hp _)

/-! ## The model's step draws at most a seed -/
section Step
variable {β γ : Type} {n : ℕ}
theorem noDraw_forEach (L : Fin n → Option β) {f : Fin n → β → Code E γ} (hf : ∀ k v, NoDraw (f k v)) :
    NoDraw (forEach L f) := noDraw_each n fun k => by
  cases h : L k with
  | none => exact trivial
  | some v => exact noDraw_map _ (hf k v)
theorem noDraw_pad (p : Secrets) (S : Finset Party) (m : Masked) (x : Context) : NoDraw (pad (E := E) p S m x) := by
  unfold pad; (repeat' (first | exact noDraw_pure _ | exact noDraw_call _ | exact trivial | intro _ | (apply noDraw_forEach) | (apply noDraw_each) | (apply noDraw_mapM) | (apply noDraw_ite) | (apply noDraw_map) | (apply noDraw_bind) | split))
theorem noDraw_openAll (S : Finset Party) {commit : Party → Opener → Code E (Digest × β)} (hc : ∀ j o, NoDraw (commit j o))
    (L : ByParty Digest) (r : ByParty Opener) : NoDraw (openAll S commit L r) :=
  noDraw_map _ (noDraw_each _ fun j => by split; exacts [noDraw_map _ (hc _ _), trivial])
theorem noDraw_commitW (p : Secrets) (S : Finset Party) (string : Seed) (rid : Digest) (a : Attempt) (b : E.Block) :
    NoDraw (commitW p S string rid a b) := by
  unfold commitW coins oracle
  exact noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_pad _ _ _ _)
    fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem noDraw_gated (p : Secrets) (S : Finset Party) (view : Digest) (r : ByAttempt Opener) :
    NoDraw (gated (E := E) p S view r) :=
  noDraw_bind (noDraw_forEach _ fun _ _ => noDraw_call _) fun _ => noDraw_bind (noDraw_forEach _ fun _ _ => noDraw_call _)
    fun _ => noDraw_map _ (noDraw_forEach _ fun _ _ => noDraw_map _ (noDraw_call _))
theorem noDraw_bindC {α β : Type} {p : Code E α} {f : α → Code E β} (hp : NoDraw p) (hf : ∀ a, NoDraw (f a)) :
    NoDraw (p >>= f) := noDraw_bind hp hf
theorem noDraw_eachC {α : Type} (n : ℕ) {f : Fin n → Code E α} (h : ∀ i, NoDraw (f i)) :
    NoDraw (each (M := Code E) n f) := noDraw_each n h
theorem noDraw_shake (x : Bytes) : NoDraw (shake (E := E) x) := noDraw_call _
theorem noDraw_ball (x : Bytes) : NoDraw (sampleInBall <$> shake (E := E) x) := noDraw_map _ (noDraw_call _)
theorem noDraw_each_bind {α β : Type} (n : ℕ) (f : Fin n → Code E α) (k : (Fin n → α) → Code E β)
    (hf : ∀ j, NoDraw (f j)) (hk : ∀ o, NoDraw (k o)) : NoDraw (each n f >>= k) := noDraw_bindC (noDraw_each n hf) hk
attribute [local irreducible] each in
theorem noDraw_pickChallenge (A : Mat) (μ : Bytes) (w : Rounded) : NoDraw (pickChallenge (E := E) A μ w) := by
  unfold pickChallenge
  generalize rankedPoints A μ w = rp
  generalize (firstGood : (Fin 16 → Challenge) → Option (Fin 16)) = fg
  refine noDraw_each_bind 16 _ _ (fun j => noDraw_shake _) fun o => ?_
  exact noDraw_each_bind 16 _ _ (fun j => noDraw_ball _) fun c => noDraw_pure _
theorem noDraw_shareValue (p : Secrets) (S : Finset Party) (view : Digest) (a : Attempt) (k : Kept E × Pick) :
    NoDraw (shareValue p S view a k) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_map _ (noDraw_pad _ _ _ _)
theorem noDraw_shareResponse (p : Secrets) (S : Finset Party) (rid view : Digest) (a : Attempt) (k : (Kept E × Pick) × Fin P4) :
    NoDraw (shareResponse p S rid view a k) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_each _ fun _ => noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    noDraw_bind (noDraw_each _ fun _ => noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ =>
    noDraw_bind (noDraw_pad _ _ _ _) fun _ => noDraw_bind (noDraw_pad _ _ _ _) fun _ => noDraw_pure _
theorem noDraw_digest (k : PK) (msg : Bytes) : NoDraw (digest (shake (E := E)) k msg) :=
  noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => noDraw_pure _
theorem noDraw_hash (x : HashInput E) : NoDraw (_root_.Graupel.hash x) := noDraw_call _
theorem noDraw_oracle (z : Oracle) : NoDraw (oracle (E := E) z) := noDraw_call _
theorem noDraw_coins (p : Secrets) (string : Seed) (u : Use) (x : Context) : NoDraw (coins (E := E) p string u x) :=
  noDraw_call _
end Step

attribute [local irreducible] each pickChallenge commitW gated shareValue shareResponse pad openAll forEach digest in
/-- A step of the model draws at most once, a seed. -/
theorem atMost_step (s : State E) (r : ℕ) (x : Input) : AtMostSeed (step s r x) := by
  unfold _root_.Graupel.step
  split
  · exact atMost_ite (atMost_seed fun _ => by (repeat' (first | exact noDraw_pure _ | exact noDraw_call _ | exact noDraw_hash _ | exact noDraw_oracle _ | exact noDraw_coins _ _ _ _ | exact noDraw_pad _ _ _ _ | exact noDraw_gated _ _ _ _ | exact noDraw_digest _ _ | exact noDraw_pickChallenge _ _ _ | exact noDraw_commitW _ _ _ _ _ _ | exact noDraw_shareValue _ _ _ _ _ | exact noDraw_shareResponse _ _ _ _ _ _ | exact trivial | intro _ | (apply noDraw_forEach) | (apply noDraw_openAll) | (apply noDraw_each) | (apply noDraw_mapM) | (apply noDraw_ite) | (apply noDraw_map) | (apply noDraw_bind) | split))) (NoDraw.atMost (by (repeat' (first | exact noDraw_pure _ | exact noDraw_call _ | exact noDraw_hash _ | exact noDraw_oracle _ | exact noDraw_coins _ _ _ _ | exact noDraw_pad _ _ _ _ | exact noDraw_gated _ _ _ _ | exact noDraw_digest _ _ | exact noDraw_pickChallenge _ _ _ | exact noDraw_commitW _ _ _ _ _ _ | exact noDraw_shareValue _ _ _ _ _ | exact noDraw_shareResponse _ _ _ _ _ _ | exact trivial | intro _ | (apply noDraw_forEach) | (apply noDraw_openAll) | (apply noDraw_each) | (apply noDraw_mapM) | (apply noDraw_ite) | (apply noDraw_map) | (apply noDraw_bind) | split))))
  all_goals exact NoDraw.atMost (by (repeat' (first | exact noDraw_pure _ | exact noDraw_call _ | exact noDraw_hash _ | exact noDraw_oracle _ | exact noDraw_coins _ _ _ _ | exact noDraw_pad _ _ _ _ | exact noDraw_gated _ _ _ _ | exact noDraw_digest _ _ | exact noDraw_pickChallenge _ _ _ | exact noDraw_commitW _ _ _ _ _ _ | exact noDraw_shareValue _ _ _ _ _ | exact noDraw_shareResponse _ _ _ _ _ _ | exact trivial | intro _ | (apply noDraw_forEach) | (apply noDraw_openAll) | (apply noDraw_each) | (apply noDraw_mapM) | (apply noDraw_ite) | (apply noDraw_map) | (apply noDraw_bind) | split)))
end Refine.Graupel
