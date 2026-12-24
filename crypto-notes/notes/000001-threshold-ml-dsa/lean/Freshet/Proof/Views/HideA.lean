import Freshet.Proof.Views.HideCouple
import Freshet.Proof.Views.Pre
/-! # Two locks: the flagged run is the run with lock calls

With the known and free parts of the dealt views kept by `hostA`, the step with lock calls runs as the game's step with
the early reads (`stepL_via`), so the game's flagged run is the image of the run with lock calls (`badMass_eq`). -/
noncomputable section
namespace Freshet.Views
open Common ShortLived Classical Finset Function
open scoped ENNReal

section
variable {Q α σ τ : Type} {R : Q → Type}
/-- `lawWith_abs` for states that keep an invariant. -/
theorem lawWith_abs_inv {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} (abs : σ → τ)
    {Inv : σ → Prop} (e : ∀ x s, Inv s → (h x s).map (fun r => (r.1, abs r.2)) = h' x (abs s))
    (hh : ∀ x s, Inv s → ∀ r ∈ (h x s).support, Inv r.2) (p : Prog Q R α) {s : σ} (hs : Inv s) :
    (lawWith h p s).map (fun r => (r.1, abs r.2)) = lawWith h' p (abs s) := by
  induction p generalizing s with
  | ret a => exact PMF.pure_map _ _
  | draw l k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b hs)
  | ask x k ih =>
    simp only [lawWith, PMF.map_bind, ← e x s hs, PMF.bind_map]
    exact bind_congr_support _ fun r hr => ih r.1 (hh x s hs r hr)
end

variable {St : Setting}

/-- The deals among the lock calls. -/
def LC.isDeal : LC St → Bool | .deal .. => true | _ => false

/-- Away from a deal, `hostA` answers as the game's oracles at the points that `toPtA` names. -/
theorem hostA_eq (c : LC St) (hc : c.isDeal = false) (T : PTab St) (ψs : ℕ → Option (Known St))
    (φs : ℕ → Option (Free St)) :
    hostA St c (T, ψs, φs) = (lawWith (ro Point.law) (toPtA ψs φs c) T).map fun r => (r.1, r.2, ψs, φs) := by
  cases c with
  | pt z => simp [hostA, toPtA, lawWith_call]
  | deal v ψ => simp [LC.isDeal] at hc
  | rowVal v b α i => simp [hostA, toPtA, lawWith_pure, PMF.pure_map]; rfl
  | keyVal v α => simp [hostA, toPtA, lawWith_pure, PMF.pure_map]; rfl
  | named v α lab dig i => cases lab <;> simp [hostA, toPtA, lawWith_call]
  | preFull v dig α => simp [hostA, toPtA, lawWith_pure, PMF.pure_map]
  | adv z => simp [hostA, toPtA, lawWith_call]

/-- **A program with no deal runs under `hostA` as under the game's oracles.** -/
theorem lawWith_hostA {β : Type} (p : OL St β) (hp : p.Calls LC.isDeal 0) (T : PTab St) (ψs : ℕ → Option (Known St))
    (φs : ℕ → Option (Free St)) :
    lawWith (hostA St) p (T, ψs, φs) =
      (lawWith (ro Point.law) (p.via (toPtA ψs φs)) T).map fun r => (r.1, r.2, ψs, φs) := by
  induction p using Prog.induction_do generalizing T with
  | hp b => simp [lawWith_pure, via_pure, PMF.pure_map]
  | hs γ l k ih =>
    simp only [via_bind, via_sample, lawWith_sample_seq, PMF.map_bind]
    exact congrArg _ (funext fun b => ih b (hp b) T)
  | hc c k ih =>
    have h0 : c.isDeal = false := by simpa using hp.1
    rw [via_bind, via_call, lawWith_call_seq, lawWith_seq, hostA_eq c h0, PMF.bind_map, PMF.map_bind]
    have hk : ∀ r, (k r).Calls LC.isDeal 0 := fun r => by
      have := hp.2 r; simp only [h0, Bool.toNat_false, Nat.sub_zero] at this; exact this
    exact congrArg _ (funext fun r => ih r.1 (hk r.1) r.2)

section HZ
variable {Q β γ : Type} {R : Q → Type} {o : Q → Bool}
theorem hz_bind {p : Prog Q R β} {f : β → Prog Q R γ} (hp : p.Calls o 0) (hf : ∀ x, (f x).Calls o 0) :
    (p >>= f).Calls o 0 := by simpa using Prog.Calls.bind hp hf
theorem hz_each {n : ℕ} {f : Fin n → Prog Q R β} (hf : ∀ i, (f i).Calls o 0) : (each n f).Calls o 0 := by
  simpa using Prog.Calls.each hf
theorem hz_map {p : Prog Q R β} {f : β → γ} (hp : p.Calls o 0) : (f <$> p).Calls o 0 := Prog.Calls.map hp
theorem hz_pure (b : β) : (pure b : Prog Q R β).Calls o 0 := Prog.Calls.pure _ _
theorem hz_call {x : Q} (h : o x = false) : (call x : Prog Q R (R x)).Calls o 0 := Prog.Calls.call_zero h 0
theorem hz_sample (p : PMF β) : (sample p : Prog Q R β).Calls o 0 := Prog.Calls.sample _ _
theorem hz_ite {c : Prop} [Decidable c] {p p' : Prog Q R β} (h : p.Calls o 0) (h' : p'.Calls o 0) :
    (if c then p else p').Calls o 0 := Prog.Calls.ite h h'
end HZ

/-- **No move but a deal deals.** -/
theorem stepL_nodeal (a : Rho × Mat) (x : Move St) (hx : ∀ v ψ, x ≠ .deal v ψ) (s : State St) :
    (stepL St a x s).Calls LC.isDeal 0 := by
  cases x with
  | deal v ψ => exact absurd rfl (hx v ψ)
  | _ =>
    simp only [stepL, touchL, passesL, lH, lG, digest, challengeOf]
    repeat (first
      | exact hz_pure _ | exact hz_sample _
      | exact hz_call (by simp [LC.isDeal])
      | refine hz_bind ?_ fun _ => ?_ | refine hz_each fun _ => ?_ | refine hz_map ?_
      | refine hz_ite ?_ ?_ | split)

/-- The state of the run with lock calls: the step's state, the host's state, and the flag. -/
abbrev LA (St : Setting) := State St × SA St × Prop
/-- The state of the named run: the step's state, and the named tables with the lock. -/
abbrev LN (St : Setting) := State St × (NB St × Lin.LState St.F (Free St) ℕ)

variable (St)
/-- The moves of the run with lock calls: the step under `hostA`, with the game's flag. -/
def hLA (a : Rho × Mat) (x : Move St) (u : LA St) : PMF (x.Reply × LA St) :=
  (lawWith (hostA St) (stepL St a x u.1) u.2.1).map fun r =>
    (r.1.1, r.1.2, r.2, u.2.2 ∨ badStep x (absS u.2.1.2.1 u.2.1.2.2 u.1) u.2.1.1 (absS r.2.2.1 r.2.2.2 r.1.2) r.2.1)
/-- The moves of the named run: the step, its lock calls answered by the named game. -/
def hLN (a : Rho × Mat) (x : Move St) (u : LN St) : PMF (x.Reply × LN St) :=
  (lawWith (Lin.both (hostNB St)) ((stepL St a x u.1).via tB) u.2).map fun r => (r.1.1, r.1.2, r.2)
/-- The first state of the run with lock calls. -/
def laStart : LA St := (.empty, (fun _ => none, fun _ => none, fun _ => none), False)
/-- The first state of the named run. -/
def lnStart : LN St := (.empty, (NB.empty, Lin.LState.empty))
variable {St}
/-- The named run is bad: its tables collided, or the lock was hit. -/
def BadN (u : LN St) : Prop := u.2.1.coll ∨ ∃ v, 0 < u.2.2.hits v


/-- The game's state and table from the state of the run with lock calls. -/
def absJ (u : LA St) : J1 St := (absS u.2.1.2.1 u.2.1.2.2 u.1, u.2.1.1, u.2.2)
/-- The step's state keeps the known part of each dealt view, and the two parts are dealt together. -/
def LAInv (u : LA St) : Prop := LocksInv u.2.1.2.1 u.2.1.2.2 u.1

/-- A move that is not a deal keeps the step's polynomials. -/
theorem stepL_locks (a : Rho × Mat) (x : Move St) (hx : ∀ v ψ, x ≠ .deal v ψ) (s : State St) :
    Leaves (fun r => r.2.locks = s.locks) (stepL St a x s) := by
  cases x with
  | deal v ψ => exact absurd rfl (hx v ψ)
  | _ =>
    simp only [stepL, touchL, passesL, lH, lG]
    repeat (first | rfl | (refine leaves_pure ?_) | (refine leaves_bind_all _ fun _ => ?_) | (refine leaves_map _ fun _ => ?_) | split)

/-- **A move of the run with lock calls is a move of the flagged game.** -/
theorem hLA_abs (a : Rho × Mat) (x : Move St) (u : LA St) (hu : LAInv u) :
    (hLA St a x u).map (fun r => (r.1, absJ r.2)) = hostJ1 St a x (absJ u) := by
  obtain ⟨sL, ⟨T, ψs, φs⟩, fl⟩ := u
  simp only [LAInv] at hu
  by_cases hx : ∃ v ψ, x = .deal v ψ
  · obtain ⟨v, ψ, rfl⟩ := hx
    rcases hu v with ⟨h1, h2, h3⟩ | ⟨ψ', φ', h1, h2, h3⟩
    · have hf : fullLocks ψs φs v = none := by simp [fullLocks, h2]
      simp only [hLA, hostJ1, absJ, stepL, step1, step, extra, absS_locks, h1, hf, if_true, PMF.map_comp]
      simp only [lawWith_seq, lawWith_pure, PMF.map_bind, LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
      rw [lawWith_call, lawWith_sample]
      simp only [hostA, h3, PMF.bind_map, PMF.pure_map, Function.comp_def]
      refine congrArg _ (funext fun φ => ?_)
      have hL : fullLocks (update ψs v (some ψ)) (update φs v (some φ)) =
          update (fullLocks ψs φs) v (some fun k a b => poly2 (ψ k) a b + Locks.shift St.x St.C (φ k) a b) := by
        funext w; by_cases hw : w = v
        · subst hw; simp [fullLocks]; rfl
        · simp [fullLocks, hw]
      simp only [badStep, or_false, absS, hL]
    · have hf : fullLocks ψs φs v = some (fullP ψ' φ') := by simp [fullLocks, h2, h3]
      simp only [hLA, hostJ1, absJ, stepL, step1, step, extra, absS_locks, h1, hf, PMF.map_comp]
      simp [lawWith_pure, PMF.pure_map, badStep]
  · push Not at hx
    have e1 := stepL_via a x hx sL ψs φs hu
    simp only [hLA, hostJ1, absJ, PMF.map_comp]
    rw [lawWith_hostA _ (stepL_nodeal a x hx sL), ← e1, lawWith_map, PMF.map_comp, PMF.map_comp]
    rfl

theorem leaves_via {Q Q' β : Type} {R : Q → Type} {R' : Q' → Type} {P : β → Prop} {p : Prog Q R β}
    (g : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret b => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind_all (g x) fun r => ih r (h r)

/-- **The run with lock calls keeps its invariant.** -/
theorem hLA_inv (a : Rho × Mat) (x : Move St) (u : LA St) (hu : LAInv u) :
    ∀ r ∈ (hLA St a x u).support, LAInv r.2 := by
  obtain ⟨sL, ⟨T, ψs, φs⟩, fl⟩ := u
  simp only [LAInv] at hu
  intro r hr
  by_cases hx : ∃ v ψ, x = .deal v ψ
  · obtain ⟨v, ψ, rfl⟩ := hx
    rcases hu v with ⟨h1, h2, h3⟩ | ⟨ψ', φ', h1, h2, h3⟩
    · simp only [hLA, stepL, h1, if_true, lawWith_seq, lawWith_call, lawWith_pure, hostA, h3, PMF.mem_support_map_iff,
        PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hr
      obtain ⟨y, ⟨z, ⟨φ, -, rfl⟩, rfl⟩, rfl⟩ := hr
      intro w; by_cases hw : w = v
      · subst hw; exact Or.inr ⟨ψ, φ, by simp, by simp, by simp⟩
      · simp only [update_of_ne hw]; exact hu w
    · simp only [hLA, stepL, h1, reduceCtorEq, if_false, lawWith_pure, PMF.mem_support_map_iff,
        PMF.mem_support_pure_iff] at hr
      obtain ⟨y, rfl, rfl⟩ := hr
      exact hu
  · push Not at hx
    simp only [hLA, lawWith_hostA _ (stepL_nodeal a x hx sL), PMF.map_comp, PMF.mem_support_map_iff] at hr
    obtain ⟨y, hy, rfl⟩ := hr
    have hl := lawWith_leaves (leaves_via (toPtA ψs φs) (stepL_locks a x hx sL)) T y hy
    intro w
    simp only [Function.comp_apply] at hl ⊢
    rw [show y.1.2.locks = sL.locks from hl]
    exact hu w
end Freshet.Views
