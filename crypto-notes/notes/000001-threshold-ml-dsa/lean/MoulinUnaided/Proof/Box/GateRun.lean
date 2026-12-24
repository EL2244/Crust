import MoulinUnaided.Proof.Box.Base
open Moulin.Proof Moulin.Proof.Box
noncomputable section
namespace MoulinUnaided.Box.Gate
open Classical Finset Function Shared.Games Common
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {α β : Type}

section
variable {Z : Type} {V : Z → Type} (g : (z : Z) → V z)
theorem at_pure (a : α) (F : α → ℝ≥0∞) : avg (fixed g (pure a : Prog Z V α)) F = F a := avg_pure a F
theorem at_bind (p : Prog Z V α) (f : α → Prog Z V β) (F : β → ℝ≥0∞) :
    avg (fixed g (p >>= f)) F = avg (fixed g p) fun a => avg (fixed g (f a)) F := by rw [fixed_bind, mean_bind]
theorem at_map (f : α → β) (p : Prog Z V α) (F : β → ℝ≥0∞) :
    avg (fixed g (f <$> p)) F = avg (fixed g p) fun a => F (f a) := by rw [fixed_map, mean_map]
theorem at_sample (μ : PMF α) (F : α → ℝ≥0∞) : avg (fixed g (sample μ : Prog Z V α)) F = avg μ F := by rw [fixed_sample]
theorem at_call (z : Z) (F : V z → ℝ≥0∞) : avg (fixed g (call z)) F = F (g z) := avg_pure _ F
end

variable (O : Table) (C : Caps)
def run (p : Boxed α) (l : List KeyState) (F : α × List KeyState → ℝ≥0∞) : ℝ≥0∞ :=
  avg (fixed O (p.serve (Moulin.Proof.Box.answer C (step C)) l)) F
variable {l : List KeyState}
theorem run_pure (a : α) (F : α × List KeyState → ℝ≥0∞) : run O C (pure a) l F = F (a, l) := avg_pure _ F
theorem run_bind (p : Boxed α) (f : α → Boxed β) (F : β × List KeyState → ℝ≥0∞) :
    run O C (p >>= f) l F = run O C p l fun r => run O C (f r.1) r.2 F := by
  rw [run, serve_bind, at_bind]
  rfl
theorem run_map (f : α → β) (p : Boxed α) (F : β × List KeyState → ℝ≥0∞) :
    run O C (f <$> p) l F = run O C p l fun r => F (f r.1, r.2) :=
  (run_bind O C p (fun a => pure (f a)) F).trans (congrArg _ (funext fun r => run_pure O C (f r.1) F))
theorem run_sample (μ : PMF α) (F : α × List KeyState → ℝ≥0∞) : run O C (sample μ) l F = avg μ fun a => F (a, l) := by
  simp only [run, sample, Prog.serve, fixed, mean_bind, mean_pure]
theorem run_call (x : Moulin.Proof.Box.Call) (F : x.Reply × List KeyState → ℝ≥0∞) :
    run O C (call x) l F = avg (fixed O (Moulin.Proof.Box.answer C (step C) x l)) F :=
  (at_bind O _ _ F).trans (congrArg _ (funext fun r => at_pure O (r.1, r.2) F))
theorem run_ora (z : Ora) (F : z.Ans × List KeyState → ℝ≥0∞) : run O C (boxed (call z)) l F = F (O z, l) := by
  change run O C (call (Moulin.Proof.Box.Call.ora z) >>= fun r => pure r) l F = _
  rw [run_bind, run_call]
  exact (at_map O _ _ _).trans ((at_call O z fun a => run O C (pure a) l F).trans (run_pure O C _ F))
theorem run_key {cls : Moulin.Proof.Class} (h : l.length < C.keys) (F : Option ℕ × List KeyState → ℝ≥0∞) :
    run O C (call (Call.key cls)) l F =
      avg (unif Signs) fun e => F (some l.length, l ++ [⟨cls, keyOf e, [], none, none, ⟨[], []⟩⟩]) := by
  rw [run_call, Moulin.Proof.Box.answer, if_pos h, at_map, at_sample, keyLaw, mean_map]
theorem run_under {of : ℕ} (h : of < l.length) (k : KeyState) (x : Step) (d : x.Value)
    (F : x.Value × List KeyState → ℝ≥0∞) : run O C (under of x d) (l.set of k) F =
      avg (fixed O (step C x k)) fun o => o.elim (F (d, l.set of k)) fun r => F (r.1, l.set of r.2) := by
  rw [under, run_map, run_call, Moulin.Proof.Box.answer, List.getElem?_set_self h]
  refine (at_map O _ _ _).trans (congrArg _ (funext fun o => ?_))
  cases o with
  | none => rfl
  | some r => simp only [List.set_set, Option.getD_some, Option.elim_some]
theorem both_eq {G : Setup} (x : Call G) (D : Duo G) (F : x.Reply × Duo G → ℝ≥0∞) :
    avg (fixed O (both x D)) F = run O G.caps (Sim.judged D.Valid x D.1) D.2 fun r => F (r.1.1, r.1.2, r.2) := at_map O _ _ F

theorem lookup_put {γ : Type} {j : ℕ} {x : γ} (y : γ) : ∀ {L : List (ℕ × γ)}, L.lookup j = some x →
    (L.map fun b => if b.1 = j then (j, y) else b).lookup j = some y
  | [], h => by simp at h
  | (i, z) :: L, h => by
    by_cases e : i = j
    · subst e; simp
    · have e' : (j == i) = false := by simpa using Ne.symm e
      rw [List.lookup_cons, e'] at h
      rw [List.map_cons, if_neg e, List.lookup_cons, e']
      exact lookup_put y h
theorem lookup_last {γ : Type} {j : ℕ} (y : γ) {L : List (ℕ × γ)} (h : L.lookup j = none) :
    (L ++ [(j, y)]).lookup j = some y := by rw [List.lookup_append, h]; simp
def afterMove (k : KeyState) (no : ℕ) (r : Dig) (v : Moved) : KeyState :=
  (KeyState.put { k with runs := k.runs ++ [(no, ⟨r, v.D, none, none⟩)] } no ⟨r, v.D, v.ω, none⟩).put no
    ⟨r, v.D, v.ω, v.Xi⟩
theorem afterMove_lookup {k : KeyState} {no : ℕ} (h : k.runs.lookup no = none) (r : Dig) (v : Moved) :
    (afterMove k no r v).runs.lookup no = some ⟨r, v.D, v.ω, v.Xi⟩ := lookup_put _ (lookup_put _ (lookup_last _ h))
def shows (s : Pair) (r : Dig) (wm : Vec 5 ℤ) (ω : Omega) (wb : Fin 21 → ℤ) : Moved :=
  ⟨s.1 - wm, ω, weigh (O (.tie r ω)) s.1 + wb, O (.tie r ω)⟩
abbrev wideM : PMF (Vec 5 ℤ) := each _ fun _ => gauss sW
abbrev wideB : PMF (Fin 21 → ℤ) := each _ fun _ => gauss sW
theorem run_moveIn {of : ℕ} (h : of < l.length) {k : KeyState} {no : ℕ} (r : Dig) (h1 : k.runs.lookup no = none)
    (h2 : k.runs.length ≤ C.resharings) (h3 : no = 0 ∨ k.live.isSome) (F : Moved × List KeyState → ℝ≥0∞) :
    run O C (moveIn of no r) (l.set of k) F = avg wideM fun wm => avg (unif Omega) fun ω => avg wideB fun wb =>
      F (shows O k.s r wm ω wb, l.set of (afterMove k no r (shows O k.s r wm ω wb))) := by
  rw [moveIn, run_bind, run_under O C h, step, if_pos ⟨h1, h2, h3⟩, at_bind, at_sample]
  refine congrArg _ (funext fun wm => ?_)
  rw [at_pure, Option.elim_some, run_bind, run_under O C h, step]
  simp only [lookup_last _ h1]
  rw [at_map, at_sample]
  refine congrArg _ (funext fun ω => ?_)
  rw [Option.elim_some, run_bind, run_under O C h, step]
  simp only [KeyState.put, lookup_put _ (lookup_last _ h1)]
  rw [at_bind, at_call, at_bind, at_sample]
  refine congrArg _ (funext fun wb => ?_)
  rw [at_pure, Option.elim_some, run_bind, run_ora, run_pure]
  rfl
def afterOpen (k : KeyState) (ω : Omega) (qm : Moulin.Proof.Quotient) : KeyState := let A := O (.a (rhoOf ω)); let Tz := opened A k.s qm
  { k with
    shown := some (qm, Tz)
    live := if Lives (Moulin.Proof.bits k.cls.row k.s) Tz then some (⟨rhoOf ω, A, high (reduced Tz)⟩, reduced Tz) else none }
theorem run_opens {of : ℕ} (h : of < l.length) {k : KeyState} {x : Moulin.Proof.Box.Run} {ω : Omega} (h1 : k.runs.lookup 0 = some x)
    (h2 : x.ω = some ω) (h3 : k.shown = none) (d) (F : _ × List KeyState → ℝ≥0∞) :
    run O C (under of .publish d) (l.set of k) F = avg (unif Moulin.Proof.Quotient) fun qm =>
      F ((Moulin.Proof.bits k.cls.row k.s, opened (O (.a (rhoOf ω))) k.s qm), l.set of (afterOpen O k ω qm)) := by
  obtain ⟨a, b, _, c⟩ := x
  obtain rfl : _ = some ω := h2
  rw [run_under O C h, step]
  simp only [h1, h3]
  rw [at_bind, at_call, at_bind, at_sample]
  exact congrArg _ (funext fun qm => at_pure O _ _)
end MoulinUnaided.Box.Gate
