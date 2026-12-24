import ShortLived.Proof.EnvSteps
import ShortLived.Proof.Keeps
/-! # The simulated signer on real values, in the game of `Env`

As in `ShortLived.Proof.Keeps`. A write changes the table alike on both sides, and the last test reads only the key, the
digests of the sessions and the table, on which the two sides agree. -/
noncomputable section
namespace ShortLived.Env.Steps
open Common Classical Finset Function ShortLived.Steps ShortLived.Plan
open scoped ENNReal
variable {S : Signer} {W : Widths}

/-- The right host after the key: the simulated signer of `Env` with the hints of the rotated share `s'` and of the
nonces `v`. -/
def rightHostE (a : Rho × Mat) (outs : ℕ → Out) (cs : ℕ → Fin 256 → ℤ) (s' : Pair) (v : Fin S.cap → Pair) :
    (x : Env.Move S.X S.Off) → Sim → Prg (x.Reply × Sim) :=
  Env.simHost S a ⟨fun o => (image a.2 s' + o, image a.2 s'), outs, cs, kept S cs,
    fun k => if hk : k < S.cap then hintOf s' (kept S cs k) (v ⟨k, hk⟩) else 0⟩
theorem rightHostE_core (a : Rho × Mat) (outs cs s' v) (m : ShortLived.Move S.X S.Off) (st : Sim) :
    rightHostE a outs cs s' v (.core m) st = rightHost a outs cs s' v m st := rfl
theorem rightHostE_program (a : Rho × Mat) (outs cs s' v) (x : Bytes) (o : Out) (st : Sim) :
    rightHostE (S := S) a outs cs s' v (.program x o) st = pure ((), { st with table := write x o st.table }) := rfl

theorem right_fullE {a outs cs s' v} (i : ℕ) (x : Env.Move S.X S.Off) (st : Sim) (hi : st.sessions i ≠ none) :
    Leaves (fun r => r.2.sessions i ≠ none) (rightHostE (S := S) a outs cs s' v x st) := by
  cases x with
  | core m => exact right_full i m st hi
  | program x o => exact hi
theorem right_unreadE {a outs cs s'} (i : Fin S.cap) (v : Fin S.cap → Pair) (b : Pair) (x : Env.Move S.X S.Off) (st : Sim)
    (hi : st.sessions i ≠ none) : rightHostE a outs cs s' (update v i b) x st = rightHostE a outs cs s' v x st := by
  cases x with
  | core m => exact right_unread i v b m st hi
  | program x o => rfl

theorem step_agreeE {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ}
    (hc : ∀ i, Light (cs i)) {s' : Pair} {T : Vec 6 Fq} (x : Env.Move S.X S.Off)
    (g : Setting (exact S W)) (st : Sim) (h : Agree a cs s' T g st) :
    (∃ f, (∀ v, rightHostE a outs cs s' v x st = f) ∧ Along (Agree a cs s' T) (aheadStepE (exact S W) a outs cs x g) f) ∨
      ∃ i : Fin S.cap, ∃ f : Pair → Prg (x.Reply × Sim), (∀ v, rightHostE a outs cs s' v x st = f (v i)) ∧
        (∀ b, Leaves (fun r => r.2.sessions i ≠ none) (f b)) ∧
        Along (Agree a cs s' T) (aheadStepE (exact S W) a outs cs x g) (sample (gauss₂ W.y1 W.y2) >>= f) := by
  cases x with
  | core m => exact step_agree hc m g st h
  | program x o =>
    refine .inl ⟨pure ((), { st with table := write x o st.table }), fun _ => rfl, Along.pure ?_⟩
    exact ⟨h.1, h.2.1, h.2.2.1, congrArg (write x o) h.2.2.2.1, h.2.2.2.2⟩

/-- The tests at the end of the two games. -/
abbrev leftEndE {α : Type} (fin : Env.Test α) (r : α × Setting (exact S W)) : Prg Prop :=
  (fin r.1 r.2.st.t (Env.digests r.2.st.sessions)).via (look r.2.table)
abbrev rightEndE {α : Type} (fin : Env.Test α) (r : α × Sim) : Prg Prop :=
  (fin r.1 (r.2.t.map (·.1)) (Env.digests r.2.sessions)).via (look r.2.table)
theorem digests_agree {a cs s' T} {g : Setting (exact S W)} {st : Sim} (h : Agree a cs s' T g st) :
    Env.digests g.st.sessions = Env.digests st.sessions := funext fun k => by
  unfold Env.digests
  rcases e : g.st.sessions k with _ | e1
  · rw [(h.2.2.2.2 k).1.1 e]
  · rcases e' : st.sessions k with _ | e2
    · exact absurd ((h.2.2.2.2 k).1.2 e') (by simp [e])
    · simp only [Option.map_some, ((h.2.2.2.2 k).2 e1 e2 e e').1]
theorem after_sameE {α : Type} (fin : Env.Test α) {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ}
    (hc : ∀ i, Light (cs i)) {s' : Pair} {T : Vec 6 Fq}
    (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α) {g : Setting (exact S W)} {st : Sim}
    (h : Agree a cs s' T g st) : (p.serve (aheadStepE (exact S W) a outs cs) g >>= leftEndE fin).Same
      (sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v => p.serve (rightHostE a outs cs s' v) st >>= rightEndE fin) :=
  ahead_same (Rel := Agree a cs s' T) (full := fun i st => st.sessions i ≠ none) _ (step_agreeE hc)
    (fun i v b x st => right_unreadE i v b x st) (fun i _ x st => right_fullE i x st)
    (fun out g st h => Prog.Same.of_eq (by
      simp only [leftEndE, rightEndE, h.1, h.2.1, h.2.2.2.1, Option.map_some, digests_agree h])) p h

theorem before_sameE {α : Type} (fin : Env.Test α) {a : Rho × Mat} {outs : ℕ → Out} {cs : ℕ → Fin 256 → ℤ}
    (hc : ∀ i, Light (cs i)) (p : Prog (Env.Move S.X S.Off) Env.Move.Reply α) (tb : Bytes → Option Out) :
    (sample (gauss₂ W.s1 W.s2) >>= fun s =>
      p.serve (aheadStepE (exact S W) a outs cs) ⟨⟨s, none, 0, fun _ => none⟩, tb⟩ >>= leftEndE fin).Same
    (sample (gauss₂ W.s1 W.s2) >>= fun s => sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v =>
      p.serve (rightHostE a outs cs s v) ⟨tb, none, fun _ => none⟩ >>= rightEndE fin) := by
  have swap : ∀ {β : Type} (q : Prg β) (F : β → Pair → Prg Prop) (F' : β → Pair → (Fin S.cap → Pair) → Prg Prop),
      (∀ b, (sample (gauss₂ W.s1 W.s2) >>= F b).Same (sample (gauss₂ W.s1 W.s2) >>= fun s =>
        sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= F' b s)) →
      (sample (gauss₂ W.s1 W.s2) >>= fun s => q >>= fun b => F b s).Same (sample (gauss₂ W.s1 W.s2) >>= fun s =>
        sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v => q >>= fun b => F' b s v) := fun q F F' e =>
    ((Prog.Same.sample_comm _ q fun s b => F b s).trans (Prog.Same.right q e)).trans
      ((Prog.Same.sample_comm _ q fun s b => sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= F' b s).symm.trans
        (Prog.Same.right _ fun s => (Prog.Same.sample_comm _ q fun v b => F' b s v).symm))
  induction p using Prog.induction_do generalizing tb with
  | hp out => exact Prog.Same.right _ fun s => (Prog.Same.sample_const _ _).symm
  | hs β l f ih =>
    simp only [serve_seq, serve_sample, bind_map_left, LawfulMonad.bind_assoc]
    exact swap (sample l) _ _ fun b => ih b tb
  | hc x f ih =>
    simp only [serve_seq, serve_call, LawfulMonad.bind_assoc]
    cases x with
    | program x o => exact ih () (write x o tb)
    | core m =>
    cases m with
    | hash x =>
      refine Prog.Same.trans (Prog.Same.right _ fun s => Prog.Same.of_eq ((LawfulMonad.bind_assoc _ _ _).trans
        (bind_map_left (fun o => (o, (⟨⟨s, none, 0, fun _ => none⟩, tb⟩ : Setting (exact S W)))) (look tb x)
          fun r => (f r.1).serve (aheadStepE (exact S W) a outs cs) r.2 >>= leftEndE fin))) ((swap (look tb x) _ _
            fun b => ih b tb).trans
        (Prog.Same.right _ fun s => Prog.Same.right _ fun v => Prog.Same.of_eq
          (bind_map_left (fun o => (o, (⟨tb, none, fun _ => none⟩ : Sim))) (look tb x)
            fun r => (f r.1).serve (rightHostE a outs cs s v) r.2 >>= rightEndE fin).symm))
    | answer k => exact ih none tb
    | «open» k msg rg o => exact ih none tb
    | key r o =>
      refine Prog.Same.trans (Prog.Same.right _ fun s => after_sameE (W := W) fin hc (s' := rotP r s)
        (T := image a.2 (rotP r s) + o) (f (some (image a.2 (rotP r s) + o)))
        (g := ⟨⟨s, some (image a.2 (rotP r s) + o), r, fun _ => none⟩, tb⟩)
        (st := ⟨tb, some (image a.2 (rotP r s) + o, image a.2 (rotP r s)), fun _ => none⟩)
        ⟨rfl, rfl, rfl, rfl, fun k => ⟨Iff.rfl, fun _ _ c => nomatch c⟩⟩) ?_
      exact (same_rot (W := ⟨0, 0, W.s1, W.s2⟩) r fun s => sample (each S.cap fun _ => gauss₂ W.y1 W.y2) >>= fun v =>
        (f (some (image a.2 s + o))).serve (rightHostE a outs cs s v) ⟨tb, some (image a.2 s + o, image a.2 s), fun _ => none⟩ >>=
          rightEndE fin).symm

theorem keepsE : Keeps := fun S W _ _ _ α fin 𝒜 => by
  refine pr_of_same (Prog.Same.right _ fun a => ?_)
  refine (Prog.Same.sample_comm _ (ahead S) _).trans (seq_same (leaves_ahead S) fun x hx => ?_)
  refine (before_sameE fin hx (𝒜 a) _).trans (Prog.Same.of_eq ?_)
  simp only [source, LawfulMonad.bind_assoc, pure_bind]; rfl
end ShortLived.Env.Steps
