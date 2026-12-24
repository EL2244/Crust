import Refine.GyreHelpedBatch.Proof.Play.Under
import Refine.GyreHelpedBatch.Proof.Play.JoinCalls
import Refine.GyreHelped.Proof.GameSim
/-! # Pairs in place of pads, and the seed drawn first -/
noncomputable section
namespace Refine.GyreHelpedBatch.Play
open Aeneas Aeneas.Std Result Rust Classical Finset Function Common _root_.GyreHelped _root_.GyreHelped.Engine
open Refine.GyreHelped hiding State Ask Log Links game Carries Unforgeable Forger Request Name Stage
open gyre_helped hiding Ext
open gyre_helped.wire (Abort)
open List (ofFn)
variable {c : Scene} (O : Oracles) (key : Keys c)

/-- A table of the model's oracles. -/
abbrev Cooked (c : Scene) := (x : Oracle c.p lock) → Option x.Reply
/-- The model's table is the other one, read through `cook`. -/
def Cooks (T : Tab c) (U : Cooked c) : Prop := ∀ x, U x = (T x).map (cook x)
variable {α β : Type}
abbrev keepRaw : (x : W.Q ⊕ Oracle c.p lock) → Tab c → Pg (Two W.R Raw x × Tab c) := keeps (Z := W.Q) (V := W.R) Raw.law
abbrev keepCooked : (x : W.Q ⊕ Oracle c.p lock) → Cooked c → Pg (Two W.R Oracle.Reply x × Cooked c) :=
  keeps (Z := W.Q) (V := W.R) Oracle.law
def raws (p : Host c α) (T : Tab c) : Pg (α × Tab c) := (p.via lift).serve keepRaw T
def cooked (p : Host c α) (U : Cooked c) : Pg (α × Cooked c) := p.serve keepCooked U

theorem sums_law {Γ : Type} [AddCommGroup Γ] [Fintype Γ] (P : Finset (Fin c.N)) :
    (unif (Pairs c.N Γ)).map (sums P) = Layer.fill P 0 := by
  rcases P.eq_empty_or_nonempty with rfl | hP
  · have e : (sums ∅ : Pairs c.N Γ → Fin c.N → Γ) = const _ 0 := by funext u j; simp [sums]
    rw [e, PMF.map_const, Layer.fill]
    refine (PMF.map_const _ _).symm.trans (congrArg (PMF.map · _) ?_)
    funext u j; simp
  · exact padsOf_law hP
theorem cook_law (x : Oracle c.p lock) : (Raw.law x).map (cook x) = Oracle.law x := by
  cases x
  · exact PMF.map_id _
  · exact PMF.map_id _
  · exact PMF.map_id _
  all_goals exact sums_law _

theorem Sim.weaken {R R' : α → β → Prop} {p : Pg α} {q : Pg β} (h : Sim R p q) (i : ∀ a b, R a b → R' a b) : Sim R' p q :=
  Coupled.mono h i le_rfl le_rfl
theorem Sim.law_right {R : α → β → Prop} {p : Pg α} {q q' : Pg β} (e : Env.closed.law q = Env.closed.law q') (h : Sim R p q') :
    Sim R p q := by unfold Sim at *; rwa [e]

/-- A run on pairs and a run on pads give the same result, which the larger table explains. -/
theorem sim_cook (p : Host c α) {T : Tab c} {U : Cooked c} (h : Cooks T U) :
    Sim (fun r r' => r.1 = r'.1 ∧ Cooks r.2 r'.2 ∧ T.Le r.2 ∧ Under r.2 p r.1) (raws p T) (cooked p U) := by
  induction p generalizing T U with
  | ret a => exact .pure ⟨rfl, h, fun _ _ e => e, rfl⟩
  | draw l k ih => exact Sim.same (sample l) fun b => Sim.weaken (ih b h) fun _ _ r => ⟨r.1, r.2.1, r.2.2.1, b, r.2.2.2⟩
  | ask x k ih =>
    rcases x with y | x
    · exact y.elim
    have l : raws (.ask (.inr x) k) T = keepRaw (.inr x) T >>= fun r => raws (k (cook x r.1)) r.2 := rfl
    have r : cooked (.ask (.inr x) k) U = keepCooked (.inr x) U >>= fun r => cooked (k r.1) r.2 := rfl
    rw [l, r]
    have hx := h x
    cases e : T x with
    | some v =>
      rw [e] at hx
      simp only [keepRaw, keepCooked, keeps, e, hx, Option.map_some, pure_bind]
      exact Sim.weaken (ih _ h) fun _ _ r => ⟨r.1, r.2.1, r.2.2.1, v, r.2.2.1 _ _ e, r.2.2.2⟩
    | none =>
      rw [e] at hx
      simp only [keepRaw, keepCooked, keeps, e, hx, Option.map_none, bind_map_left]
      rw [← cook_law x]
      refine (Sim.image _ _).bind ?_
      rintro v _ rfl
      have le : T.Le (update T x (some v)) := fun z u ez => by
        rw [update_of_ne]; exacts [ez, fun t => by subst t; rw [e] at ez; cases ez]
      refine Sim.weaken (ih _ fun z => ?_) fun _ _ r =>
        ⟨r.1, r.2.1, fun z u ez => r.2.2.1 _ _ (le _ _ ez), v, r.2.2.1 _ _ (by simp), r.2.2.2⟩
      by_cases t : z = x
      · subst t; simp
      · dsimp only; rw [update_of_ne t, update_of_ne t]; exact h z

variable (ω : Table c.p lock)
/-- The model's host. -/
abbrev model := answer (Q := W.Q) (R := W.R) H GyreHelped.expand slots ω
theorem answerAt_eq (g : F11) (mv : Move c.p lock) (h : third mv = false) (s) : answerAt g ω mv s = model ω mv s := by
  cases mv <;> first | rfl | cases h
theorem serve_eq (g : F11) {p : Moves c α} (h : p.Calls third 0) (s) : p.serve (answerAt g ω) s = p.serve (model ω) s := by
  induction p generalizing s with
  | ret a => rfl
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b) s)
  | ask x k ih =>
    have hx : third x = false := by have := h.1; cases e : third x; rfl; rw [e] at this; cases this
    show (answerAt g ω x s).bind _ = (model ω x s).bind _
    rw [answerAt_eq ω g x hx]
    exact congrArg _ (funext fun r => ih r.1 ((h.2 r.1).mono (Nat.sub_le _ _)) r.2)
/-- Round 3 draws its seed at the start of the one branch that reads it. -/
theorem third_cases (a j psi psi' s) : (∀ g, answerAt g ω (.round3 a j psi psi') s = model ω (.round3 a j psi psi') s) ∨
    model ω (.round3 a j psi psi') s = sample (unif F11) >>= fun g => answerAt g ω (.round3 a j psi psi') s := by
  simp only [answerAt, model, answer, answerWith]
  generalize s.took a j = t1
  generalize a.pub = t2
  generalize s.msg1 a j = t3
  generalize s.e2 a j = t4
  generalize holderKey GyreHelped.expand slots ω s j a.1.rid.run = t5
  rcases t1 with _ | _ <;> rcases t2 with _ | ⟨_ | _, d⟩ <;> rcases t3 with _ | _ <;> rcases t4 with _ | _ <;>
    rcases t5 with _ | ⟨sk, rho, t⟩ <;> first | exact .inl fun _ => rfl | skip
  simp only [digest, pure_bind]
  split
  · split
    · exact .inr rfl
    · exact .inl fun _ => rfl
  · exact .inl fun _ => rfl
theorem cooked_seq (p : Host c α) (f : α → Host c β) (U) : cooked (p >>= f) U = cooked p U >>= fun r => cooked (f r.1) r.2 :=
  serve_seq ..
/-- The seed may be drawn first. -/
theorem seed_first {p : Moves c α} (h : p.Calls third 1) (s) (U : Cooked c) :
    (unif F11).bind (fun g => Env.closed.law (cooked (p.serve (answerAt g ω) s) U)) = Env.closed.law (cooked (p.serve (model ω) s) U) := by
  induction p generalizing s U with
  | ret a =>
    have e (f : (x : Move c.p lock) → Rec c → Host c (x.Reply × Rec c)) : cooked ((Prog.ret a).serve f s) U = pure ((a, s), U) := rfl
    simp only [e, PMF.bind_const]
  | draw l k ih =>
    have e (f : (x : Move c.p lock) → Rec c → Host c (x.Reply × Rec c)) : Env.closed.law (cooked ((Prog.draw l k).serve f s) U) =
        l.bind fun b => Env.closed.law (cooked ((k b).serve f s) U) := Env.law_sample_seq ..
    simp only [e]
    rw [PMF.bind_comm]
    exact congrArg _ (funext fun b => ih b (h b) s U)
  | ask x k ih =>
    have e (f : (x : Move c.p lock) → Rec c → Host c (x.Reply × Rec c)) : Env.closed.law (cooked ((Prog.ask x k).serve f s) U) =
        (Env.closed.law (cooked (f x s) U)).bind fun r => Env.closed.law (cooked ((k r.1.1).serve f r.1.2) r.2) :=
      (congrArg _ (cooked_seq (f x s) _ U)).trans (law_seq ..)
    simp only [e]
    cases hx : third x
    swap
    · have rest (r) : (k r).Calls third 0 := by have := h.2 r; rwa [hx] at this
      simp only [serve_eq ω _ (rest _)]
      rw [← PMF.bind_bind]
      congr 1
      cases x <;> first | cases hx | skip
      rcases third_cases ω _ _ _ _ s with t | t
      · exact (congrArg _ (funext fun g => congrArg (fun q => Env.closed.law (cooked q U)) (t g))).trans (PMF.bind_const _ _)
      · rw [t]; exact (Env.law_sample_seq ..).symm
    · simp only [answerAt_eq ω _ x hx]
      rw [PMF.bind_comm]
      exact congrArg _ (funext fun r => ih _ ((h.2 _).mono (Nat.sub_le _ _)) _ _)
end Refine.GyreHelpedBatch.Play
