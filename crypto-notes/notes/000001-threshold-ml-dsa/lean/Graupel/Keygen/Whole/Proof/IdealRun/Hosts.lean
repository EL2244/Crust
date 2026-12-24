import Graupel.Keygen.Whole.Proof.Step
import Graupel.Keygen.Whole.Proof.IdealRun.Plant
/-! # Key generation: the answers of the reduction under the ideal game, as code on the oracles -/
noncomputable section
namespace Graupel.Keygen.Whole.Bridge
open Classical Finset Function Common Common.Threshold
open Graupel.Release (Entry)
open _root_.Graupel.Keygen.Whole.Order

variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {E : Evaluator} {F : Primitives E}

/-! ## A step does not read the stored keys -/
def rekey (s : Run) (K : Party × Party → Key) : Run := { s with keys := K }
theorem note_rekey (s : Run) (K) (i : Party) (x : Reply) : (rekey s K).note i x = rekey (s.note i x) K := by cases x <;> rfl
/-- The message and the state after a step. -/
def trim (y : Option (Message ⊕ Secrets) × Run) : Option Message × Run := (y.1.bind Sum.getLeft?, y.2)
theorem step_rekey (s : Run) (K) (i : Party) (x : Reply) : trim <$> (rekey s K).step T N C loads i x =
    (fun y => (y.1.bind Sum.getLeft?, rekey y.2 K)) <$> s.step T N C loads i x := by
  rcases h : (s.view i).take (s.round i) x with _ | p
  · rw [step_none h, step_none (s := rekey s K) h]; rfl
  rw [step_some h, step_some (s := rekey s K) h, _root_.map_bind, _root_.map_bind]
  refine congrArg _ (funext fun v => ?_)
  have e : (rekey s K).Passes T N C loads i ((rekey s K).view i) v ((rekey s K).round i) =
      s.Passes T N C loads i (s.view i) v (s.round i) := rfl
  have e' : (rekey s K).round = s.round := rfl
  unfold after
  rw [e, e', note_rekey]
  split_ifs <;> rfl

/-! ## The reduction and the ideal game as one host -/
variable (T N C loads F) in
def both (x : Call T N F ⊕ Names) (u : (Kit × Bool × Run) × Under T N F) :
    Code (Tamper.Named (Call.Ans T N F) Names x × (Kit × Bool × Run) × Under T N F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((toIdeal T N C loads F).host x u.1).serve (below T N C F) u.2
variable (K : Kit) (b : Bool) (s : Run) (u : Under T N F)
theorem both_name (σ : Names) : both T N C loads F (.inr σ) ((K, b, s), u) = pure ((), (K, true, if b then s else
    { s with held := handed N C σ (K.lead.whole K.pub.coin K.others), round := fun _ => 22 }), u) := rfl
theorem both_closed {x : Move (scheme F T N)} (h : ¬ Open T N F s x) :
    both T N C loads F (.inl (.inl x)) ((K, b, s), u) = pure (Tamper.refusal F T N x, (K, b, s), u) := by
  simp only [both, toIdeal, if_neg h]; rfl
theorem both_open {x : Move (scheme F T N)} (h : Open T N F s x) : both T N C loads F (.inl (.inl x)) ((K, b, s), u) =
    (fun r => (r.1, (K, b, s), r.2)) <$> below T N C F (.inl (.inl (.inl x))) u := by
  simp only [both, toIdeal, if_pos h, serve_map, serve_call, Functor.map_map]
theorem both_stream (z : Stream) : both T N C loads F (.inl (.inr (.inl z))) ((K, b, s), u) =
    (·, (K, b, s), u) <$> plant K.pub (.inr z) := by
  simp only [both, toIdeal, serve_map, Functor.map_map]
  exact (congrArg _ (below_relay K.pub T N C F (.inr z) u)).trans (Functor.map_map ..)
theorem both_other {i : Party} (h : i ∉ honest N C) (x : Reply) :
    both T N C loads F (.inl (.inr (.inr (i, x)))) ((K, b, s), u) = pure (none, (K, b, s), u) := by
  simp only [both, toIdeal, if_pos h]; rfl
/-- The state of the ideal game after a step of party i from s to s'. -/
def afterStep (i : Party) (s' : Run) : Under T N F :=
  if s.stored.isNone ∧ s'.stored.isSome then let d := K.change T N C s' (s.view i)
    (true, (true, d.moved u.2.1.2.1, d.config F T N C u.2.1.2.1 u.2.1.2.2), u.2.2)
  else u
theorem both_step {i : Party} (h : i ∈ honest N C) (x : Reply) (hu : s.stored.isNone → u.1 = true ∧ u.2.1.1 = false) :
    both T N C loads F (.inl (.inr (.inr (i, x)))) ((K, b, s), u) =
      (fun y => (y.1, (K, b, y.2), afterStep (C := C) K s u i y.2)) <$> (trim <$> s.step T N C loads i x).via (plant K.pub) := by
  simp only [both, toIdeal, if_neg (not_not.2 h), serve_seq, below_via, via_map, Functor.map_map, bind_map_left, _root_.map_bind]
  rw [← bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  unfold afterStep trim
  split_ifs with c
  · obtain ⟨_, ⟨_, k, g⟩, l⟩ := u
    obtain ⟨rfl, rfl⟩ := hu c.1
    rw [serve_seq, serve_call, below_change]; rfl
  · rfl

/-! ## The answers on the left -/
variable {w : Held} {lift : Party → RQ} (n : Option Names) (g : Config (scheme F T N)) (l : List Entry)
theorem fixed_closed {x : Move (scheme F T N)} (h : ¬ Open T N F s x) :
    fixed T N C loads F w lift (.inl (.inl x)) (n, s, g, l) = pure (Tamper.refusal F T N x, n, s, g, l) := by
  rw [fixed_move]; simp only [host, if_neg h]; rfl
theorem fixed_open {x : Move (scheme F T N)} (h : Open T N F s x) : fixed T N C loads F w lift (.inl (.inl x)) (n, s, g, l) =
    (fun r => (r.1, n, s, r.2, entries T N F g x r.1 ++ l)) <$> onOracle ((model F T N).answer x g) := by
  rw [fixed_move]; simp only [host, if_pos h]; exact Functor.map_map _ _ (onOracle ((model F T N).answer x g))
theorem fixed_call (z : Stream) : fixed T N C loads F w lift (.inl (.inr (.inl z))) (n, s, g, l) =
    (·, n, s, g, l) <$> (call (Sum.inr z) : Code _) := rfl
/-- The state of signing after party i stores p. -/
def stores (lift : Party → RQ) (g : Config (scheme F T N)) (i : Party) (p : Secrets) : Config (scheme F T N) :=
  ⟨{ g.log with pub := p.table }, update g.state i ⟨{ p with share := p.share + lift i }, fun _ => .idle, fun _ => none⟩, ()⟩
theorem stores_self (i : Party) (p : Secrets) :
    (stores lift g i p).state i = ⟨{ p with share := p.share + lift i }, fun _ => .idle, fun _ => none⟩ := update_self ..
theorem stores_other {i j : Party} (h : j ≠ i) (p : Secrets) : (stores lift g i p).state j = g.state j := update_of_ne h ..
theorem fixed_honest {i : Party} (h : i ∈ honest N C) (x : Reply) :
    fixed T N C loads F w lift (.inl (.inr (.inr (i, x)))) (n, s, g, l) = (fun y => (y.1.bind Sum.getLeft?, n, { y.2 with held := 0 },
      (y.1.bind Sum.getRight?).elim g (stores lift g i), l)) <$> (s.holding N C n w).step T N C loads i x := by
  rw [fixed_step, if_neg (not_not.2 h)]; rfl
/-- The record reads the state of the party that moves, and no key. -/
theorem entries_eq (k : Keys) {g' : Config (scheme F T N)} {i : Party} (h : g'.state i = g.state i) (run x r) :
    Tamper.Release.entries F T N (fun _ _ _ _ _ => True) k g' (.step i run x) r = entries T N F g (.step i run x) r := by
  show Tamper.Release.entries F T N Tamper.Release.Answered k g' _ r = Tamper.Release.entries F T N _ _ g _ r
  rcases x with x | x
  · rfl
  rcases r with _ | ⟨o, _⟩
  · cases x <;> rfl
  cases x <;> cases o <;> first | rfl | (simp only [Tamper.Release.entries, h]; rfl)
theorem goal_eq {g' : Config (scheme F T N)} (h : g'.log = g.log) (f) :
    Graupel.Release.goal F T N l f g' = Graupel.Release.goal F T N l f g := by
  simp only [Graupel.Release.goal, Model.forged, h]
end Graupel.Keygen.Whole.Bridge
