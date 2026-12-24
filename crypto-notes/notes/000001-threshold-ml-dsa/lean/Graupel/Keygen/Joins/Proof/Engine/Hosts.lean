import Graupel.Keygen.Joins.Proof.Engine.Step
import Graupel.Keygen.Whole.Proof.IdealRun
/-! # Key generation before any later game: the answers of the reduction under the ideal game, as code on the oracles -/
noncomputable section
namespace Graupel.Keygen.Whole.Joins.Bridge
open Classical Finset Function Common
open _root_.Graupel.Keygen.Joins (After Naming Formed inside)
open _root_.Graupel.Keygen.Whole.Order _root_.Graupel.Keygen.Whole.Bridge
variable {T N : ℕ} {C : Finset Party} {loads : Table → Prop} {D α : Type} {F : After D α} {K : Party × Party → Key}

/-! ## The calls of the reduction -/
variable (F) in
/-- The state of the ideal game. -/
abbrev Under := Keygen.Joins.Ideal.Stage D × F.S
/-- This state after a change, and after a store. -/
def nameIt (d : Naming D) : Under F → Under F | (.naming κ, g) => (.storing κ d ∅, g) | u => u
variable (T N C K) in
def storeIt (i : Party) : Under F → Under F
  | (.storing κ d S, g) => if i ∈ honest N C ∧ i ∉ S then (.storing κ d (insert i S), F.store (d.stored T N C κ K i) g) else (.storing κ d S, g)
  | u => u
theorem below_name (d : Naming D) (u : Under F) : below T N C F K (.inl (.name d)) u = pure ((), nameIt d u) := by
  obtain ⟨_ | _ | _, g⟩ := u <;> rfl
theorem below_store (i : Party) (u : Under F) : below T N C F K (.inl (.store i)) u = pure ((), storeIt T N C K i u) := by
  obtain ⟨_ | _ | _, g⟩ := u <;> rfl
theorem below_later (x : F.Q) (u : Under F) :
    below T N C F K (.inl (.later x)) u = (fun r => (r.1, u.1, r.2)) <$> onOracle (F.answer x u.2) := onOracle_map ..
theorem below_relay (P : Public) (z : Oracle ⊕ Stream) (u : Under F) :
    (relay F P z).serve (below T N C F K) u = (·, u) <$> plant P z := by
  rcases z with z | ω | ω | ω
  · rw [relay, tell, serve_call]; rfl
  all_goals
    rw [relay, plant]
    split_ifs
    · rfl
    · rw [serve_call]; rfl
theorem below_via {β : Type} (P : Public) (p : Code β) (u : Under F) :
    (p.via (relay F P)).serve (below T N C F K) u = (·, u) <$> p.via (plant P) := by
  rw [serve_via, ← serve_still]
  exact congrArg (Prog.serve · p u) (funext₂ (below_relay P))

/-! ## A step does not read the stored keys -/
/-- The message, whether the party stores, and the state after a step. -/
def trim (y : Option (Message ⊕ Secrets) × Run) : Option Message × Bool × Run :=
  (y.1.bind Sum.getLeft?, (y.1.bind Sum.getRight?).isSome, y.2)
theorem step_rekey (s : Run) (K) (i : Party) (x : Reply) : trim <$> (rekey s K).step T N C loads i x =
    (fun y => (y.1.bind Sum.getLeft?, (y.1.bind Sum.getRight?).isSome, rekey y.2 K)) <$> s.step T N C loads i x := by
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
variable (T N C loads F K) in
def both (x : Call F ⊕ Names) (u : (Kit × Bool × Run) × Under F) :
    Code (Tamper.Named (Call.Ans F) Names x × (Kit × Bool × Run) × Under F) :=
  (fun r => (r.1.1, r.1.2, r.2)) <$> ((toIdeal T N C loads F).host x u.1).serve (below T N C F K) u.2
variable (k : Kit) (b : Bool) (s : Run) (u : Under F)
theorem both_name (σ : Names) : both T N C loads F K (.inr σ) ((k, b, s), u) = pure ((), (k, true, if b then s else
    { s with held := handed N C σ (k.lead.whole k.pub.coin k.others), round := fun _ => 22 }), u) := rfl
theorem both_later (x : F.Q) : both T N C loads F K (.inl (.inl x)) ((k, b, s), u) =
    (fun r => (r.1, (k, b, s), u.1, r.2)) <$> onOracle (F.answer x u.2) := by
  simp only [both, toIdeal, tell, serve_map, serve_call, Functor.map_map]
  exact (congrArg _ (below_later x u)).trans (Functor.map_map ..)
theorem both_stream (z : Oracle ⊕ Stream) : both T N C loads F K (.inl (.inr (.inl z))) ((k, b, s), u) =
    (·, (k, b, s), u) <$> plant k.pub z := by
  simp only [both, toIdeal, serve_map, Functor.map_map]
  exact (congrArg _ (below_relay k.pub z u)).trans (Functor.map_map ..)
theorem both_other {i : Party} (h : i ∉ honest N C) (x : Reply) (d : D) :
    both T N C loads F K (.inl (.inr (.inr (i, x, d)))) ((k, b, s), u) = pure (none, (k, b, s), u) := by
  simp only [both, toIdeal, if_pos h]; rfl
variable (T N C K) in
/-- The state of the ideal game after a step of party i from s to s', where c says whether the party stores. -/
def afterStep (i : Party) (d : D) (c : Bool) (s' : Run) : Under F :=
  let u := if s.stored.isNone ∧ s'.stored.isSome then nameIt (naming T N C k s' (s.view i) d) u else u
  if c then storeIt T N C K i u else u
theorem both_step {i : Party} (h : i ∈ honest N C) (x : Reply) (d : D) :
    both T N C loads F K (.inl (.inr (.inr (i, x, d)))) ((k, b, s), u) =
      (fun y => (y.1, (k, b, y.2.2), afterStep T N C K k s u i d y.2.1 y.2.2)) <$>
        (trim <$> s.step T N C loads i x).via (plant k.pub) := by
  simp only [both, toIdeal, if_neg (not_not.2 h), serve_seq, below_via, via_map, Functor.map_map, bind_map_left, _root_.map_bind]
  rw [← bind_pure_comp]
  refine congrArg _ (funext fun y => ?_)
  unfold afterStep trim
  dsimp only
  split_ifs <;> first | (simp only [tell, serve_seq, serve_call, below_name, below_store, pure_bind]; rfl) | rfl

/-! ## The answers on the left -/
variable {w : Held} {lift : Party → RQ} (n : Option Names) (g : Rest F)
theorem fixed_later (x : F.Q) : fixed T N C loads F w lift (.inl (.inl x)) (n, s, g) =
    (fun r => (r.1, n, s, g.1, g.2.1, r.2)) <$> onOracle (F.answer x g.2.2) :=
  Functor.map_map _ _ (onOracle (F.answer x g.2.2))
theorem fixed_call (z : Oracle ⊕ Stream) : fixed T N C loads F w lift (.inl (.inr (.inl z))) (n, s, g) =
    (·, n, s, g) <$> (call z : Code _) := rfl
theorem fixed_honest {i : Party} (h : i ∈ honest N C) (x : Reply) (d : D) :
    fixed T N C loads F w lift (.inl (.inr (.inr (i, x, d)))) (n, s, g) = (fun y => (y.1.bind Sum.getLeft?, n, { y.2 with held := 0 },
      raisedNote T N C F (lift i) i (s.round i) d y g)) <$> (s.holding N C n w).step T N C loads i x := by
  rw [fixed_step, if_neg (not_not.2 h)]
end Graupel.Keygen.Whole.Joins.Bridge
