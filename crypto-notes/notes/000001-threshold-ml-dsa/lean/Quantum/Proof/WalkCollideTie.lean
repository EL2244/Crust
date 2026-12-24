import Quantum.Proof.WalkTreeDefs
import Quantum.Proof.BaseMean
import Quantum.Proof.BaseLaw
import Common.OracleGames.Proof.RelayTop
import Common.OracleGames.Proof.Law
import Common.Prog
import Common.Oracle
/-! # The chance in Collide as a mean under the host that keeps the entries of look -/
noncomputable section
open Classical Finset
namespace Common.Walk
open Quantum Compressed
open scoped ENNReal
variable {X V A α : Type} {Y : X → Type} {S : Regs}

/-- The program with the bit of each call dropped. -/
def untag {G β : Type} {RG : G → Type} : Prog (G × Bool) (fun g => RG g.1) β → Prog G RG β
  | .ret a => .ret a
  | .draw p k => .draw p fun c => untag (k c)
  | .ask g k => .ask g.1 fun r => untag (k r)
theorem untag_tag_bind {G β γ : Type} {RG : G → Type} (b : Bool) (t : Prog G RG β)
    (f : β → Prog (G × Bool) (fun g => RG g.1) γ) : untag ((tag b t).bind f) = t.bind fun r => untag (f r) := by
  induction t with
  | ret a => rfl
  | draw p k ih => exact congrArg (Prog.draw p) (funext ih)
  | ask g k ih => exact congrArg (Prog.ask g) (funext ih)
theorem untag_marked {Q G : Type} {R : Q → Type} {RG : G → Type} (W : Relay R RG) (o : Q → Bool) (p : Prog Q R α) :
    untag ((W.marked o).run p) = W.run p := by
  have all : ∀ (s : W.σ) (T : Side W.V), untag ((W.marked o).go p s T) = W.go p s T := by
    induction p with
    | ret a => exact fun _ _ => rfl
    | draw p k ih => exact fun s T => congrArg (Prog.draw p) (funext fun b => ih b s T)
    | ask x k ih =>
      intro s T
      have e := down_marked W o x s T
      show untag ((Common.down W.ν ((W.marked o).answer x s) T).bind _) = _
      rw [e]
      exact (untag_tag_bind (!o x) (Common.down W.ν (W.answer x s) T) fun r => (W.marked o).go (k r.1.1) r.1.2 r.2).trans
        (congrArg (Prog.bind _) (funext fun r => ih r.1.1 r.1.2 r.2))
  rw [Relay.run_eq, Relay.run_eq]
  exact all _ _
/-- Two entries at unequal points have equal marks. -/
def Meet {T : Type} (f : (x : X) → Y x → T) (D : Set ((x : X) × Y x)) : Prop :=
  ∃ a ∈ D, ∃ b ∈ D, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2
def isLook : Probe X → Bool | .look _ => true | .ask _ => false
theorem seen_some (μ : (x : X) → PMF (Y x)) (c : Bit X) (T : (x : X) → Option (Y x)) (D) {v} (h : T c.1.point = some v) :
    seen μ c (T, D) = PMF.pure (v, T, if isLook c.1 then insert ⟨c.1.point, v⟩ D else D) := by
  unfold seen
  simp only [h, Option.elim_some, PMF.pure_map]
  rw [← h, Function.update_eq_self]
  rcases c with ⟨_ | _, _⟩ <;> rfl
theorem seen_none (μ : (x : X) → PMF (Y x)) (c : Bit X) (T : (x : X) → Option (Y x)) (D) (h : T c.1.point = none) :
    seen μ c (T, D) = (μ c.1.point).map fun y => (y, Function.update T c.1.point (some y),
      if isLook c.1 then insert ⟨c.1.point, y⟩ D else D) := by
  unfold seen
  simp only [h, Option.elim_none]
  rcases c with ⟨_ | _, _⟩ <;> rfl
theorem list_step (c : Probe X) (y : Y c.point) (l : List ((x : X) × Y x)) :
    {a | a ∈ (if isLook c then ⟨c.point, y⟩ :: l else l)} =
      if isLook c then insert ⟨c.point, y⟩ {a | a ∈ l} else {a | a ∈ l} := by
  cases c
  · rfl
  · ext a; simp [isLook]
theorem collide_tie {T : Type} (μ : (x : X) → PMF (Y x)) (f : (x : X) → Y x → T) (p : Prog (Bit X) (Bit.Reply Y) α)
    (tab : (x : X) → Option (Y x)) (l : List ((x : X) × Y x)) :
    lazy μ ((((fun _ => ()) <$> untag (RG := fun c : Probe X => Y c.point) p).serve Collide.answer l).bind fun r =>
      pure (decide (∃ a ∈ r.2, ∃ b ∈ r.2, a.1 ≠ b.1 ∧ f a.1 a.2 = f b.1 b.2))) tab true =
    Quantum.mean (seen μ) p (tab, {a | a ∈ l}) fun a => if Meet f a.2.2 then 1 else 0 := by
  induction p generalizing tab l with
  | ret a =>
    rw [mean_ret]
    show PMF.pure (decide _) true = _
    rw [PMF.pure_apply]
    simp only [Meet, Set.mem_ofPred_eq, eq_comm (a := true), decide_eq_true_eq]
    congr
  | draw q k ih =>
    rw [mean_draw]
    show (q.bind fun b => lazy μ _ tab) true = _
    rw [PMF.bind_apply]
    exact tsum_congr fun b => congrArg _ (ih b tab l)
  | ask c k ih =>
    rw [mean_ask]
    have e (g : Unit × List ((x : X) × Y x) → Prog X Y Bool) :
        (((fun _ => ()) <$> untag (RG := fun c : Probe X => Y c.point) (.ask c k)).serve Collide.answer l).bind g =
        .ask c.1.point fun y => (((fun _ => ()) <$> untag (RG := fun c : Probe X => Y c.point) (k y)).serve
          Collide.answer (if isLook c.1 then ⟨c.1.point, y⟩ :: l else l)).bind g := by
      rcases c with ⟨_ | _, _⟩ <;> rfl
    rw [e]
    cases h : tab c.1.point with
    | some v =>
      rw [lazy_ask_some _ h, seen_some μ c tab _ h, tsum_pure_mul', ih, list_step]
    | none =>
      rw [lazy_ask_none _ h, seen_none μ c tab _ h, PMF.map, tsum_bind_mul', PMF.bind_apply]
      refine tsum_congr fun y => congrArg _ ?_
      rw [Function.comp, tsum_pure_mul', ih, list_step]
/-- The chance in Collide is the mean over w of looked for the marked relay. -/
theorem collide_looked {Q W T : Type} {R : Q → Type} (ω : PMF W) (μ : (x : X) → PMF (Y x)) (f : W → (x : X) → Y x → T)
    (H : W → Relay R fun c : Probe X => Y c.point) (o : Q → Bool) (p : Prog Q R α) :
    Collide.chance ω μ f (fun w => (fun _ => ()) <$> (H w).run p) =
      (∑' w, ω w * looked μ (Meet (f w)) (((H w).marked o).run p)).toReal := by
  unfold Collide.chance
  congr 1
  show (ω.bind fun w => lazy μ _ _) true = _
  rw [PMF.bind_apply]
  refine tsum_congr fun w => congrArg _ ?_
  have := collide_tie μ (f w) (((H w).marked o).run p) (fun _ => none) []
  rw [untag_marked] at this
  have e : {a : (x : X) × Y x | a ∈ ([] : List ((x : X) × Y x))} = ∅ := by ext a; simp
  rw [e] at this
  exact this
end Common.Walk
