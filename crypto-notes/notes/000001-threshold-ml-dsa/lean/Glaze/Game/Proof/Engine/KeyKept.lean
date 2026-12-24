import Glaze.Game.Statement.EngineWire
import Common.Tools.Law
/-! # The key in the log stays through the game on real messages -/
noncomputable section
namespace Glaze.Game.OnWire.Kept
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical OnEngine

section
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α}
theorem any (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ih
theorem seq {S : β → Prop} {f : α → Prog Q R β} (h : Leaves P p) (hf : ∀ a, P a → Leaves S (f a)) : Leaves S (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem routed (g : (x : Q) → Prog Q' R' (R x)) (h : Leaves P p) : Leaves P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact seq (any (g x)) fun r _ => ih r (h r)
theorem served (g : (x : Q) → σ → Prog Q' R' (R x × σ)) (h : Leaves P p) (s) : Leaves (P ·.1) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask x k ih => exact seq (any (g x s)) fun r _ => ih r.1 (h r.1) r.2
theorem held {g : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (h : ∀ x s, I s → Leaves (I ·.2) (g x s)) (p : Prog Q R α) {s} (hs : I s) :
    Leaves (I ·.2) (p.serve g s) := by
  induction p generalizing s with
  | ret a => exact hs
  | draw l k ih => exact fun b => ih b hs
  | ask x k ih => exact seq (h x s hs) fun r hr => ih r.1 hr
theorem either {c : Prop} {i : Decidable c} {p' : Prog Q R α} (h : Leaves P p) (h' : Leaves P p') : Leaves P (@ite _ c i p p') := by
  cases i <;> assumption
theorem mapped {S : β → Prop} {f : α → β} (h : Leaves (fun a => S (f a)) p) : Leaves S (f <$> p) := seq h fun _ h => h
theorem never (E : Env Q R) {p : Prog Q R Prop} (h : Leaves Not p) : E.Pr p = 0 := by
  refine (ENNReal.toReal_eq_zero_iff _).2 (.inl ((PMF.apply_eq_zero_iff ..).2 fun m => ?_))
  obtain ⟨s, -, m⟩ := (PMF.mem_support_bind_iff ..).1 m
  obtain ⟨r, hr, e⟩ := (PMF.mem_support_map_iff ..).1 m
  exact lawWith_leaves h s r hr (e ▸ trivial)
end

section
variable {G : Moulin.Engine.Setup} {α : Type}
attribute [local irreducible] openGame MoulinUnaided.EngineWire.toPrf in
theorem chance_zero {F : Moulin.Engine.Face G} {Φ : MoulinUnaided.EngineWire.Suite G} {ρ} {K : Moulin.Engine.After F α} {A : MoulinUnaided.EngineWire.Attacker F Φ α}
    (h : Leaves Not (MoulinUnaided.EngineWire.toPrf K (openGame ρ K A))) : chance ρ K A = 0 := never _ (mapped (served _ h _))
attribute [local irreducible] MoulinUnaided.EngineWire.constants wired in
/-- A property of the later game's state that its steps keep and that bars a win. -/
theorem barred {F : Moulin.Engine.Face G} {Φ : MoulinUnaided.EngineWire.Suite G} (ρ) (K : Moulin.Engine.After F α) (I : K.σ → Prop)
    (init : Leaves (I ·.2) K.init) (answer : ∀ x w, I w → Leaves (I ·.2) (K.answer x w)) (enter : ∀ v e w, I w → Leaves (I ·.2) (K.enter v e w))
    (last : ∀ a w, I w → Leaves (· = false) (K.last a w)) (A : MoulinUnaided.EngineWire.Attacker F Φ α) : chance ρ K A = 0 := by
  have around (x w) (h : I w) : Leaves (I ·.2) (K.around x w) := by
    cases x
    exacts [answer _ _ h, fun _ => h, enter _ _ _ h]
  have below (s x z) (hz : I z.1.2) : Leaves (fun r => I r.2.1.2) (MoulinUnaided.EngineWire.below (Γ := Φ) ρ s K x z) := by
    rcases x with x | x
    exacts [mapped (routed _ (held around _ hz)), seq (any _) fun _ _ => by exact hz]
  refine chance_zero (routed _ (seq (any _) fun s _ => seq (routed _ init) fun y hy => seq (held (I := fun z => I z.1.2) (below s) _ hy) fun r hr => ?_))
  exact seq (routed _ (last _ _ hr)) fun b hb => by subst hb; exact Bool.false_ne_true
variable (K : MoulinUnaided.Engine.Rest G α) (lay) {I : K.σ → Prop} (answer : ∀ x w, I w → Leaves (I ·.2) (K.answer x w)) (enter : ∀ v e w, I w → Leaves (I ·.2) (K.enter v e w))
include enter in
theorem handed (v e w) (h : I w.1) : Leaves (I ·.2.1) (K.handOver v e w) := either (mapped (enter _ _ _ h)) h
include answer enter in
theorem asked (x w) (h : I w.1) : Leaves (I ·.2.1) (K.functionality lay x w) := by
  rcases x with x | ⟨_ | v, _ | _⟩
  exacts [mapped (answer _ _ h), either (fun _ => h) h, h, h, either (fun _ => handed K enter _ _ _ h) h]
end
variable {Γ : Setting} {P : Above Γ} (M : Model P.scheme) (C R) (k : (types Γ).Pub → Prop)
theorem enter (v e w) (h : k w.log.pub) : Leaves (k ·.2.log.pub) ((rest C R M).enter v e w) := by
  show k (store ..).log.pub
  unfold store; split <;> exact h
theorem answer (x w) (h : k w.log.pub) : Leaves (k ·.2.log.pub) ((rest C R M).answer x w) := by
  rcases x with z | ⟨i, run, x⟩ | i | ⟨a, x⟩
  exacts [fun _ => h, either (seq (any _) fun _ _ => seq (any _) fun ⟨⟨_, _⟩, _⟩ _ => by exact h) h, h, h]
end Glaze.Game.OnWire.Kept
