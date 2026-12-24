import Quantum.Proof.BaseServe
import MoulinMajority.Proof.Blame.Plan
open Common
noncomputable section
namespace MoulinMajority
open Classical Finset Shared.Games Moulin.Proof Common Quantum
open Moulin.Proof.Box (Ora X)
variable {G : Setup} {α β : Type} {U : Above G} {μ : Mode G (Laws U)} {m m' : CoordRuns G} {z z' : St U}

section
variable {p : Prog (Move G ⊕ CoordRuns G × View G) (Two Move.Reply fun _ => CorruptReply G) α} {Q Q' : α → St U → Prop}
theorem Steady.free {I : St U → Prop} (hI : Steady μ I) (h : Free μ m z z') (hz : I z) : I z' := by
  induction h with
  | refl => exact hz
  | tail _ h ih => obtain ⟨x, -, y, hy⟩ := h; exact hI x _ ih _ hy
theorem Wp.both {I : St U → Prop} (hI : Steady μ I) (hz : I z) (h : Wp μ p z Q) (hQ : ∀ a z', I z' → Q a z' → Q' a z') :
    Wp μ p z Q' := by
  induction p generalizing z with
  | ret a => exact hQ _ _ hz h
  | draw p k ih => exact fun b hb => ih b hz (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r hr => ih _ (hI x z hz r hr) (h r hr)
    · exact fun a z' hf => ih _ (hI.free hf hz) (h a z' hf)
theorem Wp.trivial : Wp μ p z fun _ _ => True := by
  induction p generalizing z with
  | ret a => exact True.intro
  | draw p k ih => exact fun b _ => ih b
  | ask x k ih => rcases x with x | x <;> intros _ _ <;> intros <;> exact ih _
theorem Wp.bind {f : α → Prog _ _ β} {Q : β → St U → Prop} (h : Wp μ p z fun a z' => Wp μ (f a) z' Q) : Wp μ (p.bind f) z Q := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b hb => ih b (h b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r hr => ih _ (h r hr)
    · exact fun a z' hf => ih _ (h a z' hf)
theorem Wp.and (h : Wp μ p z Q) (h' : Wp μ p z Q') : Wp μ p z fun a z' => Q a z' ∧ Q' a z' := by
  induction p generalizing z with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun b hb => ih b (h b hb) (h' b hb)
  | ask x k ih =>
    rcases x with x | x
    · exact fun r hr => ih _ (h r hr) (h' r hr)
    · exact fun a z' hf => ih _ (h a z' hf) (h' a z' hf)
theorem free_of_calls {p : Prog (Move G) Move.Reply α} (hp : Law.Calls (fun x => decide (m.Holds x)) p 0) :
    ∀ r ∈ (lawWith (step Task.plan μ) p z).support, Free μ m z r.2 := by
  induction p generalizing z with
  | ret a => intro r hr; rw [lawWith, PMF.support_pure] at hr; subst hr; exact .refl
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (hp b hb) r hr
  | ask x k ih =>
    intro r hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    have hx : ¬ m.Holds x := fun e => by simpa [e] using hp.1
    refine Relation.ReflTransGen.head ⟨x, hx, y.1, hy⟩ (ih y.1 ?_ r hr)
    simpa using hp.2 y.1
theorem Wp.sound (B : Cheaters G) (h : Wp μ p z Q) (σ : B.σ) : ∀ r ∈ (lawWith (step Task.plan μ)
    (p.serve (fun | .inl x, s => (·, s) <$> call x | .inr x, s => B.act x s) σ) z).support, Q r.1.1 r.2 := by
  induction p generalizing z σ with
  | ret a => intro r hr; rw [Prog.serve, lawWith, PMF.support_pure] at hr; subst hr; exact h
  | draw p k ih =>
    intro r hr
    obtain ⟨b, hb, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    exact ih b (h b hb) σ r hr
  | ask x k ih =>
    intro r hr
    rw [Prog.serve, lawWith_bind] at hr
    obtain ⟨y, hy, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
    rcases x with x | x
    · obtain ⟨u, hu, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
      have e : y = ((u.1, σ), u.2) := (PMF.mem_support_pure_iff ..).1 hy
      subst e
      exact ih _ (h u hu) σ r hr
    · exact ih _ (h y.1.1 y.2 (free_of_calls (B.apart x σ) y hy)) _ r hr
end

variable {p : Coordinator G α} {Q Q' : α → CoordRuns G → St U → Prop}
theorem Gives.both {I : St U → Prop} (hI : Steady μ I) (hz : I z) (h : Gives μ p m z Q)
    (hQ : ∀ a m' z', I z' → Q a m' z' → Q' a m' z') : Gives μ p m z Q' := Wp.both hI hz h fun _ _ => hQ _ _ _
theorem Gives.mono (h : Gives μ p m z Q) (hQ : ∀ a m' z', Q a m' z' → Q' a m' z') : Gives μ p m z Q' :=
  h.both (I := fun _ => True) (fun _ _ _ _ _ => trivial) trivial fun _ _ _ _ => hQ _ _ _
theorem Gives.steady {I : St U → Prop} (hI : Steady μ I) (hz : I z) (hQ : ∀ a m' z', I z' → Q a m' z') : Gives μ p m z Q :=
  Wp.both hI hz Wp.trivial fun _ _ h _ => hQ _ _ _ h
theorem Gives.and (h : Gives μ p m z Q) (h' : Gives μ p m z Q') : Gives μ p m z fun a m' z' => Q a m' z' ∧ Q' a m' z' :=
  Wp.and h h'
theorem Gives.pure {a : α} (h : Q a m z) : Gives μ (Pure.pure a) m z Q := h
theorem Gives.bind {f : α → Coordinator G β} {Q : β → CoordRuns G → St U → Prop} (h : Gives μ p m z fun a m' z' => Gives μ (f a) m' z' Q) :
    Gives μ (p >>= f) m z Q := Wp.bind h
theorem Gives.map {f : α → β} {Q : β → CoordRuns G → St U → Prop} (h : Gives μ p m z fun a => Q (f a)) : Gives μ (f <$> p) m z Q :=
  Wp.bind h
theorem Gives.move {x : Move G} {Q : x.Reply → CoordRuns G → St U → Prop} (h : ∀ r ∈ (step Task.plan μ x z).support, Q r.1 m r.2) :
    Gives μ (MoulinMajority.move x) m z Q := h
theorem Gives.hear {v : View G} {Q : CorruptReply G → CoordRuns G → St U → Prop} (h : ∀ a z', Free μ m z z' → Q a m z') :
    Gives μ (askCorrupt v) m z Q := h
theorem Gives.drawn {p : PMF α} (h : ∀ a, Q a m z) : Gives μ (MoulinMajority.drawn p) m z Q := fun a _ => h a
theorem Gives.modify {f : CoordRuns G → CoordRuns G} {Q : PUnit → CoordRuns G → St U → Prop} (h : Q ⟨⟩ (f m) z) :
    Gives μ (_root_.modify f) m z Q := h
theorem Gives.each {n : ℕ} {f : Fin n → Coordinator G α} (I : CoordRuns G → St U → Prop) (Pre : Fin n → CoordRuns G → St U → Prop)
    (Post : Fin n → α → CoordRuns G → St U → Prop)
    (turn : ∀ j m z, I m z → Pre j m z → Gives μ (f j) m z fun y m' z' => I m' z' ∧ Post j y m' z' ∧
      ∀ j' ≠ j, (Pre j' m z → Pre j' m' z') ∧ ∀ y', Post j' y' m z → Post j' y' m' z')
    (hI : I m z) (hP : ∀ j, Pre j m z) :
    Gives μ (Common.each n f) m z fun y m' z' => I m' z' ∧ ∀ j, Post j (y j) m' z' := by
  induction n generalizing m z I with
  | zero => exact ⟨hI, fun j => j.elim0⟩
  | succ n ih =>
    refine Gives.bind ((turn 0 m z hI (hP 0)).mono fun y m₁ z₁ h₁ => Gives.bind ?_)
    refine (ih (fun m z => I m z ∧ Post 0 y m z) (fun j => Pre j.succ) (fun j => Post j.succ) (fun j m z hI hP => ?_)
      ⟨h₁.1, h₁.2.1⟩ fun j => (h₁.2.2 _ (Fin.succ_ne_zero j)).1 (hP _)).mono fun v m₂ z₂ h₂ => ⟨h₂.1.1, fun j => ?_⟩
    · exact (turn j.succ m z hI.1 hP).mono fun y' m' z' h => ⟨⟨h.1, (h.2.2 0 (Fin.succ_ne_zero j).symm).2 y hI.2⟩, h.2.1,
        fun j' e => h.2.2 j'.succ fun e' => e (Fin.succ_injective _ e')⟩
    · exact Fin.cases h₂.1.2 h₂.2 j

theorem CoordRuns.Le.refl (m : CoordRuns G) : m.Le m := ⟨List.Subset.refl _, List.Subset.refl _, Subset.refl _⟩
theorem CoordRuns.Le.trans {m'' : CoordRuns G} (h : m.Le m') (h' : m'.Le m'') : m.Le m'' :=
  ⟨List.Subset.trans h.1 h'.1, List.Subset.trans h.2.1 h'.2.1, Subset.trans h.2.2 h'.2.2⟩
end MoulinMajority
