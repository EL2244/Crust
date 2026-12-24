import MoulinUnaided.Proof.Box.BasePlus
open Common
noncomputable section
namespace MoulinUnaided.Box
open Classical Finset Function Shared.Games Common
open Shared.Gauss (Chal Key)
open Moulin.Proof.Box (Ora X)
open scoped ENNReal
variable {G : Setup} {Q Q' α β : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {P' : β → Prop}

def Yields (P : α → Prop) : Prog Q R α → Prop
  | .ret a => P a
  | .draw _ k => ∀ b, Yields P (k b)
  | .ask _ k => ∀ b, Yields P (k b)
namespace Yields
theorem pure {a : α} (h : P a) : Yields P (Pure.pure a : Prog Q R α) := h
theorem bind {p : Prog Q R α} {f : α → Prog Q R β} (h : Yields P p) (hf : ∀ a, P a → Yields P' (f a)) :
    Yields P' (p >>= f) := by
  induction p with
  | ret a => exact hf a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun b => ih b (h b)
theorem all {p : Prog Q R α} (h : ∀ a, P a) : Yields P p := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem any {p : Prog Q R α} {f : α → Prog Q R β} (hf : ∀ a, Yields P' (f a)) : Yields P' (p >>= f) :=
  (all fun _ => trivial).bind fun a _ => hf a
theorem map {p : Prog Q R α} {f : α → β} (h : Yields (fun a => P' (f a)) p) : Yields P' (f <$> p) := by
  rw [map_eq_pure_bind]; exact h.bind fun _ y => y
theorem ite {c : Prop} {_ : Decidable c} {p q : Prog Q R α} (h : c → Yields P p) (h' : ¬ c → Yields P q) :
    Yields P (if c then p else q) := by
  split_ifs with e
  · exact h e
  · exact h' e
theorem mono {P₂ : α → Prop} {p : Prog Q R α} (h : Yields P p) (m : ∀ a, P a → P₂ a) : Yields P₂ p := by
  rw [← bind_pure p]; exact h.bind m
theorem via {p : Prog Q R α} (h : Yields P p) (g : (x : Q) → Prog Q' R' (R x)) : Yields P (p.via g) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact any fun b => ih b (h b)
theorem fixed {p : Prog Q R α} (h : Yields P p) (g : (x : Q) → R x) : ∀ a ∈ (Common.fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; rw [(PMF.mem_support_pure_iff ..).1 hb]; exact h
  | draw q k ih => intro b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) b hc
  | ask x k ih => exact ih _ (h _)
theorem onBox {p : Boxed α} (h : Yields P p) (O : Table) : ∀ l, ∀ r ∈ (Box.onBox G O p l).support, P r.1 := by
  induction p with
  | ret a => intro l b hb; rw [(PMF.mem_support_pure_iff ..).1 hb]; exact h
  | draw q k ih => intro l b hb; obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb; exact ih c (h c) l b hc
  | ask x k ih =>
    intro l b hb
    rw [show Prog.ask x k = call x >>= k from rfl, onBox_bind] at hb
    obtain ⟨c, -, hc⟩ := (PMF.mem_support_bind_iff ..).1 hb
    exact ih _ (h _) _ b hc
theorem play {m : Sim G} {x : Call G} {P : x.Reply × Sim G → Prop}
    (h : Yields (fun o => P (o.1, { m with s := o.2 })) (answer x m.s)) : Yields P (m.play x) := (h.via _).map
end Yields

theorem on_some {a : α} (h : P a) : ∀ r ∈ some a, P r := fun _ e => Option.some.inj e ▸ h
namespace KeepWave
variable {s : State G} {m : Sim G} {c : ℕ} {u : Run G} {a : Request G} {ok : ℕ → Auth Moulin.Fp → Prop}
theorem led_iff : s.led c = some (u, a) ↔ s.requests[c]? = some a ∧ s.runs[a.run]? = some u ∧ lead u.parties = some a.party := by
  simp only [State.led, Option.bind_eq_some_iff, Option.ite_none_right_eq_some, Option.some.injEq, Prod.mk.injEq]
  exact ⟨fun ⟨_, x, _, y, z, e, e'⟩ => by subst e e'; exact ⟨x, y, z⟩, fun ⟨x, y, z⟩ => ⟨a, x, u, y, z, rfl, rfl⟩⟩
theorem judged_turn (x : Item G) : (∃ u a ts y, m.s.led c = some (u, a) ∧ a.attempts = .four ts ∧ x = .four y ∧
      Sim.judged ok (.turn c (.four y)) m = m.cover u c a y ts) ∨
    (∀ u a ts y, m.s.led c = some (u, a) → a.attempts = .four ts → x ≠ .four y) ∧ Sim.judged ok (.turn c x) m = m.play (.turn c x) := by
  by_cases h : ∃ u a ts y, m.s.led c = some (u, a) ∧ a.attempts = .four ts ∧ x = .four y
  · obtain ⟨u, a, ts, y, e, t, rfl⟩ := h
    refine .inl ⟨u, a, ts, y, e, t, rfl, ?_⟩
    cases a; cases t
    simp only [Sim.judged, e]
  · refine .inr ⟨fun u a ts y e t z => h ⟨u, a, ts, y, e, t, z⟩, ?_⟩
    simp only [Sim.judged]
    split
    · next e => exact absurd ⟨_, _, _, _, e, rfl, rfl⟩ h
    · rfl
end KeepWave
end MoulinUnaided.Box
