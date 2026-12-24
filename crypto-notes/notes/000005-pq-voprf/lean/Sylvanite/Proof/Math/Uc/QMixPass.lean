import Sylvanite.Proof.Math.Quantum.Raise
import Sylvanite.Spec.Final.QuantumSim
/-! Simulators that pass some hash inputs on to their outer oracle. -/
open ENNReal
namespace Sylvanite

namespace Comp
variable {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {α β σ : Type}

/-- Every run whose answers are `ok` ends in `P`. -/
inductive EndsOn (ok : ∀ q, R q → Prop) (P : α → Prop) : Comp Q R α → Prop
  | pure (a) : P a → EndsOn ok P (pure a)
  | query (q k) : (∀ r, ok q r → EndsOn ok P (k r)) → EndsOn ok P (query q k)
  | sample {β : Type} (p : PMF β) (k) : (∀ b ∈ p.support, EndsOn ok P (k b)) → EndsOn ok P (sample p k)

namespace EndsOn
variable {ok : ∀ q, R q → Prop} {ok' : ∀ q, R' q → Prop} {P P' : α → Prop} {c : Comp Q R α}

theorem bind {P' : β → Prop} {f : α → Comp Q R β} (h : c.EndsOn ok P)
    (hf : ∀ a, P a → (f a).EndsOn ok P') : (c >>= f).EndsOn ok P' := by
  induction h with
  | pure a ha => exact hf a ha
  | query q k _ ih => exact .query _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem triv (ok : ∀ q, R q → Prop) (c : Comp Q R α) : c.EndsOn ok fun _ => True := by
  induction c with
  | pure a => exact .pure _ trivial
  | query q k ih => exact .query _ _ fun r _ => ih r
  | sample p k ih => exact .sample _ _ fun b _ => ih b

theorem mono (h : c.EndsOn ok P) (hP : ∀ a, P a → P' a) : c.EndsOn ok P' := by
  induction h with
  | pure a ha => exact .pure _ (hP a ha)
  | query q k _ ih => exact .query _ _ ih
  | sample p k _ ih => exact .sample _ _ ih

theorem and (h : c.EndsOn ok P) (h' : c.EndsOn ok P') : c.EndsOn ok fun a => P a ∧ P' a := by
  induction h with
  | pure a ha => cases h' with | pure _ hb => exact .pure _ ⟨ha, hb⟩
  | query q k _ ih => cases h' with | query _ _ hb => exact .query _ _ fun r e => ih r e (hb r e)
  | sample p k _ ih => cases h' with | sample _ _ hb => exact .sample _ _ fun r e => ih r e (hb r e)

theorem map {P' : β → Prop} {f : α → β} (h : c.EndsOn ok fun a => P' (f a)) :
    (f <$> c).EndsOn ok P' := h.bind fun _ ha => .pure _ ha

theorem ask (q : Q) : (Comp.ask q : Comp Q R _).EndsOn ok (ok q) := .query _ _ fun _ h => .pure _ h

theorem coin (p : PMF α) : (Comp.coin p : Comp Q R α).EndsOn ok (· ∈ p.support) :=
  .sample _ _ fun _ h => .pure _ h

/-- A handler whose answers are `ok` and that keeps `I`. -/
theorem sim {h : ∀ q, σ → Comp Q' R' (R q × σ)} {I : σ → Prop} (hc : c.EndsOn ok P)
    (hh : ∀ q s, I s → (h q s).EndsOn ok' fun o => ok q o.1 ∧ I o.2) {s} (hs : I s) :
    (c.sim h s).EndsOn ok' fun o => P o.1 ∧ I o.2 := by
  induction hc generalizing s with
  | pure a ha => exact .pure _ ⟨ha, hs⟩
  | query q k _ ih => exact (hh q s hs).bind fun o ho => ih o.1 ho.1 ho.2
  | sample p k _ ih => exact .sample _ _ fun b hb => ih b hb hs

theorem subst {g : ∀ q, Comp Q' R' (R q)} (hc : c.EndsOn ok P) (hg : ∀ q, (g q).EndsOn ok' (ok q)) :
    (c.subst g).EndsOn ok' P := by
  induction hc with
  | pure a ha => exact .pure _ ha
  | query q k _ ih => exact (hg q).bind ih
  | sample p k _ ih => exact .sample _ _ ih

theorem run {h : ∀ q, σ → PMF (R q × σ)} (hc : c.EndsOn ok P)
    (hh : ∀ q s, ∀ o ∈ (h q s).support, ok q o.1) (s) : ∀ o ∈ (c.run h s).support, P o.1 := by
  induction hc generalizing s with
  | pure a ha => intro o ho; simp only [run_pure, PMF.mem_support_pure_iff] at ho; exact ho ▸ ha
  | query q k _ ih =>
    intro o ho
    rw [run_query, PMF.mem_support_bind_iff] at ho
    obtain ⟨r, hr, ho⟩ := ho
    exact ih r.1 (hh q s r hr) r.2 o ho
  | sample p k _ ih =>
    intro o ho
    rw [run_sample, PMF.mem_support_bind_iff] at ho
    obtain ⟨b, hb, ho⟩ := ho
    exact ih b hb s o ho

theorem eval (H : ∀ q, R q) (c : Comp Q R α) :
    c.EndsOn (fun q r => r = H q) (· ∈ (c.eval H).support) := by
  induction c with
  | pure a => exact .pure _ (by simp)
  | query q k ih => exact .query _ _ fun r e => e ▸ ih _
  | sample p k ih =>
    exact .sample _ _ fun b hb => (ih b).mono fun a ha => by
      rw [eval_sample, PMF.mem_support_bind_iff]; exact ⟨b, hb, ha⟩

end EndsOn
end Comp

namespace Final
open Quantum Sylvanite.Comp Bridge
variable {Bq A Qt Q' : Type} {Rt : Qt → Type} {R' : Q' → Type} {M : Reg Bq} {Leak α : Type}

/-- Classical calls of the outer oracle are answered by `H`. -/
def under (H : ∀ q, R' q) {N : Reg (Q' ⊕ Triple)} :
    ∀ x : Op (SimR R') N ⊕ (Q' ⊕ Triple), SumR OpR (SimR R') x → Prop
  | .inr (.inl q), r => r = H q
  | _, _ => True

/-- Counts queries to the outer oracle, classical or in superposition. -/
abbrev wOuter {N : Reg (Q' ⊕ Triple)} : Op (SimR R') N ⊕ (Q' ⊕ Triple) → ℕ :=
  weight 1 (Sum.elim (fun _ => 1) fun _ => 0)

/-- Counts everything but classical calls of the outer oracle. -/
def wLoud {N : Reg (Q' ⊕ Triple)} : Op (SimR R') N ⊕ (Q' ⊕ Triple) → ℕ
  | .inr (.inl _) => 0
  | _ => 1

/-- The calls that concern servers only. -/
def SimQ.served : SimQ → Bool
  | .session .. | .start .. | .finish .. => false
  | _ => true

variable [DecidableEq Qt] [DecidableEq Bq] (β : Bridge Bq A Qt Rt)

abbrev Sides := Log (Qt ⊕ Bq) β.SideR

variable {β} in
/-- The function `T` agrees with the table. -/
def Sides.Fits (L : Sides β) (T : ∀ q, β.SideR q) : Prop := ∀ q r, L.get q = some r → T q = r

/-- The string encodes a query in `pass`, or none. -/
def Passed (pass : Qt → Prop) (b : Bq) : Prop := ∀ x, β.dec b = some x → pass x.1

/-- `X` keeps a growing side table and answers a passed string from it and from `rd H`, the typed
reading of the outer function. It makes keys by classical calls, and its costs are bounded. -/
structure QSim.Passes (X : QSim (RB Bq A) R' M Leak) (pass : Qt → Prop) (rd : (∀ q, R' q) → ∀ q, Rt q)
    (a : ℕ) (c : SimQ → ℕ) where
  side : X.σ → Sides β
  wake : ∀ H s, (X.wake s).EndsOn (under H) fun s' => ∀ T, (side s').Fits T → (side s).Fits T
  query : ∀ H q s, (X.query q s).EndsOn (under H) fun s' => ∀ T, (side s').Fits T → (side s).Fits T
  call : ∀ H q s, (X.call q s).EndsOn (under H) fun o => ∀ T, (side o.2).Fits T → (side s).Fits T
  ask : ∀ H b s, Passed β pass b → (X.call (.inl b) s).EndsOn (under H) fun o =>
    ∀ T, (side o.2).Fits T → o.1 = β.toLocal.Φ (rd H) T b
  quiet : ∀ src s, (X.call (.inr (.key src)) s).Cost wLoud 0
  /-- States in which the keys are made. From them a query or a hash call costs at most `a`, and a call `q` that
  concerns servers only costs at most `c q`. -/
  Up : X.σ → Prop
  upKey : ∀ src s, (X.call (.inr (.key src)) s).EndsOn (fun _ _ => True) fun o => Up o.2
  upWake : ∀ s, Up s → (X.wake s).Cost wOuter 0 ∧ (X.wake s).EndsOn (fun _ _ => True) Up
  upQuery : ∀ q s, Up s → (X.query q s).Cost wOuter a ∧ (X.query q s).EndsOn (fun _ _ => True) Up
  upCall : ∀ q s, Up s → (X.call q s).EndsOn (fun _ _ => True) fun o => Up o.2
  hashCost : ∀ b s, Up s → (X.call (.inl b) s).Cost wOuter a
  callCost : ∀ q s, Up s → q.served → (X.call (.inr q) s).Cost wOuter (c q)

open Classical in
/-- Counts the strings that are not passed. -/
noncomputable def wKept (pass : Qt → Prop) (b : Bq) : ℕ := if Passed β pass b then 0 else 1

end Final
end Sylvanite
