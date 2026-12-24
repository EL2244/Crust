import Refine.MoulinMajorityFull.Proof.LevelPaceRunState
open MoulinMajority
noncomputable section
namespace Refine.MoulinMajorityFull.Level
open Classical Finset Shared.Games Moulin.Proof Common
open Refine.MoulinMajorityFull.Coordinator
variable {G : Setup} {α β S : Type} {c : ℕ} {I : S → Prop}

def Up (P : α → ℕ → ℕ → Prop) : Prop := ∀ a t n t' n', P a t n → t' ≤ t → n ≤ n' → P a t' n'
theorem PS.up {p : Prg α} {t n n' : ℕ} {P : α → ℕ → ℕ → Prop} (h : PS t n p P) (hP : Up P) (l : n ≤ n') : PS t n' p P :=
  Spends.mono h le_rfl l fun e _ _ _ _ h' a b => by cases e <;> first | trivial | exact hP _ _ _ _ _ h' a b
theorem Cost.then' {p : Prg α} {f : α → Prg β} {Q : α → Prop} {P : β → ℕ → ℕ → Prop} {t n : ℕ} (h : Cost p c Q)
    (u : ∀ x, Q x → PS t n (f x) P) (hP : Up P) : PS t (n + c) (p >>= f) P :=
  ps_bind ((h t n).imp fun a t' n' e => e.1 ▸ (u a e.2.2).up hP e.2.1)
theorem SC.then {p : StateT S Prg α} {f : α → StateT S Prg β} {Q : α → Prop} {P : β × S → ℕ → ℕ → Prop} {t n : ℕ}
    (h : SC I p c Q) (u : ∀ x s, Q x → I s → PS t n ((f x).run s) P) (hP : Up P) (s : S) (hs : I s) :
    PS t (n + c) ((p >>= f).run s) P := by
  rw [StateT.run_bind]
  exact (h s hs).then' (fun r e => u r.1 r.2 e.2 e.1) hP
theorem SC.then0 {p : StateT S Prg α} {f : α → StateT S Prg β} {Q : α → Prop} {P : β × S → ℕ → ℕ → Prop} {t n : ℕ}
    (h : SC I p 0 Q) (u : ∀ x s, Q x → I s → PS t n ((f x).run s) P) (hP : Up P) (s : S) (hs : I s) :
    PS t n ((p >>= f).run s) P := h.then u hP s hs
theorem trade_then {f : Got → StateT S Prg β} {P : β × S → ℕ → ℕ → Prop} {t n : ℕ} (m : Option Bytes) (s : S)
    (u : ∀ t', t = t' + 1 → ∀ r, PS t' n ((f r).run s) P) :
    PS t n ((StateT.lift (query (.trade m)) >>= f).run s) P := by
  rw [StateT.run_bind, StateT.run_lift]
  simp only [LawfulMonad.bind_assoc, LawfulMonad.pure_bind]
  exact ps_bind (ps_trade m fun t' e r => u t' e r)
theorem send_runState (spread : Bool) (step : Step) {f : Last (Broadcast G × (Party G → Vals)) → AtRunState G β}
    {P : β × RunState G → ℕ → ℕ → Prop} (hP : Up P) {t n : ℕ} (D : RunState G) (hD : Small D)
    (u : ∀ t', t = t' + 1 → ∀ x (D' : RunState G), Small D' → PS t' n ((f x).run D') P) :
    PS t (n + 4) ((RunState.oneRound spread step >>= f).run D) P := by
  unfold RunState.oneRound
  simp only [LawfulMonad.bind_assoc]
  refine (sc_modify (c := 0) (I := Small) (g := fun x => x.lively step) fun D' h => h).then (n := n + 4)
    (fun _ D₁ _ h₁ => ?_) hP D hD
  refine (sc_get (c := 0) (I := Small)).then (n := n + 4) (fun D₂ D₃ h₂ h₃ => ?_) hP D₁ h₁
  rw [show n + 4 = (n + 3) + 1 by omega]
  refine (sc_up (cost_boarding D₂)).then (fun b D₄ _ h₄ => ?_) hP D₃ h₃
  refine trade_then _ D₄ fun t' e got => ?_
  exact (sc_landing b spread got).then (fun x D₅ _ h₅ => u t' e x D₅ h₅) hP D₄ h₄

irreducible_def roundCost : ℕ := 131072
theorem roundCost_ge : 2 ^ 16 + 4 ≤ roundCost := by rw [roundCost_def]; norm_num
def Rate (I : S → Prop) (F : ℕ) (p : StateT S Prg β) : Prop :=
  ∀ t s x, I s → PS t (t * F + F + x) (p.run s) fun r t' n' => I r.2 ∧ t' * F + x ≤ n'
theorem up_rate (F x : ℕ) : Up (fun (r : β × S) (t' n' : ℕ) => I r.2 ∧ t' * F + x ≤ n') :=
  fun _ _ _ _ _ h a b => ⟨h.1, (Nat.add_le_add_right (Nat.mul_le_mul_right _ a) _).trans (h.2.trans b)⟩
theorem budget_step (t x m F e : ℕ) (hc : e + 4 ≤ F) (hm : (t + 1) * F + F + x = m + 4) : t * F + F + x + e ≤ m := by
  have : (t + 1) * F = t * F + F := by rw [Nat.add_mul, one_mul]
  rw [this] at hm
  generalize t * F = a at hm ⊢
  omega
end Refine.MoulinMajorityFull.Level
