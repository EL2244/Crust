import Common.Hops.Proof.Eval
import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import Rime.Mldsa87.Proof.EndBase
import Shared.Circuit.Base1
noncomputable section
namespace Rime.Mldsa87.Ideal
open Classical Finset Function Shared.Games Common
open Rime.Mldsa87.Box (head Named)
open scoped ENNReal
variable {ρ : Row} {T : ℕ} {Cn α : Type} [Fintype Cn] [Nonempty Cn] (O : Opener ρ Cn)

structure Tabs.Same (F F' : Tabs ρ T) (P : Data ρ → Prop) : Prop where
  γ : F.γ = F'.γ
  base : F.base = F'.base
  plants : F.plants ↔ F'.plants
  stops : F.stops ↔ F'.stops
  may : ∀ d, P d → (F.may d ↔ F'.may d)
  u : F.u = F'.u
  offs : F.offs = F'.offs
  coins : F.coins = F'.coins
  own : F.own = F'.own
  halt : F.halt = F'.halt
  sums : F.sums = F'.sums
variable {F F' : Tabs ρ T} {P : Data ρ → Prop} {s : State ρ T}
def Slots.All (P : Data ρ → Prop) (sl : Slots ρ T) : Prop := ∀ tk d, sl tk = some d → P d
theorem named_mem {γ : B 55 → B 9} {sl : Slots ρ T} {mu : Dig} {a : Fin T × Data ρ} (h : named γ sl mu = some a) :
    sl a.1 = some a.2 := by
  unfold named at h; split_ifs at h with e
  · cases h; exact e.choose_spec.2
theorem Tabs.Same.x (e : F.Same F' P) : F.x = F'.x := by
  funext d tk mu; unfold Tabs.x; rw [e.offs, e.u]
theorem Tabs.Same.place (e : F.Same F' P) {sl : Slots ρ T} (h : Slots.All P sl) (y : Bytes) : F.place sl y = F'.place sl y := by
  unfold Tabs.place
  rw [e.γ, e.coins, e.x, e.own]
  by_cases l : y.length = 1088
  · rw [if_pos l, if_pos l]
    cases c : named F'.γ sl (toDig y) with
    | none => rfl
    | some a =>
      have hd := h a.1 a.2 (named_mem c)
      show (if F.may a.2 then _ else none) = (if F'.may a.2 then _ else none)
      exact if_congr (e.may a.2 hd) rfl rfl
  · rw [if_neg l, if_neg l]
theorem Tabs.Same.read (e : F.Same F' P) {sl : Slots ρ T} (h : Slots.All P sl) (y : Bytes) : F.read sl y = F'.read sl y := by
  unfold Tabs.read; rw [e.place h, e.base]; exact if_congr e.plants rfl rfl
theorem Tabs.Same.step (e : F.Same F' P) (h : Slots.All P s.slots) (x : Call ρ T) : Ideal.step O F x s = Ideal.step O F' x s := by
  have rd : F.read s.slots = F'.read s.slots := funext (e.read h)
  cases x with
  | peek tk mu i =>
    simp only [Ideal.step]
    cases c : s.slots tk with
    | none => rfl
    | some d =>
      dsimp only
      rw [e.γ, e.halt, rd, e.x, e.coins, e.sums]
      refine if_congr Iff.rfl ?_ rfl
      refine congrArg _ (funext fun b => ?_)
      by_cases hb : b = true
      · rw [if_pos hb, if_pos hb]
      · rw [if_neg hb, if_neg hb]; exact if_congr (and_congr e.stops Iff.rfl) rfl rfl
  | f y => show PMF.pure (F.read s.slots y, s) = PMF.pure (F'.read s.slots y, s); rw [rd]
  | gm h => show PMF.pure (F.γ h, s) = PMF.pure (F'.γ h, s); rw [e.γ]
  | digits tk mu k =>
    show PMF.pure (F.ora s.slots (.digits tk mu k), s) = PMF.pure (F'.ora s.slots (.digits tk mu k), s)
    simp only [Tabs.ora, e.u]
  | offset tk mu k =>
    show PMF.pure (F.ora s.slots (.offset tk mu k), s) = PMF.pure (F'.ora s.slots (.offset tk mu k), s)
    simp only [Tabs.ora, e.offs]
  | deal _ => rfl
  | plant tk a => rfl
theorem Tabs.Same.ends (e : F.Same F' P) (h : Slots.All P s.slots) (w o) : verdict F w o s = verdict F' w o s := by
  unfold Ideal.verdict
  rw [show F.read s.slots = F'.read s.slots from funext (e.read h), show F.place s.slots = F'.place s.slots from funext (e.place h)]
end Rime.Mldsa87.Ideal
