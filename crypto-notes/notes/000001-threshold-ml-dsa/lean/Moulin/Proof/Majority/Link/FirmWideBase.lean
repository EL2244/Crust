import Moulin.Proof.Engine.WholeLift
import Moulin.Proof.Majority.Link.StringLaw
import MoulinUnaided.Proof.Box.AlgRingRoot
import MoulinUnaided.Proof.Box.BaseRows
open Common.ExpandA Common.ExpandA.Bundled Common.Hop
noncomputable section
namespace Moulin.Proof.Real.Firm.Wide
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine (M)
open Moulin.Engine.Maj
open Shared.Gauss (Key)
open Common (Game Layer Gains Sends)
open Common.Hop (tools raise lower)
open Shared.Gauss.Top (Owed Credit)
open Common.ExpandA (Apart Slots widen narrow)
open Quantum (Yields yields_bind yields_all)
open MoulinUnaided.Whole.Parts.Layouts (Small via_calls)
open MoulinUnaided.Whole.Parts.Layouts.Wide (Points chance_tame some_result calls_less yields_via)
open Moulin.Proof.Box (X)
variable {α β : Type}
theorem lift_last {I Q D : Type} {R : Q → Type} {Γ : Game I R α} {o ok τ ask read σ} (p : MoulinUnaided.Whole.Parts.Layouts.Wide.Points Γ o ok τ ask read σ)
    {data : Γ.σ → D} {fits c w e} {l : α → Γ.σ → Prog _ _ Bool} (h : Owed { Γ with last := l } o (fun _ => false) data fits c w e)
    (hl : ∀ a s, Law.Calls Sum.isLeft ((raise (Γ.last a s)).via σ) w) {A} {v : Gains} {M : ℕ} (b : v.Bounds (ExpandA.Ask.isOra o) A)
    (n : Sends (ExpandA.Ask.isOra o) A M) : let B := (narrow I R α ok ask read).run A
    ((v.under (· + 1) 0).Bounds o B ∧ Sends o B M) ∧
      ∀ x, Γ.chance B ≤ x → (widen Γ ok τ).chance A ≤ plusShort v (30 * ((w + e * (M + 1)) * (M + 2))) x := by
  have q := (Bundled.passing tools).1 _ _ _ _ o ok ask read A v M p.marked b n
  refine ⟨q, fun x hx => ?_⟩
  obtain ⟨ans, Inv, φ, r, u, -⟩ := h
  have ne (z : Empty ⊕ Γ.Z) : Nonempty (Two Nothing Γ.V z) := by
    rcases z with z | z
    exacts [z.elim, ⟨(Γ.ν z).support_nonempty.some⟩]
  let Γ' : Game I R α := { Γ with
    host := fun x s => if o x ∨ Inv s then Γ.host x s else pure (some_result ne (Γ.host x s)).some
    last := fun a s => if Inv s ∧ φ s ≤ e * (M + 1) then Γ.last a s else pure false }
  have left {β : Type} {g : Prog (Empty ⊕ Γ.Z) (Two Nothing Γ.V) β} {j} (h : Law.Calls (Sum.elim (fun _ => false)
      fun _ => true) g j) (l : j ≤ w + e * (M + 1)) : Law.Calls Sum.isLeft ((raise g).via σ) (w + e * (M + 1)) :=
    Law.calls_mono (via_calls (k := 1) (c := fun _ => true) (fun z => calls_less (fun _ _ => rfl) (p.one z)) (via_calls (k := 1)
      (fun | .inl z => z.elim | .inr z => calls_call _ le_rfl) h)) (by omega)
  have S : Slots Γ' o ok τ ask read σ (w + e * (M + 1)) := by
    refine ⟨p.count, (some_result ne (Γ.first ())).map (·.2), p.through, p.law, fun rho s => ?_, fun c s k m => ?_,
      left (Made.calls_of_spends (u.first ())) (by omega), fun c s m => ?_, fun a s => ?_⟩ <;> simp only [Γ']
    · rw [if_pos (.inl (p.marked rho))]; exact p.asks rho s
    · rw [if_pos (.inl m)]; exact (p.plain c k m).imp fun _ => .imp fun _ h => h s
    · split_ifs with g
      exacts [left (Made.calls_of_spends (u.host c s m (g.resolve_left m))) (by omega), trivial]
    · split_ifs with g
      exacts [Law.calls_mono (hl a s) (by omega), trivial]
  have step (x s) (hs : Inv s) : Yields (Γ.host x s) fun r => Inv r.2 ∧ φ r.2 ≤ φ s + e * (!o x).toNat := by
    cases m : o x
    · simpa using Made.yields_of_spends (u.host x s (by simp [m]) hs)
    · rw [r.host s x m]
      exact yields_bind.2 (yields_all _ fun _ => ⟨hs, Nat.le_add_right _ _⟩)
  have e1 : (widen Γ ok τ).chance A = (widen Γ' ok τ).chance A :=
    chance_tame (widen Γ ok τ) (widen Γ' ok τ).host (widen Γ' ok τ).last (ExpandA.Ask.isOra o) Inv φ e M
      (yields_via (yields_via (yields_via (Made.yields_of_spends (u.first ())) _) _) _) (fun
        | .x _, _, hs => ⟨rfl, le_rfl, fun _ => ⟨hs, Nat.le_add_right _ _⟩⟩
        | .send c _, s, hs => ⟨congrArg (fun p => lower ((raise p).via τ)) (if_pos (.inr hs)).symm,
          yields_via (yields_via (yields_via (step c s hs) _) _) _⟩)
      (fun a s hs c => congrArg (fun p => lower ((raise p).via τ)) (if_pos ⟨hs, c⟩).symm) n
  have e2 : Γ.chance _ = Γ'.chance _ := chance_tame Γ Γ'.host Γ'.last o Inv φ e M (Made.yields_of_spends (u.first ()))
    (fun x s hs => ⟨(if_pos (.inr hs)).symm, step x s hs⟩) (fun a s hs c => (if_pos ⟨hs, c⟩).symm) q.2
  exact e1.trans_le (plusShort_of (chance_nonneg _ _)
    (Bundled.hides tools facts.2.2 _ _ _ _ _ _ _ _ _ _ _ _ A S v M b n)
    ((exact tools _ _ _ _ _ _ _ _ _ _ _ _ A S).trans_le (e2 ▸ hx)))

end Moulin.Proof.Real.Firm.Wide
