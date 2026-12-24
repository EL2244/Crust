import Moulin.Proof.Majority.Link.FirmWideBase
import Moulin.Proof.Majority.String.WholeLift
open Common.ExpandA Common.Hop
noncomputable section
namespace Moulin.Proof.Taken.Firm
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Shared.Gauss (Key)
open Common (Game Layer Gains Sends)
open Common.Hop (raise lower)
open Shared.Gauss.Top (Owed)
open Common.ExpandA (narrow)
open Quantum (Yields yields_bind yields_all)
open MoulinUnaided.Whole.Parts.Layouts (Small)
open MoulinUnaided.Whole.Parts.Layouts.Wide (Spots Points some_yield chance_tame yields_via)
open Moulin.Proof.Real.Firm.Wide (lift_last)
open Moulin.Proof.Box (X)
variable {I Q α D : Type} {R : Q → Type}

theorem lift_spots {Γ : Game I R α} {o ok τ ask read σ} {data : Γ.σ → D} {fits c w e} {l : α → Γ.σ → Prog _ _ Bool}
    (p : Spots Γ o ok τ ask read σ data fits)
    (h : Owed { Γ with last := l } o (fun _ => false) data fits c w e)
    (hl : ∀ a s, Law.Calls Sum.isLeft ((raise (Γ.last a s)).via σ) w) {A} {v : Gains} {M : ℕ} (b : v.Bounds (ExpandA.Ask.isOra o) A)
    (n : Sends (ExpandA.Ask.isOra o) A M) : let B := (narrow I R α ok ask read).run A
    ((v.under (· + 1) 0).Bounds o B ∧ Sends o B M) ∧
      ∀ x, Γ.chance B ≤ x → (widen Γ ok τ).chance A ≤ plusShort v (30 * ((w + e * (M + 1)) * (M + 2))) x := by
  obtain ⟨ans, Inv, φ, r, u, fit⟩ := h
  have ne (z : Empty ⊕ Γ.Z) : Nonempty (Two Nothing Γ.V z) := by
    rcases z with z | z
    exacts [z.elim, ⟨(Γ.ν z).support_nonempty.some⟩]
  obtain ⟨⟨_, s₀⟩, h₀, -⟩ := some_yield ne (Made.yields_of_spends (u.first ()))
  let host (x : Q) (s : Γ.σ) := if o x ∧ ¬ fits (data s) then (fun y => (y.1, s)) <$> Γ.host x s₀ else Γ.host x s
  let Γ' : Game I R α := { Γ with host := host }
  have moved (x) (s : Γ.σ) : (raise ((fun y => (y.1, s)) <$> Γ.host x s₀)).via σ = (fun y => (y.1, s)) <$> (raise (Γ.host x s₀)).via σ := by
    rw [raise_map, Hop.via_map]
  have P : MoulinUnaided.Whole.Parts.Layouts.Wide.Points Γ' o ok τ ask read σ := by
    refine ⟨p.count, p.through, p.one, p.law, p.marked, fun rho s => ?_, fun c k m => ?_⟩
    · simp only [Γ', host]
      split_ifs
      · obtain ⟨back, e, f⟩ := p.asks rho s₀
        exact ⟨back, (moved ..).trans (by rw [e]; rfl), f⟩
      · exact p.asks rho s
    · obtain ⟨z, f, set, none, e⟩ := p.plain c k m
      refine ⟨z, f, fun s => ?_⟩
      simp only [Γ', host]
      split_ifs with g
      · rw [moved, e, none _ (fit _ h₀)]; rfl
      · rw [e, none _ (by simpa [m] using g)]; rfl
  have O : Owed { Γ' with last := l } o (fun _ => false) data fits c w e := by
    refine ⟨fun d => if fits d then ans d else ans (data s₀), Inv, φ, ⟨fun s x hx => ?_, fun d x k hx => ?_⟩,
      ⟨u.first, fun x s hx hs => ?_, u.last⟩, fit⟩
    · show host x s = _
      by_cases g : fits (data s)
      · simp only [host, g, not_true, and_false, if_false, if_true]; exact r.host s x hx
      · simp only [host, g, hx, not_false_iff, and_true, if_false, if_true]
        rw [r.host s₀ x hx, Functor.map_map]
    · split_ifs
      exacts [r.weigh _ x k hx, r.weigh _ x k hx]
    · show Law.Spends _ (host x s) _ _
      simp only [host, if_neg fun g : o x ∧ _ => hx g.1]
      exact u.host x s hx hs
  obtain ⟨q, lift⟩ := lift_last P O hl b n
  refine ⟨q, fun x hx => ?_⟩
  have same (x s) (hs : Inv s) : Γ.host x s = host x s := (if_neg fun g => g.2 (fit s hs)).symm
  have step (x s) (hs : Inv s) : Yields (Γ.host x s) fun r => Inv r.2 ∧ 0 ≤ 0 + 0 * (!o x).toNat := by
    cases m : o x
    · exact (Made.yields_of_spends (u.host x s (by simp [m]) hs)).imp fun _ h => ⟨h.1, Nat.zero_le _⟩
    · rw [r.host s x m]
      exact yields_bind.2 (yields_all _ fun _ => ⟨hs, Nat.zero_le _⟩)
  have first : Yields (Γ.first ()) fun y => Inv y.2 ∧ 0 ≤ 0 := (Made.yields_of_spends (u.first ())).imp fun _ h => ⟨h.1, le_rfl⟩
  have e1 : (widen Γ ok τ).chance A = (widen Γ' ok τ).chance A :=
    chance_tame (widen Γ ok τ) (widen Γ' ok τ).host (widen Γ' ok τ).last (ExpandA.Ask.isOra o) Inv
      (fun _ => 0) 0 M (yields_via (yields_via (yields_via first _) _) _) (fun
        | .x _, _, hs => ⟨rfl, le_rfl, fun _ => ⟨hs, Nat.le_add_right _ _⟩⟩
        | .send c _, s, hs => ⟨congrArg (fun p => lower ((raise p).via τ)) (same c s hs),
          yields_via (yields_via (yields_via (step c s hs) _) _) _⟩) (fun _ _ _ _ => rfl) n
  have e2 : Γ.chance _ = Γ'.chance _ := chance_tame Γ Γ'.host Γ'.last o Inv (fun _ => 0) 0 M first
    (fun x s hs => ⟨same x s hs, step x s hs⟩) (fun _ _ _ _ => rfl) q.2
  exact e1.trans_le (lift x (e2 ▸ hx))
def forA {Z : Type} : Empty ⊕ Box.Ora ⊕ Z → Bool | .inr (.inl z) => Chain.Wide.isA z | _ => false
end Moulin.Proof.Taken.Firm
