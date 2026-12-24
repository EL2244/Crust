import Gyre.Records.Quantum.Proof.Any
import Gyre.Records.Quantum.Proof.Format
import Gyre.Records.Quantum.Proof.Count
import Gyre.Records.Quantum.Statement.Prices
import Gyre.Records.Proof.Service
/-! # The claims, from the steps -/
noncomputable section
namespace Gyre.Records.Typed.Lifted
open Common Gyre.Circuit Classical Finset Quantum
open Gyre.Engine (Setup Party Poly Rows total trim Event View Members Plan Coins Suite Note Ext header gyre)
open Gyre.Reshare (Committee program tape slice pick dealt)
open Gyre.Keyed (Key Nil closed Digest Long spread start)
open Gyre.Keyed.Typed (flat embed opens)
open Gyre.Keyed.Typed.Lifted (block inlay)
open Gyre.Engine (gyreGood)

theorem hides_of (h₀ : Splits) (h₁ : Conceals) (h₂ : Scrubs) (h₃ : Redraws) (h₄ : Follows) (h₅ : Passes) (hR : Late.Records)
    (hB : Late.Begins) : Hides := by
  intro p π _ enc mat H E 𝒜 NG N a e₁ x e₂ e₃ fair z₁ zx z₂ z₃ m W
  have one := over_draw H E (fun rho s => Reduce.host H (rho, E rho) s) (seeds π)
    (fun z => Late.game (format mat z.public) gyre H E NG N (simulator z enc mat gyre H E 𝒜)) NG
    (fun g z => Late.toOnline (format mat z.public) H E g N (simulator z enc mat gyre H E 𝒜)) (fun B => W.Pr (Online.game W false B))
    (fun _ => Env.pr_nonneg _ _) (fun B => (Env.ofReal_pr _ _).trans (Gyre.Late.online_mean H E B)) z₃ fun z =>
      (hR p _ (format mat z.public) H E (simulator z enc mat gyre H E 𝒜) NG N fair.1 fun a => Gyre.Late.Chain.noDraw (code_plain mat z.public a)).trans
        (add_le_add_right (h₅ p π enc mat gyre gyreGood H E 𝒜 NG N a fair (fun k => (m k).1) e₃ z₃ (fun k => (m k).2.2.2) z) _)
  refine ⟨down_any h₀ h₁ h₂ h₃ h₄ gyreGood enc mat H E 𝒜 NG N a fair z₁ zx z₂ m one, fun g pk => ?_⟩
  exact (Busy.closed' (seeds π) 0).bind_le (fun z => hB p _ (format mat z.public) H E (simulator z enc mat gyre H E 𝒜) N g pk) (by omega)
theorem byRules_of (h : Hides) : ByRules := by
  intro p π _ _ enc mat H E 𝒜 NG N L a e₁ x e₂ e₃ fair hL z₁ zx z₂ z₃ m
  obtain ⟨h₁, h₂⟩ := h p π enc mat H E 𝒜 NG N a e₁ x e₂ e₃ fair z₁ zx z₂ z₃ m
  have h₃ := h₁.trans (rooted_mono p π a zx ((sum_le_sum fun g _ => (Online.unforgeable H E N L _ (h₂ g) hL).1).trans_eq (by
    rw [sum_add_distrib, sum_const, card_range, nsmul_eq_mul])))
  have h₄ := provides p.N π p.C (Givers.client enc mat gyre H E NG N 𝒜)
  unfold Below linkTerms; dsimp only; linarith
theorem tables : Tables := by
  intro p π _ enc mat Γ H E keys
  have one (y : In p π) : Law.Plain Sum.isRight (ask y) 1 := ⟨rfl, one_pos, fun _ => trivial⟩
  constructor <;> rintro (x | x) s hx <;> first | cases x <;> first | exact ⟨.ret (0 : Digest), trivial, rfl⟩ | exact ⟨_, one _, rfl⟩ | cases hx
theorem againstQuantum_of (h : ByRules) : AgainstQuantum := fun p π _ _ enc mat H E A NG N L a q d k fair hL caps ha =>
  h p π enc mat H E _ NG N L a _ _ _ _ fair hL (by unfold collisions collisionBound; positivity) (by positivity) (by positivity)
    (by unfold chains chainBound; positivity) (meets_shadow A caps ha)
theorem lawful : Lawful := fun _ _ _ mat pub => ⟨⟨names, format_ok mat pub⟩, fun _ _ _ _ _ _ => ⟨⟨rfl, rfl⟩, ⟨rfl, rfl⟩, rfl, _, rfl, rfl⟩⟩
end Gyre.Records.Typed.Lifted
