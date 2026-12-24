import LowerBounds.Generic.Outside.Proof.Lifting
import LowerBounds.Generic.Outside.Proof.TrueBytes
import LowerBounds.Generic.Outside.Proof.Counts
import LowerBounds.Generic.Main
/-! # The claims, joined to the bound of the base -/
noncomputable section
namespace LowerBounds.Generic.Outside
open Classical Finset Function Common LowerBounds.Exact
open Graupel.Outside (Vouchers)

theorem sameAnswer : SameAnswer := fun _ _ _ _ _ _ _ _ _ => rfl
theorem lifting_holds : Lifting := fun _ _ _ _ _ _ Λ A => ⟨Λ.lifts A, Λ.lift_asks A⟩
theorem trueBytes : TrueBytes := fun _ _ _ _ _ _ Λ A =>
  ⟨fun v => Λ.event_le A _ fun r b t => Λ.untrue_ends A r b t v, Λ.event_le A _ (Λ.misnamed_ends A), fun _ _ _ x h =>
    ⟨(Λ.vouchers_calls A _ 0 0 (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h x).mono (by simp),
      (Λ.vouchers_calls A _ 0 1 (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h x).mono (by simp),
      (Λ.vouchers_calls A _ 1 0 (fun _ _ _ _ => le_rfl) (fun _ _ => le_rfl) h x).mono (by simp)⟩⟩
theorem tags_holds : Tags := fun _ tag pair bad C X _ ht =>
  ⟨tags_bound tag pair bad C X ht, fun _ hn p => tags_calls tag pair bad C X hn ht p⟩

theorem within {S : Signer} {K : Type} [Fintype K] [Nonempty K] {ρ : Params S K} {E : FHE (S.Γ.SK × K) S.Γ.PK ρ.m}
    (Λ : Form ρ E) (A : Λ.Forger) {y : ℝ} (h : Λ.W.forged A.bad A.held (Λ.toVouchers A) ≤ y) : Λ.Within A (Λ.clash A + y) := by
  obtain ⟨h1, h2, -⟩ := trueBytes S K ρ E Λ A
  refine ⟨?_, by linarith⟩
  intro B' Q D B hS hP v
  have a := Λ.lifts A
  have b := ((padded S K ρ E (Λ.lift A)).1 D).1
  have c := unforgeable S K ρ E B' Q B hS hP
  have d := h1 v
  linarith
theorem withSignatures : WithSignatures := by
  intro S K _ _ ρ E Γ encode listed small outside inside hash n₁ n₂ light rest Λ A he hl B
  have h := Graupel.Outside.signatures _ Γ (outside ∪ inside) encode listed A.bad A.held (Λ.toVouchers A) he hl
  exact ⟨within Λ A h.1, fun Q' Qe Qj e pk hb => h.2 Qe e pk fun x => ((trueBytes S K ρ E Λ A).2.2 Q' Qe Qj x hb).2.1.law⟩
theorem withTags_holds : WithTags := by
  intro S K _ _ ρ E tag small outside inside pair hash n₁ n₂ light rest Λ A Q' Qe Qj hb
  have c x := (trueBytes S K ρ E Λ A).2.2 Q' Qe Qj x hb
  refine ⟨?_, hidden_card pair _ _ _ _ fun _ _ h => ⟨h.1, h.2.1⟩,
    tags_calls tag pair _ _ _ (fun x => (c x).2.1) fun x => (c x).2.2⟩
  have h := tags_bound tag pair A.bad A.held (Λ.toVouchers A) fun x => (c x).2.2
  rw [add_assoc]
  exact within Λ A (by exact_mod_cast h)
theorem atStandard : AtStandard := fun X b => ⟨standard_hedged X b, fun _ => rfl⟩
theorem at87 : At87 := by
  intro X b b' ctx K _ _ ρ E encode listed small outside inside hash n₁ n₂ light rest Γ Λ A B' Q more B he hl hP hv
  exact (withSignatures _ K ρ E Γ encode listed small outside inside hash n₁ n₂ light rest A he hl).1.1 B' Q more
    (standard_hedged X b) hP hv
theorem names : Names := by
  intro S K ρ E Λ A k part d n j e mu h w hj he ok hh
  have g : Λ.plain k (.test e j (Λ.hash (Λ.named d), mu, h) w) ∧ h ≠ Λ.hash (.vectors (Λ.truth d mu)) := ⟨ok, hh⟩
  simp only [Form.replies, prog_pure_bind]
  rw [if_pos ⟨hj, he⟩, if_pos g, eq_true g]

end LowerBounds.Generic.Outside
