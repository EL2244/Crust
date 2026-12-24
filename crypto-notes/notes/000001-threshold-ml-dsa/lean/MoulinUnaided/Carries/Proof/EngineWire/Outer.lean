import MoulinUnaided.Carries.Statement.EngineCompiled
import MoulinUnaided.Carries.Statement.EngineOuter
import MoulinUnaided.Proof.EngineWire.Outer
/-! # The streams of pads, drawn by the adversary -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Finset Function
open scoped ENNReal

variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)
theorem padsC : PadsC := fun G α F K ρ Γ Φ L A => by
  refine ⟨fun n q h => ⟨calls_drawing Φ (fun _ _ _ _ _ _ => rfl) h.messages, calls_drawing Φ (fun _ _ _ _ _ _ => rfl) h.hashes, h.tosses⟩, ?_⟩
  rw [paddedChanceC, chanceC, prfMany, prfMany, sub_sub_cancel, sub_sub_cancel, Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  let hs : (x : K.Z ⊕ Handle G × In G) → Prog (K.Z ⊕ Handle G × Input G Piece Piece) (Two K.V fun _ => Γ.Tag × Dealt) (Two K.V (fun _ => Γ.Tag × Dealt) x) :=
    fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Γ.hashed y.2)) .ret
  have wd {β : Type} (p : Open K Γ β) : widen K p = (p.via hs).via (lift _ Pad) := by
    rw [via_via]; exact congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl)
  have inl {β : Type} (p : Prog K.Z K.V β) : (p.via fun y => .ask (.inl y) .ret : Wide K Γ β) =
      ((p.via fun y => .ask (.inl y) .ret : Open K Γ β).via hs).via (lift _ Pad) := by rw [via_via, via_via]; rfl
  have none₂ : Halves (H := Handle G) (X := Input G Piece Piece) (X' := PadInput G) (Y := Γ.Tag × Dealt) (Y' := Pad) (fun _ => none)
    (fun _ => none) fun _ => none := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, wideGameC, toPrf, openGameC, via_bind,
    mean_lawWith_seq, mean_lawWith_seq, lawWith_via, lawWith_constants, lawWith_constants, mean_map, mean_map]
  refine mean_mono _ fun s _ => ?_
  erw [via_bind, mean_lawWith_seq, mean_lawWith_seq, inl]
  refine ((lift_le (.random K.ν) none₂ _ e) _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by simp; rfl)
  rintro ⟨⟨i, k⟩, T, e⟩ ⟨_, T₁, _⟩ ⟨rfl, h, rfl⟩
  let net (x : Move F Γ) (z : Desk G × (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan) :=
    (((fun r => (r.1.1, r.1.2, r.2)) <$> (wire L s.W x z.1).serve (belowC ρ s K) z.2 : Open K Γ _)).via hs
  have := wide_le (.random K.ν) net (padded Φ A (i, s))
    (fun r => (((· = true) <$> (K.last r.1 r.2.2.1.2).via fun y => .ask (.inl y) .ret : Open K Γ Prop)).via hs)
    (⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩, (⟨[], [], 0⟩, k), fun _ _ _ => default, .init _) h e
  have ar : aroundC ρ L K s = wide net := funext fun
    | .inl x => funext fun z => by rw [aroundC, wd, wide]; simp only [net, via_map]
    | .inr _ => rfl
  refine le_of_eq_of_le ?_ (this.trans_eq ?_)
  · simp only [ar, via_map, ← inl]
  · refine congrArg (fun p => mean (lawWith _ p _) _) ?_
    symm
    rw [wired, serve_map, serve_serve_pair]
    simp only [via_map, bind_map_left, via_serve, net]
    rfl
theorem padded_realizesC (h : RealizesC) : PaddedRealizesC := fun G α K D ρ Γ Φ L A n q hG hρ hK hA hD => by
  have a := padsC G α _ (K.after ρ.lay) ρ Γ Φ L A
  have b := h G α K D ρ Γ L _ n q hG hρ hK (a.1 n q hA) hD
  simp only [costC, paddedCostC] at b ⊢
  linarith [a.2]
end MoulinUnaided.EngineWire
