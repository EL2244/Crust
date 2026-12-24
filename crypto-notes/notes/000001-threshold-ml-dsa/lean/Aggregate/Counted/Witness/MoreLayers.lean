import Aggregate.Counted.Proof.Planted.MoreLayers
import Aggregate.Counted.Witness.TwoLayer
/-! # Witnesses for the counted bounds on the ring form and on the form near category 3 -/
noncomputable section
set_option maxRecDepth 8000
namespace Aggregate.Planted.More.Witness
open Classical Common Cost Form Layers.Witness

/-! ## Claims -/
/-- Both forms have players that meet some caps and fail them with one count lowered. -/
def CapsMet : Prop := (∀ i, Met (ringLayer i) ∧ Nonempty (ringLayer i).F.List') ∧ ∀ i, Met (highLayer i) ∧ Nonempty (highLayer i).F.List'
/-- At the stated prices no lent routine makes more calls than its fee. -/
def PricesFair : Prop := ∀ ζ, (∀ i (ρ : Role (ringLayer i)), (library ρ (layerPrices ζ)).Fair) ∧
  ∀ i (ρ : Role (highLayer i)), (library ρ (highPrices ζ)).Fair
/-- Players lose nothing against adversaries whose lists pass the tests on sizes and on ExpandA. -/
def Players : Prop :=
  (∀ i U (A : Lazy.Reader (ringLayer i).F U), (∀ pk s, Leaves (fun o => Expands i.v 16320 (RingForm.Sub.list o.1)) (A pk s)) → Played A) ∧
  ∀ i U (A : Lazy.Reader (highLayer i).F U), (∀ pk s, Leaves (fun o => Expands i.v 1024 (High.Sub.list o.1)) (A pk s)) → Played A

/-! ## Proofs -/
theorem capsMet : CapsMet := ⟨fun _ => ⟨met _, ⟨.inl []⟩⟩, fun _ => ⟨met _, ⟨([] : Iop.KeyLists.Lst)⟩⟩⟩
theorem pricesFair : PricesFair := fun _ => ⟨fun i ρ => fair (ring_fits i) ρ _ (show 1692 ≤ 2 ^ 74 by decide),
  fun i ρ => fair (high_fits i) ρ _ (show 2048 ≤ 2 ^ 74 by decide)⟩
theorem players : Players := by
  refine ⟨fun i U A h => played (X := ringLayer i) (fun o : RingForm.Sub × Unit => (o.1.list, o.1.salt, o.1.shown,
      (match o.1.call with | .each l => .inl l | .one m => .inr m), o.1.bytes)) A fun pk s => leaves_of (fun o e => ?_) (h pk s),
    fun i U A h => played (X := highLayer i) (fun o : High.Sub × Unit => (o.1.list, o.1.salt, o.1.shown, o.1.msg, o.1.bytes)) A
      fun pk s => leaves_of (fun o e => ?_) (h pk s)⟩
  · obtain ⟨⟨l, σ, sh, cl, by'⟩, _⟩ := o
    cases cl <;> exact Prod.ext (by dsimp only [ringLayer]; rw [if_pos e, if_pos e]; rfl) rfl
  · obtain ⟨⟨l, σ, sh, m, by'⟩, _⟩ := o
    exact Prod.ext (by dsimp only [highLayer]; rw [if_pos e, if_pos e]) rfl
end Aggregate.Planted.More.Witness
