import ExactSeeds.Statement.Rounds
import ExactSeeds.Proof.LinesHidden
import ExactSeeds.Proof.LinesFold
/-! # The pieces of honest dealers as a function of the residues and a rest -/
noncomputable section
namespace ExactSeeds.Proof
open Classical Finset Common Matrix ExactSeeds.Lines ExactSeeds.Batch
open scoped BigOperators ENNReal

/-- A uniform value is a function of its uniform image under an affine map that is onto, and of an independent uniform value. -/
theorem unif_split {A B : Type} [AddCommGroup A] [AddCommGroup B] [Fintype A] [Fintype B] (e : A → B) (s : B →+ A)
    (h : ∀ a b, e (a + s b) = e a + b) :
    unif A = (unif B).bind fun b => (unif A).bind fun a => pure (a + s (b - e a)) := ext_mean fun g => by
  have hσ : Function.Involutive fun x : B × A => (e x.2, x.2 + s (x.1 - e x.2)) := fun x => by
    simp only [h, add_sub_cancel]
    refine Prod.ext rfl ?_
    show x.2 + s (x.1 - e x.2) + s (e x.2 - x.1) = x.2
    rw [add_assoc, ← map_add, sub_add_sub_cancel, sub_self, map_zero, add_zero]
  have e₁ := mean_unif_equiv hσ.toPerm fun x => g x.2
  rw [mean_unif_prod, mean_unif_prod] at e₁
  simp only [mean_const, Function.Involutive.coe_toPerm] at e₁
  simp only [mean_bind, mean_pure']
  exact e₁.symm

theorem dealt : Dealt := by
  intro m n _ P κ ι γ _ _ _ c f C known chain S hc hC hm hrow hu value
  let φ : (ι → ZMod m) →ₗ[ZMod m] (κ → ZMod m) :=
    { toFun := fun r => c.mod m *ᵥ fun d => if c.dealer d ∈ C then 0 else r d
      map_add' := fun r r' => by
        simp only [mulVec_off, Pi.add_apply]
        exact mulVec_add _ _ _
      map_smul' := fun a r => by
        simp only [mulVec_off, Pi.smul_apply, RingHom.id_apply]
        exact mulVec_smul _ a fun d : {d // c.dealer d ∉ C} => r d.1 }
  have hφ : LinearMap.range φ = ⊤ := LinearMap.range_eq_top.2 fun y => by
    obtain ⟨r, h0, hr⟩ := (hides_iff m f c).1 hc C hC y
    refine ⟨r, hr ▸ congrArg (c.mod m *ᵥ ·) (funext fun d => ?_)⟩
    split_ifs with h
    exacts [(h0 d h).symm, rfl]
  obtain ⟨ψ, hψ⟩ := φ.exists_rightInverse_of_surjective hφ
  have hval (r : γ → ι → ZMod m) (g : γ) : c.mod m *ᵥ value r g = c.mod m *ᵥ known g + φ (r g) := mulVec_add _ (known g) _
  let s : (γ → κ → ZMod m) →+ (γ → ι → ZMod m) :=
    { toFun := fun y g => ψ (y g), map_zero' := funext fun _ => map_zero ψ, map_add' := fun _ _ => funext fun _ => map_add ψ _ _ }
  let e (r : γ → ι → ZMod m) (g : γ) : κ → ZMod m := c.mod m *ᵥ value r g
  have he (r y) : e (r + s y) = e r + y := funext fun g => by
    show c.mod m *ᵥ value (r + s y) g = c.mod m *ᵥ value r g + y g
    rw [hval, hval, Pi.add_apply, map_add, add_assoc]
    exact congrArg _ (congrArg _ (LinearMap.congr_fun hψ (y g)))
  refine ⟨fun ξ ρ => ρ + s (ξ - e ρ), ?_, fun ξ ρ g => ?_⟩
  · conv_lhs => rw [unif_split e s he]
    simp only [PMF.map_bind]
    refine congrArg _ (funext fun ξ => congrArg _ (funext fun ρ => PMF.pure_map _ _))
  have row : c.mod m *ᵥ value (ρ + s (ξ - e ρ)) g = ξ g := by
    have := congrFun (he ρ (ξ - e ρ)) g
    rwa [add_sub_cancel] at this
  refine ⟨row, fun D v => ?_⟩
  intro shift tie i
  let bits (d : ι) := if c.dealer d ∈ C then v d else bit (value (ρ + s (ξ - e ρ)) g d + shift d).val
  choose T hb hT hE using fun i => rows n ι (chain i) bits
  refine ⟨T i, hb i, hT i, ?_⟩
  rw [← row]
  refine absorb m P κ ι c S (fun i => (chain i).off n) D _ (fun d => num n (bits d)) T (by convert hu) (fun d => ?_)
    (fun i => by rw [hE, hrow]) i
  by_cases h : c.dealer d ∈ C
  · simp only [bits, value, if_pos h, add_zero]
    convert tie d h
  · simp only [bits, if_neg h]
    rw [num_bit, Nat.mod_eq_of_lt ((ZMod.val_lt _).trans_le hm), ZMod.natCast_zmod_val]
end ExactSeeds.Proof
