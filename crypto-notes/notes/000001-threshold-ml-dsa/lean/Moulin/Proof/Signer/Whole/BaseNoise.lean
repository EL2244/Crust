import Moulin.Proof.Signer.Whole.Base
noncomputable section
namespace Moulin.Proof.Up
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {Ω A B ι : Type}

structure Lens (Ω A : Type) where
  get : Ω → A
  put : Ω → A → Ω
  get_put : ∀ w a, get (put w a) = a
  put_get : ∀ w, put w (get w) = w
  put_put : ∀ w a b, put (put w a) b = put w b
namespace Lens
def entry [DecidableEq ι] (i : ι) : Lens (ι → A) A :=
  ⟨(· i), (update · i), fun _ _ => update_self .., update_eq_self i, fun _ _ _ => update_idem ..⟩
variable [Fintype Ω] [Nonempty Ω] (L : Lens Ω A)
variable [Fintype A] [Nonempty A]
theorem redraw (f : Ω → ℝ≥0∞) : avg (unif Ω) f = avg (unif Ω) fun w => avg (unif A) fun a => f (L.put w a) := by
  have e := mean_unif_equiv (α := Ω × A) (β := Ω × A) ⟨fun x => (L.put x.1 x.2, L.get x.1), fun x => (L.put x.1 x.2, L.get x.1),
    fun x => by simp only [L.get_put, L.put_put, L.put_get], fun x => by simp only [L.get_put, L.put_put, L.put_get]⟩
    fun x => f x.1
  rw [mean_unif_prod, mean_unif_prod] at e
  simpa only [mean_const, Equiv.coe_fn_mk] using e.symm
end Lens

end Moulin.Proof.Up
