import Nunatak.Engine.Proof.Laws.Frame
/-! # The parts of the hidden values are a reparametrization

The keys, the fixed part and the drawn part determine the hidden values, and each hidden value comes from exactly one
choice of them. So uniform parts give uniform hidden values. -/
noncomputable section
namespace Nunatak.Engine.Laws
open Classical Finset Function Common Nunatak.Protocol

variable {M : EtaMac}

section Projections
variable (e : ZMod (8 * q) ≃ Fin q × Fin 8) (κ : Keys M) (f : Free) (r : Drawn)

theorem build_nonce : (build e κ f r).1.nonce = fun k c => e.symm (f.1 k c, (r.1 (k, c)).1) := rfl
theorem build_nonce_apply (k : Fin cap) (c : Fin 1280) :
    (build e κ f r).1.nonce k c = e.symm (f.1 k c, (r.1 (k, c)).1) := rfl
theorem build_attempt : (build e κ f r).1.attempt = f.2 := rfl
theorem build_eta : (build e κ f r).1.eta = fun a c => (r.2 (a, c)).1 := rfl
theorem build_eta_apply (a : Fin cap) (c : Fin 1536) : (build e κ f r).1.eta a c = (r.2 (a, c)).1 := rfl
theorem build_batchKey : (build e κ f r).1.batchKey = κ.1 := rfl
theorem build_attemptKey : (build e κ f r).1.attemptKey = κ.2 := rfl
theorem build_halves_nonce : (build e κ f r).2 .nonce = fun k c => (r.1 (k, c)).2 := rfl
theorem build_halves_nonce_apply (k : Fin cap) (c : Fin (Side.coords .nonce)) :
    (build e κ f r).2 .nonce k c = (r.1 (k, c)).2 := rfl
theorem build_halves_commit : (build e κ f r).2 .commit = fun a c => (r.2 (a, c)).2 := rfl
theorem build_halves_commit_apply (a : Fin cap) (c : Fin (Side.coords .commit)) :
    (build e κ f r).2 .commit a c = (r.2 (a, c)).2 := rfl

/-- The nonce pieces read the fixed part and the drawn values of the nonce side alone. -/
theorem build_nonce_congr (κ' : Keys M) (r' : Drawn) (h : r.1 = r'.1) :
    (build e κ f r).1.nonce = (build e κ' f r').1.nonce := by
  rw [build_nonce, build_nonce, h]
/-- The halves of the nonce side read the drawn values of the nonce side alone. -/
theorem build_halves_nonce_congr (κ' : Keys M) (f' : Free) (r' : Drawn) (h : r.1 = r'.1) :
    (build e κ f r).2 .nonce = (build e κ' f' r').2 .nonce := by
  rw [build_halves_nonce, build_halves_nonce, h]
end Projections

/-- The parts of hidden values: the keys; the low parts of the nonce pieces and the attempt pieces; and for each coordinate
the top part or the value of `η`, with the halves there. -/
def unbuild (e : ZMod (8 * q) ≃ Fin q × Fin 8) (ω : Hidden M) : Keys M × Free × Drawn :=
  ((ω.1.batchKey, ω.1.attemptKey), (fun k c => (e (ω.1.nonce k c)).1, ω.1.attempt),
    (fun kc => ((e (ω.1.nonce kc.1 kc.2)).2, ω.2 .nonce kc.1 kc.2), fun ac => (ω.1.eta ac.1 ac.2, ω.2 .commit ac.1 ac.2)))

theorem unbuild_build (e : ZMod (8 * q) ≃ Fin q × Fin 8) (x : Keys M × Free × Drawn) :
    unbuild e (build e x.1 x.2.1 x.2.2) = x := by
  obtain ⟨⟨b, a⟩, ⟨ξ, p⟩, ⟨r₁, r₂⟩⟩ := x
  refine Prod.ext rfl (Prod.ext (Prod.ext ?_ rfl) (Prod.ext ?_ rfl))
  · funext k c
    exact congrArg Prod.fst (e.apply_symm_apply (ξ k c, (r₁ (k, c)).1))
  · funext kc
    exact Prod.ext (congrArg Prod.snd (e.apply_symm_apply (ξ kc.1 kc.2, (r₁ (kc.1, kc.2)).1))) rfl

theorem build_unbuild (e : ZMod (8 * q) ≃ Fin q × Fin 8) (ω : Hidden M) :
    build e (unbuild e ω).1 (unbuild e ω).2.1 (unbuild e ω).2.2 = ω := by
  obtain ⟨⟨n, a, η, b, k⟩, h⟩ := ω
  refine Prod.ext ?_ ?_
  · have hn : (fun (k : Fin cap) (c : Fin (5 * 256)) => e.symm ((e (n k c)).1, (e (n k c)).2)) = n := by
      funext k c; exact e.symm_apply_apply (n k c)
    exact congrArg (fun n' => (⟨n', a, η, b, k⟩ : Fields M)) hn
  · funext s; cases s <;> rfl

/-- **The parts are a reparametrization of the hidden values.** -/
def buildEquiv (e : ZMod (8 * q) ≃ Fin q × Fin 8) : Keys M × Free × Drawn ≃ Hidden M where
  toFun x := build e x.1 x.2.1 x.2.2
  invFun := unbuild e
  left_inv := unbuild_build e
  right_inv := build_unbuild e

theorem build_equiv_apply (e : ZMod (8 * q) ≃ Fin q × Fin 8) (x : Keys M × Free × Drawn) :
    buildEquiv e x = build e x.1 x.2.1 x.2.2 := rfl

theorem build_equiv_symm_apply (e : ZMod (8 * q) ≃ Fin q × Fin 8) (ω : Hidden M) :
    (buildEquiv e).symm ω = unbuild e ω := rfl

/-- The uniform law does not depend on the instances that count a type. -/
theorem unif_inst {β : Type} (i i' : Fintype β) (n n' : Nonempty β) : @unif β i n = @unif β i' n' := by
  cases Subsingleton.elim i i'; rfl

section Uniform
set_option synthInstance.maxHeartbeats 1000000
set_option synthInstance.maxSize 100000

/-- **Uniform parts give uniform hidden values.** -/
theorem unif_build (e : ZMod (8 * q) ≃ Fin q × Fin 8) :
    (unif (Keys M × Free × Drawn)).map (fun x => build e x.1 x.2.1 x.2.2) = unif (Hidden M) :=
  unif_map_equiv (buildEquiv e)

/-- A map of uniform hidden values is the map of uniform parts through `build`. -/
theorem unif_hidden_map {γ : Type} (e : ZMod (8 * q) ≃ Fin q × Fin 8) (g : Hidden M → γ) :
    (unif (Hidden M)).map g = (unif (Keys M × Free × Drawn)).map fun x => g (build e x.1 x.2.1 x.2.2) := by
  rw [← unif_build e, PMF.map_comp]; rfl

/-- A pair read from uniform hidden values, whose first part reads the keys alone and whose second part reads the fixed and
drawn parts alone, with one law for every fixed part: its two parts are independent, with these laws. -/
theorem unif_hidden_split {γ δ : Type} (e : ZMod (8 * q) ≃ Fin q × Fin 8) (T : Keys M → γ) (D : Free → Drawn → δ)
    (ν : PMF δ) (g : Hidden M → γ × δ) (hg : ∀ κ f r, g (build e κ f r) = (T κ, D f r))
    (hD : ∀ f, (unif Drawn).map (D f) = ν) :
    (unif (Hidden M)).map g = ((unif (Keys M)).map T).bind fun y => ν.map (y, ·) := by
  rw [unif_hidden_map e]
  simp only [hg]
  exact unif_map_tri T (fun _ (x : Free × Drawn) => D x.1 x.2) ν fun _ => unif_map_mix D ν hD
end Uniform
end Nunatak.Engine.Laws
