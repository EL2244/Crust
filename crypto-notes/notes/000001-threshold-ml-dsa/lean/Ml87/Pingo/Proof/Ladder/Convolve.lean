import Ml87.Pingo.Statement.Ladder
import Ml87.Glaze.Common.Ladder.Proof.Convolve
import Ml87.Glaze.Common.Tools.Same
-- A copy of parts of `Common.Ladder.Proof.Convolve` and `Wide` at the constants of ML-DSA-87.
/-! # Adding an independent value to the secret -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A S T α β γ : Type} {R : Q → Type}

theorem pmf_map (f : α → β) (p : PMF α) : f <$> p = p.map f := rfl
theorem unif_add_right [AddGroup T] [Fintype T] (c : T) : (unif T).map (· + c) = unif T :=
  unif_map_equiv (Equiv.addRight c)

theorem boxInt_eq (n : ℕ) (lo : ℤ) (w : ℕ) : boxInt n lo w = each _ fun _ => interval lo w := by
  unfold boxInt interval
  simp only [pmf_map]
  rw [each_map _ (fun _ => unif (Fin (w + 1))) fun _ v => lo + v.val, each_unif]
theorem key_eq : Stock.key = indep₂ (fun _ => five) fun _ => five := by
  unfold Stock.key indep₂; rw [boxInt_eq, boxInt_eq]
theorem ringMul_add' {n : ℕ} {S : Type} [CommRing S] (a : Fin 256 → S) (v v' : Vec n S) (j k) :
    ringMul a (v + v') j k = ringMul a v j k + ringMul a v' j k := by
  simp only [ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem image_add' (A : Mat) (s s' : Pair) : image A (s + s') = image A s + image A s' := by
  have m : ∀ {n} (v v' : Vec n ℤ), modq (v + v') = modq v + modq v' := fun v v' => by funext i; simp [modq]
  have a : ∀ v v', A.app (v + v') = A.app v + A.app v' := fun v v' => by
    funext c; simp only [Mat.app, ringMul_add', sum_add_distrib, Pi.add_apply]
  simp only [image, Prod.fst_add, Prod.snd_add, m, a]; abel

theorem widen_real [Add S] [Add T] (f : A → S → T) (χ ν : PMF S) (D : A → T → Prog Q R Prop) (a : A)
    (hf : ∀ s s', f a (s + s') = f a s + f a s') :
    Prog.Same (do D a (f a (← sample (conv χ ν)))) (do widen f ν D a (f a (← sample χ))) := by
  refine (Prog.Same.sample_bind χ _ _).trans (Prog.Same.right _ fun s => ?_)
  refine (Prog.Same.sample_map ν (s + ·) _).trans (.of_eq ?_)
  simp only [widen, hf]
theorem widen_uniform [AddGroup T] [Fintype T] (f : A → S → T) (ν : PMF S) (D : A → T → Prog Q R Prop) (a : A) :
    Prog.Same (do widen f ν D a (← sample (unif T))) (do D a (← sample (unif T))) := by
  refine (Prog.Same.sample_comm (unif T) (sample ν) fun t s => D a (t + f a s)).trans ?_
  refine (Prog.Same.right _ fun s => ?_).trans (Prog.Same.sample_const ν _)
  conv_rhs => rw [← unif_add_right (f a s)]
  exact (Prog.Same.sample_map (unif T) (· + f a s) (D a)).symm
theorem lwe_conv [Add S] [AddGroup T] [Fintype T] (E : Env Q R) (pub : Prog Q R A) (f : A → S → T)
    (χ ν : PMF S) (D) (hf : ∀ a s s', f a (s + s') = f a s + f a s') :
    lwe E pub f (conv χ ν) D = lwe E pub f χ (widen f ν D) := by
  unfold lwe
  rw [(Prog.Same.right pub fun a => widen_real f χ ν D a (hf a)).pr E, (Prog.Same.right pub fun a => widen_uniform f ν D a).pr E]
theorem mlwe_conv (W : World) (χ ν : PMF Pair) (D) : W.mlwe (conv χ ν) D = W.mlwe χ (widenM ν D) :=
  lwe_conv _ _ _ _ _ _ fun a => image_add' a.2
theorem interval_five (lo : ℤ) (m : ℕ) :
    interval lo (5 * m + 4) = conv five ((fun x => 5 * x + lo + 2) <$> interval 0 m) := by
  unfold five interval
  let e : Fin (4 + 1) × Fin (m + 1) ≃ Fin (5 * m + 4 + 1) :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by ring)))
  rw [← unif_map_equiv e, unif_prod]
  simp only [pmf_map, conv_eq, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1; funext a; congr 1; funext b
  simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val]
  push_cast; ring
theorem coefficients : Coefficients :=
  ⟨fun _ _ => by rw [indep₂_conv, key_eq], fun W _ _ D => by rw [indep₂_conv, ← key_eq, mlwe_conv],
    interval_five, boxInt_eq⟩
theorem conv_restAt {a1 a2 : ℝ} (u : Vec 7 ℝ × Vec 8 ℝ) : conv Stock.key (restAt a1 a2 u) =
    indep₂ (fun i => conv five (rest a1 (u.1 i))) fun i => conv five (rest a2 (u.2 i)) := (coefficients.1 _ _).symm
end Common.Ladder
