import Common.Ladder.Statement.Convolve
import Common.Ladder.Proof.Law
/-! # Adding an independent value to the secret -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q A S T α β γ : Type} {R : Q → Type}

theorem pmf_bind (p : PMF α) (f : α → PMF β) : p >>= f = p.bind f := rfl
theorem pmf_pure (a : α) : (pure a : PMF α) = PMF.pure a := rfl
theorem pmf_map (f : α → β) (p : PMF α) : f <$> p = p.map f := rfl
theorem conv_eq [Add β] (p p' : PMF β) : conv p p' = p.bind fun x => p'.map (x + ·) := rfl
theorem unif_map_equiv [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] (e : α ≃ β) : (unif α).map e = unif β := by
  ext b
  rw [PMF.map_apply, tsum_eq_single (e.symm b) fun i hi => if_neg fun h => hi (by rw [h, Equiv.symm_apply_apply])]
  simp only [Equiv.apply_symm_apply, if_true, PMF.uniformOfFintype_apply, Fintype.card_congr e]
theorem unif_prod [Fintype α] [Nonempty α] [Fintype β] [Nonempty β] :
    unif (α × β) = (unif α).bind fun a => (unif β).map (a, ·) := by
  ext ⟨a, b⟩
  rw [PMF.bind_apply, tsum_eq_single a fun i hi => by
    rw [PMF.map_apply]; simp [Prod.ext_iff, Ne.symm hi]]
  rw [PMF.map_apply, tsum_eq_single b fun i hi => by simp [Prod.ext_iff, Ne.symm hi]]
  simp only [if_true, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul]
  rw [ENNReal.mul_inv (by simp) (by simp)]
theorem unif_add_right [AddGroup T] [Fintype T] (c : T) : (unif T).map (· + c) = unif T :=
  unif_map_equiv (Equiv.addRight c)

/-! ## Independent coordinates -/
theorem each_succ (n : ℕ) (p : Fin (n + 1) → PMF β) :
    each (n + 1) p = (p 0).bind fun a => (each n fun i => p i.succ).map (Fin.cons a) := rfl
theorem each_map (n : ℕ) (p : Fin n → PMF α) (g : Fin n → α → β) :
    each n (fun i => (p i).map (g i)) = (each n p).map fun v i => g i (v i) := by
  induction n with
  | zero => simp only [each, pmf_pure, PMF.pure_map]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    simp only [each_succ, ih, PMF.bind_map, PMF.map_bind, PMF.map_comp]
    congr 1; funext a; simp only [Function.comp_def]; congr 1; funext v i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
theorem each_conv [Add β] (n : ℕ) (p p' : Fin n → PMF β) :
    each n (fun i => conv (p i) (p' i)) = conv (each n p) (each n p') := by
  induction n with
  | zero => simp only [each, pmf_pure, conv_eq, PMF.pure_bind, PMF.pure_map]; congr 1; exact Subsingleton.elim _ _
  | succ n ih =>
    rw [each_succ, each_succ, each_succ, ih]
    simp only [conv_eq, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.bind_bind, Function.comp_def]
    congr 1; funext a
    rw [PMF.bind_comm]
    congr 1; funext v; congr 1; funext a'; congr 1; funext v' i
    refine Fin.cases ?_ (fun i => ?_) i <;> simp
theorem each_unif [Fintype β] [Nonempty β] (n : ℕ) : each n (fun _ => unif β) = unif (Fin n → β) := by
  induction n with
  | zero => ext v; simp [each, pmf_pure, PMF.pure_apply, Subsingleton.elim v Fin.elim0]
  | succ n ih =>
    rw [each_succ, ih, ← unif_map_equiv (Fin.consEquiv fun _ : Fin (n + 1) => β), unif_prod, PMF.map_bind]
    simp only [PMF.map_comp]; rfl
theorem boxInt_eq (n : ℕ) (lo : ℤ) (w : ℕ) : boxInt n lo w = each _ fun _ => interval lo w := by
  unfold boxInt interval
  simp only [pmf_map]
  rw [each_map _ (fun _ => unif (Fin (w + 1))) fun _ v => lo + v.val, each_unif]
theorem indep₂_eq (p1 p2) : indep₂ p1 p2 = (each _ p1).bind fun x => (each _ p2).map (x, ·) := rfl
theorem key_eq : Stock.key = indep₂ (fun _ => nine) fun _ => nine := by
  unfold Stock.key indep₂; rw [boxInt_eq, boxInt_eq]
theorem indep₂_conv (p1 p1' p2 p2') : indep₂ (fun i => conv (p1 i) (p1' i)) (fun i => conv (p2 i) (p2' i)) =
    conv (indep₂ p1 p2) (indep₂ p1' p2') := by
  simp only [indep₂_eq, each_conv]
  simp only [conv_eq, PMF.bind_map, PMF.map_bind, PMF.map_comp, PMF.bind_bind, Function.comp_def]
  congr 1; funext a
  rw [PMF.bind_comm]; rfl

/-! ## The image is additive -/
theorem ringMul_add' {n : ℕ} {S : Type} [CommRing S] (a : Fin 256 → S) (v v' : Vec n S) (j k) :
    ringMul a (v + v') j k = ringMul a v j k + ringMul a v' j k := by
  simp only [ringMul, Pi.add_apply, mul_add, sum_add_distrib]
theorem image_add' (A : Mat) (s s' : Pair) : image A (s + s') = image A s + image A s' := by
  have m : ∀ {n} (v v' : Vec n ℤ), modq (v + v') = modq v + modq v' := fun v v' => by funext i; simp [modq]
  have a : ∀ v v', A.app (v + v') = A.app v + A.app v' := fun v v' => by
    funext c; simp only [Mat.app, ringMul_add', sum_add_distrib, Pi.add_apply]
  simp only [image, Prod.fst_add, Prod.snd_add, m, a]; abel

/-! ## The claims -/
theorem widen_real [Add S] [Add T] (f : A → S → T) (χ ν : PMF S) (D : A → T → Prog Q R Prop) (a : A)
    (hf : ∀ s s', f a (s + s') = f a s + f a s') :
    Same (do D a (f a (← sample (conv χ ν)))) (do widen f ν D a (f a (← sample χ))) := by
  refine (Same.sample_bind χ _ _).trans (Same.right _ fun s => ?_)
  refine (Same.sample_map ν (s + ·) _).trans (.of_eq ?_)
  simp only [widen, hf]
theorem widen_uniform [AddGroup T] [Fintype T] (f : A → S → T) (ν : PMF S) (D : A → T → Prog Q R Prop) (a : A) :
    Same (do widen f ν D a (← sample (unif T))) (do D a (← sample (unif T))) := by
  refine (Same.sample_comm (unif T) (sample ν) fun t s => D a (t + f a s)).trans ?_
  refine (Same.right _ fun s => ?_).trans (Same.sample_const ν _)
  conv_rhs => rw [← unif_add_right (f a s)]
  exact (Same.sample_map (unif T) (· + f a s) (D a)).symm
theorem lwe_conv [Add S] [AddGroup T] [Fintype T] (E : Env Q R) (pub : Prog Q R A) (f : A → S → T)
    (χ ν : PMF S) (D) (hf : ∀ a s s', f a (s + s') = f a s + f a s') :
    lwe E pub f (conv χ ν) D = lwe E pub f χ (widen f ν D) := by
  unfold lwe
  rw [(Same.right pub fun a => widen_real f χ ν D a (hf a)).pr E, (Same.right pub fun a => widen_uniform f ν D a).pr E]
theorem mlwe_conv (W : World) (χ ν : PMF Pair) (D) : W.mlwe (conv χ ν) D = W.mlwe χ (widenM ν D) :=
  lwe_conv _ _ _ _ _ _ fun a => image_add' a.2
theorem convolution : Convolution := ⟨fun _ _ _ _ _ _ _ _ E pub f χ ν D => lwe_conv E pub f χ ν D, mlwe_conv⟩

theorem interval_nine (lo : ℤ) (m : ℕ) :
    interval lo (9 * m + 8) = conv nine ((fun x => 9 * x + lo + 4) <$> interval 0 m) := by
  unfold nine interval
  let e : Fin (8 + 1) × Fin (m + 1) ≃ Fin (9 * m + 8 + 1) :=
    (Equiv.prodComm _ _).trans (finProdFinEquiv.trans (finCongr (by ring)))
  rw [← unif_map_equiv e, unif_prod]
  simp only [pmf_map, conv_eq, PMF.bind_map, PMF.map_bind, PMF.map_comp, Function.comp_def]
  congr 1; funext a; congr 1; funext b
  simp only [e, Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk, finCongr_apply, Fin.val_cast,
    finProdFinEquiv_apply_val]
  push_cast; ring
theorem coefficients : Coefficients :=
  ⟨fun _ _ => by rw [indep₂_conv, key_eq], fun W _ _ D => by rw [indep₂_conv, ← key_eq, mlwe_conv],
    interval_nine, boxInt_eq⟩
end Common.Ladder
