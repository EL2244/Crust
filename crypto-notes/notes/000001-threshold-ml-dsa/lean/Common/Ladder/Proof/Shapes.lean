import Common.Ladder.Proof.Room
/-! # Fewer rows and more columns -/
noncomputable section
namespace Common.Ladder
open Classical Finset Function
open scoped ENNReal
variable {Q α β γ : Type} {R : Q → Type} {n m k l : ℕ}

/-- A part of independent draws. -/
theorem each_part (p : PMF β) {ι : Fin m → Fin n} (hι : Injective ι) :
    (each n fun _ => p).map (· ∘ ι) = each m fun _ => p := by
  ext w
  let f : Fin n → β → ℝ≥0∞ := extend ι (fun i x => ind (x = w i)) fun _ _ => 1
  have out : ∀ c ∉ Set.range ι, f c = fun _ => 1 := fun c hc => extend_apply' _ _ _ hc
  have : ∀ v : Fin n → β, ind (v ∘ ι = w) = ∏ c, f c (v c) := fun v => by
    rw [← Fintype.prod_of_injective ι hι (fun i => ind (v (ι i) = w i)) _ (fun c hc => by rw [out c hc])
      fun i => by simp only [f, hι.extend_apply]]
    by_cases h : v ∘ ι = w
    · rw [ind_pos h]; exact (prod_eq_one fun i _ => ind_pos (congrFun h i)).symm
    · obtain ⟨i, hi⟩ := ne_iff.1 h
      rw [ind_neg h]; exact (prod_eq_zero (mem_univ i) (ind_neg hi)).symm
  rw [← mean_ind_eq, mean_map]
  simp only [this]
  rw [mean_each_prod, each_apply']
  exact (Fintype.prod_of_injective ι hι _ _ (fun c hc => by rw [out c hc, mean_const])
    fun i => by simp only [f, hι.extend_apply, mean_ind_eq]).symm
theorem pair_apply (p : PMF α) (p' : PMF β) {Φ : α → β → γ} (hΦ : ∀ a b a' b', Φ a b = Φ a' b' → a = a' ∧ b = b') (a b) :
    (p.bind fun x => p'.map (Φ x)) (Φ a b) = p a * p' b := by
  rw [PMF.bind_apply, tsum_eq_single a, PMF.map_apply, tsum_eq_single b, if_pos rfl]
  · exact fun b' hb => if_neg fun e => hb (hΦ _ _ _ _ e).2.symm
  · intro a' ha; rw [PMF.map_apply, ENNReal.tsum_eq_zero.2, mul_zero]
    exact fun w => if_neg fun e => ha (hΦ _ _ _ _ e).1.symm
theorem div_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).divNat = j :=
  congrArg Prod.fst (finProdFinEquiv.symm_apply_apply (j, e))
theorem mod_pair (j : Fin n) (e : Fin 256) : (finProdFinEquiv (j, e)).modNat = e :=
  congrArg Prod.snd (finProdFinEquiv.symm_apply_apply (j, e))
theorem pair_div_mod (c : Fin (n * 256)) : finProdFinEquiv (c.divNat, c.modNat) = c := finProdFinEquiv.apply_symm_apply c

/-! ## Rows -/
/-- The place of a coefficient among the first rows. -/
def upper (c : Fin (k * 256)) : Fin ((k + 1) * 256) := finProdFinEquiv (c.divNat.castSucc, c.modNat)
theorem upper_injective : Injective (upper (k := k)) := fun c c' e => by
  obtain ⟨e1, e2⟩ := Prod.mk.inj (finProdFinEquiv.injective e)
  rw [← pair_div_mod c, ← pair_div_mod c', Fin.castSucc_injective _ e1, e2]
theorem imageOf_upper (A : MatOf (k + 1) l) (s1 : Vec l ℤ) (s2 : Vec (k + 1) ℤ) :
    imageOf A (s1, s2) ∘ upper = imageOf (A ∘ Fin.castSucc) (s1, s2 ∘ upper) := by
  funext c
  simp only [imageOf, Function.comp, upper, div_pair, mod_pair, modq]
theorem unif_rows : (unif (MatOf (k + 1) l)).map (· ∘ Fin.castSucc) = unif (MatOf k l) := by
  rw [← each_unif, each_part _ (Fin.castSucc_injective _), each_unif]
theorem secret_eq (p : PMF ℤ) : (do pure (← each _ fun _ => p, ← each _ fun _ => p) : PMF (Vec l ℤ × Vec k ℤ)) =
    (each _ fun _ => p).bind fun x => (each _ fun _ => p).map (x, ·) := rfl
theorem same_secret (p : PMF ℤ) (f : Vec l ℤ × Vec k ℤ → Prog Q R α) :
    Same (sample (do pure (← each _ fun _ => p, ← each _ fun _ => p)) >>= f)
      (sample (each _ fun _ => p) >>= fun x => sample (each _ fun _ => p) >>= fun y => f (x, y)) :=
  (Same.sample_bind _ _ f).trans (Same.right _ fun _ => Same.sample_map _ _ f)
theorem drop_row (E : Env Q R) (p : PMF ℤ) (D) : mlweOf E k l p D = mlweOf E (k + 1) l p (dropRow D) := by
  unfold mlweOf lwe
  rw [← unif_rows]
  congr 1 <;> refine Same.pr ((Same.sample_map _ _ _).trans (Same.right _ fun A => ?_)) _
  · refine (same_secret p _).trans (Same.trans (Same.right _ fun x => ?_) (same_secret p _).symm)
    rw [← each_part p (upper_injective (k := k))]
    refine (Same.sample_map _ _ _).trans (Same.right _ fun y => Same.of_eq ?_)
    rw [← imageOf_upper]; rfl
  · rw [← each_unif (k * 256), ← each_part _ (upper_injective (k := k)), each_unif]
    exact Same.sample_map _ _ _

/-! ## Columns -/
def joinVec (u : Vec l β) (v : Vec 1 β) : Vec (l + 1) β := fun c =>
  Fin.snoc (α := fun _ => β) (fun j => u (finProdFinEquiv (j, c.modNat))) (v (finProdFinEquiv (0, c.modNat))) c.divNat
theorem join_left (u : Vec l β) (v : Vec 1 β) (j e) :
    joinVec u v (finProdFinEquiv (Fin.castSucc j, e)) = u (finProdFinEquiv (j, e)) := by
  simp only [joinVec, div_pair, mod_pair, Fin.snoc_castSucc]
theorem join_right (u : Vec l β) (v : Vec 1 β) (e) :
    joinVec u v (finProdFinEquiv (Fin.last l, e)) = v (finProdFinEquiv (0, e)) := by
  simp only [joinVec, div_pair, mod_pair, Fin.snoc_last]
theorem prod_pairs (f : Fin (n * m) → ℝ≥0∞) : ∏ c, f c = ∏ j, ∏ e, f (finProdFinEquiv (j, e)) := by
  rw [← finProdFinEquiv.prod_comp, Fintype.prod_prod_type]
theorem each_join (p : PMF β) : (each ((l + 1) * 256) fun _ => p) =
    (each (l * 256) fun _ => p).bind fun u => (each (1 * 256) fun _ => p).map (joinVec u) := by
  ext w
  obtain ⟨u, v, rfl⟩ : ∃ u v, w = joinVec u v := by
    refine ⟨fun c => w (finProdFinEquiv (c.divNat.castSucc, c.modNat)), fun c => w (finProdFinEquiv (Fin.last l, c.modNat)),
      funext fun c => ?_⟩
    rw [← pair_div_mod c]
    generalize c.divNat = j
    refine Fin.lastCases ?_ (fun j => ?_) j
    · rw [join_right, mod_pair]
    · rw [join_left, div_pair, mod_pair]
  rw [pair_apply _ _ fun a b a' b' e => ⟨funext fun c => ?_, funext fun c => ?_⟩]
  · refine ((each_apply' _ _).trans (prod_pairs (n := l + 1) (m := 256) _)).trans (Eq.symm ?_)
    refine (congrArg₂ (· * ·) ((each_apply' _ u).trans (prod_pairs (n := l) (m := 256) _))
      ((each_apply' _ v).trans (prod_pairs (n := 1) (m := 256) _))).trans ?_
    rw [Fin.prod_univ_castSucc (n := l), Fin.prod_univ_one]
    simp only [join_left, join_right]
  · rw [← pair_div_mod c, ← join_left a b, e, join_left]
  · rw [← pair_div_mod c, Subsingleton.elim c.divNat 0, ← join_right a b, e, join_right]
/-- A matrix with one more column. -/
def joinMat : MatOf k l × MatOf k 1 ≃ MatOf k (l + 1) where
  toFun x i := Fin.snoc (x.1 i) (x.2 i 0)
  invFun A := (fun i => Fin.init (A i), fun i _ => A i (Fin.last l))
  left_inv x := Prod.ext (funext fun i => by simp only [Fin.init_snoc]) (funext fun i => funext fun j => by
    rw [Subsingleton.elim j 0]; simp only [Fin.snoc_last])
  right_inv A := funext fun i => Fin.snoc_init_self _
theorem unif_columns : unif (MatOf k (l + 1)) = (unif (MatOf k l)).bind fun A => (unif (MatOf k 1)).map fun b => joinMat (A, b) := by
  rw [← unif_map_equiv joinMat, unif_prod, PMF.map_bind]
  simp only [PMF.map_comp]; rfl
theorem imageOf_join (A : MatOf k l) (b : MatOf k 1) (u : Vec l ℤ) (v : Vec 1 ℤ) (e : Vec k ℤ) :
    imageOf (joinMat (A, b)) (joinVec u v, e) = imageOf A (u, e) + imageOf b (v, 0) := by
  funext c
  simp only [imageOf, Pi.add_apply, Fin.sum_univ_castSucc (n := l), Fin.sum_univ_one, joinMat, Equiv.coe_fn_mk,
    Fin.snoc_castSucc, Fin.snoc_last, ringMul, modq, join_left, join_right, Pi.zero_apply, Int.cast_zero]
  ring
theorem add_column (E : Env Q R) (p : PMF ℤ) (D) : mlweOf E k (l + 1) p D = mlweOf E k l p (addColumn p D) := by
  unfold mlweOf lwe
  rw [unif_columns]
  congr 1 <;> refine Same.pr ((Same.sample_bind _ _ _).trans (Same.right _ fun A => (Same.sample_map _ _ _).trans ?_)) _
  · calc _ = sample (unif (MatOf k 1)) >>= fun b => sample (do pure (← each _ fun _ => p, ← each _ fun _ => p)) >>= fun s =>
          D (joinMat (A, b)) (imageOf (joinMat (A, b)) s) := rfl
      Same _ (sample (unif (MatOf k 1)) >>= fun b => sample (each _ fun _ => p) >>= fun u => sample (each _ fun _ => p) >>= fun v =>
          sample (each _ fun _ => p) >>= fun e => D (joinMat (A, b)) (imageOf A (u, e) + imageOf b (v, 0))) :=
        Same.right _ fun b => (same_secret p _).trans (by
          rw [each_join]
          refine (Same.sample_bind _ _ _).trans (Same.right _ fun u => (Same.sample_map _ _ _).trans ?_)
          simp only [imageOf_join]; rfl)
      Same _ (sample (each _ fun _ => p) >>= fun u => sample (each _ fun _ => p) >>= fun e => sample (unif (MatOf k 1)) >>= fun b =>
          sample (each _ fun _ => p) >>= fun v => D (joinMat (A, b)) (imageOf A (u, e) + imageOf b (v, 0))) :=
        (Same.sample_comm _ _ _).trans (Same.right _ fun u =>
          (Same.right _ fun b => Same.sample_comm _ _ _).trans (Same.sample_comm _ _ _))
      Same _ _ := (same_secret p fun s => addColumn p D A (imageOf A s)).symm
  · refine Same.trans (Same.right _ fun b => ?_) (Same.sample_comm (unif (Vec k Fq)) (sample (unif (MatOf k 1))) fun t b =>
      sample (each (1 * 256) fun _ => p) >>= fun s => D (joinMat (A, b)) (t + imageOf b (s, 0))).symm
    refine Same.trans ?_ (Same.sample_comm _ _ _).symm
    refine (Same.sample_const (each (1 * 256) fun _ => p) _).symm.trans (Same.right _ fun s => ?_)
    conv_lhs => rw [← unif_add_right (imageOf b (s, 0))]
    exact Same.sample_map _ _ _
theorem shapes : Shapes := by
  refine ⟨fun _ _ E k l p => ⟨drop_row E p, add_column E p⟩, fun D => ?_⟩
  unfold mlweOf World.mlwe65 World.mlwe lwe
  rw [← unif_snd (α := Rho), key_eq]
  congr 1 <;> exact Same.pr (Same.sample_map _ _ _) _
end Common.Ladder
