import IncrementalProofs.BlockCube
import IncrementalProofs.TWiseIndependence
/-! Shears and h on blocks, with their extensions; the shear bounds for them. -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law
variable {K : Type} [Field K] [Fintype K] {lam : ℕ}

abbrev Bits (u : ℕ) := Fin u → ZMod 2
def zb : ZMod 2 ≃ Bool := finTwoEquiv
abbrev hl (lam n : ℕ) := bits lam n / 2
abbrev hr (lam n : ℕ) := bits lam n - bits lam n / 2
theorem hlr (lam n : ℕ) : hl lam n + hr lam n = bits lam n := by unfold hl hr; omega
/-- coordinates after j: xL the first floor half, xR the rest -/
def spx (X : Type) (lam n : ℕ) : Pt X lam n ≃ (Fin (hl lam n) → X) × (Fin (hr lam n) → X) where
  toFun p := (low (hlr lam n) (toB n p), high (hlr lam n) (toB n p))
  invFun z := ofB n (merge (hlr lam n) z.1 z.2)
  left_inv p := by
    refine Eq.trans (congrArg _ (funext fun i => ?_)) (of_to n p)
    simp only [merge, low, high]; split_ifs
    · rfl
    · congr 1; ext; simp; omega
  right_inv z := by
    simp only [to_of]
    ext i <;> simp [merge, low, high]
def zbs (u : ℕ) : Bits u ≃ (Fin u → Bool) := Equiv.arrowCongr (Equiv.refl _) zb
def spl (lam n : ℕ) : Row lam n ≃ Bits (hl lam n) × Bits (hr lam n) :=
  (spx Bool lam n).trans ((zbs _).symm.prodCongr (zbs _).symm)
theorem bits_sub {u : ℕ} (a b : Bits u) : a - b = a + b := funext fun _ => CharTwo.sub_eq_add _ _

theorem TW.equiv {H X Y Y' : Type} [Fintype H] [Fintype Y] [Fintype Y'] {μ : Law H} {h : H → X → Y}
    {t : ℕ} (hw : TW μ h t) (e : Y ≃ Y') : TW μ (fun η x => e (h η x)) t := by
  intro s hs f
  rw [← Fintype.card_congr e, ← hw s hs (fun x => e.symm (f x))]
  simp only [Equiv.eq_symm_apply]

def PM.comp {d n1 n2 n3 : ℕ} {f : Row lam n1 → Row lam n2} {f' : Row lam n2 → Row lam n3}
    {F : Row lam n1 → Row lam n3} (φ : PM K d f) (φ' : PM K d f') (h : ∀ y, F y = f' (f y)) :
    PM K (d * d + 2 * d) F where
  fx p := φ'.fx (φ.fx p)
  agree y := by rw [φ.agree, φ'.agree, h]
  deg i := TDeg.mono (le_of_eq (by ring)) ((φ'.deg i).comp φ)

variable [Algebra (ZMod 2) K] [CharP K 2] (g : ℕ → K) {t : ℕ}
theorem bv_zbs {u : ℕ} (a : Bits u) : (bv (zbs u a) : _ → K) = fun i => algebraMap _ K (a i) := by
  funext i
  show (if zb (a i) = true then (1:K) else 0) = _
  generalize a i = z
  fin_cases z
  · exact (if_neg (by decide)).trans (map_zero _).symm
  · exact (if_pos (by decide)).trans (map_one _).symm
theorem spx_bvn (n : ℕ) (y : Row lam n) : spx K lam n (bvn n y) =
    (fun i => algebraMap _ K ((spl lam n y).1 i), fun i => algebraMap _ K ((spl lam n y).2 i)) := by
  rw [← bv_zbs, ← bv_zbs]
  simp only [spl, Equiv.trans_apply, Equiv.prodCongr_apply, Prod.map_fst, Prod.map_snd,
    Equiv.apply_symm_apply]
  show (low _ (toB n _), high _ (toB n _)) = _
  rw [toB_bvn]; rfl
theorem bv_append {a b : ℕ} (x : Fin a → Bool) (y : Fin b → Bool) :
    (bv (Fin.append x y) : _ → K) = Fin.append (bv x) (bv y) := by
  funext i; refine Fin.addCases (fun i => ?_) (fun i => ?_) i <;> simp [bv]

/-- h(j,x) for the coin P -/
noncomputable def hj {u : ℕ} (v : ℕ) (P : Fin t → K) (z : Blk lam × Bits u) : Bits v :=
  hfam (fun i => g i) (fun i => g i) P (Fin.append z.1 (zbs u z.2))
/-- the extension h^_i -/
noncomputable def hX {a : ℕ} (P : Fin t → K) (i : ℕ) (w : Fin a → K) : K :=
  hext (fun i => g i) (Module.finrank (ZMod 2) K) t (g i) (fun n => if h : n < t then P ⟨n, h⟩ else 0) w
theorem hX_bv {a v : ℕ} (P : Fin t → K) (i : Fin v) (w : Fin a → Bool) :
    hX g P i (bv w) = algebraMap _ K (hfam (fun i => g i) (fun i : Fin v => g i) P w i) := by
  rw [hX, hext_eq_hfam (fun i => g i) (fun i : Fin v => g i)]; simp
theorem hX_hj {u v : ℕ} (P : Fin t → K) (i : Fin v) (j : Blk lam) (a : Bits u) :
    hX g P i (Fin.append (bv j) fun i => algebraMap _ K (a i)) = algebraMap _ K (hj g v P (j, a) i) := by
  rw [← bv_zbs, ← bv_append, hX_bv]; rfl
theorem deg_hX {a n d : ℕ} (hd : Nat.log 2 t ≤ d) (P : Fin t → K) (i : ℕ) {w : Pt K lam n → Fin a → K}
    (hw : ∀ i, Deg 1 fun p => w p i) : Deg d fun p => hX g P i (w p) :=
  TDeg.mono (by omega) (TDeg.comp (tdeg_hext _ _ t _ _) hw)
theorem deg_app {a b n d : ℕ} {x : Pt K lam n → Fin a → K} {y : Pt K lam n → Fin b → K}
    (hx : ∀ i, Deg d fun p => x p i) (hy : ∀ i, Deg d fun p => y p i) (i) :
    Deg d fun p => Fin.append (x p) (y p) i := by
  refine Fin.addCases (fun i => ?_) (fun i => ?_) i
  · simpa only [Fin.append_left] using hx i
  · simpa only [Fin.append_right] using hy i
theorem deg_spx {n n' d : ℕ} {x : Pt K lam n' → Fin (hl lam n) → K} {y : Pt K lam n' → Fin (hr lam n) → K}
    (hx : ∀ i, Deg d fun p => x p i) (hy : ∀ i, Deg d fun p => y p i) (i) :
    Deg d fun p => toB n ((spx K lam n).symm (x p, y p)) i := by
  show Deg d fun p => toB n (ofB n (merge _ (x p) (y p))) i
  simp only [to_of, merge]
  split_ifs
  · exact hx _
  · exact hy _
theorem deg_L {n d : ℕ} (i) : Deg (d+1) fun p : Pt K lam (n+1) => (spx K lam n p.2).1 i := (deg_co _).snd
theorem deg_R {n d : ℕ} (i) : Deg (d+1) fun p : Pt K lam (n+1) => (spx K lam n p.2).2 i := (deg_co _).snd

theorem Deg.add' {n d : ℕ} {x y : Pt K lam n → K} (hx : Deg d x) (hy : Deg d y) :
    Deg d fun p => x p + y p := TDeg.add hx hy

noncomputable def hsR (n : ℕ) (P : Fin t → K) (y : Row lam (n+1)) : Row lam (n+1) :=
  (y.1, (spl lam n).symm ((spl lam n y.2).1, (spl lam n y.2).2 + hj g _ P (y.1, (spl lam n y.2).1)))
noncomputable def hsL (n : ℕ) (P : Fin t → K) (y : Row lam (n+1)) : Row lam (n+1) :=
  (y.1, (spl lam n).symm ((spl lam n y.2).1 + hj g _ P (y.1, (spl lam n y.2).2), (spl lam n y.2).2))
noncomputable def hsRx (n : ℕ) (P : Fin t → K) : PM K (Nat.log 2 t - 1) (hsR (lam := lam) g n P) where
  fx p := (p.1, (spx K lam n).symm ((spx K lam n p.2).1,
    fun i => (spx K lam n p.2).2 i + hX g P i (Fin.append p.1 (spx K lam n p.2).1)))
  agree y := Prod.ext rfl ((spx K lam n).injective (by
    simp only [bvn, hsR, spx_bvn, Equiv.apply_symm_apply, hX_hj, Pi.add_apply, map_add]))
  deg := deg_pair deg_fst (deg_spx deg_L fun i =>
    (deg_R i).add' (deg_hX g (by omega) P i (deg_app (deg_fst (d := 0)) (deg_L (d := 0)))))
noncomputable def hsLx (n : ℕ) (P : Fin t → K) : PM K (Nat.log 2 t - 1) (hsL (lam := lam) g n P) where
  fx p := (p.1, (spx K lam n).symm
    (fun i => (spx K lam n p.2).1 i + hX g P i (Fin.append p.1 (spx K lam n p.2).2), (spx K lam n p.2).2))
  agree y := Prod.ext rfl ((spx K lam n).injective (by
    simp only [bvn, hsL, spx_bvn, Equiv.apply_symm_apply, hX_hj, Pi.add_apply, map_add]))
  deg := deg_pair deg_fst (deg_spx (fun i =>
    (deg_L i).add' (deg_hX g (by omega) P i (deg_app (deg_fst (d := 0)) (deg_R (d := 0))))) deg_R)

/-- kap on B^((n+1) lam); the coin is (P1,P2) -/
noncomputable def kapI (n : ℕ) (P : (Fin t → K) × (Fin t → K)) : Equiv.Perm (Row lam (n+1)) :=
  (Equiv.prodCongr (Equiv.refl (Blk lam)) (spl lam n)).trans
    ((shear (hj g _ P.1) (hj g _ P.2)).trans (Equiv.prodCongr (Equiv.refl (Blk lam)) (spl lam n).symm))
/-- dx + 1 = floor(lg t)^2 -/
def dxI (t : ℕ) := (Nat.log 2 t - 1) * (Nat.log 2 t - 1) + 2 * (Nat.log 2 t - 1)
theorem dxI_eq {t : ℕ} (h : 2 ≤ t) : dxI t + 1 = Nat.log 2 t ^ 2 := by
  obtain ⟨d, hd⟩ : ∃ d, Nat.log 2 t = d + 1 := ⟨_, (Nat.succ_pred_eq_of_pos (Nat.log_pos (by norm_num) h)).symm⟩
  simp only [dxI, hd, Nat.add_sub_cancel]; ring
noncomputable def kapxI (n : ℕ) (P : (Fin t → K) × (Fin t → K)) : PM K (dxI t) (kapI (lam := lam) g n P) :=
  (hsRx g n P.1).comp (hsLx g n P.2) fun y => by
    simp only [hsL, hsR, Equiv.apply_symm_apply]; rfl
noncomputable def kinvxI (n : ℕ) (P : (Fin t → K) × (Fin t → K)) :
    PM K (dxI t) (kapI (lam := lam) g n P).symm :=
  (hsLx g n P.2).comp (hsRx g n P.1) fun y => by
    simp only [hsL, hsR, Equiv.apply_symm_apply, ← bits_sub]; rfl
noncomputable def hhI (A : ℕ) (P : Fin t → K) (y : Row lam A) : Blk lam :=
  zbs lam (hfam (fun i => g i) (fun i => g i) P (toB A y))
noncomputable def hxI (A : ℕ) (P : Fin t → K) : PH K (dxI t) (hhI (lam := lam) g A P) where
  hx p i := hX g P i (toB A p)
  agree y := by funext i; rw [toB_bvn, hX_bv, hhI, bv_zbs]
  deg i := deg_hX g (by unfold dxI; omega) P i deg_co

variable {g}
theorem li_le {M v : ℕ} (hg : LinearIndependent (ZMod 2) (fun i : Fin M => g i)) (h : v ≤ M) :
    LinearIndependent (ZMod 2) (fun i : Fin v => g i) :=
  hg.comp (Fin.castLE h) (Fin.castLE_injective h)
theorem tw_hj {M u v : ℕ} (hg : LinearIndependent (ZMod 2) (fun i : Fin M => g i)) (hu : lam + u ≤ M)
    (hv : v ≤ M) : TW (unif (Fin t → K)) (hj (lam := lam) (u := u) g v) t :=
  tw_poly (fun z : Blk lam × Bits u => ang (fun i => g i) (Fin.append z.1 (zbs u z.2)))
    (fun z z' e => by
      have := Prod.mk.inj ((Fin.appendEquiv lam u).injective (a₁ := (z.1, zbs u z.2))
        (a₂ := (z'.1, zbs u z'.2)) (ang_injective (li_le hg hu) e))
      exact Prod.ext this.1 ((zbs u).injective this.2)) _ (trVec_surj (li_le hg hv)) t

theorem second_shear_inst {M A k : ℕ} (hk : 2 ≤ k) (hg : LinearIndependent (ZMod 2) (fun i : Fin M => g i))
    (hM : (A+1) * lam ≤ M) (E : Finset (Row lam (A+1))) (hE : k * 2 ^ lam ≤ E.card) :
    dens (fun h : Fin (4*k) → K => ∀ y, ((hhI g A h y, y) : Row lam (A+1)) ∉ E) ≤ (1/2) ^ k := by
  rw [← pr_unif]
  rw [add_mul, ← bits_eq] at hM
  exact second_shear_bound hk ((tw_poly _ ((ang_injective (li_le hg (by omega))).comp (eB Bool lam A).injective)
    _ (trVec_surj (li_le (v := lam) hg (by omega))) (4*k)).equiv (zbs lam)) E (by
      simp only [Fintype.card_fun, Fintype.card_bool, Fintype.card_fin]; exact hE)

theorem first_shear_inst {M A n e k : ℕ} (hk : 6 ≤ k) (hg : LinearIndependent (ZMod 2) (fun i : Fin M => g i))
    (hM : (n+1) * lam ≤ M) (hA : A < n)
    (ha : (e+1) ^ 2 ≤ 2 ^ ((A+1) * lam / 2)) (E : Finset (Row lam (n+1))) (hE : E.card ≤ e + 1) :
    dens (fun κ => (E.image fun p => (kapI (t := 4*k) g n κ p).2).card + 4 * k ^ 2 < E.card)
      ≤ (1/2) ^ k := by
  let ι : Row lam (n+1) ≃ _ := Equiv.prodCongr (Equiv.refl (Blk lam)) (spl lam n)
  have hle : (A+1) * lam ≤ n * lam := Nat.mul_le_mul_right _ hA
  rw [add_mul, ← bits_eq] at hM
  rw [← bits_eq lam n] at hle
  have c0 : (E.map ι.toEmbedding).card ^ 2 ≤ 2 ^ (hl lam n) := by
    rw [Finset.card_map]
    exact ((Nat.pow_le_pow_left hE 2).trans ha).trans
      (Nat.pow_le_pow_right (by norm_num) (by unfold hl; omega))
  have h1 := hlr lam n
  have := first_shear_bound hk
    ((tw_hj (t := 4*k) (u := hl lam n) (v := hr lam n) hg (by omega) (by omega)).mono (by omega))
    ((tw_hj (t := 4*k) (u := hr lam n) (v := hl lam n) hg (by omega) (by omega)).mono (by omega))
    (E.map ι.toEmbedding) (by simpa using c0)
    (by simpa using c0.trans (Nat.pow_le_pow_right (by norm_num) (by unfold hl hr; omega)))
  rw [unif_prod] at this
  refine le_trans (dens_mono fun κ hκ => ?_) this
  rw [Finset.card_map]
  refine lt_of_le_of_lt (Nat.add_le_add_right ?_ _) hκ
  refine Finset.card_le_card_of_injOn (spl lam n).symm (fun y hy => ?_)
    (spl lam n).symm.injective.injOn
  simp only [Finset.coe_image, Finset.coe_map] at hy ⊢
  obtain ⟨_, ⟨p, hp, rfl⟩, rfl⟩ := hy
  exact ⟨p, hp, rfl⟩

#print axioms kapxI
#print axioms kinvxI
#print axioms hxI
#print axioms first_shear_inst
#print axioms second_shear_inst
end IncrementalProofs
