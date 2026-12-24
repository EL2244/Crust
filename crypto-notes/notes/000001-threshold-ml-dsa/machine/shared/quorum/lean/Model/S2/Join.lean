import Model.S2.Stmt
import Model.QM.Bridge
import Model.QT.One
namespace E2E.S2
open MM Fields Classical Skel Skel.Dist Skel.Q E2E.RO E2E.QM
variable {K : Kem1} {R : Reg' K}

theorem Ev.and {C : Type} {P Q : List C → Prop} (h : Ev P) (h' : Ev Q) : Ev fun zs => P zs ∧ Q zs :=
  let ⟨a, ha⟩ := h; let ⟨b, hb⟩ := h'
  ⟨a ++ b, fun zs n s => ⟨ha zs n fun x hx => s x (List.mem_append_left _ hx), hb zs n fun x hx => s x (List.mem_append_right _ hx)⟩⟩
theorem Ev.mono {C : Type} {P Q : List C → Prop} (h : Ev P) (f : ∀ zs, zs.Nodup → P zs → Q zs) : Ev Q :=
  let ⟨a, ha⟩ := h; ⟨a, fun zs n s => f zs n (ha zs n s)⟩
theorem Ev.list {C ι : Type} {P : ι → List C → Prop} (h : ∀ i, Ev (P i)) (l : List ι) : Ev fun zs => ∀ i ∈ l, P i zs := by
  induction l with
  | nil => exact ⟨[], fun _ _ _ _ hi => nomatch hi⟩
  | cons a l ih => exact ((h a).and ih).mono fun zs _ x i hi => (List.mem_cons.1 hi).elim (fun e => e ▸ x.1) (x.2 i)
theorem Ev.supp {C ι : Type} {P : ι → List C → Prop} (h : ∀ i, Ev (P i)) (d : Dist ι) : Ev fun zs => ∀ i, d.Supp i → P i zs :=
  (Ev.list h (d.atoms.map Prod.fst)).mono fun _ _ x i ⟨w, hw, _⟩ => x i (List.mem_map.2 ⟨(i, w), hw, rfl⟩)
theorem E_affine {ι : Type} (d : Dist ι) (X : ι → Rat) {f t : Rat} (hf : 0 ≤ f) (ht : 0 ≤ t) :
    d.E (fun i => f * (X i + t)) ≤ f * (d.E X + t) := by
  rw [E_mul_left, E_add]
  have := E_le_const d (f := fun _ => t) ht (fun _ _ => Rat.le_refl)
  exact Rat.mul_le_mul_of_nonneg_left (by grind) hf
theorem around_le {F G : List (Call K) → Env → (Bytes → Y) → Table Bytes Y → Rat} {f t : Rat} (hf : 0 ≤ f) (ht : 0 ≤ t) {zs}
    (h : ∀ E, envLaw.Supp E → ∀ u, ((readAll R.y0 R.toReg.pts).run (lazy (univ Y)) []).Supp u → F zs E u.1 u.2 ≤ f * (G zs E u.1 u.2 + t)) :
    around R (F zs) ≤ f * (around R (G zs) + t) :=
  Rat.le_trans (E_mono_supp fun E hE => Rat.le_trans (E_mono_supp (h E hE)) (E_affine _ _ hf ht)) (E_affine envLaw _ hf ht)
theorem ev_around {P : Env → (Bytes → Y) → Table Bytes Y → List (Call K) → Prop} (h : ∀ E h τ, Ev (P E h τ)) :
    Ev fun zs => ∀ E, envLaw.Supp E → ∀ u, ((readAll R.y0 R.toReg.pts).run (lazy (univ Y)) []).Supp u → P E u.1 u.2 zs :=
  Ev.supp (fun E => Ev.supp (fun u : (Bytes → Y) × Table Bytes Y => h E u.1 u.2) _) envLaw

theorem w_nn (k : Nat) : (0 : Rat) ≤ 1 / 2 ^ k := div_nonneg' (by decide) (Rat.pow_nonneg (by decide))
theorem nn (n : Nat) : (0 : Rat) ≤ n := Rat.natCast_nonneg
theorem inv1 {e a : Rat} (h : 0 < e) (ha : 0 ≤ a) : 0 ≤ a + e⁻¹ := Rat.add_nonneg ha (inv_nonneg' (Rat.le_of_lt h))
theorem pw {e : Rat} (h : 0 < e) (n : Nat) : 0 ≤ (1 + e) ^ n := Rat.pow_nonneg (by grind)
theorem facD_nn {e₁ e₃ : Rat} (h₁ : 0 < e₁) (h₃ : 0 < e₃) (q n : Nat) : 0 ≤ facD e₁ e₃ q n := Rat.mul_nonneg (pw h₁ _) (pw h₃ _)
theorem facB_nn {e₁ e₂ e₃ : Rat} (h₁ : 0 < e₁) (h₂ : 0 < e₂) (h₃ : 0 < e₃) (q np n : Nat) : 0 ≤ facB e₁ e₂ e₃ q np n :=
  Rat.mul_nonneg (Rat.mul_nonneg (pw h₁ _) (pw h₂ _)) (pw h₃ _)
theorem collP_nn (q n : Nat) : 0 ≤ collP q n := Rat.mul_nonneg (Rat.mul_nonneg (by decide) (Rat.pow_nonneg (nn _))) (w_nn _)
theorem A {a b : Rat} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a + b := Rat.add_nonneg h k
theorem M {a b : Rat} (h : 0 ≤ a) (k : 0 ≤ b) : 0 ≤ a * b := Rat.mul_nonneg h k
theorem errD_nn {γ e₁ e₃ : Rat} (hγ : 0 ≤ γ) (h₁ : 0 < e₁) (h₃ : 0 < e₃) (q n ne nd : Nat) : 0 ≤ errD γ e₁ e₃ q n ne nd := by
  have f : (0 : Rat) ≤ 4 := by decide
  exact A (A (A (M (by decide) (M (M (nn _) (nn _)) (w_nn _))) (M (M (nn _) (A (nn _) (nn _))) hγ))
    (M (inv1 h₁ (by decide)) (M (nn _) (M f (M (nn _) (w_nn _)))))) (M (M (inv1 h₃ (by decide)) (M (nn _) (w_nn _))) (M f (nn _)))

theorem ar {a b c d e f g k x y z w : Rat} (h1 : a ≤ 1 * (b + 0)) (h2 : b ≤ f * (c + x)) (h3 : c ≤ d + k) (h4 : d ≤ g * (e + y))
    (h5 : e ≤ 1 * (w + z)) (hf : 0 ≤ f) (hg : 0 ≤ g) : a ≤ f * (g * (w + z + y) + k + x) := by
  have i : g * (e + y) ≤ g * (w + z + y) := Rat.mul_le_mul_of_nonneg_left (by grind) hg
  have j : f * (c + x) ≤ f * (g * (w + z + y) + k + x) := Rat.mul_le_mul_of_nonneg_left (by grind) hf
  grind

theorem spare_bound (R : Reg' K) (zs : List (Call K)) (cap : Caps) (κ a : Rat) (qH qM : Nat) {u : Nat} {V F : (Call K → Big) → Rat}
    (h : ∀ g, V g ≤ QT.keyPart cap κ a (F g) u qH qM) : spare R zs V ≤ QT.keyPart cap κ a (spare R zs F) u qH qM := by
  have m : (tabs (univ Big) R.y0' zs).mass = 1 := tabs_mass ⟨nodup_univ, mem_univ⟩ _ _
  refine Rat.le_trans (E_mono _ h) (le_of_eq' ?_)
  unfold QT.keyPart spare
  simp only [E_add, E_mul_left, E_const, m, Rat.one_mul]

end E2E.S2
