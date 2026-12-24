import NistP.Formulas.LowerBound.Sums

/-!
# Top forms along a program

Give the variables positive weights. `tops w W d` is the space of the parts of weight `d` of those members of `W` that have no
higher part. A product adds at most one form `h` to one of these spaces: the product of two older forms, or a form below an older
one that this product cancels (`exists_step`). It serves `PlaneProducts`.
-/
namespace NistP.LowerBound.Tops

open MvPolynomial

variable {K : Type*} [Field K] (w : Fin 3 → ℕ)

/-- The grading by weight, as a homomorphism to polynomials in `T`. -/
noncomputable def gw : A K →ₐ[K] Polynomial (A K) := aeval fun i => Polynomial.C (X i) * Polynomial.X ^ w i

theorem gw_X (i : Fin 3) : gw w (X i : A K) = Polynomial.C (X i) * Polynomial.X ^ w i := aeval_X _ i

theorem eval_one_gw (f : A K) : (gw w f).eval 1 = f := by
  induction f using MvPolynomial.induction_on with
  | C c => simp [gw]
  | add f g hf hg => simp [hf, hg]
  | mul_X f i hf => simp [hf, gw_X]

/-- The weight of the highest part. -/
noncomputable def dg (f : A K) : ℕ := (gw w f).natDegree

/-- The part of weight `d`. -/
noncomputable def co (d : ℕ) : A K →ₗ[K] A K := (Polynomial.lcoeff (A K) d).restrictScalars K ∘ₗ (gw w).toLinearMap

theorem co_apply (d : ℕ) (f : A K) : co w d f = (gw w f).coeff d := rfl

/-- The polynomials of weight at most `d`. -/
noncomputable def upTo (K : Type*) [Field K] (d : ℕ) : Submodule K (A K) where
  carrier := {f | dg w f ≤ d}
  add_mem' := fun h h' => by
    simp only [Set.mem_setOf_eq, dg, map_add] at *
    exact (Polynomial.natDegree_add_le _ _).trans (max_le h h')
  zero_mem' := by simp [dg]
  smul_mem' := fun c _ h => by
    simp only [Set.mem_setOf_eq, dg, map_smul] at *
    exact (Polynomial.natDegree_smul_le c _).trans h

/-- The parts of weight `d` of the members of `W` without higher parts. -/
noncomputable def tops (W : Submodule K (A K)) (d : ℕ) : Submodule K (A K) := (W ⊓ upTo w K d).map (co w d)

variable {w} {W : Submodule K (A K)} {d : ℕ} {f g : A K}

theorem mem_tops {t : A K} : t ∈ tops w W d ↔ ∃ y ∈ W, dg w y ≤ d ∧ co w d y = t :=
  ⟨fun ⟨y, hy, e⟩ => ⟨y, hy.1, hy.2, e⟩, fun ⟨y, h, h', e⟩ => ⟨y, ⟨h, h'⟩, e⟩⟩

theorem tops_mono {W' : Submodule K (A K)} (h : W ≤ W') (d : ℕ) : tops w W d ≤ tops w W' d :=
  Submodule.map_mono (inf_le_inf_right _ h)

theorem co_of_lt (h : dg w f < d) : co w d f = 0 := Polynomial.coeff_eq_zero_of_natDegree_lt h

theorem co_dg_ne (h : f ≠ 0) : co w (dg w f) f ≠ 0 :=
  Polynomial.leadingCoeff_ne_zero.2 fun h0 => h (by
    rw [← eval_one_gw w f, show gw w f = 0 from h0, Polynomial.eval_zero])

theorem dg_lt (h : dg w f ≤ d) (h0 : co w d f = 0) (hd : d ≠ 0) : dg w f < d :=
  h.lt_of_ne fun e => by
    by_cases hf : f = 0
    · simp [hf, dg] at e; exact hd e.symm
    · exact co_dg_ne hf (e ▸ h0)

theorem le_dg (h : co w d f ≠ 0) : d ≤ dg w f := Polynomial.le_natDegree_of_ne_zero h

theorem dg_add_le {f g : A K} (hf : dg w f ≤ d) (hg : dg w g ≤ d) : dg w (f + g) ≤ d := (upTo w K d).add_mem hf hg
theorem dg_sub_le {f g : A K} (hf : dg w f ≤ d) (hg : dg w g ≤ d) : dg w (f - g) ≤ d := (upTo w K d).sub_mem hf hg
theorem dg_smul_le (c : K) (hf : dg w f ≤ d) : dg w (c • f) ≤ d := (upTo w K d).smul_mem c hf

theorem dg_mul_le {i j : ℕ} (hf : dg w f ≤ i) (hg : dg w g ≤ j) : dg w (f * g) ≤ i + j := by
  rw [dg, map_mul]; exact Polynomial.natDegree_mul_le.trans (add_le_add hf hg)

theorem co_mul {i j : ℕ} (hf : dg w f ≤ i) (hg : dg w g ≤ j) : co w (i + j) (f * g) = co w i f * co w j g := by
  rw [co_apply, map_mul]; exact Polynomial.coeff_mul_add_eq_of_natDegree_le hf hg

theorem eq_C_of_dg (hw : ∀ i, w i ≠ 0) (h : dg w f = 0) : ∃ c, f = C c := by
  have : ∀ f : A K, ∃ c, (gw w f).coeff 0 = C c := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => exact ⟨c, by simp [gw]⟩
    | add f g hf hg => obtain ⟨c, hc⟩ := hf; obtain ⟨c', hc'⟩ := hg; exact ⟨c + c', by simp [hc, hc']⟩
    | mul_X f i hf => exact ⟨0, by simp [gw_X, (hw i).symm]⟩
  obtain ⟨c, hc⟩ := this f
  exact ⟨c, by rw [← eval_one_gw w f, Polynomial.eq_C_of_natDegree_eq_zero h, hc, Polynomial.eval_C]⟩

theorem dg_mul (hf : f ≠ 0) (hg : g ≠ 0) : dg w (f * g) = dg w f + dg w g :=
  le_antisymm (dg_mul_le le_rfl le_rfl) (le_dg (by
    rw [co_mul le_rfl le_rfl]; exact mul_ne_zero (co_dg_ne hf) (co_dg_ne hg)))

/-- Products of two members of `W + ⟨p⟩`. -/
theorem exists_mul_add {W' : Submodule K (A K)} {p : A K} (hp : p ∈ W') (le : W ≤ W') (h : W' ≤ W ⊔ Submodule.span K {p})
    {y : A K} (hy : y ∈ W' * W') : ∃ a ∈ W', ∃ z ∈ W * W, y = p * a + z := by
  refine Submodule.mul_induction_on hy (fun f hf g hg => ?_) fun f g ⟨a, ha, z, hz, e⟩ ⟨a', ha', z', hz', e'⟩ =>
    ⟨a + a', add_mem ha ha', z + z', add_mem hz hz', by rw [e, e']; ring⟩
  obtain ⟨α, u, hu, rfl⟩ := mem_step.1 (h hf)
  obtain ⟨β, v, hv, e⟩ := mem_step.1 (h hg)
  exact ⟨α • g + β • u, add_mem (W'.smul_mem α hg) (W'.smul_mem β (le hu)), u * v, Submodule.mul_mem_mul hu hv, by
    rw [e]; simp only [smul_eq_C_mul]; ring⟩

theorem dg_le_of_mul {M : ℕ} (hM : ∀ f ∈ W, dg w f ≤ M) {z : A K} (hz : z ∈ W * W) : dg w z ≤ M + M :=
  Submodule.mul_induction_on hz (fun f hf g hg => dg_mul_le (hM f hf) (hM g hg)) fun _ _ => dg_add_le

/-- A member of `W + ⟨y⟩` below the weight of `y`, if all of `W` is below it, lies in `W`. -/
theorem mem_of_dg_lt {y : A K} (hy : co w d y ≠ 0) (hW : ∀ v ∈ W, dg w v < d) (hf : f ∈ W ⊔ Submodule.span K {y})
    (lt : dg w f < d) : f ∈ W := by
  obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hf
  have := co_of_lt lt
  rw [map_add, map_smul, co_of_lt (hW v hv), add_zero, smul_eq_zero] at this
  simpa [this.resolve_right hy] using hv

/-- A form of weight `d`. -/
def Form (w : Fin 3 → ℕ) (t : A K) (d : ℕ) : Prop := gw w t = Polynomial.C t * Polynomial.X ^ d

theorem Form.dg_le {t : A K} (h : Form w t d) : dg w t ≤ d := by
  rw [dg, h]; exact Polynomial.natDegree_C_mul_X_pow_le ..

theorem Form.co {t : A K} (h : Form w t d) (e : ℕ) : co w e t = if e = d then t else 0 := by
  rw [co_apply, h, Polynomial.coeff_C_mul_X_pow]

theorem Form.mem_tops {t : A K} (h : Form w t d) (ht : t ∈ W) : t ∈ tops w W d :=
  Tops.mem_tops.2 ⟨t, ht, h.dg_le, by rw [h.co, if_pos rfl]⟩

theorem constantCoeff_of_mem_tops {t : A K} (h : t ∈ tops w W d) (hd : d ≠ 0) : constantCoeff t = 0 := by
  obtain ⟨y, -, -, rfl⟩ := Tops.mem_tops.1 h
  have e : (Polynomial.mapRingHom (constantCoeff : A K →+* K)).comp (gw w).toRingHom
      = Polynomial.C.comp constantCoeff := by
    refine ringHom_ext (fun c => by simp [gw]) fun i => by simp [gw_X]
  have := congrArg (·.coeff d) (RingHom.congr_fun e y)
  rw [co_apply]
  simpa [Polynomial.coeff_C, hd] using this

/-- `G` is no product of two polynomials without constant term. -/
def NoSplit (G : A K) : Prop := ∀ t t' : A K, constantCoeff t = 0 → constantCoeff t' = 0 → G ≠ t * t'

theorem noSplit_of_irreducible (φ : A K →ₐ[K] A K) (hφ : ∀ i, constantCoeff (φ (X i)) = 0) {G : A K}
    (h : Irreducible (φ G)) : NoSplit G := fun t t' ht ht' e => by
  have z : ∀ f, constantCoeff (φ f) = constantCoeff f := fun f => by
    induction f using MvPolynomial.induction_on with
    | C c => simp [algHom_C]
    | add f g hf hg => simp [hf, hg]
    | mul_X f i hf => simp [hφ]
  rcases h.isUnit_or_isUnit (by rw [e, map_mul]) with hu | hu
  · exact (hu.map constantCoeff).ne_zero (by rw [z, ht])
  · exact (hu.map constantCoeff).ne_zero (by rw [z, ht'])

/-- One step of a program, from `W` to `W'`, adds the form `h` of weight `d` (which may be zero). -/
structure Step (w : Fin 3 → ℕ) (W W' : Submodule K (A K)) (d : ℕ) (h : A K) : Prop where
  le : W ≤ W'
  same : ∀ e, e ≠ d → tops w W' e ≤ tops w W e
  new : tops w W' d ≤ tops w W d ⊔ Submodule.span K {h}
  gen : ∃ y ∈ W' ⊓ (W ⊔ W * W), dg w y ≤ d ∧ co w d y = h ∧ W' ≤ W ⊔ Submodule.span K {y}
  how : (h = 0 ∧ d = 0) ∨ h ≠ 0 ∧ ((∃ i j, ∃ t ∈ tops w W i, ∃ t' ∈ tops w W j, i ≠ 0 ∧ j ≠ 0 ∧ i + j = d ∧ h = t * t') ∨
    ∃ f ∈ W, ∃ g ∈ W, ∃ v ∈ W, d < dg w f + dg w g ∧ dg w f ≠ 0 ∧ dg w g ≠ 0 ∧ dg w v = dg w f + dg w g ∧
      dg w (f * g - v) ≤ d ∧ co w d (f * g - v) = h)

theorem Step.refl : Step w W W 0 0 := ⟨le_rfl, fun _ _ => le_rfl, le_sup_left,
  ⟨0, zero_mem _, by simp [dg], by simp, le_sup_left⟩, .inl ⟨rfl, rfl⟩⟩

theorem exists_step (hw : ∀ i, w i ≠ 0) (h1 : (1 : A K) ∈ W) (hf : f ∈ W) (hg : g ∈ W) :
    ∃ d h, Step w W (W ⊔ Submodule.span K {f * g}) d h := by
  classical
  by_cases triv : f * g ∈ W
  · rw [sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 triv)]
    exact ⟨0, 0, .refl⟩
  have pos : ∀ {f g : A K}, g ∈ W → f * g ∉ W → dg w f ≠ 0 := fun {f g} hg hn h0 => by
    obtain ⟨c, rfl⟩ := eq_C_of_dg hw h0
    exact hn (by rw [← smul_eq_C_mul]; exact W.smul_mem c hg)
  have f0 := pos hg triv
  have g0 := pos hf (mul_comm f g ▸ triv)
  have ex : ∃ d, ∃ v ∈ W, dg w (f * g - v) ≤ d := ⟨_, 0, zero_mem _, le_rfl⟩
  have min : ∀ v ∈ W, Nat.find ex ≤ dg w (f * g - v) := fun v hv => Nat.find_min' ex ⟨v, hv, le_rfl⟩
  have key : ∀ v ∈ W, dg w (f * g - v) ≤ Nat.find ex → (∀ e, e ≠ Nat.find ex →
      tops w (W ⊔ Submodule.span K {f * g}) e ≤ tops w W e) ∧ tops w (W ⊔ Submodule.span K {f * g}) (Nat.find ex)
        ≤ tops w W (Nat.find ex) ⊔ Submodule.span K {co w (Nat.find ex) (f * g - v)} := fun v hv hd => by
    have all : ∀ e, ∀ t ∈ tops w (W ⊔ Submodule.span K {f * g}) e, ∃ c : K, ∃ s ∈ tops w W e,
        t = c • co w e (f * g - v) + s ∧ (c ≠ 0 → Nat.find ex ≤ e) := fun e t ht => by
      obtain ⟨y, hy, dy, rfl⟩ := mem_tops.1 ht
      obtain ⟨c, u, hu, rfl⟩ := mem_step.1 hy
      by_cases hc : c = 0
      · exact ⟨0, _, mem_tops.2 ⟨u, hu, by simpa [hc] using dy, rfl⟩, by simp [hc], fun h => absurd rfl h⟩
      have le : Nat.find ex ≤ e := by
        refine (min (-(c⁻¹ • u)) (neg_mem (W.smul_mem _ hu))).trans ?_
        have := dg_smul_le c⁻¹ dy
        rwa [smul_add, inv_smul_smul₀ hc, ← sub_neg_eq_add] at this
      have e' : c • (f * g) + u = c • (f * g - v) + (c • v + u) := by rw [smul_sub]; abel
      refine ⟨c, _, mem_tops.2 ⟨c • v + u, add_mem (W.smul_mem c hv) hu, ?_, rfl⟩, by rw [e', map_add, map_smul],
        fun _ => le⟩
      have := dg_sub_le dy (dg_smul_le c (hd.trans le))
      rwa [e', add_sub_cancel_left] at this
    refine ⟨fun e he t ht => ?_, fun t ht => ?_⟩
    · obtain ⟨c, s, hs, rfl, le⟩ := all e t ht
      by_cases hc : c = 0
      · simpa [hc] using hs
      · rwa [co_of_lt (hd.trans_lt ((le hc).lt_of_ne he.symm)), smul_zero, zero_add]
    · obtain ⟨c, s, hs, rfl, -⟩ := all _ t ht
      exact mem_step.2 ⟨c, s, hs, rfl⟩
  have gen : ∀ v ∈ W, f * g - v ∈ (W ⊔ Submodule.span K {f * g}) ⊓ (W ⊔ W * W) ∧
      W ⊔ Submodule.span K {f * g} ≤ W ⊔ Submodule.span K {f * g - v} := fun v hv =>
    ⟨⟨sub_mem (new_mem _ _) (Submodule.mem_sup_left hv), sub_mem (Submodule.mem_sup_right (Submodule.mul_mem_mul hf hg))
      (Submodule.mem_sup_left hv)⟩, sup_le le_sup_left ((Submodule.span_singleton_le_iff_mem _ _).2
        (mem_step.2 ⟨1, v, hv, by simp⟩))⟩
  have ne : ∀ v ∈ W, dg w (f * g - v) ≤ Nat.find ex → co w (Nat.find ex) (f * g - v) ≠ 0 := fun v hv hd => by
    rw [← le_antisymm hd (min v hv)]
    exact co_dg_ne fun h0 => triv (sub_eq_zero.1 h0 ▸ hv)
  have up := dg_mul_le (w := w) (f := f) (g := g) le_rfl le_rfl
  rcases (show Nat.find ex ≤ dg w f + dg w g from (min 0 (zero_mem _)).trans (by simpa using up)).eq_or_lt with e | lt
  · obtain ⟨k₁, k₂⟩ := key 0 (zero_mem _) (by simpa [e] using up)
    refine ⟨_, _, le_sup_left, k₁, k₂, ⟨_, (gen 0 (zero_mem _)).1, by simpa [e] using up, rfl, (gen 0 (zero_mem _)).2⟩,
      .inr ⟨ne 0 (zero_mem _) (by simpa [e] using up), .inl ⟨_, _, _, mem_tops.2 ⟨f, hf, le_rfl, rfl⟩, _,
      mem_tops.2 ⟨g, hg, le_rfl, rfl⟩, f0, g0, e.symm, ?_⟩⟩⟩
    rw [sub_zero, e, co_mul le_rfl le_rfl]
  · obtain ⟨v, hv, hd⟩ := Nat.find_spec ex
    obtain ⟨k₁, k₂⟩ := key v hv hd
    refine ⟨_, _, le_sup_left, k₁, k₂, ⟨_, (gen v hv).1, hd, rfl, (gen v hv).2⟩, .inr ⟨ne v hv hd,
      .inr ⟨f, hf, g, hg, v, hv, lt, f0, g0, le_antisymm ?_ (le_dg ?_), hd, rfl⟩⟩⟩
    · simpa using dg_sub_le up (hd.trans lt.le)
    · have := co_of_lt (hd.trans_lt lt)
      rw [map_sub, co_mul le_rfl le_rfl, sub_eq_zero] at this
      rw [← this]
      exact mul_ne_zero (co_dg_ne fun h => f0 (by simp [h, dg])) (co_dg_ne fun h => g0 (by simp [h, dg]))

/-! ## Lists of forms -/

/-- The span of the forms of weight `e` in a list. -/
noncomputable def sp (L : List (ℕ × A K)) (e : ℕ) : Submodule K (A K) := Submodule.span K {h | (e, h) ∈ L}

theorem mem_sp_nil {e : ℕ} {t : A K} : t ∈ sp [] e ↔ t = 0 := by simp [sp]

theorem mem_sp_cons {L : List (ℕ × A K)} {e : ℕ} {h t : A K} :
    t ∈ sp ((d, h) :: L) e ↔ ∃ c : K, ∃ s ∈ sp L e, t = (if d = e then c • h else 0) + s := by
  split_ifs with he
  · have : {h' | (e, h') ∈ (d, h) :: L} = insert h {h' | (e, h') ∈ L} := by ext; simp [he]
    rw [sp, this, Submodule.span_insert, sup_comm, mem_step]; rfl
  · have : {h' | (e, h') ∈ (d, h) :: L} = {h' | (e, h') ∈ L} := by ext; simp [Ne.symm he]
    rw [sp, this]; simp [sp]

theorem sp_mono {L L' : List (ℕ × A K)} (h : L ⊆ L') (e : ℕ) : sp L e ≤ sp L' e :=
  Submodule.span_mono fun _ hm => h hm

theorem sp_eq_zero {L : List (ℕ × A K)} {e : ℕ} {t : A K} (ht : t ∈ sp L e) (h : e ∉ L.map Prod.fst) : t = 0 := by
  have : {h | (e, h) ∈ L} = ∅ := Set.eq_empty_of_forall_notMem fun x hx => h (List.mem_map.2 ⟨_, hx, rfl⟩)
  simpa [sp, this] using ht

/-- The list `L` spans the top forms of `W`. -/
def Desc (w : Fin 3 → ℕ) (W : Submodule K (A K)) (L : List (ℕ × A K)) : Prop := ∀ e, tops w W e ≤ sp L e

theorem Desc.mono {L L' : List (ℕ × A K)} (h : Desc w W L) (le : L ⊆ L') : Desc w W L' :=
  fun e => (h e).trans (sp_mono le e)

theorem Desc.dg_mem {L : List (ℕ × A K)} (h : Desc w W L) (hf : f ∈ W) (h0 : dg w f ≠ 0) : dg w f ∈ L.map Prod.fst := by
  by_contra hn
  exact co_dg_ne (fun h => h0 (by simp [h, dg])) (sp_eq_zero (h _ (mem_tops.2 ⟨f, hf, le_rfl, rfl⟩)) hn)

/-- A value whose top form is new adds just that form. -/
theorem Desc.add {L : List (ℕ × A K)} (h : Desc w W L) {y : A K} (hd : dg w y ≤ d) (hn : co w d y ∉ sp L d) :
    Desc w (W ⊔ Submodule.span K {y}) ((d, co w d y) :: L) := fun e t ht => by
  obtain ⟨z, hz, dz, rfl⟩ := mem_tops.1 ht
  obtain ⟨c, v, hv, rfl⟩ := mem_step.1 hz
  have dv : ∀ m, d ≤ m → e ≤ m → dg w v ≤ m := fun m h₁ h₂ => by
    simpa using dg_sub_le (dz.trans h₂) (dg_smul_le c (hd.trans h₁))
  by_cases hc : c = 0
  · exact mem_sp_cons.2 ⟨0, _, h e (mem_tops.2 ⟨v, hv, by simpa [hc] using dz, rfl⟩), by simp [hc]⟩
  rcases Nat.lt_or_ge e d with lt | le
  · have := co_of_lt (dz.trans_lt lt)
    rw [map_add, map_smul] at this
    refine absurd ((Submodule.smul_mem_iff _ hc).1 ?_) hn
    rw [eq_neg_of_add_eq_zero_left this]
    exact neg_mem (h d (mem_tops.2 ⟨v, hv, dv d le_rfl lt.le, rfl⟩))
  · refine mem_sp_cons.2 ⟨c, _, h e (mem_tops.2 ⟨v, hv, dv e le le_rfl, rfl⟩), ?_⟩
    rw [map_add, map_smul]
    split_ifs with he
    · rw [he]
    · rw [co_of_lt (hd.trans_lt (le.lt_of_ne he)), smul_zero]

theorem Desc.dg_le {L : List (ℕ × A K)} (h : Desc w W L) {M : ℕ} (hM : ∀ e ∈ L.map Prod.fst, e ≤ M) (hf : f ∈ W) :
    dg w f ≤ M := by
  by_cases h0 : dg w f = 0
  · omega
  · exact hM _ (h.dg_mem hf h0)

theorem desc_inputs (hw : ∀ i, w i ≠ 0) :
    Desc w (inputs K (Fin 3)) [(0, 1), (w 0, X 0), (w 1, X 1), (w 2, X 2)] := by
  rintro e _ ⟨y, ⟨hy, -⟩, rfl⟩
  refine (Submodule.span_le (p := (sp _ e).comap (co w e))).2 ?_ hy
  have fm : ∀ {t : A K} {d : ℕ}, Form w t d → (d, t) ∈ [(0, 1), (w 0, X 0), (w 1, X 1), (w 2, X 2)] →
      co w e t ∈ sp [(0, 1), (w 0, X 0), (w 1, X 1), (w 2, X 2)] e := fun {t d} ht hm => by
    rw [ht.co]
    split_ifs with he
    · exact Submodule.subset_span (he ▸ hm)
    · exact zero_mem _
  rintro _ (rfl | ⟨i, rfl⟩)
  · exact fm (d := 0) (by simp [Form]) (by simp)
  · exact fm (gw_X w i) (by fin_cases i <;> simp)

namespace Step
variable {W' : Submodule K (A K)} {h : A K} {L : List (ℕ × A K)} (s : Step w W W' d h) (D : Desc w W L)
include s D

theorem desc : Desc w W' ((d, h) :: L) := fun e t ht => by
  by_cases he : d = e
  · subst he
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 (s.new ht)
    exact mem_sp_cons.2 ⟨c, v, D _ hv, by simp⟩
  · exact mem_sp_cons.2 ⟨0, t, D _ (s.same e (Ne.symm he) ht), by simp [he]⟩

/-- The new form is a product of two older ones, or lies below one. -/
theorem cases : (h = 0 ∧ d = 0) ∨ (∃ i ∈ L.map Prod.fst, ∃ j ∈ L.map Prod.fst, ∃ t ∈ sp L i, ∃ t' ∈ sp L j,
      i ≠ 0 ∧ j ≠ 0 ∧ i + j = d ∧ h = t * t') ∨
    ∃ i ∈ L.map Prod.fst, ∃ j ∈ L.map Prod.fst, i ≠ 0 ∧ j ≠ 0 ∧ d < i + j ∧ i + j ∈ L.map Prod.fst := by
  rcases s.how with H | ⟨h0, ⟨i, j, t, ht, t', ht', i0, j0, e, rfl⟩ | ⟨f, hf, g, hg, v, hv, lt, f0, g0, e, -⟩⟩
  · exact .inl H
  · exact .inr (.inl ⟨i, by_contra fun hn => h0 (by rw [sp_eq_zero (D _ ht) hn, zero_mul]), j,
      by_contra fun hn => h0 (by rw [sp_eq_zero (D _ ht') hn, mul_zero]), t, D _ ht, t', D _ ht', i0, j0, e, rfl⟩)
  · exact .inr (.inr ⟨_, D.dg_mem hf f0, _, D.dg_mem hg g0, f0, g0, lt, e ▸ D.dg_mem hv (by omega)⟩)

theorem le_two_mul {M : ℕ} (hM : ∀ e ∈ L.map Prod.fst, e ≤ M) : d ≤ 2 * M := by
  rcases s.cases D with ⟨-, rfl⟩ | ⟨i, hi, j, hj, -, -, -, -, -, -, rfl, -⟩ | ⟨i, hi, j, hj, -, -, lt, -⟩
  · omega
  · have := hM i hi; have := hM j hj; omega
  · have := hM i hi; have := hM j hj; omega

omit D in
theorem keep {e : ℕ} {G : A K} (hn : G ∉ tops w W e) (he : d ≠ e) : G ∉ tops w W' e :=
  fun hG => hn (s.same e he.symm hG)

omit D in
/-- A form `G` that comes in at this step can stand for the new form. -/
theorem enter {e : ℕ} {G : A K} (hG : G ∈ tops w W' e) (hn : G ∉ tops w W e) :
    d = e ∧ ∃ c : K, c ≠ 0 ∧ ∃ v ∈ tops w W e, G = c • h + v := by
  by_cases he : e = d
  · subst he
    obtain ⟨c, v, hv, rfl⟩ := mem_step.1 (s.new hG)
    exact ⟨rfl, c, fun hc => hn (by simpa [hc] using hv), v, hv, rfl⟩
  · exact absurd (s.same e he hG) hn

theorem desc_enter {e : ℕ} {G : A K} (hG : G ∈ tops w W' e) (hn : G ∉ tops w W e) : Desc w W' ((e, G) :: L) := by
  obtain ⟨rfl, c, hc, v, hv, rfl⟩ := s.enter hG hn
  intro e t ht
  obtain ⟨c', u, hu, rfl⟩ := mem_sp_cons.1 (s.desc D e ht)
  by_cases he : d = e
  · subst he
    exact mem_sp_cons.2 ⟨c' * c⁻¹, u - (c' * c⁻¹) • v, sub_mem hu (Submodule.smul_mem _ _ (D _ hv)), by
      simp only [if_true, smul_add, smul_smul, inv_mul_cancel_right₀ hc]; abel⟩
  · exact mem_sp_cons.2 ⟨0, u, hu, by simp [he]⟩

/-- How a form comes in: as a product plus older forms of its weight, or below an older form. -/
theorem enter_cases {e : ℕ} {G : A K} (hG : G ∈ tops w W' e) (hn : G ∉ tops w W e) :
    (∃ i j, ∃ t ∈ tops w W i, ∃ t' ∈ tops w W j, ∃ v ∈ sp L e, i ≠ 0 ∧ j ≠ 0 ∧ i + j = e ∧ G = t * t' + v) ∨
    ∃ i ∈ L.map Prod.fst, ∃ j ∈ L.map Prod.fst, i ≠ 0 ∧ j ≠ 0 ∧ e < i + j ∧ i + j ∈ L.map Prod.fst := by
  obtain ⟨rfl, c, -, v, hv, rfl⟩ := s.enter hG hn
  rcases s.how with ⟨rfl, -⟩ | ⟨-, ⟨i, j, t, ht, t', ht', i0, j0, e, rfl⟩ | ⟨f, hf, g, hg, v, hv, lt, f0, g0, e, -⟩⟩
  · exact absurd (by simpa using hv) hn
  · exact .inl ⟨i, j, c • t, Submodule.smul_mem _ c ht, t', ht', v, D _ hv, i0, j0, e, by rw [smul_mul_assoc]⟩
  · exact .inr ⟨_, D.dg_mem hf f0, _, D.dg_mem hg g0, f0, g0, lt, e ▸ D.dg_mem hv (by omega)⟩

/-- An irreducible form needs an older form of at least its weight. -/
theorem partner {e : ℕ} {G : A K} (hG : G ∈ tops w W' e) (hn : G ∉ tops w W e) (hi : NoSplit G) :
    ∃ e' ∈ L.map Prod.fst, e ≤ e' := by
  rcases s.enter_cases D hG hn with ⟨i, j, t, ht, t', ht', v, hv, i0, j0, -, e'⟩ | ⟨i, -, j, -, -, -, lt, hm⟩
  · by_contra hc
    rw [sp_eq_zero hv fun hm => hc ⟨_, hm, le_rfl⟩, add_zero] at e'
    exact hi _ _ (constantCoeff_of_mem_tops ht i0) (constantCoeff_of_mem_tops ht' j0) e'
  · exact ⟨_, hm, lt.le⟩

end Step

section Order
variable {R : Type*} [CommRing R] [Algebra K R] {U₀ U V T : Submodule K R} {k : ℕ}

theorem _root_.NistP.LowerBound.Reach.finrank_le (h : Reach U₀ k V) (fg : U₀.FG) :
    V.FG ∧ Module.finrank K V ≤ Module.finrank K U₀ + k := by
  induction h with
  | base => exact ⟨fg, le_rfl⟩
  | step _ _ _ ih =>
    have := Module.Finite.iff_fg.2 ih.1
    exact ⟨ih.1.sup (Submodule.fg_span_singleton _), (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
      (by rw [← add_assoc]; exact add_le_add ih.2 ((finrank_span_le_card _).trans (by simp)))⟩

/-- If `k` products give `k` new dimensions of targets, they give nothing else. -/
theorem _root_.NistP.LowerBound.Reach.le_sup (h : Reach U₀ k V) (fg : U₀.FG) (hT : T ≤ V) (hd : Disjoint U₀ T)
    (hk : k ≤ Module.finrank K T) : V ≤ U₀ ⊔ T := by
  obtain ⟨fgV, le⟩ := h.finrank_le fg
  have := Module.Finite.iff_fg.2 fgV
  have := Module.Finite.iff_fg.2 fg
  have := Submodule.finiteDimensional_of_le hT
  have e := Submodule.finrank_sup_add_finrank_inf_eq U₀ T
  rw [hd.eq_bot, finrank_bot] at e
  exact (Submodule.eq_of_le_of_finrank_le (sup_le h.base_le hT) (by omega)).ge

/-- The step at which a program leaves `U`. -/
theorem _root_.NistP.LowerBound.Reach.exists_exit (h : Reach U₀ k V) (h₀ : U₀ ≤ U) {y : R}
    (le : V ≤ U ⊔ Submodule.span K {y}) (hn : ¬V ≤ U) : ∃ f ∈ U, ∃ g ∈ U, y ∈ U ⊔ Submodule.span K {f * g} := by
  induction h with
  | base => exact absurd h₀ hn
  | @step k V f g _ hf hg ih =>
    by_cases hV : V ≤ U
    · obtain ⟨c, u, hu, e⟩ := mem_step.1 (le (new_mem V (f * g)))
      have hc : c ≠ 0 := fun hc => hn (sup_le hV ((Submodule.span_singleton_le_iff_mem _ _).2 (by simpa [e, hc] using hu)))
      exact ⟨f, hV hf, g, hV hg, mem_step.2 ⟨c⁻¹, -(c⁻¹ • u), neg_mem (U.smul_mem _ hu), by
        rw [e, smul_add, inv_smul_smul₀ hc, add_neg_cancel_right]⟩⟩
    · exact ih (le_sup_left.trans le) hV

theorem _root_.NistP.LowerBound.Reach.map_eq {S : Type*} [CommRing S] [Algebra K S] (φ : R →ₐ[K] S) (h : Reach U₀ k V) :
    Reach (U₀.map φ.toLinearMap) k (V.map φ.toLinearMap) := by
  induction h with
  | base => exact .base
  | @step k V f g _ hf hg ih =>
    rw [Submodule.map_sup, Submodule.map_span, Set.image_singleton, AlgHom.toLinearMap_apply, map_mul]
    exact ih.step ⟨f, hf, rfl⟩ ⟨g, hg, rfl⟩

end Order

/-- A program of at most five multiplications as five steps. -/
theorem exists_steps (hw : ∀ i, w i ≠ 0) {V₀ : Submodule K (A K)} (h1 : (1 : A K) ∈ V₀) {k : ℕ} (h : Reach V₀ k W)
    (hk : k ≤ 5) :
    ∃ W₁ W₂ W₃ W₄ W₅ d₁ h₁ d₂ h₂ d₃ h₃ d₄ h₄ d₅ h₅, Step w V₀ W₁ d₁ h₁ ∧ Step w W₁ W₂ d₂ h₂ ∧ Step w W₂ W₃ d₃ h₃ ∧
      Step w W₃ W₄ d₄ h₄ ∧ Step w W₄ W₅ d₅ h₅ ∧ W ≤ W₅ ∧ Reach V₀ 1 W₁ ∧ Reach V₀ 2 W₂ ∧ Reach V₀ 3 W₃ := by
  obtain ⟨W₅, r₅, le⟩ := h.pad hk
  obtain ⟨W₄, f₅, g₅, r₄, hf₅, hg₅, rfl⟩ := r₅.succ_inv
  obtain ⟨W₃, f₄, g₄, r₃, hf₄, hg₄, rfl⟩ := r₄.succ_inv
  have r₃' := r₃
  obtain ⟨W₂, f₃, g₃, r₂, hf₃, hg₃, rfl⟩ := r₃.succ_inv
  have r₂' := r₂
  obtain ⟨W₁, f₂, g₂, r₁, hf₂, hg₂, rfl⟩ := r₂.succ_inv
  have r₁' := r₁
  obtain ⟨W₀, f₁, g₁, r₀, hf₁, hg₁, rfl⟩ := r₁.succ_inv
  obtain rfl := r₀.zero_inv
  obtain ⟨d₁, h₁, s₁⟩ := exists_step hw h1 hf₁ hg₁
  obtain ⟨d₂, h₂, s₂⟩ := exists_step hw (r₁'.base_le h1) hf₂ hg₂
  obtain ⟨d₃, h₃, s₃⟩ := exists_step hw (r₂'.base_le h1) hf₃ hg₃
  obtain ⟨d₄, h₄, s₄⟩ := exists_step hw (r₃'.base_le h1) hf₄ hg₄
  obtain ⟨d₅, h₅, s₅⟩ := exists_step hw (s₄.le (r₃'.base_le h1)) hf₅ hg₅
  exact ⟨_, _, _, _, _, _, _, _, _, _, _, _, _, _, _, s₁, s₂, s₃, s₄, s₅, le, r₁', r₂', r₃'⟩

end NistP.LowerBound.Tops
