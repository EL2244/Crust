import LowerBounds.Joint.Proof.Pool

/-! # Secret material is spent

Let `Wⱼ` be the pairs of material and key that make the first `j` answers zero. Two independent draws of the next challenge
cut out subspaces of `Wⱼ` that meet in little, so each answer lowers the dimension of `Wⱼ` by about the dimension of the
keys that remain. -/

open Finset Module

set_option linter.unusedSectionVars false

namespace LowerBounds.Joint.Span

/-- Weights of a distribution. -/
structure Wt (C : Type*) [Fintype C] where
  w : C → ℝ
  nonneg : ∀ x, 0 ≤ w x
  sum_one : ∑ x, w x = 1

/-- The weight of the points with image `v`. -/
def massAt {C F : Type*} [Fintype C] [DecidableEq F] (μ : Wt C) (φ : C → F) (v : F) : ℝ :=
  ∑ x, if φ x = v then μ.w x else 0

section Dim
variable {F U S V C : Type*} [Field F] [AddCommGroup U] [Module F U] [AddCommGroup S] [Module F S]
  [AddCommGroup V] [Module F V]

def rowMap (m : C → S →ₗ[F] V) (B : U →ₗ[F] V) (x : C) : U × S →ₗ[F] V :=
  B.comp (LinearMap.fst F U S) + (m x).comp (LinearMap.snd F U S)

def Wsp (m : C → S →ₗ[F] V) (B : ℕ → U →ₗ[F] V) (c : ℕ → C) (j : ℕ) : Submodule F (U × S) :=
  ⨅ i ∈ Finset.range j, LinearMap.ker (rowMap m (B i) (c i))

noncomputable def dS (W : Submodule F (U × S)) : ℕ := finrank F (W.map (LinearMap.snd F U S))

def zeroPart (W : Submodule F (U × S)) : Submodule F (U × S) := W ⊓ LinearMap.ker (LinearMap.snd F U S)

theorem mem_Wsp (m : C → S →ₗ[F] V) (B : ℕ → U →ₗ[F] V) (c : ℕ → C) (j : ℕ) (p : U × S) :
    p ∈ Wsp m B c j ↔ ∀ i < j, B i p.1 + m (c i) p.2 = 0 := by
  simp [Wsp, rowMap, Submodule.mem_iInf]

theorem Wsp_succ (m : C → S →ₗ[F] V) (B : ℕ → U →ₗ[F] V) (c : ℕ → C) (j : ℕ) :
    Wsp m B c (j + 1) = Wsp m B c j ⊓ LinearMap.ker (rowMap m (B j) (c j)) := by
  ext p; simp only [mem_Wsp, Submodule.mem_inf, LinearMap.mem_ker, rowMap, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  constructor
  · intro h; exact ⟨fun i hi => h i (by omega), h j (by omega)⟩
  · rintro ⟨h1, h2⟩ i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with h | h
    · exact h1 i h
    · subst h; exact h2

theorem finrank_split {X Y : Type*} [AddCommGroup X] [Module F X] [AddCommGroup Y] [Module F Y]
    [FiniteDimensional F X] (W : Submodule F X) (g : X →ₗ[F] Y) :
    finrank F W = finrank F (W.map g) + finrank F (W ⊓ LinearMap.ker g : Submodule F X) := by
  let f : W →ₗ[F] Y := g.comp W.subtype
  have h1 := LinearMap.finrank_range_add_finrank_ker f
  have hr : LinearMap.range f = W.map g := by
    rw [LinearMap.range_comp, Submodule.range_subtype]
  have hk : (LinearMap.ker f).map W.subtype = W ⊓ LinearMap.ker g := by
    rw [LinearMap.ker_comp, Submodule.map_comap_subtype]
  have hk2 : finrank F (LinearMap.ker f) = finrank F ((LinearMap.ker f).map W.subtype) :=
    LinearEquiv.finrank_eq (Submodule.equivMapOfInjective _ W.injective_subtype _)
  rw [← hr, ← hk, ← hk2]; omega

variable [FiniteDimensional F U] [FiniteDimensional F S]

theorem finrank_eq_dS_add (W : Submodule F (U × S)) : finrank F W = dS W + finrank F (zeroPart W) :=
  finrank_split W (LinearMap.snd F U S)

theorem base_le (m : C → S →ₗ[F] V) (B : U →ₗ[F] V) (x : C) (W : Submodule F (U × S))
    (hW : W ≤ LinearMap.ker (rowMap m B x)) :
    finrank F W ≤ finrank F U + finrank F (LinearMap.ker (m x)) := by
  have h1 := finrank_split W (LinearMap.fst F U S)
  set W' : Submodule F (U × S) := W ⊓ LinearMap.ker (LinearMap.fst F U S)
  have h2 := finrank_split W' (LinearMap.snd F U S)
  have h3 : W' ⊓ LinearMap.ker (LinearMap.snd F U S) = ⊥ := by
    rw [eq_bot_iff]; rintro ⟨a, b⟩ hp
    obtain ⟨⟨_, ha⟩, hb⟩ := Submodule.mem_inf.1 hp
    simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.fst_apply, LinearMap.snd_apply] at ha hb
    simp [ha, hb]
  rw [h3, finrank_bot] at h2
  have h4 : W'.map (LinearMap.snd F U S) ≤ LinearMap.ker (m x) := by
    rintro _ ⟨⟨a, b⟩, hp, rfl⟩
    obtain ⟨hpW, hpa⟩ := Submodule.mem_inf.1 hp
    simp only [LinearMap.mem_ker, LinearMap.fst_apply] at hpa
    have := hW hpW
    simp only [LinearMap.mem_ker, rowMap, LinearMap.add_apply, LinearMap.comp_apply, LinearMap.fst_apply,
      LinearMap.snd_apply, hpa, map_zero, zero_add] at this
    simpa using this
  have h5 := Submodule.finrank_mono h4
  have h6 := Submodule.finrank_le (W.map (LinearMap.fst F U S))
  omega

omit [FiniteDimensional F U] [FiniteDimensional F S] in
theorem sum_sum_left [Fintype C] (μ : Wt C) (f : C → ℝ) : ∑ x, ∑ y, μ.w x * μ.w y * f x = ∑ x, μ.w x * f x := by
  refine sum_congr rfl fun x _ => ?_
  rw [show ∑ y, μ.w x * μ.w y * f x = (μ.w x * f x) * ∑ y, μ.w y by
    rw [mul_sum]; exact sum_congr rfl fun y _ => by ring, μ.sum_one, mul_one]

omit [FiniteDimensional F U] [FiniteDimensional F S] in
theorem sum_sum_right [Fintype C] (μ : Wt C) (f : C → ℝ) : ∑ x, ∑ y, μ.w x * μ.w y * f y = ∑ y, μ.w y * f y := by
  rw [sum_comm]; refine sum_congr rfl fun y _ => ?_
  rw [show ∑ x, μ.w x * μ.w y * f y = (μ.w y * f y) * ∑ x, μ.w x by
    rw [mul_sum]; exact sum_congr rfl fun x _ => by ring, μ.sum_one, mul_one]

omit [FiniteDimensional F U] [FiniteDimensional F S] in
theorem sum_w_const [Fintype C] (μ : Wt C) (a : ℝ) : ∑ x, μ.w x * a = a := by
  rw [← sum_mul, μ.sum_one, one_mul]

omit [FiniteDimensional F U] [FiniteDimensional F S] in
theorem sum_sum_const [Fintype C] (μ : Wt C) (a : ℝ) : ∑ x, ∑ y, μ.w x * μ.w y * a = a := by
  have := sum_sum_left μ (fun _ => a); rw [this, ← sum_mul, μ.sum_one, one_mul]

def nextW (m : C → S →ₗ[F] V) (W0 : Submodule F (U × S)) (B : U →ₗ[F] V) (x : C) : Submodule F (U × S) :=
  W0 ⊓ LinearMap.ker (rowMap m B x)

omit [FiniteDimensional F U] [FiniteDimensional F S] in
theorem zeroPart_nextW (m : C → S →ₗ[F] V) (W0 : Submodule F (U × S)) (B : U →ₗ[F] V) (x y : C) :
    zeroPart (nextW m W0 B x) = zeroPart (nextW m W0 B y) := by
  ext ⟨a, b⟩
  simp only [zeroPart, nextW, Submodule.mem_inf, LinearMap.mem_ker, rowMap, LinearMap.add_apply,
    LinearMap.comp_apply, LinearMap.fst_apply, LinearMap.snd_apply]
  constructor <;> rintro ⟨⟨h1, h2⟩, h3⟩ <;> subst h3 <;> simp_all

theorem pair_le (m : C → S →ₗ[F] V) (W0 : Submodule F (U × S)) (B : U →ₗ[F] V) (x y : C) :
    finrank F (nextW m W0 B x) + finrank F (nextW m W0 B y) ≤
      finrank F W0 + finrank F (zeroPart (nextW m W0 B x)) + finrank F (LinearMap.ker (m x - m y)) := by
  set Wx := nextW m W0 B x; set Wy := nextW m W0 B y
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq Wx Wy
  have h2 := Submodule.finrank_mono (sup_le (inf_le_left : Wx ≤ W0) (inf_le_left : Wy ≤ W0))
  have h3 := finrank_eq_dS_add (Wx ⊓ Wy)
  have h4 : zeroPart (Wx ⊓ Wy) ≤ zeroPart Wx := inf_le_inf_right _ inf_le_left
  have h5 := Submodule.finrank_mono h4
  have h6 : (Wx ⊓ Wy).map (LinearMap.snd F U S) ≤ LinearMap.ker (m x - m y) := by
    rintro _ ⟨⟨a, b⟩, hp, rfl⟩
    simp only [LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.snd_apply]
    rw [sub_eq_zero]; exact add_left_cancel (hp.1.2.trans hp.2.2.symm)
  have h7 := Submodule.finrank_mono h6
  have h3' : finrank F (Wx ⊓ Wy : Submodule F (U × S)) = finrank F ((Wx ⊓ Wy).map (LinearMap.snd F U S)) +
      finrank F (zeroPart (Wx ⊓ Wy)) := h3
  have h1' : finrank F (Wx ⊔ Wy : Submodule F (U × S)) + finrank F (Wx ⊓ Wy : Submodule F (U × S)) =
      finrank F Wx + finrank F Wy := h1
  have h2' : finrank F (Wx ⊔ Wy : Submodule F (U × S)) ≤ finrank F W0 := h2
  omega

theorem avg_step (m : C → S →ₗ[F] V) [Fintype C] (μ : Wt C) (W0 : Submodule F (U × S)) (B : U →ₗ[F] V)
    (κ : ℝ) (hκ : ∑ x, ∑ y, μ.w x * μ.w y * (finrank F (LinearMap.ker (m x - m y)) : ℝ) ≤ κ) :
    ∑ x, μ.w x * ((finrank F (nextW m W0 B x) : ℝ) + dS (nextW m W0 B x)) ≤ finrank F W0 + κ := by
  classical
  obtain ⟨x0⟩ : Nonempty C := by
    by_contra h; rw [not_nonempty_iff] at h; have := μ.sum_one; simp at this
  set z : ℝ := ((finrank F (zeroPart (nextW m W0 B x0)) : ℕ) : ℝ) with hzdef
  have hz : ∀ x, (finrank F (zeroPart (nextW m W0 B x)) : ℝ) = z := fun x => by
    rw [zeroPart_nextW m W0 B x x0]
  have hnd : ∀ x, (finrank F (nextW m W0 B x) : ℝ) = dS (nextW m W0 B x) + z := fun x => by
    rw [← hz x]; exact_mod_cast finrank_eq_dS_add _
  have hp : ∀ x y, (finrank F (nextW m W0 B x) : ℝ) + finrank F (nextW m W0 B y) ≤
      finrank F W0 + z + finrank F (LinearMap.ker (m x - m y)) := fun x y => by
    rw [← hz x]; exact_mod_cast pair_le m W0 B x y
  set n : C → ℝ := fun x => finrank F (nextW m W0 B x)
  have key : ∑ x, ∑ y, μ.w x * μ.w y * (n x + n y) ≤
      ∑ x, ∑ y, μ.w x * μ.w y * (((finrank F W0 : ℝ) + z) + finrank F (LinearMap.ker (m x - m y))) :=
    sum_le_sum fun x _ => sum_le_sum fun y _ =>
      mul_le_mul_of_nonneg_left (by have := hp x y; simp only [n]; linarith) (mul_nonneg (μ.nonneg x) (μ.nonneg y))
  simp only [mul_add, sum_add_distrib, sum_sum_left μ, sum_sum_right μ] at key
  rw [sum_w_const μ, sum_w_const μ] at key
  have e2 : ∑ x, μ.w x * ((finrank F (nextW m W0 B x) : ℝ) + dS (nextW m W0 B x)) =
      2 * ∑ x, μ.w x * n x - z := by
    have : ∀ x, μ.w x * ((finrank F (nextW m W0 B x) : ℝ) + dS (nextW m W0 B x)) =
        2 * (μ.w x * n x) - μ.w x * z := fun x => by simp only [n]; rw [hnd x]; ring
    simp only [this, sum_sub_distrib, ← mul_sum, ← sum_mul, μ.sum_one, one_mul]
  rw [e2]; linarith

omit [FiniteDimensional F U] [FiniteDimensional F S] in
theorem Wsp_congr (m : C → S →ₗ[F] V) {B B' : ℕ → U →ₗ[F] V} {c c' : ℕ → C} (j : ℕ)
    (hB : ∀ i < j, B i = B' i) (hc : ∀ i < j, c i = c' i) : Wsp m B c j = Wsp m B' c' j := by
  ext p; simp only [mem_Wsp]
  exact ⟨fun h i hi => by rw [← hB i hi, ← hc i hi]; exact h i hi,
    fun h i hi => by rw [hB i hi, hc i hi]; exact h i hi⟩

omit [FiniteDimensional F U] [FiniteDimensional F S] in
theorem Wsp_zero (m : C → S →ₗ[F] V) (B : ℕ → U →ₗ[F] V) (c : ℕ → C) : Wsp m B c 0 = ⊤ := by
  ext p; simp [mem_Wsp]

theorem d_succ_le (m : C → S →ₗ[F] V) (B : ℕ → U →ₗ[F] V) (c : ℕ → C) (j : ℕ) :
    dS (Wsp m B c (j + 1)) ≤ dS (Wsp m B c j) := by
  unfold dS; rw [Wsp_succ]; exact Submodule.finrank_mono (Submodule.map_mono inf_le_left)

theorem d_le_n (W : Submodule F (U × S)) : dS W ≤ finrank F W := by
  have := finrank_eq_dS_add W; omega

end Dim

theorem compose (a b : ℕ → ℝ) (D κ : ℝ) (r : ℕ) (h1 : a 1 ≤ D + κ)
    (hs : ∀ j, 1 ≤ j → j < r → a (j + 1) + b (j + 1) ≤ a j + κ)
    (hm : ∀ j, b (j + 1) ≤ b j) (hba : ∀ j, b j ≤ a j) (hr : 1 ≤ r) :
    (r : ℝ) * b r ≤ D + r * κ := by
  have key : ∀ r', 1 ≤ r' → r' ≤ r → a r' + ((r' : ℝ) - 1) * b r' ≤ D + r' * κ := by
    intro r' hr'
    induction r', hr' using Nat.le_induction with
    | base => intro _; simpa using h1
    | succ k hk ih =>
      intro hkr
      have ih := ih (by omega)
      have h2 := hs k hk (by omega)
      have hk1 : (1 : ℝ) ≤ k := by exact_mod_cast hk
      have hk' : (0 : ℝ) ≤ (k : ℝ) - 1 := by linarith
      have h3 := mul_le_mul_of_nonneg_left (hm k) hk'
      push_cast; nlinarith
  have h4 := key r hr le_rfl; have h5 := hba r; nlinarith

variable {F : Type*} [Field F] [DecidableEq F] {L l : ℕ}

def mProd (c : Fin L → F) : (Fin L → Fin l → F) →ₗ[F] (Fin L → Fin l → F) where
  toFun s p k := c p * s p k
  map_add' s t := by ext p k; simp [mul_add]
  map_smul' a s := by ext p k; simp [mul_left_comm]

theorem mProd_sub (x y : Fin L → F) : (mProd x : (Fin L → Fin l → F) →ₗ[F] _) - mProd y = mProd (x - y) := by
  ext s p k; simp [mProd, sub_mul]

theorem finrank_ker_mProd (d : Fin L → F) :
    finrank F (LinearMap.ker (mProd (l := l) d)) ≤ l * #{p | d p = 0} := by
  classical
  set Z := ({p | d p = 0} : Finset (Fin L))
  let f : LinearMap.ker (mProd (l := l) d) →ₗ[F] (Z → Fin l → F) :=
    { toFun := fun s p => s.1 p.1
      map_add' := fun s t => by ext; simp
      map_smul' := fun a s => by ext; simp }
  have hf : Function.Injective f := by
    rw [← LinearMap.ker_eq_bot, eq_bot_iff]
    rintro ⟨s, hs⟩ h
    simp only [LinearMap.mem_ker] at h hs
    simp only [Submodule.mem_bot, Subtype.ext_iff, Submodule.coe_zero]
    ext p k
    by_cases hp : d p = 0
    · have := congr_fun (congr_fun h ⟨p, by simp [Z, hp]⟩) k; simpa [f] using this
    · have := congr_fun (congr_fun hs p) k; simp [mProd] at this
      rcases this with h1 | h1
      · exact absurd h1 hp
      · simpa using h1
  have h1 := LinearMap.finrank_le_finrank_of_injective hf
  have h2 : finrank F (Z → Fin l → F) = #Z * l := by
    rw [Module.finrank_pi_fintype]; simp
  rw [h2] at h1; rw [mul_comm]; exact h1

theorem kappa_prod [Fintype (Fin L → F)] (μ : Wt (Fin L → F)) (ε : ℝ)
    (hε : ∀ p v, massAt μ (fun x => x p) v ≤ ε) :
    (∑ x, μ.w x * (finrank F (LinearMap.ker (mProd (l := l) x)) : ℝ) ≤ L * l * ε) ∧
    (∑ x, ∑ y, μ.w x * μ.w y * (finrank F (LinearMap.ker (mProd (l := l) x - mProd y)) : ℝ) ≤ L * l * ε) := by
  classical
  have hcount : ∀ d : Fin L → F, (#{p | d p = 0} : ℝ) = ∑ p, if d p = 0 then 1 else 0 := fun d => by
    rw [Finset.card_filter]; push_cast; rfl
  constructor
  · calc ∑ x, μ.w x * (finrank F (LinearMap.ker (mProd (l := l) x)) : ℝ)
        ≤ ∑ x, μ.w x * (l * ∑ p, if x p = 0 then (1 : ℝ) else 0) :=
          sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (by
            rw [← hcount]; exact_mod_cast finrank_ker_mProd x) (μ.nonneg x)
      _ = l * ∑ p, massAt μ (fun x => x p) 0 := by
          unfold massAt; rw [mul_sum]; simp only [mul_sum]; rw [sum_comm]
          refine sum_congr rfl fun p _ => sum_congr rfl fun x _ => ?_; split_ifs <;> ring
      _ ≤ l * ∑ _p : Fin L, ε := mul_le_mul_of_nonneg_left (sum_le_sum fun p _ => hε p 0) (by positivity)
      _ = L * l * ε := by simp; ring
  · calc ∑ x, ∑ y, μ.w x * μ.w y * (finrank F (LinearMap.ker (mProd (l := l) x - mProd y)) : ℝ)
        ≤ ∑ x, ∑ y, μ.w x * μ.w y * (l * ∑ p, if x p = y p then (1 : ℝ) else 0) :=
          sum_le_sum fun x _ => sum_le_sum fun y _ => mul_le_mul_of_nonneg_left (by
            rw [mProd_sub]
            have h1 := finrank_ker_mProd (l := l) (x - y)
            have h2 : (#{p | (x - y) p = 0} : ℝ) = ∑ p, if x p = y p then (1 : ℝ) else 0 := by
              rw [hcount]; simp [sub_eq_zero]
            rw [← h2]; exact_mod_cast h1) (mul_nonneg (μ.nonneg x) (μ.nonneg y))
      _ = ∑ x, ∑ y, ∑ p, (l : ℝ) * (μ.w x * (if y p = x p then μ.w y else 0)) := by
          refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
          rw [mul_sum, mul_sum]; refine sum_congr rfl fun p _ => ?_
          by_cases h : x p = y p
          · simp [h]; ring
          · simp [h, Ne.symm h]
      _ = ∑ p, ∑ x, ∑ y, (l : ℝ) * (μ.w x * (if y p = x p then μ.w y else 0)) := by
          rw [show (∑ x, ∑ y, ∑ p, (l : ℝ) * (μ.w x * (if y p = x p then μ.w y else 0))) =
            ∑ x, ∑ p, ∑ y, (l : ℝ) * (μ.w x * (if y p = x p then μ.w y else 0)) from
              sum_congr rfl fun x _ => sum_comm]
          exact sum_comm
      _ = l * ∑ p, ∑ x, μ.w x * massAt μ (fun z => z p) (x p) := by
          unfold massAt; simp only [mul_sum]
      _ ≤ l * ∑ _p : Fin L, ∑ x, μ.w x * ε := mul_le_mul_of_nonneg_left
          (sum_le_sum fun p _ => sum_le_sum fun x _ => mul_le_mul_of_nonneg_left (hε p _) (μ.nonneg x))
          (by positivity)
      _ = L * l * ε := by simp only [← sum_mul, μ.sum_one, one_mul]; simp; ring

end LowerBounds.Joint.Span

namespace LowerBounds.Joint
open Span Var Function Module

theorem claimMaterial : ClaimMaterial := by
  intro F U _ _ _ _ _ _ L l r P ε B hr hε hB
  classical
  let μ : Fin r → Wt (Fin L → F) := fun j => ⟨P.p j, P.nonneg j, P.sum_one j⟩
  have κ := fun j => kappa_prod (l := l) (μ j) ε fun p v => by
    have := hε p j v
    rw [sum_filter] at this
    exact this
  set W : (Fin r → Fin L → F) → ℕ → Submodule F (U × (Fin L → Fin l → F)) := fun c j =>
    Wsp mProd (pad fun i => B i c) (pad c) j with hW
  have step : ∀ (j : Fin r) c x, W (update c j x) (j + 1) = nextW mProd (W c j) (B j c) x := fun j c x => by
    have b := pad_before hB id c j x
    have u := pad_update id c j x
    simp only [id] at b u
    simp only [hW]
    rw [Wsp_succ, Wsp_congr mProd j (fun i hi => b i hi.le) u.2, b j le_rfl, u.1]
    simp [nextW, pad]
  have mono : ∀ {f g : (Fin r → Fin L → F) → ℝ}, (∀ c, f c ≤ g c) → P.mean f ≤ P.mean g := fun h =>
    sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (P.wt_nonneg c)
  have const : ∀ (f : (Fin r → Fin L → F) → ℝ) (t : ℝ), P.mean (fun c => f c + t) = P.mean f + t := fun f t => by
    simp only [Inputs.mean, mul_add, sum_add_distrib, ← sum_mul, P.wt_sum, one_mul]
  have via : ∀ (j : Fin r) (f g : (Fin r → Fin L → F) → ℝ), (∀ c, ∑ x, P.p j x * f (update c j x) ≤ g c) →
      P.mean f ≤ P.mean g := fun j f g h =>
    (mean_avg P.isDist j f).trans_le (sum_le_sum fun c _ => mul_le_mul_of_nonneg_left (h c) (P.wt_nonneg c))
  have main := compose (fun j => P.mean fun c => finrank F (W c j)) (fun j => P.mean fun c => dS (W c j))
    (finrank F U) (L * l * ε) r ?_ (fun j _ hj => ?_) (fun j => mono fun c => by exact_mod_cast d_succ_le _ _ _ j)
    (fun j => mono fun c => by exact_mod_cast d_le_n _) hr
  · have e : ∀ c, (W c r).map (LinearMap.snd F U _) = unknownKeys (fun j => B j c) c := fun c => by
      ext s
      simp only [hW, Submodule.mem_map, mem_Wsp, LinearMap.snd_apply, Prod.exists, exists_eq_right]
      refine exists_congr fun u => ⟨fun h j => ?_, fun h i hi => ?_⟩
      · have := h j j.2
        simp only [pad, j.2, dif_pos] at this; exact this
      · simp only [pad, hi, dif_pos]; exact h ⟨i, hi⟩
    have e' : ∀ c, (dS (W c r) : ℝ) = finrank F (unknownKeys (fun j => B j c) c) := fun c => by rw [dS, e]
    simp only [e'] at main
    have r0 : (0 : ℝ) < r := by exact_mod_cast hr
    rw [div_add' _ _ _ r0.ne', le_div_iff₀ r0]; linarith
  · refine (via ⟨0, hr⟩ _ (fun _ => 0 + (finrank F U + L * l * ε)) fun c => ?_).trans
      (by rw [const]; simp [Inputs.mean])
    have s := fun x => step ⟨0, hr⟩ c x
    simp only [zero_add] at s ⊢
    refine (sum_le_sum (g := fun x => P.p ⟨0, hr⟩ x * (finrank F U + finrank F (LinearMap.ker (mProd (l := l) x))))
      fun x _ => mul_le_mul_of_nonneg_left ?_ (P.nonneg _ x)).trans ?_
    · rw [s]; exact_mod_cast base_le mProd _ x _ inf_le_right
    · simp only [mul_add, sum_add_distrib, ← sum_mul, P.sum_one, one_mul]
      exact add_le_add le_rfl (κ ⟨0, hr⟩).1
  · rw [show ∀ f g : (Fin r → Fin L → F) → ℝ, P.mean f + P.mean g = P.mean fun c => f c + g c from
      fun f g => by simp only [Inputs.mean, mul_add, sum_add_distrib], ← const _ (L * l * ε)]
    refine via ⟨j, hj⟩ _ _ fun c => ?_
    have s := fun x => step ⟨j, hj⟩ c x
    simp only at s
    refine le_trans (le_of_eq (sum_congr rfl fun x _ => by rw [s x]))
      (avg_step (F := F) (mProd (l := l)) (μ ⟨j, hj⟩) (W c j) (B ⟨j, hj⟩ c) (L * l * ε) (κ ⟨j, hj⟩).2)

end LowerBounds.Joint
