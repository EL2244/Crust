import NistP.Formulas.LowerBound.CurveTops
import NistP.Formulas.LowerBound.FixedCurve
import NistP.Formulas.LowerBound.FixedASeven

/-!
# One curve: the first two products

The spaces that two products reach from `1, Z, X, N, L, N Z` are `Shallow`, `Flat` or `Deep`. The result is in
`NistP.Formulas.LowerBound.CurveSeven`.
-/
set_option maxHeartbeats 200000
namespace NistP.LowerBound.OnCurve

open Polynomial

variable {K : Type*} [Field K] {a b : K}

local notation "ι" => algebraMap K (Fn a b)
local notation "x" => fnX a b
local notation "n" => fnN a b
local notation "l" => fnL a b
local notation "f" => fnF a b
local notation "φ" => ofX a b (dX a b)
local notation "ν" => ofX a b (dN a b)
local notation "lam" => ofX a b (dL a b)
local notation "Pl" => Polynomial (Fn a b)

theorem top_add {u v : Pl} (h : v.natDegree < u.natDegree) :
    (u + v).natDegree = u.natDegree ∧ (u + v).leadingCoeff = u.leadingCoeff := by
  have e := natDegree_add_eq_left_of_natDegree_lt h
  exact ⟨e, by rw [leadingCoeff, e, coeff_add, coeff_eq_zero_of_natDegree_lt h, add_zero, coeff_natDegree]⟩

theorem coeff_smul' (c : K) (u : Pl) (d : ℕ) : (c • u).coeff d = ι c * u.coeff d := by
  rw [coeff_smul, Algebra.smul_def]

theorem top_smul {c : K} (hc : c ≠ 0) (u : Pl) :
    (c • u).natDegree = u.natDegree ∧ (c • u).leadingCoeff = ι c * u.leadingCoeff := by
  have e : (c • u).natDegree = u.natDegree := natDegree_smul_of_smul_regular _ (IsSMulRegular.of_ne_zero hc)
  exact ⟨e, by rw [leadingCoeff, e, coeff_smul', coeff_natDegree]⟩

theorem le_of_add {u w : Pl} {d : ℕ} (hu : u.natDegree ≤ d) (h : (u + w).natDegree ≤ d) : w.natDegree ≤ d := by
  have := natDegree_sub_le (u + w) u
  rw [add_sub_cancel_left] at this
  omega

theorem InCone.smul' {g : Pl} (h : InCone g) (c : K) : InCone (c • g) := fun i => by
  rw [coeff_smul]; exact (pole_smul_le _ _).trans (h i)

theorem InCone.const {g : Pl} (h : InCone g) {i : ℕ} (hi : i ≤ 1) : ∃ c, g.coeff i = ι c := by
  obtain ⟨p, q, e, z⟩ := of_pole_le_two ((h i).trans (by omega : i ≤ 2))
  exact ⟨p, by rw [e, z ((h i).trans hi), map_zero, zero_mul, add_zero]⟩

/-- The product is zero, or both factors have a positive weight. -/
def Proper (u v : Pl) : Prop := u * v = 0 ∨ 1 ≤ u.natDegree ∧ 1 ≤ v.natDegree ∧ (u * v).natDegree = u.natDegree + v.natDegree

theorem mul_mem_of_const {V : Submodule K Pl} {u v : Pl} (hu : InCone u) (h : u.natDegree = 0) (hv : v ∈ V) :
    u * v ∈ V := by
  obtain ⟨s, hs⟩ := InCone.const hu (i := 0) (by omega)
  rw [eq_C_of_natDegree_eq_zero h, hs]
  convert V.smul_mem s hv using 1
  rw [Algebra.smul_def]; rfl

theorem step_form {V : Submodule K Pl} (hV : ∀ y ∈ V, InCone y) {u v y : Pl} (hu : u ∈ V) (hv : v ∈ V)
    (hy : y ∈ V ⊔ Submodule.span K {u * v}) : ∃ u' ∈ V, ∃ v' ∈ V, ∃ w ∈ V, y = u' * v' + w ∧ Proper u' v' := by
  obtain ⟨c, w, hw, rfl⟩ := (mem_step (K := K) (A := Pl)).1 hy
  by_cases h : c = 0 ∨ u.natDegree = 0 ∨ v.natDegree = 0
  · refine ⟨0, zero_mem _, 0, zero_mem _, c • (u * v) + w, add_mem ?_ hw, by simp, .inl (by simp)⟩
    rcases h with rfl | h | h
    · simp
    · exact V.smul_mem c (mul_mem_of_const (hV u hu) h hv)
    · exact V.smul_mem c (mul_comm v u ▸ mul_mem_of_const (hV v hv) h hu)
  · push Not at h
    have e := (top_smul h.1 u).1
    have u0 : c • u ≠ 0 := fun h0 => h.2.1 (by rw [← e, h0, natDegree_zero])
    have v0 : v ≠ 0 := fun h0 => h.2.2 (by rw [h0, natDegree_zero])
    exact ⟨c • u, V.smul_mem c hu, v, hv, w, hw, by rw [smul_mul_assoc],
      .inr ⟨by omega, by omega, natDegree_mul u0 v0⟩⟩

theorem top_of_lt {u v w : Pl} (h : w.natDegree < (u * v + w).natDegree) (hp : Proper u v) :
    1 ≤ u.natDegree ∧ 1 ≤ v.natDegree ∧ u.natDegree + v.natDegree = (u * v + w).natDegree ∧
      u.leadingCoeff * v.leadingCoeff = (u * v + w).leadingCoeff := by
  replace hp := hp.resolve_left fun h0 => by rw [h0, zero_add] at h; omega
  have := natDegree_add_le (u * v) w
  obtain ⟨d, e⟩ := top_add (u := u * v) (v := w) (by omega)
  exact ⟨hp.1, hp.2.1, by omega, by rw [e, leadingCoeff_mul]⟩

variable (a b) in
/-- The combinations of `1, Z, X, N, L, N Z`. -/
def Low : Submodule K Pl where
  carrier := {g | IsLow n g}
  add_mem' := fun h h' => by simpa using IsLow.add 1 h h'
  zero_mem' := ⟨by simp, 0, 0, 0, 0, 0, 0, by simp⟩
  smul_mem' := fun c _ h => by simpa using IsLow.add c h (g' := 0) ⟨by simp, 0, 0, 0, 0, 0, 0, by simp⟩

theorem one_mem_Low : (1 : Pl) ∈ Low a b := ⟨by simp, 1, 0, 0, 0, 0, 0, by simp [coeff_one]⟩

theorem Low.sq {g : Pl} (h : g ∈ Low a b) : g ∈ Low a b * Low a b := by
  simpa using Submodule.mul_mem_mul h one_mem_Low

variable (a b) in
/-- The parts of weight three and four of sums of products of such combinations. -/
def Mid : Submodule K Pl where
  carrier := {g | InCone g ∧ (∃ β μ : K, g.coeff 3 = ι β * x + ι μ * n) ∧
    ∃ u0 u2 m : K, g.coeff 4 = ι u0 + ι u2 * x ^ 2 + ι m * n}
  add_mem' := by
    rintro _ _ ⟨c, ⟨β, μ, e⟩, u0, u2, m, e₄⟩ ⟨c', ⟨β', μ', e'⟩, u0', u2', m', e₄'⟩
    exact ⟨c.add c', ⟨β + β', μ + μ', by simp only [coeff_add, e, e', map_add]; ring⟩, u0 + u0', u2 + u2', m + m', by
      simp only [coeff_add, e₄, e₄', map_add]; ring⟩
  zero_mem' := ⟨fun i => by simp [pole_zero], ⟨0, 0, by simp⟩, 0, 0, 0, by simp⟩
  smul_mem' := by
    rintro s _ ⟨c, ⟨β, μ, e⟩, u0, u2, m, e₄⟩
    exact ⟨InCone.smul' c s, ⟨s * β, s * μ, by simp only [coeff_smul', e, map_mul]; ring⟩, s * u0, s * u2, s * m, by
      simp only [coeff_smul', e₄, map_mul]; ring⟩

theorem Mid.ev {g : Pl} (h : g ∈ Mid a b) : g.coeff 4 ∈ Ev a b := by
  obtain ⟨-, -, u0, u2, m, e⟩ := h
  exact e ▸ add_mem (add_mem (ι_mem _) (mul_mem (ι_mem _) xx_mem)) (mul_mem (ι_mem _) n_mem)

theorem quad {g : Pl} (h : g ∈ Low a b * Low a b) : Quad n g := quad_of_mem (fun _ h => h) h

theorem ev_eight {g : Pl} (h : g ∈ Low a b * Low a b) : g.coeff 8 ∈ Ev a b := by
  obtain ⟨s1, s2, s3, e⟩ := (quad h).eight
  exact e ▸ add_mem (add_mem (mul_mem (ι_mem _) (pow_mem l_mem 2)) (mul_mem (mul_mem (ι_mem _) l_mem) n_mem))
    (mul_mem (ι_mem _) (pow_mem n_mem 2))

theorem ev_seven {g : Pl} (h : g ∈ Low a b * Low a b) : g.coeff 7 ∈ Ev a b ∧ n ∣ g.coeff 7 := by
  obtain ⟨s1, s2, e⟩ := (quad h).seven
  exact ⟨e ▸ add_mem (mul_mem (mul_mem (ι_mem _) n_mem) l_mem) (mul_mem (mul_mem (ι_mem _) n_mem) n_mem),
    ι s1 * l + ι s2 * n, by rw [e]; ring⟩

variable (h2 : (2 : K) ≠ 0) (h3 : (3 : K) ≠ 0)
include h2 h3

theorem Low.pure {g : Pl} (h : g ∈ Low a b) (i : ℕ) : Pure a b i (g.coeff i) := by
  obtain ⟨d, c0, c1, c2, c3, c4, c5, e0, e1, e2, e3, e4⟩ := h
  have m : ∀ (c : K) (s : Fn a b), pole (ι c * s) ≤ pole s := fun c s => by
    simpa [pole_algebraMap] using pole_mul_le (ι c) s
  rcases Nat.lt_or_ge 4 i with hi | hi
  · rw [coeff_eq_zero_of_natDegree_lt (by omega)]; exact .zero i
  interval_cases i
  · exact e0 ▸ .const c0
  · rw [e1]; exact ⟨by simp [pole_algebraMap], .inr (.inl (by simp [pole_algebraMap]))⟩
  · rw [e2]; exact ⟨(m _ _).trans pole_fnX.le, .inr (.inr ⟨1, 0, rfl, _, ι_mem c2, by ring⟩)⟩
  · rw [e3]; exact ⟨(m _ _).trans (pole_fnN h2).le, .inl (dvd_mul_left _ _)⟩
  · rw [e4]
    exact ⟨(pole_add_le _ _).trans (max_le ((m _ _).trans (pole_fnL h3).le) ((m _ _).trans (by rw [pole_fnN h2]; omega))),
      .inr (.inr ⟨0, 1, rfl, _, add_mem (mul_mem (ι_mem c4) l_mem) (mul_mem (ι_mem c5) n_mem), by ring⟩)⟩

theorem Low.cone {g : Pl} (h : g ∈ Low a b) : InCone g := fun i => (Low.pure h2 h3 h i).1

theorem reach_cone {k : ℕ} {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Low a b) k W) : ∀ y ∈ W, InCone y :=
  h.mem_subalgebra (B := {
    carrier := {g | InCone g}, mul_mem' := InCone.mul, add_mem' := InCone.add
    algebraMap_mem' := fun c => by
      simpa [Algebra.smul_def] using InCone.smul' (Low.cone h2 h3 (a := a) (b := b) one_mem_Low) c }) fun _ hy =>
    Low.cone h2 h3 hy

theorem mid_of_mem {g : Pl} (h : g ∈ Low a b * Low a b) : g ∈ Mid a b := by
  refine (Submodule.mul_le (P := Mid a b)).2 (fun u hu v hv => ?_) h
  refine ⟨(Low.cone h2 h3 hu).mul (Low.cone h2 h3 hv), ?_, ?_⟩
  · obtain ⟨-, c0, c1, c2, c3, -, -, e0, e1, e2, e3, -⟩ := hu
    obtain ⟨-, k0, k1, k2, k3, -, -, f0, f1, f2, f3, -⟩ := hv
    refine ⟨c1 * k2 + c2 * k1, c0 * k3 + c3 * k0, ?_⟩
    rw [coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.reduceSub, Nat.sub_zero, Nat.sub_self, e0, e1, e2, e3,
      f0, f1, f2, f3, map_add, map_mul]
    ring
  · obtain ⟨s1, s2, s3, s4, e⟩ := (quad (Submodule.mul_mem_mul hu hv)).four
    exact ⟨s1 * a, 3 * s1 + s4, s2 + s3, by simp only [e, fnL, map_add, map_mul, map_ofNat]; ring⟩

omit h2 h3 in
/-- The first product has weight at most four. -/
def Shallow (W : Submodule K Pl) : Prop := ∃ u ∈ Mid a b, ∃ v ∈ Mid a b, u.natDegree ≤ 4 ∧ v.natDegree ≤ 4 ∧
  ∀ y ∈ W, ∃ β : K, ∃ r ∈ Mid a b, r.natDegree ≤ 4 ∧ y = β • (u * v) + r

omit h2 h3 in
/-- Both products are products of inputs. -/
def Flat (W : Submodule K Pl) : Prop := ∃ f₁ ∈ Low a b, ∃ g₁ ∈ Low a b, ∃ f₂ ∈ Low a b, ∃ g₂ ∈ Low a b,
  ∀ y ∈ W, ∃ α β : K, ∃ r ∈ Low a b, y = α • (f₁ * g₁) + β • (f₂ * g₂) + r

omit h2 h3 in
/-- The second product `q` has the first, `p`, of weight five or more, in a factor. -/
structure Deep (W : Submodule K Pl) (p q : Pl) : Prop where
  prod : ∃ u ∈ Low a b, ∃ v ∈ Low a b, p = u * v
  five : 5 ≤ p.natDegree
  lt : p.natDegree < q.natDegree
  top : (∃ m ∈ Low a b, ∃ c : K, q.leadingCoeff = ι c * p.leadingCoeff * m.leadingCoeff ∧
    q.natDegree = p.natDegree + m.natDegree) ∨
    ∃ c : K, q.leadingCoeff = ι c * p.leadingCoeff * p.leadingCoeff ∧ q.natDegree = 2 * p.natDegree
  form : ∃ κ : K, ∃ A ∈ Low a b, ∃ B ∈ Low a b * Low a b, q = κ • p ^ 2 + p * A + B
  mem : ∀ y ∈ W, ∃ α β : K, ∃ r ∈ Low a b, y = α • p + β • q + r

omit h2 h3 in
theorem first_level {p r : Pl} (hp : 5 ≤ p.natDegree) (hr : r ∈ Low a b) (α : K) : α • p + r ∈ Low a b ∨
    (α • p + r).natDegree = p.natDegree ∧ (α • p + r).leadingCoeff = ι α * p.leadingCoeff := by
  by_cases hα : α = 0
  · rw [hα, zero_smul, zero_add]; exact .inl hr
  · obtain ⟨e, e'⟩ := top_smul hα p
    obtain ⟨d, d'⟩ := top_add (u := α • p) (v := r) (by have := hr.1; omega)
    exact .inr ⟨d.trans e, d'.trans e'⟩

theorem three_kinds {W : Submodule K Pl} (h : Reach (K := K) (A := Pl) (Low a b) 2 W) :
    Shallow W ∨ Flat W ∨ ∃ p q, Deep W p q := by
  obtain ⟨W₁, f₂, g₂, h₁, hf₂, hg₂, rfl⟩ := h.succ_inv
  have im₁ := reach_cone h2 h3 h₁
  clear h
  obtain ⟨W₀, f₁, g₁, h₀, hf₁, hg₁, rfl⟩ := h₁.succ_inv
  obtain rfl := h₀.zero_inv
  have ms := fun (V : Submodule K Pl) (w y : Pl) => @mem_step K _ Pl _ _ V w y
  have mem : ∀ y ∈ Low a b ⊔ Submodule.span K {f₁ * g₁} ⊔ Submodule.span K {f₂ * g₂},
      ∃ α β : K, ∃ r ∈ Low a b, y = α • (f₁ * g₁) + β • (f₂ * g₂) + r := fun y hy => by
    obtain ⟨β, v, hv, rfl⟩ := (ms _ _ _).1 hy
    obtain ⟨α, r, hr, rfl⟩ := (ms _ _ _).1 hv
    exact ⟨α, β, r, hr, by abel⟩
  rcases Nat.lt_or_ge (f₁ * g₁).natDegree 5 with four | five
  · have rel : ∀ y ∈ Low a b ⊔ Submodule.span K {f₁ * g₁}, y ∈ Mid a b ∧ y.natDegree ≤ 4 := fun y hy => by
      obtain ⟨α, r, hr, rfl⟩ := (ms _ _ _).1 hy
      exact ⟨mid_of_mem h2 h3 (add_mem (Submodule.smul_mem _ _ (Submodule.mul_mem_mul hf₁ hg₁)) (Low.sq hr)),
        (natDegree_add_le _ _).trans (max_le ((natDegree_smul_le _ _).trans (by omega)) hr.1)⟩
    refine .inl ⟨f₂, (rel _ hf₂).1, g₂, (rel _ hg₂).1, (rel _ hf₂).2, (rel _ hg₂).2, fun y hy => ?_⟩
    obtain ⟨β, v, hv, rfl⟩ := (ms _ _ _).1 hy
    exact ⟨β, v, (rel v hv).1, (rel v hv).2, rfl⟩
  right
  by_cases low : f₂ ∈ Low a b ∧ g₂ ∈ Low a b
  · exact .inl ⟨f₁, hf₁, g₁, hg₁, f₂, low.1, g₂, low.2, mem⟩
  wlog hf : f₂ ∉ Low a b generalizing f₂ g₂
  · rw [mul_comm f₂]
    exact this g₂ f₂ hg₂ hf₂ (by rwa [mul_comm g₂]) (fun h => low h.symm) fun h => low ⟨not_not.1 hf, h⟩
  by_cases g0 : g₂.natDegree = 0
  · refine .inl ⟨f₁, hf₁, g₁, hg₁, 0, zero_mem _, 0, zero_mem _, fun y hy => ?_⟩
    have := mul_mem_of_const (im₁ _ hg₂) g0 hf₂
    rw [mul_comm f₂, sup_eq_left.2 ((Submodule.span_singleton_le_iff_mem _ _).2 this)] at hy
    obtain ⟨α, r, hr, rfl⟩ := (ms _ _ _).1 hy
    exact ⟨α, 0, r, hr, by simp⟩
  obtain ⟨s, r, hr, rfl⟩ := (ms _ _ _).1 hf₂
  obtain ⟨t, m, hm, rfl⟩ := (ms _ _ _).1 hg₂
  obtain ⟨d₁, e₁⟩ := (first_level five hr s).resolve_left hf
  have e := natDegree_mul (p := s • (f₁ * g₁) + r) (q := t • (f₁ * g₁) + m)
    (fun h0 => hf (h0 ▸ zero_mem _)) fun h0 => g0 (by rw [h0, natDegree_zero])
  refine .inr ⟨_, _, ⟨f₁, hf₁, g₁, hg₁, rfl⟩, five, by omega, ?_, ⟨s * t, s • m + t • r,
    add_mem ((Low a b).smul_mem _ hm) ((Low a b).smul_mem _ hr), r * m, Submodule.mul_mem_mul hr hm, ?_⟩, mem⟩
  · rcases first_level five hm t with d₂ | ⟨d₂, e₂⟩
    · exact .inl ⟨_, d₂, s, by rw [leadingCoeff_mul (s • (f₁ * g₁) + r), e₁], by omega⟩
    · exact .inr ⟨s * t, by rw [leadingCoeff_mul (s • (f₁ * g₁) + r), e₁, e₂, map_mul]; ring, by omega⟩
  · simp only [Algebra.smul_def, map_mul]; ring

namespace Deep
variable {W : Submodule K (Fn a b)[X]} {p q : (Fn a b)[X]} (h : Deep W p q)
include h

omit h2 h3 in
theorem sq : p ∈ Low a b * Low a b := by
  obtain ⟨u, hu, v, hv, rfl⟩ := h.prod; exact Submodule.mul_mem_mul hu hv

theorem pure_p : Pure a b p.natDegree p.leadingCoeff := by
  obtain ⟨u, hu, v, hv, e⟩ := h.prod
  have p0 : u * v ≠ 0 := fun h0 => by have := h.five; simp [e, h0] at this
  rw [e, natDegree_mul (left_ne_zero_of_mul p0) (right_ne_zero_of_mul p0), leadingCoeff_mul]
  exact (Low.pure h2 h3 hu _).mul (Low.pure h2 h3 hv _)

theorem pure_q : Pure a b q.natDegree q.leadingCoeff := by
  rcases h.top with ⟨m, hm, c, e, d⟩ | ⟨c, e, d⟩
  · rw [e, d]; exact ((h.pure_p h2 h3).smul c).mul (Low.pure h2 h3 hm _)
  · rw [e, d, two_mul]; exact ((h.pure_p h2 h3).smul c).mul (h.pure_p h2 h3)

omit h2 h3 in
theorem kinds {y : Pl} (hy : y ∈ W) : (∃ α : K, ∃ r ∈ Low a b, y = α • p + r) ∧
    (y ∈ Low a b ∨ y.natDegree = p.natDegree ∧ ∃ c : K, y.leadingCoeff = ι c * p.leadingCoeff) ∨
    y.natDegree = q.natDegree ∧ ∃ c : K, y.leadingCoeff = ι c * q.leadingCoeff := by
  obtain ⟨α, β, r, hr, rfl⟩ := h.mem y hy
  have d₁ := first_level h.five hr α
  by_cases hβ : β = 0
  · rw [hβ, zero_smul, add_zero]
    exact .inl ⟨⟨α, r, hr, rfl⟩, d₁.imp_right fun d => ⟨d.1, α, d.2⟩⟩
  · obtain ⟨e, e'⟩ := top_smul hβ q
    have := h.five
    have := h.lt
    obtain ⟨d, d'⟩ := top_add (u := β • q) (v := α • p + r) (by
      rcases d₁ with d₁ | d₁
      · have := d₁.1; omega
      · omega)
    rw [show α • p + β • q + r = β • q + (α • p + r) by abel]
    exact .inr ⟨d.trans e, β, d'.trans e'⟩

theorem pure {y : Pl} (hy : y ∈ W) : Pure a b y.natDegree y.leadingCoeff := by
  rcases h.kinds hy with ⟨-, m | ⟨d, c, e⟩⟩ | ⟨d, c, e⟩
  · exact Low.pure h2 h3 m _
  · rw [d, e]; exact (h.pure_p h2 h3).smul c
  · rw [d, e]; exact (h.pure_q h2 h3).smul c

/-- Above the first product, the part of weight `d` of a product plus an older value is a product of top forms. -/
theorem pure_coeff {u v w : Pl} (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W) (hp : Proper u v) {d : ℕ}
    (hd : p.natDegree < d) (hlow : u ∈ Low a b → v ∈ Low a b → (u * v).natDegree < d) (d₁ : (u * v).natDegree ≤ d)
    (d₂ : w.natDegree ≤ d) : Pure a b d ((u * v + w).coeff d) := by
  have p5 := h.five
  rw [coeff_add]
  rcases d₁.eq_or_lt with d₁ | d₁
  swap
  · rw [coeff_eq_zero_of_natDegree_lt d₁, zero_add]
    rcases d₂.eq_or_lt with rfl | d₂
    · exact h.pure h2 h3 hw
    · rw [coeff_eq_zero_of_natDegree_lt d₂]; exact .zero d
  replace hp := hp.resolve_left fun h0 => by rw [h0, natDegree_zero] at d₁; omega
  have e₁ : (u * v).coeff d = u.leadingCoeff * v.leadingCoeff := by rw [← d₁, coeff_natDegree, leadingCoeff_mul]
  rw [e₁]
  rcases d₂.eq_or_lt with d₂ | d₂
  swap
  · rw [coeff_eq_zero_of_natDegree_lt d₂, add_zero, ← d₁, hp.2.2]
    exact (h.pure h2 h3 hu).mul (h.pure h2 h3 hv)
  obtain ⟨dq, β, eβ⟩ := (h.kinds hw).resolve_left (by
    rintro ⟨-, m | m⟩
    · have := m.1; omega
    · omega)
  rw [show w.coeff d = ι β * q.leadingCoeff by rw [← eβ, ← d₂, coeff_natDegree]]
  wlog hl : u ∉ Low a b generalizing u v
  · rw [mul_comm u v] at d₁ e₁ hp hlow
    rw [mul_comm u.leadingCoeff] at e₁ ⊢
    exact this hv hu (fun h h' => hlow h' h) d₁.le d₁ ⟨hp.2.1, hp.1, by omega⟩ e₁ fun m => by
      have := hlow (not_not.1 hl) m; omega
  obtain ⟨du, c, eu⟩ := (((h.kinds hu).resolve_right fun k => by omega).2).resolve_left hl
  rcases ((h.kinds hv).resolve_right fun k => by omega).2 with m | ⟨dv, c', ev⟩
  · rcases h.top with ⟨r, hr, k, e, dr⟩ | ⟨k, e, dr⟩
    · have := (h.pure_p h2 h3).mul (Low.pure h2 h3 (add_mem ((Low a b).smul_mem c m) ((Low a b).smul_mem (β * k) hr))
        v.natDegree)
      rw [show p.natDegree + v.natDegree = d by omega] at this
      convert this using 1
      rw [eu, e, coeff_add, coeff_smul', coeff_smul', coeff_natDegree, show v.natDegree = r.natDegree by omega,
        coeff_natDegree, map_mul]
      ring
    · have := m.1; omega
  · rcases h.top with ⟨r, hr, k, e, dr⟩ | ⟨k, e, dr⟩
    · have := hr.1; omega
    · have := ((h.pure_p h2 h3).smul (c * c' + β * k)).mul (h.pure_p h2 h3)
      rw [show p.natDegree + p.natDegree = d by omega] at this
      convert this using 1
      rw [eu, ev, e, map_add, map_mul, map_mul]; ring

omit h2 h3 in
/-- If the top of a third product cancels, the result is linear in the first product. -/
theorem cancel_top {u v w : Pl} (hu : u ∈ W) (hv : v ∈ W) (hw : w ∈ W) (hp : Proper u v)
    (h8 : 8 ≤ (u * v + w).natDegree) (hlt : (u * v + w).natDegree < (u * v).natDegree) :
    8 < q.natDegree ∧ ∃ A ∈ Low a b, ∃ B ∈ Low a b * Low a b, u * v + w = p * A + B := by
  have dw : w.natDegree = (u * v).natDegree := by
    rw [← natDegree_sub_eq_right_of_natDegree_lt hlt, add_sub_cancel_left]
  have p8 := (quad h.sq).deg
  have p5 := h.five
  have dq : w.natDegree = q.natDegree := by
    rcases h.kinds hw with ⟨-, d | d⟩ | d
    · have := d.1; omega
    · omega
    · exact d.1
  replace hp := hp.resolve_left fun h0 => by rw [h0, natDegree_zero] at hlt; omega
  obtain ⟨α, r, hr, rfl⟩ := ((h.kinds hu).resolve_right fun d => by omega).1
  obtain ⟨α', r', hr', rfl⟩ := ((h.kinds hv).resolve_right fun d => by omega).1
  obtain ⟨α₃, β₃, r₃, hr₃, rfl⟩ := h.mem w hw
  obtain ⟨κ, A, hA, B, hB, e⟩ := h.form
  have mA : α • r' + α' • r + β₃ • A + α₃ • 1 ∈ Low a b := add_mem (add_mem (add_mem ((Low a b).smul_mem _ hr')
    ((Low a b).smul_mem _ hr)) ((Low a b).smul_mem _ hA)) ((Low a b).smul_mem _ one_mem_Low)
  have mB : r * r' + β₃ • B + r₃ ∈ Low a b * Low a b :=
    add_mem (add_mem (Submodule.mul_mem_mul hr hr') (Submodule.smul_mem _ _ hB)) (Low.sq hr₃)
  have key : (α • p + r) * (α' • p + r') + (α₃ • p + β₃ • q + r₃) = (α * α' + β₃ * κ) • p ^ 2
      + (p * (α • r' + α' • r + β₃ • A + α₃ • 1) + (r * r' + β₃ • B + r₃)) := by
    rw [e]; simp only [Algebra.smul_def, map_mul, map_add]; ring
  refine ⟨by omega, _, mA, _, mB, ?_⟩
  by_cases hc : α * α' + β₃ * κ = 0
  · rw [key, hc, zero_smul, zero_add]
  · have d₁ := (top_smul hc (p ^ 2)).1
    have d₂ := natDegree_add_le (p * (α • r' + α' • r + β₃ • A + α₃ • 1)) (r * r' + β₃ • B + r₃)
    have d₃ := natDegree_mul_le (p := p) (q := α • r' + α' • r + β₃ • A + α₃ • 1)
    have := mA.1
    have := (quad mB).deg
    rw [natDegree_pow] at d₁
    rw [key, (top_add (by omega)).1, d₁] at hlt
    rcases h.top with ⟨m, hm, -, -, d⟩ | ⟨-, -, d⟩
    · have := hm.1; omega
    · omega

omit h2 h3 in
/-- The top of the first product times that of an input, at weight eight, is even or a multiple of `x n²`. -/
theorem eight {m : Pl} (hm : m ∈ Low a b) (d : p.natDegree + m.natDegree = 8) :
    p.leadingCoeff * m.leadingCoeff ∈ Ev a b ∨
      p.natDegree ≤ 6 ∧ (n ∣ p.leadingCoeff ∧ (p.natDegree = 6 → ∃ c : K, p.leadingCoeff = ι c * f)) ∧
        ∃ c : K, p.leadingCoeff * m.leadingCoeff = ι c * (x * f) := by
  have p5 := h.five
  obtain ⟨-, c0, c1, c2, c3, -, -, e0, e1, e2, e3, -⟩ := hm
  rcases Nat.lt_or_ge 6 p.natDegree with hi | lo
  · left
    rcases (by omega : p.natDegree = 7 ∧ m.natDegree = 1 ∨ p.natDegree = 8 ∧ m.natDegree = 0) with ⟨d, d'⟩ | ⟨d, d'⟩
    · rw [leadingCoeff, leadingCoeff, d, d', e1]; exact mul_mem (ev_seven h.sq).1 (ι_mem _)
    · rw [leadingCoeff, leadingCoeff, d, d', e0]; exact mul_mem (ev_eight h.sq) (ι_mem _)
  obtain ⟨u, hu, v, hv, e⟩ := h.prod
  have p0 : u * v ≠ 0 := fun h0 => by simp [e, h0] at p5
  have dm := natDegree_mul (left_ne_zero_of_mul p0) (right_ne_zero_of_mul p0)
  rw [← e] at dm
  wlog le : u.natDegree ≤ v.natDegree generalizing u v
  · exact this v hv u hu (e.trans (mul_comm _ _)) (mul_comm u v ▸ p0) (by omega) (by omega)
  obtain ⟨du, -, k1, k2, k3, -, -, -, u1, u2, u3, -⟩ := hu
  obtain ⟨dv, -, -, -, j3, j4, j5, -, -, -, v3, v4⟩ := hv
  have ev4 : v.coeff 4 ∈ Ev a b := v4 ▸ add_mem (mul_mem (ι_mem _) l_mem) (mul_mem (ι_mem _) n_mem)
  have lc : p.leadingCoeff = u.coeff u.natDegree * v.coeff v.natDegree := by rw [e, leadingCoeff_mul]; rfl
  rw [lc, show m.leadingCoeff = m.coeff m.natDegree from rfl]
  rcases (by omega : u.natDegree = 1 ∧ v.natDegree = 4 ∧ m.natDegree = 3 ∨ u.natDegree = 2 ∧ v.natDegree = 4 ∧
    m.natDegree = 2 ∨ u.natDegree = 2 ∧ v.natDegree = 3 ∧ m.natDegree = 3 ∨ u.natDegree = 3 ∧ v.natDegree = 3 ∧
    m.natDegree = 2) with ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ | ⟨a₁, a₂, a₃⟩ <;> rw [a₁, a₂, a₃]
  · rw [u1, e3]; exact .inl (mul_mem (mul_mem (ι_mem _) ev4) (mul_mem (ι_mem _) n_mem))
  · left
    rw [u2, e2, show ι k2 * x * v.coeff 4 * (ι c2 * x) = ι k2 * ι c2 * x ^ 2 * v.coeff 4 by ring]
    exact mul_mem (mul_mem (mul_mem (ι_mem _) (ι_mem _)) xx_mem) ev4
  · rw [u2, v3, e3]
    exact .inr ⟨lo, ⟨⟨ι k2 * x * ι j3, by ring⟩, by omega⟩, k2 * j3 * c3, by rw [← fnN_sq']; simp only [map_mul]; ring⟩
  · rw [u3, v3, e2]
    exact .inr ⟨lo, ⟨⟨ι k3 * ι j3 * n, by ring⟩, fun _ => ⟨k3 * j3, by rw [← fnN_sq', map_mul]; ring⟩⟩, k3 * j3 * c2, by rw [← fnN_sq']; simp only [map_mul]; ring⟩

end Deep

end NistP.LowerBound.OnCurve
