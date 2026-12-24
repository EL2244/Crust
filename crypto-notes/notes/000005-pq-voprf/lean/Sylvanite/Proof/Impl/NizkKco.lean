import Sylvanite.Proof.Impl.NizkDefs
import Sylvanite.Proof.Impl.Ext
/-! Coefficients of elements of `K`. -/
open Aeneas Aeneas.Std sylvanite_core Finset

namespace Sylvanite.Impl
variable {q : ℕ} [Fact q.Prime] {e : ℕ} [NeZero e] {β : ZMod q}

theorem kco_ext {x y : Kx e β} (h : ∀ i < e, kco x i = kco y i) : x = y :=
  (Kx.basis e β).ext_elem fun i => by simpa [kco] using h i i.2

theorem kco_ge (x : Kx e β) {i} (h : e ≤ i) : kco x i = 0 := dif_neg (by omega)

theorem kco_zero (i) : kco (0 : Kx e β) i = 0 := by simp [kco]

theorem kco_add (x y : Kx e β) (i) : kco (x + y) i = kco x i + kco y i := by
  unfold kco; split <;> simp

theorem kco_sub (x y : Kx e β) (i) : kco (x - y) i = kco x i - kco y i := by
  unfold kco; split <;> simp

theorem kco_smul (c : ZMod q) (x : Kx e β) (i) : kco (c • x) i = c * kco x i := by
  unfold kco; split <;> simp

theorem kco_sum {ι} (s : Finset ι) (x : ι → Kx e β) (i) : kco (∑ j ∈ s, x j) i = ∑ j ∈ s, kco (x j) i := by
  unfold kco; split <;> simp

theorem kco_fin (x : Kx e β) (i : Fin e) : kco x i = (Kx.basis e β).repr x i := by simp [kco]

theorem kco_pow {j : ℕ} (hj : j < e) (i) : kco (Kx.y e β ^ j) i = if i = j then 1 else 0 := by
  unfold kco
  split
  · rename_i h
    rw [show Kx.y e β ^ j = Kx.basis e β ⟨j, hj⟩ by simp, Module.Basis.repr_self, Finsupp.single_apply]
    simp [Fin.ext_iff, eq_comm]
  · rw [if_neg (by omega)]

theorem kco_one (i) : kco (1 : Kx e β) i = if i = 0 then 1 else 0 := by
  simpa using kco_pow (β := β) (Nat.pos_of_ne_zero (NeZero.ne e)) i

theorem kco_algebraMap (c : ZMod q) (i) : kco (algebraMap _ (Kx e β) c) i = if i = 0 then c else 0 := by
  rw [Algebra.algebraMap_eq_smul_one, kco_smul, kco_one]; simp

theorem kco_comb (f : ℕ → ZMod q) {i} (hi : i < e) : kco (∑ j ∈ range e, f j • Kx.y e β ^ j) i = f i := by
  rw [kco_sum, sum_congr rfl fun j hj => by rw [kco_smul, kco_pow (mem_range.1 hj)]]
  simp [hi]

theorem eq_comb (x : Kx e β) : x = ∑ j ∈ range e, kco x j • Kx.y e β ^ j :=
  kco_ext fun _ hi => (kco_comb _ hi).symm

theorem kco_mul (r a : Kx e β) (k) : kco (r * a) k = ∑ i ∈ range e, kco (r * Kx.y e β ^ i) k * kco a i := by
  conv_lhs => rw [eq_comb a, mul_sum, kco_sum]
  exact sum_congr rfl fun i _ => by rw [mul_smul_comm, kco_smul, mul_comm]

/-- With all `e` planes present, a vector over `K` is a matrix. -/
theorem isKVec_iff {n M} {g : ℕ → Kx e β} (hl : M.length = e) :
    IsKVec n M g ↔ IsMat q e n M fun i c => kco (g c) i :=
  ⟨fun h => ⟨hl, fun i hi => h.row i (hl ▸ hi)⟩,
   fun h => ⟨hl.le, fun i hi => h.row i (hl ▸ hi), fun _ hi _ _ => kco_ge _ (hl ▸ hi)⟩⟩

theorem IsKVec.mat {n M} {g : ℕ → Kx e β} (h : IsKVec n M g) : IsMat q M.length n M fun i c => kco (g c) i :=
  ⟨rfl, h.row⟩

theorem IsKVec.congr {n M} {f g : ℕ → Kx e β} (h : IsKVec n M f) (hfg : ∀ c < n, f c = g c) : IsKVec n M g :=
  ⟨h.le, fun i hi => (h.row i hi).congr fun c hc => by rw [hfg c hc],
   fun i hi c hc => hfg c hc ▸ h.zero i hi c hc⟩

theorem IsKVec.nil (n) : IsKVec (e := e) (β := β) n [] fun _ => 0 :=
  ⟨by simp, by simp, fun _ _ _ _ => kco_zero _⟩

/-- A value as a sum over the planes that are present. -/
theorem IsKVec.comb {n M} {g : ℕ → Kx e β} (h : IsKVec n M g) {c} (hc : c < n) :
    g c = ∑ j ∈ range M.length, kco (g c) j • Kx.y e β ^ j := by
  conv_lhs => rw [eq_comb (g c)]
  refine (sum_subset (range_subset_range.2 h.le) fun j _ hj => ?_).symm
  rw [h.zero j (by simpa using hj) c hc, zero_smul]

/-- Powers from `Y^e` on are folded down with `Y^e = β`. -/
theorem kco_wide (F : ℕ → ZMod q) {i} (hi : i < e) :
    kco (∑ j ∈ range (2 * e - 1), F j • Kx.y e β ^ j) i = F i + if i + 1 < e then β * F (i + e) else 0 := by
  rw [show 2 * e - 1 = e + (e - 1) by omega, sum_range_add, kco_add, kco_comb _ hi, kco_sum,
    sum_congr rfl fun j hj => by
      rw [pow_add, Kx.y_pow, ← Algebra.smul_def, kco_smul, kco_smul,
        kco_pow (by have := mem_range.1 hj; omega)]]
  simp only [mul_ite, mul_one, mul_zero, sum_ite_eq, mem_range]
  rw [add_comm e i, mul_comm]
  congr 1
  exact if_congr (by omega) rfl rfl

theorem kco_kv (a : KA) {i} (hi : i < e) : kco (kv e β a) i = vw q a.val i := kco_comb _ hi

end Sylvanite.Impl
