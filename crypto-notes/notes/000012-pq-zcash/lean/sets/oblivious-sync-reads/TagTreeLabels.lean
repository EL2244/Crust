import Mathlib.Data.Matrix.ColumnRowPartitioned
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic
/-! The identity for a tree of tags, and rounding to a list of two. The label identity, the noise bound, the
simulation identity and `filed` are for the chain scheme of reverse-lookup-labels.
R is any commutative ring (Z_q); short matrices and noise are integral. -/
namespace TagTreeLabels
open Matrix
variable {R : Type} [CommRing R] {ν a b m t w : Type} [Fintype ν] [Fintype a] [Fintype m] [Fintype t]

def up (Z : Matrix a b ℤ) : Matrix a b R := Z.map (Int.cast)
/-- v = sᵀM + e with |e|∞ ≤ B -/
def Enc (s : ν → R) (M : Matrix ν b R) (v : b → R) (B : ℤ) : Prop :=
  ∃ e : b → ℤ, (∀ j, |e j| ≤ B) ∧ v = s ᵥ* M + fun j => (e j : R)
/-- every column has l1 norm at most γ -/
def Col (Z : Matrix a b ℤ) (γ : ℤ) : Prop := ∀ j, ∑ i, |Z i j| ≤ γ

theorem Enc.mono {s : ν → R} {M : Matrix ν b R} {v B C} (h : Enc s M v B) (hc : B ≤ C) :
    Enc s M v C := let ⟨e, h1, h2⟩ := h; ⟨e, fun j => (h1 j).trans hc, h2⟩
theorem Enc.add {s : ν → R} {M N : Matrix ν b R} {v u B C} (h : Enc s M v B) (g : Enc s N u C) :
    Enc s (M + N) (v + u) (B + C) := by
  obtain ⟨e, h1, rfl⟩ := h; obtain ⟨f, g1, rfl⟩ := g
  refine ⟨e + f, fun j => (abs_add_le _ _).trans (add_le_add (h1 j) (g1 j)), ?_⟩
  ext j; simp [vecMul_add]; ring
theorem Enc.mul {s : ν → R} {M : Matrix ν a R} {v B γ} {Z : Matrix a b ℤ} (h : Enc s M v B)
    (hB : 0 ≤ B) (hZ : Col Z γ) : Enc s (M * up Z) (v ᵥ* up Z) (B * γ) := by
  obtain ⟨e, h1, rfl⟩ := h
  refine ⟨e ᵥ* Z, fun j => ?_, ?_⟩
  · calc |(e ᵥ* Z) j| = |∑ i, e i * Z i j| := rfl
      _ ≤ ∑ i, |e i * Z i j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i, B * |Z i j| := Finset.sum_le_sum fun i _ => by
          rw [abs_mul]; exact mul_le_mul_of_nonneg_right (h1 i) (abs_nonneg _)
      _ = B * ∑ i, |Z i j| := by rw [Finset.mul_sum]
      _ ≤ B * γ := mul_le_mul_of_nonneg_left (hZ j) hB
  · rw [add_vecMul, vecMul_vecMul]; congr 1
    ext j; simp [vecMul, dotProduct, up]
theorem Enc.sub {c : Type} {s : ν → R} {M : Matrix ν b R} {v B} (h : Enc s M v B) (p : c → b) :
    Enc s (M.submatrix id p) (v ∘ p) B := by
  obtain ⟨e, h1, rfl⟩ := h
  exact ⟨e ∘ p, fun j => h1 _, by ext j; simp [vecMul, dotProduct]⟩

/-- sparse tag tree; a leaf is present (value 0) or absent/empty subtree (value Gt) -/
inductive Tr | leaf (present : Bool) | node (l r : Tr)
section tree
variable (Gt : Matrix ν t R) (gi : Matrix ν t R → Matrix t t ℤ) (A : ℕ → Matrix ν t R)
def root : ℕ → Tr → Matrix ν t R
  | _, .leaf p => if p then 0 else Gt
  | d, .node l r => root (d+1) l + A d * up (gi (root (d+1) r - root (d+1) l))
def mem (τ : ℕ → Bool) : ℕ → Tr → Bool
  | _, .leaf p => p
  | d, .node l r => if τ d then mem τ (d+1) r else mem τ (d+1) l
def depth : Tr → ℕ | .leaf _ => 0 | .node l r => max (depth l) (depth r) + 1
/-- public path sum Σ c_d D_d(τ) -/
def psum (τ : ℕ → Bool) (c : ℕ → t → R) : ℕ → Tr → t → R
  | _, .leaf _ => 0
  | d, .node l r => c d ᵥ* up (gi (root Gt gi A (d+1) r - root Gt gi A (d+1) l)) +
      (if τ d then psum τ c (d+1) r else psum τ c (d+1) l)

theorem tree_enc (hg : ∀ X, Gt * up (gi X) = X) {γ B : ℤ} (hc : ∀ X, Col (gi X) γ) (hB : 0 ≤ B)
    (hγ : 0 ≤ γ) (s : ν → R) (τ : ℕ → Bool) (c : ℕ → t → R)
    (h : ∀ d, Enc s (A d - if τ d then Gt else 0) (c d) B) : ∀ (T : Tr) (d : ℕ),
    Enc s (root Gt gi A d T - if mem τ d T then 0 else Gt) (psum Gt gi A τ c d T) (depth T * (B*γ))
  | .leaf p, d => ⟨0, by simp [depth], by cases p <;> (ext j; simp [root, mem, psum])⟩
  | .node l r, d => by
      have h1 := (h d).mul hB (hc (root Gt gi A (d+1) r - root Gt gi A (d+1) l))
      have hp : 0 ≤ B * γ := mul_nonneg hB hγ
      have hl : (depth l : ℤ) ≤ (max (depth l) (depth r) : ℕ) := by exact_mod_cast le_max_left _ _
      have hr : (depth r : ℤ) ≤ (max (depth l) (depth r) : ℕ) := by exact_mod_cast le_max_right _ _
      cases hτ : τ d
      · have := (h1.add (tree_enc hg hc hB hγ s τ c h l (d+1))).mono
          (C := depth (.node l r) * (B*γ)) (by simp only [depth]; push_cast at *; nlinarith)
        convert this using 1
        · simp [root, mem, hτ]; abel
        · simp [psum, hτ]
      · have := (h1.add (tree_enc hg hc hB hγ s τ c h r (d+1))).mono
          (C := depth (.node l r) * (B*γ)) (by simp only [depth]; push_cast at *; nlinarith)
        convert this using 1
        · rw [Matrix.sub_mul]; simp only [root, mem, hτ, ite_true]; rw [hg]; abel
        · simp [psum, hτ]
end tree

section chain
variable (G : Matrix ν m R) (Z : ℕ → Matrix m (m ⊕ w) ℤ)
/-- P i is the digest before place i; F i = (P (i+1) | Λ i) -/
def P : ℕ → Matrix ν m R
  | 0 => G
  | i+1 => (P i * up (Z i)).submatrix id Sum.inl
def F (i : ℕ) : Matrix ν (m ⊕ w) R := P G Z i * up (Z i)
/-- builder's push from place i, j further steps -/
def push (a0 : m ⊕ w → R) (i : ℕ) : ℕ → m ⊕ w → R
  | 0 => a0
  | j+1 => (push a0 i j ∘ Sum.inl) ᵥ* up (Z (i+j+1))

/-- label identity: tag present at place i, any admissible noise -/
theorem label (s : ν → R) {γ δ η φ : ℤ} (hZ : ∀ i, Col (Z i) γ) (hγ : 0 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hφ : 0 ≤ φ) (i : ℕ) (Rt : Matrix ν t R) (W : Matrix t (m ⊕ w) ℤ) (hW : Col W δ)
    (hL : G * up (Z i) = Rt * up W) (y h) (hy : Enc s (P G Z i - G) y φ) (hh : Enc s Rt h η) :
    ∀ j, Enc s (F G Z (i+j)) (push Z (y ᵥ* up (Z i) + h ᵥ* up W) i j) ((φ*γ + η*δ) * γ^j)
  | 0 => by
      have := (hy.mul hφ (hZ i)).add (hh.mul hη hW)
      rw [Matrix.sub_mul, hL, sub_add_cancel] at this
      simpa [F, push] using this
  | j+1 => by
      have ih := label s hZ hγ hδ hη hφ i Rt W hW hL y h hy hh j
      have := (ih.sub Sum.inl).mul (by positivity) (hZ (i+j+1))
      rw [pow_succ, ← mul_assoc]
      exact this

/-- noise bound for the chain scheme of reverse-lookup-labels: if the flooding term x at place i is at most
Φβγ^i, then (Φ+1)βγ^(g-1) bounds the noise for all places and tables -/
theorem noise_le {γ β Φ x : ℤ} {i j g : ℕ} (hγ : 1 ≤ γ) (hβ : 0 ≤ β) (hΦ : 0 ≤ Φ)
    (hx : x ≤ Φ*β*γ^i) (hg : i + j < g) : (x + β) * γ^j ≤ (Φ+1)*β*γ^(g-1) := by
  have h1 : (1:ℤ) ≤ γ^i := one_le_pow₀ hγ
  have h2 : γ^(i+j) ≤ γ^(g-1) := pow_le_pow_right₀ hγ (by omega)
  have h3 : x + β ≤ (Φ+1)*β*γ^i := by nlinarith
  calc (x+β) * γ^j ≤ ((Φ+1)*β*γ^i) * γ^j := mul_le_mul_of_nonneg_right h3 (by positivity)
    _ = (Φ+1)*β*γ^(i+j) := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left h2 (by positivity)

/-- simulator's recursion from path sums h and samples u only -/
def sim (W : ℕ → Matrix t (m ⊕ w) ℤ) (h : ℕ → t → R) (u : ℕ → m ⊕ w → R) : ℕ → m ⊕ w → R
  | 0 => h 0 ᵥ* up (W 0) + u 0
  | i+1 => (sim W h u i ∘ Sum.inl) ᵥ* up (Z (i+1)) + (h (i+1) ᵥ* up (W (i+1)) + u (i+1))

theorem sim_enc (s : ν → R) {γ δ η B : ℤ} (hZ : ∀ i, Col (Z i) γ) (hγ : 2 ≤ γ) (hδ : 0 ≤ δ)
    (hη : 0 ≤ η) (hB : 0 ≤ B) (Gt : Matrix ν t R) (Rt : ℕ → Matrix ν t R) (W) (hW : ∀ i, Col (W i) δ)
    (hL : ∀ i, G * up (Z i) = Rt i * up (W i)) (h u) (hh : ∀ i, Enc s (Rt i - Gt) (h i) η)
    (hu : ∀ i, Enc s (Gt * up (W i) - fromCols G 0) (u i) B) :
    ∀ i, Enc s (F G Z i - fromCols G 0) (sim Z W h u i) ((2*γ^i - 1) * (η*δ + B))
  | 0 => by
      have := ((hh 0).mul hη (hW 0)).add (hu 0)
      rw [Matrix.sub_mul, ← hL, sub_add_sub_cancel] at this
      exact this.mono (by simp)
  | i+1 => by
      have ih := sim_enc s hZ hγ hδ hη hB Gt Rt W hW hL h u hh hu i
      have h1 : (1:ℤ) ≤ γ^i := one_le_pow₀ (by omega)
      have hb : 0 ≤ η*δ + B := by positivity
      have := (((ih.sub Sum.inl).mul (mul_nonneg (by omega) hb) (hZ (i+1))).add
        (((hh (i+1)).mul hη (hW (i+1))).add (hu (i+1)))).mono
        (C := (2*γ^(i+1) - 1) * (η*δ + B)) (by rw [pow_succ]; nlinarith)
      have e : (F G Z i - fromCols G 0).submatrix id Sum.inl = P G Z (i+1) - G := by
        ext x y; simp [F, P]
      rw [e, Matrix.sub_mul, Matrix.sub_mul, ← hL, sub_add_sub_cancel, sub_add_sub_cancel] at this
      exact this
end chain

/-- list filing: q = pΔ, 2E ≤ Δ; the true rounded value is one of the two filed -/
def rnd (p Δ x : ℤ) : ℤ := (x / Δ) % p
theorem list_filing {p Δ E x v e k : ℤ} (hΔ : 0 < Δ) (hE : 2*E ≤ Δ) (he : |e| ≤ E)
    (h : v = x + e + k * (p*Δ)) : rnd p Δ x = rnd p Δ (v - E) ∨ rnd p Δ x = rnd p Δ (v + E) := by
  obtain ⟨h1, h2⟩ := abs_le.mp he
  have key : ∀ y, rnd p Δ (y + k*(p*Δ)) = rnd p Δ y := fun y => by
    unfold rnd
    rw [← mul_assoc, Int.add_mul_ediv_right _ _ hΔ.ne', Int.add_mul_emod_self_right]
  have e1 : v - E = (x + e - E) + k*(p*Δ) := by rw [h]; ring
  have e2 : v + E = (x + e + E) + k*(p*Δ) := by rw [h]; ring
  rw [e1, e2, key, key]
  have a1 : (x + e - E) / Δ ≤ x / Δ := Int.ediv_le_ediv hΔ (by omega)
  have a2 : x / Δ ≤ (x + e + E) / Δ := Int.ediv_le_ediv hΔ (by omega)
  have a3 : (x + e + E) / Δ ≤ (x + e - E + 1*Δ) / Δ := Int.ediv_le_ediv hΔ (by omega)
  rw [Int.add_mul_ediv_right _ _ hΔ.ne'] at a3
  unfold rnd
  rcases (by omega : x / Δ = (x + e - E) / Δ ∨ x / Δ = (x + e + E) / Δ) with g | g
  · left; rw [g]
  · right; rw [g]

/-- end to end over Z_q, q = pΔ: a well-formed key whose tag is in the tree at place i makes the
builder file the reader's label of every later table of the block, for every shift r -/
theorem filed {q : ℕ} [NeZero q] {p Δ : ℤ} (hq : (q:ℤ) = p*Δ) (hΔ : 0 < Δ)
    (s : ν → ZMod q) (G : Matrix ν m (ZMod q)) (Gt : Matrix ν t (ZMod q)) (gi) (A : ℕ → _)
    (hg : ∀ X, Gt * up (gi X) = X) {γ δ B φ Φ β : ℤ} (hc : ∀ X, Col (gi X) δ)
    (Z : ℕ → Matrix m (m ⊕ w) ℤ) (hZ : ∀ i, Col (Z i) γ) (W : Matrix t (m ⊕ w) ℤ) (hW : Col W δ)
    (hγ : 1 ≤ γ) (hδ : 0 ≤ δ) (hB : 0 ≤ B) (hφ : 0 ≤ φ) (hΦ : 0 ≤ Φ)
    (T : Tr) (τ : ℕ → Bool) (hin : mem τ 0 T = true) (i j g : ℕ) (hij : i + j < g)
    (hL : G * up (Z i) = root Gt gi A 0 T * up W)
    (c) (hcc : ∀ d, Enc s (A d - if τ d then Gt else 0) (c d) B)
    (y) (hy : Enc s (P G Z i - G) y φ) (hβ : depth T * (B*δ) * δ ≤ β) (hfl : φ*γ ≤ Φ*β*γ^i)
    (hE : 2 * ((Φ+1)*β*γ^(g-1)) ≤ Δ) (r : w → ZMod q) (x : w) :
    let E := (Φ+1)*β*γ^(g-1)
    let tr : ℤ := ((s ᵥ* F G Z (i+j)) (.inr x) + r x).val
    let v : ℤ := (push Z (y ᵥ* up (Z i) + psum Gt gi A τ c 0 T ᵥ* up W) i j (.inr x) + r x).val
    rnd p Δ tr = rnd p Δ (v - E) ∨ rnd p Δ tr = rnd p Δ (v + E) := by
  intro E tr v
  have h0 := tree_enc Gt gi A hg hc hB hδ s τ c hcc T 0
  simp only [hin, ite_true, sub_zero] at h0
  have hη : 0 ≤ (depth T : ℤ) * (B*δ) := by positivity
  have hb : 0 ≤ β := le_trans (by positivity) hβ
  obtain ⟨e, he, hv⟩ := (label G Z s hZ (by omega) hδ hη hφ i _ W hW hL y _ hy h0 j).mono
    (C := E) (le_trans (mul_le_mul_of_nonneg_right (by linarith) (by positivity))
      (noise_le hγ hb hΦ hfl hij))
  have : ((v - tr - e (.inr x) : ℤ) : ZMod q) = 0 := by
    simp only [v, tr, hv]; push_cast; simp
  obtain ⟨k, hk⟩ := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp this
  exact list_filing (k := k) hΔ hE (he _) (by rw [← hq]; linarith)
end TagTreeLabels
#print axioms TagTreeLabels.filed
#print axioms TagTreeLabels.tree_enc
#print axioms TagTreeLabels.label
#print axioms TagTreeLabels.noise_le
#print axioms TagTreeLabels.sim_enc
#print axioms TagTreeLabels.list_filing
