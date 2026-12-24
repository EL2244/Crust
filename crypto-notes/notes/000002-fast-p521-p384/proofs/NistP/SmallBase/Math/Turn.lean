import NistP.SmallBase.Math.Secant
import NistP.Formulas.Over
/-! # The column step R ← 2R + T -/
namespace NistP.SmallBase
variable {K : Type} [Field K] [DecidableEq K] {a b : K}

/-- The accumulator, from column j − 1 down. -/
def climb {G : Type} [AddCommGroup G] (T : ℕ → G) : ℕ → G → G
  | 0, R => R
  | j + 1, R => climb T j (2 • R + T j)
def ClimbOk {G : Type} [AddCommGroup G] (T : ℕ → G) : ℕ → G → Prop
  | 0, _ => True
  | j + 1, R => (R ≠ T j ∧ 2 • R + T j ≠ 0) ∧ ClimbOk T j (2 • R + T j)

theorem over_iff {F : K} {P : Pt a b} {p : K × K} : Over F P p ↔ NistP.Over P F p.1 p.2 := by simp only [Over, NistP.Over, Prod.ext_iff]

theorem turn_spec (h2 : (2 : K) ≠ 0) (X w m E v : K) (t : K × K) :
    ∃ D X' w', (ringOps K).turn ⟨E ^ 2, E ^ 3, X, w, t.1 * E ^ 2⟩ m t v = ⟨(E * D) ^ 2, (E * D) ^ 3, X', w', v * (E * D) ^ 2⟩ ∧
      ∀ (F : K) (R T : Pt a b), F * E ≠ 0 → Over (F * E) R (X, w - m * E ^ 3) → Over F T t →
        (D ≠ 0 ↔ R ≠ T ∧ 2 • R + T ≠ 0) ∧ (D ≠ 0 → Over (F * (E * D)) (2 • R + T) (X', w' - t.2 * (E * D) ^ 3)) := by
  obtain ⟨N, eN⟩ : ∃ N, N = w - m * E ^ 3 := ⟨_, rfl⟩
  obtain ⟨D, eD⟩ : ∃ D, D = (t.2 * E ^ 3 - N) ^ 2 - 4 * (t.1 * E ^ 2 - X) ^ 2 * (t.1 * E ^ 2 + 2 * X) := ⟨_, rfl⟩
  obtain ⟨k, ek⟩ : ∃ k, k = (t.2 * E ^ 3 - N) * D + 4 * (t.1 * E ^ 2 - X) ^ 3 * N := ⟨_, rfl⟩
  refine ⟨D, t.1 * E ^ 2 * D ^ 2 + 4 * (t.1 * E ^ 2 - X) * N * k, 2 * k * (2 * N * (k + 4 * (t.1 * E ^ 2 - X) ^ 3 * N) + D ^ 2), ?_, fun F R T hF hR hT => ?_⟩
  · simp only [Ops.turn, Ops.dbl, ringOps, ← eN, Turn.mk.injEq]
    generalize t.2 * E ^ 3 - N = r at *
    generalize eb : t.1 * E ^ 2 = B at *
    rw [show r * r - (((B - X) * (B - X) + (B - X) * (B - X)) * (B + (X + X)) + ((B - X) * (B - X) + (B - X) * (B - X)) * (B + (X + X))) = D by rw [eD]; ring,
      show D * r + (N * (B - X) + N * (B - X)) * ((B - X) * (B - X) + (B - X) * (B - X)) = k by rw [ek]; ring, ← eb]
    refine ⟨?_, ?_, ?_, ?_, ?_⟩ <;> ring
  have hR := over_iff.1 (eN ▸ hR)
  have hT := (over_iff.1 hT).lift E rfl rfl rfl
  rw [two_nsmul]
  refine ⟨by rw [eD, Over.twice_add_ne_zero_iff h2 hF hR hT, sub_ne_zero, ne_comm], fun h => over_iff.2 ?_⟩
  exact Over.twice_add h2 hR hT D 1 k (by rw [← mul_assoc]; exact mul_ne_zero hF h) (by ring) eD ek (by ring) (by ring)

theorem turns_spec (h2 : (2 : K) ≠ 0) (g : ℕ → K × K) : ∀ (j : ℕ) (X w m E : K),
    let l := ((List.range j).map g).reverse
    ∃ D X' w' m' b', (ringOps K).turns ⟨E ^ 2, E ^ 3, X, w, ((ringOps K).nth l 0).1 * E ^ 2⟩ m l = (⟨(E * D) ^ 2, (E * D) ^ 3, X', w', b'⟩, m') ∧
      ∀ (F : K) (R : Pt a b) (T : ℕ → Pt a b), F * E ≠ 0 → Over (F * E) R (X, w - m * E ^ 3) → (∀ i < j, Over F (T i) (g i)) →
        (D ≠ 0 ↔ ClimbOk T j R) ∧ (D ≠ 0 → Over (F * (E * D)) (climb T j R) (X', w' - m' * (E * D) ^ 3))
  | 0, X, w, m, E => ⟨1, X, w, m, _, by simp only [mul_one]; rfl, fun F R T _ h _ => by simpa [ClimbOk, climb] using h⟩
  | j + 1, X, w, m, E => by
    obtain ⟨D, X1, w1, e, H⟩ := turn_spec (a := a) (b := b) h2 X w m E ((ringOps K).nth ((List.range j).map g).reverse 0).1 (g j)
    obtain ⟨D', X', w', m', b', e', H'⟩ := turns_spec h2 g j X1 w1 (g j).2 (E * D)
    refine ⟨D * D', X', w', m', b', ?_, fun F R T hF hR h => ?_⟩
    · simp only [List.range_succ, List.map_append, List.reverse_append, List.map_singleton, List.reverse_singleton, List.singleton_append, ← mul_assoc]
      rw [← e', ← e]; rfl
    obtain ⟨i1, i2⟩ := H F R _ hF hR (h j (by simp))
    have k (hD : D ≠ 0) := H' F _ T (by rw [← mul_assoc]; exact mul_ne_zero hF hD) (i2 hD) fun i hi => h i (by omega)
    rw [mul_ne_zero_iff, ← mul_assoc E]
    exact ⟨⟨fun z => ⟨i1.1 z.1, (k z.1).1.1 z.2⟩, fun z => ⟨i1.2 z.1, (k (i1.2 z.1)).1.2 z.2⟩⟩, fun z => (k z.1).2 z.2⟩

/-- STATUS: for columns at scale F and R at scale F·E, the denominator grows by a D that is not zero exactly if no step meets R = T or 2R = −T. -/
theorem chainUp_spec (h2 : (2 : K) ≠ 0) (_ : (3 : K) ≠ 0) (begun : Bool) (r : K × K) {E : K} (hE : begun = false → E = 1) {ts : List (K × K)} (_ : ts ≠ []) :
    ∃ D r', (ringOps K).chainUp begun r (E ^ 2, E ^ 3) ts = (r', (E * D) ^ 2, (E * D) ^ 3) ∧
      ∀ (F : K) (R : Pt a b) (T : ℕ → Pt a b), F * E ≠ 0 → Over (F * E) R r → Holds F T ts.length ts →
        (D ≠ 0 ↔ ClimbOk T ts.length R) ∧ (D ≠ 0 → Over (F * (E * D)) (climb T ts.length R) r') := by
  obtain ⟨D, X', w', m', b', e, H⟩ := turns_spec (a := a) (b := b) h2 (ts.getD · (0, 0)) ts.length r.1 r.2 0 E
  rw [show (List.range ts.length).map (ts.getD · (0, 0)) = ts from List.ext_getElem (by simp) fun i _ h => by simp [h]] at e
  refine ⟨D, (X', w' - m' * (E * D) ^ 3), ?_, fun F R T hF hR hT => H F R T hF (by simpa using hR) fun i hi => by simpa [hi] using hT.2 i hi⟩
  have (x : K) : (if begun then (ringOps K).mul x (E ^ 2) else x) = x * E ^ 2 := by cases begun <;> simp [hE, ringOps]
  simp only [Ops.chainUp, this, show (ringOps K).zero = 0 from rfl, e]; rfl

end NistP.SmallBase
