import NistP.Small.Extra.Teeth
/-! # The sum of the two multiples, with both coordinates -/
namespace NistP.Small
variable [rt : Routines]
open NistP.SmallBase Expect
open NistP.SmallBase.Trace (real RTree)
variable {C : Curve} {R : C.S} {K : Consts} {ι : ℕ → List ℕ}
local notation "S" => real C.p (ideal C R) ι
local notation "D" => ideal C R

/-- STATUS: ONCE_G_SUM leaves the whole sum of [2 k₁] G and the point A that ONCE_KEY left, or tells whether they are equal or opposite. -/
theorem onceAll_real (k : K.Of C R) {t} (ht : Begun 1 (K.shape 0) C.G t) {k₁ : ℕ} (e : Picked ι (rowsFor C (K.shape 0) 1 t t k₁ k₁)) (hs : Paired ι 30 (startOf (K.shape 0) t)) (h₁ : k₁ < C.n) (h0 : k₁ ≠ 0)
    {A : C.Point} {E : C.F} {r : C.F × C.F} (E0 : E ≠ 0) (o : Over E A r) (i0 : Paired ι 20 r) (i2 : Paired ι 22 (E ^ 2, E ^ 3)) :
    let B := (2 * k₁ : C.S) • C.G
    ∃ (u Z : C.F) (w : C.F × C.F), (onceAll (S) K).Holds (D) [[0], [u.val], [(Z ^ 2).val], [w.1.val], [w.2.val], [(Z ^ 2).val], [(Z ^ 3).val]] ∧ Arrived (A + B) Z w ∧
      (Z = 0 → (u = 0 → A = B) ∧ (u ≠ 0 → A + B = 0)) := by
  intro B
  obtain ⟨u, X, ZZ, old, -, fail⟩ := onceG_real (R := R) k ht e hs h₁ h0 E0 o i0 i2
  obtain ⟨f, a⟩ := (k.fits 0 (by decide)).1
  obtain ⟨G, g, G0, es, ob⟩ := rows_secret f a C.G_ne_zero one_ne_zero ht h₁ h0
  rw [one_mul] at ob
  simp only [onceG, onceAll, given_real e, pair_real hs, pair_real i0, pair_real i2, ops_real, rowsFor, es, get_real] at old ⊢
  obtain ⟨n, v⟩ := old
  have pa : Over (E * G) A ((ops C).raise r (G ^ 2, G ^ 3)) := o.raise
  have pb : Over (E * G) B ((ops C).raise g (E ^ 2, E ^ 3)) := mul_comm G E ▸ ob.raise
  generalize (ops C).raise r _ = a at pa v ⊢
  generalize (ops C).raise g _ = b at pb v ⊢
  obtain ⟨ez, l, H⟩ := adds_spec (K := C.F) (a := -3) (b := C.b) two_ne false (ps := [(a, b)]) (by simp) [(ops C).raise (E ^ 2, E ^ 3) (G ^ 2, G ^ 3)]
  obtain ⟨-, f2⟩ := H _ _ _ (mul_ne_zero E0 G0) (holds_one.2 pa) (holds_one.2 pb)
  generalize (ringOps C.F).adds _ _ _ = T at ez l f2 v ⊢
  obtain ⟨w, ew⟩ := List.length_eq_one_iff.1 l
  have zz : head (S) T.2.1 = ((E * G * T.2.2) ^ 2, (E * G * T.2.2) ^ 3) := by
    rw [ez]; simp only [head, List.map_cons, List.headD_cons, Ops.raise, ops, ringOps, Prod.mk.injEq]; constructor <;> ring
  simp only [zz, List.cons.injEq, and_true] at v ⊢
  obtain ⟨v0, v1, v2, -⟩ := v
  refine ⟨_, _, head (S) T.1, ⟨n, by rw [v0]⟩, fun z => by simpa [ew, head] using (f2 (right_ne_zero_of_mul z)).2 0 (by simp [ew]), fun z => ?_⟩
  rw [ZMod.val_injective _ v1]
  exact fail (by rw [← ZMod.val_injective _ v2, z]; simp)

end NistP.Small
