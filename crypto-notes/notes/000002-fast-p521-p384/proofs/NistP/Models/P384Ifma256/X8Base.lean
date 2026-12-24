import NistP.Models.P384Ifma256.X8
import NistP.Models.P384Avx2.Common
import NistP.Formulas.Shipped.TwelveEntriesSum
import NistP.Formulas.Shipped.TwelveEntriesTwiceSum
import NistP.Scalar.CombData.P384Ifma256BaseX8
import NistP.Spec.ExecThm

/-!
# P-384 with IFMA on 256-bit registers: eight `[k] G` at once

One scalar a lane; the model is that of one lane. Four columns of twelve entries; the sum so far is doubled by adding it
twice. For one odd scalar the last addition is exceptional: the result comes from a constant, and the denominator, which
is zero, is replaced before the inversion that the lanes share. For combs and their sources see `NistP.Scalar.Comb`,
for the shared inversion `NistP.Field.Batch`.
-/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Ifma256.X8
open NistP.Formulas NistP.Sched P384Avx2

/-- The tooth that gives the sign of the entry of table `t` in column `c`; `low` has those that give its number. -/
def top (c t : Nat) : Sel := .bit (32 * t + 4 + c)

def low (c t : Nat) : List Sel := [6, 4, 2, 0, 7, 5, 3].map fun u => .bit (32 * t + 4 * u + c)

/-- The signs of the odd one of `k` and `n - k`. -/
def signs (k : Nat) : Nat := signBits 384 (makeOdd params384.n k).1

/-- The odd scalar whose last addition is exceptional, and its point. -/
def special : Nat := 0xffffffffffffffffffffffffffffffffdddddddddddddddde5416fa3d6150ffd7a382f906a928558cece3b48eee70b51

def specialPoint : Nat × Nat :=
  (0x5b9cff972f6634718a908db81bb8edc2e65cb954c0a4633b3af6f52e2bc8e5ca6e1e9668e34f426cc85c114f809c1195,
   0xa50a81981d1817f0b944f453f466e328661049830548885d9c505be2988ad799379164c4390715ac5a9d29837530a3c2)

section Model
variable {F : Type} [CommRing F] (tx ty : ℕ → ℕ → F) (k : ℕ)

/-- For six pairs of entries of column `c`: the differences and negated sums of `x`, the differences and sums of `y`. -/
def args (c : ℕ) : List F :=
  let e := fun t => look tx ty (signs k) t (top c t) (low c t)
  (List.range 6).map (fun i => (e (2 * i + 1)).1 - (e (2 * i)).1) ++
    (List.range 6).map (fun i => -((e (2 * i)).1 + (e (2 * i + 1)).1)) ++
    (List.range 6).map (fun i => (e (2 * i + 1)).2 - (e (2 * i)).2) ++
    (List.range 6).map fun i => (e (2 * i)).2 + (e (2 * i + 1)).2

/-- `[X, -2 Y, Z]` of the columns `3` down to `3 - i` by Horner's rule. -/
def total : ℕ → List F
  | 0 => twelve_entries_sum.prog.eval (args tx ty k 3)
  | i + 1 => twelve_entries_twice_sum.prog.eval (total i ++ args tx ty k (2 - i))

/-- The denominator of a lane, or the x-coordinate of `G` in its place; the lane gets the inverse of twice this. -/
def baseZ : F :=
  if (makeOdd params384.n k).1 = special then (params384.gx : F) else (total tx ty k 3).getD 2 0

/-- `[k] G` in one lane. The sum comes with the other sign, so the result is negated for odd `k`. -/
def laneBase (inv : F → F) : List F :=
  let s := total tx ty k 3
  let r := if (makeOdd params384.n k).1 = special then [(specialPoint.1 : F), -(specialPoint.2 : F)]
    else affine inv (s.getD 0 0) (s.getD 1 0) (s.getD 2 0)
  [r.getD 0 0, if (makeOdd params384.n k).2 then r.getD 1 0 else -r.getD 1 0]

end Model

variable {tx ty : ℕ → ℕ → P384.F} {T : ℕ → ℕ → P384.Point} {k : ℕ} {inv : P384.F → P384.F}

private def Front (b c : ℕ) : Prop :=
  (∀ t < 12, p384_ifma256_base_x8.steps[b + (3 * (t / 2) + t % 2)]? = some (.look t (top c t) (low c t))) ∧
    (∀ i < 6, p384_ifma256_base_x8.steps[b + (3 * i + 2)]? = some (.add (b + 3 * i) (b + (3 * i + 1)))) ∧
    p384_ifma256_base_x8.steps[b + 18]? = some (.add (b + 2) (b + 5)) ∧ p384_ifma256_base_x8.steps[b + 19]? = some (.add (b + 8) (b + 11))

private instance (b j) : Decidable (Front b j) := by unfold Front; infer_instance

private theorem steps_first : Front 0 3 ∧ p384_ifma256_base_x8.steps[20]? = some (.add 14 17) ∧
    p384_ifma256_base_x8.steps[21]? = some (.add 18 19) ∧ p384_ifma256_base_x8.steps[22]? = some (.add 21 20) := by decide +kernel

private theorem steps_next : ∀ i < 3, let b := 22 + 23 * i
    Front (b + 1) (2 - i) ∧ p384_ifma256_base_x8.steps[b + 21]? = some (.add (b + 19) (b + 20)) ∧
    p384_ifma256_base_x8.steps[b + 22]? = some (.col b (b + 15) (b + 18)) ∧
    p384_ifma256_base_x8.steps[b + 23]? = some (.add (b + 21) (b + 22)) := by decide +kernel

private theorem total_spec (hs : p384_ifma256_base_x8.Safe T (signs k)) (ht : ∀ t < 12, ∀ i < 128, IsAff (T t i) (tx t i) (ty t i)) :
    ∀ i ≤ 3, ∃ X M Z, total tx ty k i = [X, M, Z] ∧ Rep.jacN (p384_ifma256_base_x8.reg T (signs k) (22 + 23 * i)) X (-M) Z := by
  have add := fun {i a b : ℕ} (h : p384_ifma256_base_x8.steps[i]? = some (.add a b)) => Schedule.reg_add hs h
  have col := fun {i a b c : ℕ} (h : p384_ifma256_base_x8.steps[i]? = some (.col a b c)) => Schedule.reg_col hs h
  have lk : ∀ {b c}, Front b c → ∀ t < 12, Rep.aff (p384_ifma256_base_x8.reg T (signs k) (b + (3 * (t / 2) + t % 2)))
      (look tx ty (signs k) t (top c t) (low c t)).1 (look tx ty (signs k) t (top c t) (low c t)).2 := fun f t h => by
    rw [Schedule.reg_look (f.1 t h)]
    exact ⟨_, _, look_aff (ht t h), rfl, rfl⟩
  generalize p384_ifma256_base_x8.reg T (signs k) = r at *
  intro i
  induction i with
  | zero =>
      intro _
      obtain ⟨f, s₁, s₂, s₃⟩ := steps_first
      have en := lk f
      have o := fun i hi => add (f.2.1 i hi) (by omega) (by omega)
      obtain ⟨eA, oA⟩ := add f.2.2.1 (by omega) (by omega)
      obtain ⟨eB, oB⟩ := add f.2.2.2 (by omega) (by omega)
      obtain ⟨e₁, o₁⟩ := add s₁ (by omega) (by omega)
      obtain ⟨e₂, o₂⟩ := add s₂ (by omega) (by omega)
      obtain ⟨e₃, o₃⟩ := add s₃ (by omega) (by omega)
      have en0 := en 0 (by omega); have en1 := en 1 (by omega); have en2 := en 2 (by omega); have en3 := en 3 (by omega)
      have en4 := en 4 (by omega); have en5 := en 5 (by omega); have en6 := en 6 (by omega); have en7 := en 7 (by omega)
      have en8 := en 8 (by omega); have en9 := en 9 (by omega); have en10 := en 10 (by omega); have en11 := en 11 (by omega)
      obtain ⟨v0, q0⟩ := o 0 (by omega)
      obtain ⟨v1, q1⟩ := o 1 (by omega)
      obtain ⟨v2, q2⟩ := o 2 (by omega)
      obtain ⟨v3, q3⟩ := o 3 (by omega)
      obtain ⟨v4, q4⟩ := o 4 (by omega)
      obtain ⟨v5, q5⟩ := o 5 (by omega)
      simp only [Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod, Nat.zero_add] at eA oA eB oB en0 en1 en2 en3 en4 en5 en6 en7 en8 en9 en10 en11 v0 v1 v2 v3 v4 v5 q0 q1 q2 q3 q4 q5
      simp only [e₁, e₂, eA, eB, v0, v1, v2, v3, v4, v5] at oA oB o₁ o₂ o₃ e₃
      obtain ⟨X, M, Z, ε⟩ := twelve_entries_sum.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have := twelve_entries_sum.correct two_ne384 three_ne384 en0 en1 en2 en3 en4 en5 en6 en7 en8 en9 en10 en11
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
        q0.ne q0.ne_neg q1.ne q1.ne_neg q2.ne q2.ne_neg q3.ne q3.ne_neg q4.ne q4.ne_neg q5.ne q5.ne_neg
        oA.ne (ne_by oA.ne_neg) oB.ne (ne_by oB.ne_neg) (ne_by o₂.ne) (ne_by o₂.ne_neg) o₁.ne (ne_by o₁.ne_neg)
        (ne_by o₃.ne) (ne_by o₃.ne_neg)
      refine ⟨X, M, Z, ε, ?_⟩
      convert this using 1
      rw [show 22 + 23 * 0 = 22 from rfl, e₃]; abel
  | succ i ih =>
      intro hi
      obtain ⟨X₀, M₀, Z₀, es, h⟩ := ih (by omega)
      obtain ⟨f, s₁, s₂, s₃⟩ := steps_next i (by omega)
      rw [show 22 + 23 * (i + 1) = 22 + 23 * i + 23 by omega, total, es]
      generalize 22 + 23 * i = b at *
      have en := lk f
      have o := fun i hi => add (f.2.1 i hi) (by omega) (by omega)
      obtain ⟨eA, oA⟩ := add f.2.2.1 (by omega) (by omega)
      obtain ⟨eB, oB⟩ := add f.2.2.2 (by omega) (by omega)
      obtain ⟨e₁, o₁⟩ := add s₁ (by omega) (by omega)
      obtain ⟨e₂, p₁, p₂, p₃⟩ := col s₂ (by omega) (by omega) (by omega)
      obtain ⟨e₃, o₃⟩ := add s₃ (by omega) (by omega)
      have en0 := en 0 (by omega); have en1 := en 1 (by omega); have en2 := en 2 (by omega); have en3 := en 3 (by omega)
      have en4 := en 4 (by omega); have en5 := en 5 (by omega); have en6 := en 6 (by omega); have en7 := en 7 (by omega)
      have en8 := en 8 (by omega); have en9 := en 9 (by omega); have en10 := en 10 (by omega); have en11 := en 11 (by omega)
      obtain ⟨v0, q0⟩ := o 0 (by omega)
      obtain ⟨v1, q1⟩ := o 1 (by omega)
      obtain ⟨v2, q2⟩ := o 2 (by omega)
      obtain ⟨v3, q3⟩ := o 3 (by omega)
      obtain ⟨v4, q4⟩ := o 4 (by omega)
      obtain ⟨v5, q5⟩ := o 5 (by omega)
      simp only [Nat.add_assoc, Nat.reduceAdd, Nat.reduceMul, Nat.reduceDiv, Nat.reduceMod] at eA oA eB oB en0 en1 en2 en3 en4 en5 en6 en7 en8 en9 en10 en11 v0 v1 v2 v3 v4 v5 q0 q1 q2 q3 q4 q5
      simp only [e₁, e₂, eA, eB, v0, v1, v2, v3, v4, v5] at oA oB o₁ p₁ p₂ p₃ o₃ e₃
      obtain ⟨X, M, Z, ε⟩ := twelve_entries_twice_sum.shape (𝔽 := P384.F) _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _
      have := twelve_entries_twice_sum.correct two_ne384 three_ne384 en0 en1 en2 en3 en4 en5 en6 en7 en8 en9 en10 en11 h
        rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl rfl ε
        q0.ne q0.ne_neg q1.ne q1.ne_neg q2.ne q2.ne_neg q3.ne q3.ne_neg q4.ne q4.ne_neg q5.ne q5.ne_neg
        oA.ne (ne_by oA.ne_neg) oB.ne (ne_by oB.ne_neg) (ne_by o₁.ne) (ne_by o₁.ne_neg) p₁.ne (ne_by p₁.ne_neg) p₂.ne
        (ne_by p₂.ne_neg) (ne_by p₃.ne) (ne_by p₃.ne_neg) (ne_by o₃.ne) (ne_by o₃.ne_neg)
      refine ⟨X, M, Z, ε, ?_⟩
      convert this using 1
      rw [e₃]; module

/-- STATUS: P-384, IFMA on 256-bit registers, eight at once: if twelve tables hold the multiples of `G` that the schedule names,
then for every `1 ≤ k < n` the denominator of a lane of the fixed-base model, or what replaces it, is not zero, and if
`inv` inverts twice that, the lane gives the affine coordinates of `[k] G`. This is what an inversion shared among the
lanes needs. -/
theorem laneBase_shared (hT : p384_ifma256_base_x8.TablesOk P384.G T)
    (ht : ∀ t < 12, ∀ i < 128, IsAff (T t i) (tx t i) (ty t i)) (h0 : 0 < k) (hk : k < P384.n) :
    baseZ tx ty k ≠ 0 ∧ (inv (2 * baseZ tx ty k) * (2 * baseZ tx ty k) = 1 →
      ∃ x y, laneBase tx ty k inv = [x, y] ∧ IsAff (k • P384.G) x y) := by
  obtain ⟨out, hs⟩ := p384_ifma256_base_x8.certified.fixedBase P384 P384.G T (one_smul ℤ _) hT k h0 hk
  change sgn (makeOdd params384.n k).2 • p384_ifma256_base_x8.reg T (signs k) 91 = k • P384.G at out
  have sign : ∀ {Q : P384.Point} {x y : P384.F}, IsAff (-Q) x y →
      IsAff (sgn (makeOdd params384.n k).2 • Q) x (if (makeOdd params384.n k).2 then y else -y) := fun h => by
    cases (makeOdd params384.n k).2
    · simpa [sgn] using h.neg
    · simpa [sgn] using h
  by_cases e : (makeOdd params384.n k).1 = special
  · refine ⟨by rw [baseZ, ite_eq_left e]; decide +kernel, fun _ => ⟨_, _, rfl, ?_⟩⟩
    have a : IsAff (special • P384.G) (specialPoint.1 : P384.F) (specialPoint.2 : P384.F) :=
      Curve.isMul_sound (A := (P384.gx, P384.gy)) P384.G_isAff (by decide +kernel)
    have c := smul_of_choice (P384.addOrderOf_eq P384.G_ne_zero) (makeOdd_spec (n := params384.n) (by decide +kernel) hk).2.2.2
    rw [← c, e, natCast_zsmul]
    simp only [ite_true]
    exact sign a.neg
  · have o := (makeOdd_spec (n := params384.n) (k := k) (by decide +kernel) hk).1
    obtain ⟨X, M, Z, es, h⟩ := total_spec (hs fun m => e (by
      have m := List.mem_singleton.1 m
      change ((makeOdd params384.n k).1 + 2 ^ 384) >>> 1 = _ at m
      rw [Nat.shiftRight_one] at m
      unfold special
      omega)) ht 3 le_rfl
    have h' := h.over.1.neg.jacN h.over.2
    rw [neg_neg] at h'
    have z : baseZ tx ty k = Z := by rw [baseZ, ite_eq_right e, es]; rfl
    rw [z]
    refine ⟨h'.over.2, fun hi => ⟨_, _, rfl, ?_⟩⟩
    obtain ⟨x, y, ea, a⟩ := affine_of hi h'
    simp only [e, ite_false, es, List.getD_cons_zero, List.getD_cons_succ, ea]
    exact out ▸ sign a

/-- STATUS: P-384, IFMA on 256-bit registers, eight at once: if `inv` inverts every non-zero element and twelve tables hold the
multiples of `G` that the schedule names, a lane of the fixed-base model gives the affine coordinates of `[k] G` for
every `1 ≤ k < n`. -/
theorem laneBase_correct (hi : ∀ a ≠ 0, inv a * a = 1) (hT : p384_ifma256_base_x8.TablesOk P384.G T)
    (ht : ∀ t < 12, ∀ i < 128, IsAff (T t i) (tx t i) (ty t i)) (h0 : 0 < k) (hk : k < P384.n) :
    ∃ x y, laneBase tx ty k inv = [x, y] ∧ IsAff (k • P384.G) x y :=
  (laneBase_shared hT ht h0 hk).2 (hi _ (mul_ne_zero two_ne384 (laneBase_shared (inv := inv) hT ht h0 hk).1))

end NistP.Models.P384Ifma256.X8
