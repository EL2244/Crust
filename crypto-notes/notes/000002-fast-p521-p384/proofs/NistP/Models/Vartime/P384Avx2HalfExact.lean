import NistP.Models.Vartime.P384Avx2Exact
import NistP.Models.Vartime.HalfColumns

/-! # P-384 on four lanes of doubles, scalars of half the length: when the model gives `Z = 0` -/
set_option exponentiation.threshold 400

namespace NistP.Models.Vartime.P384Avx2.Half
open NistP.Formulas NistP.Sched
open NistP.Models.P384Avx512f (nth pick jac_one_aff negIf negIf_jac)

theorem result_ne {third f : P384.F} (h3 : 3 * third = 1) (hf : f ≠ 0) {s : ℕ → ℕ → P384.F × P384.F} {A B S : ℕ → P384.Point}
    (hs : ∀ c < 24, Rep.jac (A c) (s (6 + c / 4) (c % 4)).1 (s (6 + c / 4) (c % 4)).2 f ∧
      Rep.jac (B c) (s (c / 4) (c % 4)).1 (s (c / 4) (c % 4)).2 f) (h0 : S 0 = A 23 + B 23)
    (hS : ∀ i, S (i + 1) = (256 : ℤ) • S i + (A (22 - i) + B (22 - i))) (n : ∀ c < 24, Unlike (A c) (B c))
    (hn : ∀ i < 23, Unlike ((128 : ℤ) • S i) (A (22 - i) + B (22 - i)) ∧ S (i + 1) ≠ 0) : nth (result third s f) 2 ≠ 0 := by
  have aff : ∀ {Q : P384.Point} {x y : P384.F}, Rep.jac Q x y f → Rep.aff (frameHom hf Q) x y := fun h =>
    jac_one_aff.1 ((jac_frameHom_iff hf).2 (by rwa [one_mul]))
  have all : ∀ i ≤ 23, ∃ a1 a2 P1 P2 Y Z, state third s f i = [a1, a2, P1, P2, Y, Z] ∧
      Rep.jac3L (frameHom hf (S i)) Y (a1 - a2) Z (P1 - P2) := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, m, h, ε⟩ := sum_over_difference.shape (s 11 3).1 (s 11 3).2 (s 5 3).1 (s 5 3).2
      have e : columnOf s 23 = [x, m, h, 1] := congrArg (· ++ [1]) ε
      refine fun _ => ⟨_, _, _, _, _, _, by rw [state, e], ?_⟩
      obtain ⟨x', y', q, hZ, hX, hN⟩ := (jacN_frameHom_iff hf).2 (sum_over_difference.correct two_ne384 three_ne384
        (hs 23 (by omega)).1 (hs 23 (by omega)).2 ε (n 23 (by omega)).1 (n 23 (by omega)).2)
      simp only [nth, List.getD_cons_zero, List.getD_cons_succ]
      exact ⟨x', y', h0 ▸ q, hZ, by rw [hX]; ring, by rw [hN]; ring, by rw [hX]; ring⟩
    | succ i ih =>
      intro hi
      obtain ⟨a1, a2, P1, P2, Y, Z, e, h⟩ := ih (by omega)
      obtain ⟨a1', a2', P1', P2', Y', Z', ε⟩ := win256_pair_23r4.shape a1 a2 P1 P2 Y Z _ _ _ _ third
      refine ⟨_, _, _, _, _, _, by rw [state, e]; exact ε, ?_⟩
      obtain ⟨a, b⟩ := hs (22 - i) (by omega)
      have u := (n (22 - i) (by omega)).map (frameHom_eq_zero hf)
      have v := (hn i hi).1.map (frameHom_eq_zero hf)
      have w := (frameHom_eq_zero hf).not.2 (hn i hi).2
      rw [hS, ← add_assoc, map_add, map_add, map_zsmul] at w ⊢
      rw [map_add, map_zsmul] at v
      refine win256_pair_23r4.correct two_ne384 three_ne384 h (aff a) (by rw [add_sub_cancel, add_sub_cancel]; exact aff b) h3 ε
        u.1 u.2 ?_ v.1 (fun e => v.2 (e.trans (by abel))) w
      rw [← map_zsmul, Ne, frameHom_eq_zero]
      exact P384.small_smul_ne (fun e => h.over.1.ne_zero (by rw [e, map_zero])) (by norm_num) (by norm_num)
  obtain ⟨a1, a2, P1, P2, Y, Z, e, h⟩ := all 23 le_rfl
  simp only [result, e, nth, List.getD_cons_zero, List.getD_cons_succ]
  exact mul_ne_zero (mul_ne_zero two_ne384 h.over.2.1) hf

private theorem level_congr {F : Type} [CommRing F] {a a' b b' : ℕ → ℕ → F × F} (ha : ∀ i, ∀ l < 4, a i l = a' i l)
    (hb : ∀ i, ∀ l < 4, b i l = b' i l) (m plain : ℕ) (f : F) : levelFrame m f a b = levelFrame m f a' b' ∧
      ∀ i, ∀ l < 4, levelSum m plain f a b i l = levelSum m plain f a' b' i l := by
  have d : ∀ l < 4, ∀ i, diff a b i l = diff a' b' i l := fun l hl i => by rw [diff, diff, ha i l hl, hb i l hl]
  have p : ∀ l < 4, laneProd m a b l = laneProd m a' b' l := fun l hl => Finset.prod_congr rfl fun i _ => d l hl i
  have all : allProd m a b = allProd m a' b' := by
    rw [allProd, allProd, p 0 (by omega), p 1 (by omega), p 2 (by omega), p 3 (by omega)]
  have x : ∀ l < 4, ∀ k < 4, l ^^^ k < 4 := fun l hl k hk => Nat.xor_lt_two_pow (n := 2) hl hk
  exact ⟨by rw [levelFrame, levelFrame, all], fun i l hl => by
    simp only [levelSum, ha i l hl, hb i l hl, all, d l hl, p _ (x l hl 1 (by omega)), p _ (x l hl 2 (by omega)),
      p _ (x l hl 3 (by omega))]⟩

/-- The model reads two signs. -/
theorem coreHalf_signs {F : Type} [CommRing F] {p : ℕ → F × F} {third : F} {gt : ℕ → ℕ → F × F} {k : ℕ → ℕ} {m m' : ℕ → Bool} {w : ℕ}
    (h : ∀ t < 2, m t = m' t) : coreHalf p third gt k m w = coreHalf p third gt k m' w := by
  have same : ∀ {e e' g : ℕ → ℕ → F × F} {f : F}, (∀ j < 4, e j = e' j) →
      second e g f = second e' g f ∧ secondFrame e g f = secondFrame e' g f := fun {e e' g f} h => by
    obtain ⟨a, b⟩ := level_congr (a := firstA e) (a' := firstA e') (b := firstB e) (b' := firstB e')
      (fun r l hl => by rw [firstA, firstA, h _ (by omega)]) (fun r l hl => by rw [firstB, firstB, h _ (by omega)]) 12 0 f
    have A : secondA g (levelSum 12 0 f (firstA e) (firstB e)) = secondA g (levelSum 12 0 f (firstA e') (firstB e')) := by
      funext i l; rw [secondA, secondA, b _ _ (by omega)]
    have B : secondB g (levelSum 12 0 f (firstA e) (firstB e)) = secondB g (levelSum 12 0 f (firstA e') (firstB e')) := by
      funext i l; rw [secondB, secondB, b _ _ (by omega)]
    simp only [second, secondFrame, a, A, B, and_self]
  simp only [coreHalf, fromTables]
  rw [(same fun j hj => ?_).1, (same fun j hj => ?_).2] <;> rw [h _ (by omega)]

/-- In a window `256 R + C`: `128 R = ±C`, or the sum is infinity. -/
def windows : List (ℕ × Bool) := [(7, false), (7, true), (8, false)]

theorem rels_length (k minus y) : (ByteColumns.rels windows k minus y).length = 165 := ByteColumns.rels_length ..

variable {P : ℕ → P384.Point} {p : ℕ → P384.F × P384.F} {third : P384.F} {gt : ℕ → ℕ → P384.F × P384.F} {k : ℕ → ℕ} {w : ℕ}
  {minus : ℕ → Bool}

/-- STATUS: P-384 on four lanes of doubles, numbers of half the length: from right tables, the model gives `Z = 0` only if one of the
165 relations of `ByteColumns.rels` holds among the two points and `G`. -/
theorem fromTables_undecided {tbl : ℕ → List P384.F} {f : P384.F} (h3 : 3 * third = 1) (hP : ∀ t < 2, P t ≠ 0)
    (hT : TablesOk (fun l => (2 : ℤ) ^ (4 * (l % 2)) • P (l / 2)) tbl f) (hG : OddOk gt)
    (hz : nth (fromTables third tbl f gt k minus w) 2 = 0) :
    ∃ r ∈ ByteColumns.rels windows k minus (oddSigns w), ByteColumns.point P P384.G r = 0 := by
  by_contra hn
  obtain ⟨n, m⟩ := ByteColumns.clear hP P384.G_ne_zero fun r m e => hn ⟨r, m, e⟩
  have ent : ∀ h < 2, ∀ i < 8, (tableOf (lowP h 0) (topP h 0)).entry i = (2 * (i : ℤ) + 1) * 2 ^ (4 * h) := by
    decide +kernel
  have hE : ∀ j < 4, ∀ c, Rep.jac (ByteColumns.digit k minus P j c) _ _ f := fun j hj c =>
    negIf_jac (pick_val (low := lowP (j % 2) c) (top := topP (j % 2) c)
      (tab := fun i => (nth (tbl j) (2 * i), nth (tbl j) (2 * i + 1))) _ fun i hi => by
        rw [show tableOf (lowP (j % 2) c) (topP (j % 2) c) = tableOf (lowP (j % 2) 0) (topP (j % 2) 0) from rfl,
          ent _ (by omega) i hi, mul_smul]
        exact hT j hj i hi) (minus (j / 2))
  have hH : ∀ h < 2, ∀ c, Rep.jac (ByteColumns.entry (oddSigns w) P384.G h c) _ _ 1 := fun h hh c =>
    pick_val (low := lowG h c) (top := topG h c) (tab := gt h) _ fun i hi => jac_one_aff.2 ⟨_, _, hG h hh i hi, rfl, rfl⟩
  have fr := secondFrame_ne hE hH fun c hc => (n c hc).1
  refine result_ne h3 fr (fun c hc => second_exact hE hH fr hc)
    (S := fun i => ByteColumns.point P P384.G (ByteColumns.sofar k minus (oddSigns w) i)) (ByteColumns.point_column 23)
    (fun i => by rw [ByteColumns.point_sofar, ByteColumns.point_column]) (fun c hc => (n c hc).2) (fun i hi => ?_) hz
  rw [← ByteColumns.point_column, ByteColumns.point_sofar]
  exact ⟨.of (fun e => m i hi (7, true) (.tail _ (.head _)) (by rw [← e]; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; module))
    fun e => m i hi (7, false) (.head _) (by rw [← e]; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; module),
    fun e => m i hi (8, false) (.tail _ (.tail _ (.head _))) (by rw [← e]; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; module)⟩

/-- STATUS: P-384 on four lanes of doubles, numbers of half the length: for two points of the curve and the stored tables, the
model gives `Z = 0` only if one of the relations of `ByteColumns.rels` holds among the points and `G`. -/
theorem coreHalf_undecided (h3 : 3 * third = 1) (hP : ∀ t < 2, IsAff (P t) (p t).1 (p t).2)
    (hz : nth (coreHalf p third (entryAt (doubleTables halfWords 2)) k minus w) 2 = 0) :
    ∃ r ∈ ByteColumns.rels windows k minus (oddSigns w), ByteColumns.point P P384.G r = 0 := by
  refine fromTables_undecided h3 (fun t ht => (hP t ht).ne_zero) (tables_spec hP) (fun h hh i hi => ?_) hz
  have := holds_of_areCombs P384.G_isAff half_check h hh i
  interval_cases h <;> exact this hi

end NistP.Models.Vartime.P384Avx2.Half
