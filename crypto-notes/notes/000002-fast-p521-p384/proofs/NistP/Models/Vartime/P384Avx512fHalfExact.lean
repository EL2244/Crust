import NistP.Models.Vartime.P384Avx512fExact
import NistP.Models.Vartime.HalfColumns

/-! # P-384 in eight lanes of doubles, scalars of half the length: when the model gives `Z = 0` -/
set_option exponentiation.threshold 400

namespace NistP.Models.P384Avx512f.Half
open NistP.Formulas NistP.Sched NistP.Models.Vartime

theorem early_ne {a b X N L H C : P384.F} {A : Pt a b} (hA : Rep.jacL A X N (H * C) L) (n : (4 : ℤ) • A ≠ 0) :
    ∃ X' N' L' H', early [X, N, L, H, C] = [X', N', L', H', C] ∧ Rep.jacL ((4 : ℤ) • A) X' N' (H' * C) L' := by
  obtain ⟨X', N', L', H', ε⟩ := double_twice_open.shape X N L H 1
  obtain ⟨X₂, N₂, L₂, Z₂, ε₂⟩ := double_twice_open.shape X N L H C
  obtain ⟨rfl, rfl, rfl, rfl⟩ : X₂ = X' ∧ N₂ = N' ∧ L₂ = L' ∧ Z₂ = H' * C := by
    refine double_twice_open.lines ε ?_
    refine double_twice_open.lines ε₂ ?_
    intros; subst_vars
    exact ⟨rfl, rfl, rfl, by ring⟩
  exact ⟨_, _, _, _, by rw [early, Int.cast_one]; exact congrArg (· ++ [C]) ε,
    double_twice_open.correct two_ne384 three_ne384 hA ε₂ n⟩

theorem horner_ne {col : ℕ → List P384.F} {g : P384.F} (hg : g ≠ 0) {C A : ℕ → P384.Point}
    (hc : ∀ c < 24, ∃ x y z, col c = [x, y, z] ∧ Rep.jac (C c) x y (z * g)) (h0 : A 0 = C 23)
    (hA : ∀ i, A (i + 1) = (256 : ℤ) • A i + C (22 - i)) (hn : ∀ i < 23, Unlike ((256 : ℤ) • A i) (C (22 - i))) :
    ∃ X N L H Z, horner col g 23 = [X, N, L, H, Z * g] ∧ H * Z ≠ 0 := by
  have all : ∀ i ≤ 23, ∃ X N L H Z, horner col g i = [X, N, L, H, Z * if i = 23 then g else 1] ∧
      Rep.jacL (frameHom hg (A i)) X N (H * Z) L := by
    intro i
    induction i with
    | zero =>
      obtain ⟨x, y, z, e, h⟩ := hc 23 (by omega)
      refine fun _ => ⟨x, 2 * y, tangent g [x, y, z], 1, z, ?_, ?_⟩
      · simp only [horner, e, twice_eq, Int.cast_one]; simp [nth]
      · rw [one_mul]; exact (jacL_frameHom_iff hg).2 (h0 ▸ tangent_jacL h)
    | succ i ih =>
      intro hi
      obtain ⟨X, N, L, H, Z, e, h⟩ := ih (by omega)
      obtain ⟨x, y, z, ec, hcol⟩ := hc (22 - i) (by omega)
      have nz : ∀ m : ℤ, 0 < m → m < 2 ^ 255 → m • frameHom hg (A i) ≠ 0 := fun m h0 hm => by
        rw [← map_zsmul, Ne, frameHom_eq_zero]
        exact P384.small_smul_ne (fun e => h.over.1.ne_zero (by rw [e, map_zero])) h0 hm
      obtain ⟨X₁, N₁, L₁, H₁, e₁, h₁⟩ := early_ne h (nz 4 (by norm_num) (by norm_num))
      obtain ⟨X₂, N₂, L₂, H₂, e₂, h₂⟩ := early_ne h₁ (by rw [smul_smul]; exact nz _ (by norm_num) (by norm_num))
      have n := (hn i hi).map (frameHom_eq_zero hg)
      rw [map_zsmul] at n
      obtain ⟨X', N', L', H', Z', ew, hw⟩ := window_ne (w := if i + 1 = 23 then g else 1) h₂ ((jac_frameHom_iff hg).2 hcol)
        (by rw [smul_smul, smul_smul]; exact nz _ (by norm_num) (by norm_num))
        (by rw [smul_smul, smul_smul]; exact nz _ (by norm_num) (by norm_num)) (by rwa [smul_smul, smul_smul])
      refine ⟨X', N', L', H', Z', ?_, ?_⟩
      · rw [horner, e, ec, ite_eq_right (by omega), mul_one, e₁, e₂, ← ew, twice_eq]
        by_cases h22 : i = 22 <;> simp [h22, nth]
      · rw [hA, map_add, map_zsmul]
        rwa [smul_smul, smul_smul] at hw
  obtain ⟨X, N, L, H, Z, e, h⟩ := all 23 le_rfl
  exact ⟨X, N, L, H, Z, by rw [e, if_pos rfl], h.over.2.1⟩

theorem six_ne {E G : ℕ → P384.Point} {e g : ℕ → P384.F × P384.F} {f : P384.F}
    (hE : ∀ j < 4, Rep.jac (E j) (e j).1 (e j).2 f) (hG : ∀ h < 2, Rep.jac (G h) (g h).1 (g h).2 1)
    (n : (Unlike (E 0) (E 1) ∧ Unlike (E 2) (E 3) ∧ Unlike (E 0 + E 1) (E 2 + E 3) ∧ Unlike (G 0) (G 1)) ∧
      Unlike (E 0 + E 1 + (E 2 + E 3)) (G 0 + G 1)) :
    ∃ x y z, column_6_one_lane.prog.eval (f :: pairArgs (e 0) (e 1) ++ pairArgs (e 2) (e 3) ++
        [(g 0).1, twice (g 0).2, (g 1).1, twice (g 1).2]) = [x, y, z] ∧
      Rep.jac (E 0 + E 1 + (E 2 + E 3) + (G 0 + G 1)) x y (z * 4) := by
  have eg : ∀ h < 2, Rep.affN (G h) (g h).1 (twice (g h).2) := fun h hh => by
    obtain ⟨x, y, p, ex, ey⟩ := jac_one_aff.1 (hG h hh)
    exact ⟨x, y, p, ex, by rw [twice_eq, ey]⟩
  obtain ⟨x, y, z, ε⟩ := column_6_one_lane.shape f _ _ _ _ _ _ _ _ _ _ _ _
  obtain ⟨⟨n0, n1, n2, n3⟩, n4⟩ := n
  refine ⟨x, y, z, ε, ?_⟩
  have := column_6_one_lane.correct two_ne384 three_ne384 (hE 0 (by omega)) (hE 1 (by omega)) (hE 2 (by omega))
    (hE 3 (by omega)) (eg 0 (by omega)) (eg 1 (by omega)) rfl rfl rfl rfl rfl rfl rfl rfl ε n0.1 n0.2 n1.1 n1.2 n3.1 n3.2 n2.1
    (fun e => n2.2 (e.trans (by abel))) (fun e => n4.1 (by rw [← e]; abel)) fun e => n4.2 (by rw [neg_add', ← e]; abel)
  rw [mul_comm z]; convert this using 1; abel

/-- The model reads two points. -/
theorem coreHalf_points {R : Type} [CommRing R] {half : R} {tab : ℕ → ℕ → R × R} {k : ℕ → ℕ} {m : ℕ → Bool} {w : ℕ}
    {p p' : ℕ → R × R} (h : ∀ t < 2, p t = p' t) : coreHalf half tab k m w p = coreHalf half tab k m w p' := by
  have st : ∀ l < 8, states p l = states p' l := fun l hl => by rw [states, states, h _ (by omega)]
  have fo : ∀ j < 4, four (states p) j = four (states p') j := fun j hj => by
    rw [four, four, st _ (by omega), st _ (by omega)]
  have sh : ∀ j < 4, share (states p) j = share (states p') j := fun j hj => by
    simp only [share, fo j hj, st (2 * j) (by omega), st (2 * j + 1) (by omega)]
  have x : ∀ l < 4, ∀ k < 4, l ^^^ k < 4 := fun l hl k hk => Nat.xor_lt_two_pow (n := 2) hl hk
  have tb : ∀ j < 4, table (states p) j = table (states p') j := fun j hj => by
    rw [table, table, fo j hj, sh _ (x j hj 1 (by omega)), sh _ (x j hj 2 (by omega)), sh _ (x j hj 3 (by omega))]
  have fr : frame (states p) = frame (states p') := by
    rw [frame, frame, sh 0 (by omega), sh 1 (by omega), sh 2 (by omega), sh 3 (by omega)]
  have col : column (table (states p)) (frame (states p')) tab k m w = column (table (states p')) (frame (states p')) tab k m w := by
    funext c
    simp only [column, tb 0 (by omega), tb 1 (by omega), tb 2 (by omega), tb 3 (by omega)]
  rw [coreHalf, coreHalf, fromTables, fromTables, fr, col]

/-- In a window `256 R + C`: `256 R = ±C`. -/
def windows : List (ℕ × Bool) := [(8, false), (8, true)]

theorem rels_length (k minus y) : (ByteColumns.rels windows k minus y).length = 142 := ByteColumns.rels_length ..

variable {P : ℕ → P384.Point} {H : P384.Point} {half : P384.F} {tab : ℕ → ℕ → P384.F × P384.F} {k : ℕ → ℕ} {w : ℕ}
  {minus : ℕ → Bool}

/-- STATUS: P-384 on eight lanes of doubles, numbers of half the length: from right tables, the model gives `Z = 0` only if one of
the 142 relations of `ByteColumns.rels` holds among the two points and the point `H` whose multiples the constant tables hold. -/
theorem fromTables_undecided {tbl : ℕ → List P384.F} {f : P384.F} (hP : ∀ t < 2, P t ≠ 0) (hH : H ≠ 0)
    (hT : TablesOk (fun h => (2 : ℤ) ^ (4 * (h % 2)) • P (h / 2)) tbl f) (hG : OddOk H tab)
    (hz : nth (fromTables half tbl f tab k minus w) 2 = 0) :
    ∃ r ∈ ByteColumns.rels windows k minus (halfSigns w), ByteColumns.point P H r = 0 := by
  by_contra hn
  obtain ⟨n, m⟩ := ByteColumns.clear hP hH fun r m e => hn ⟨r, m, e⟩
  have h4 : (4 : P384.F) ≠ 0 := by exact_mod_cast P384.natCast_ne_zero (m := 4) (by omega) (by norm_num)
  have ent : ∀ h < 2, ∀ i < 8, (tableOf (lowP h 0) (topP h 0)).entry i = (2 * (i : ℤ) + 1) * 2 ^ (4 * h) := by
    decide +kernel
  obtain ⟨X, N, L, Hh, Z, e, h⟩ := horner_ne (col := column tbl f tab k minus w) h4
    (C := fun c => ByteColumns.point P H (ByteColumns.column k minus (halfSigns w) c))
    (A := fun i => ByteColumns.point P H (ByteColumns.sofar k minus (halfSigns w) i))
    (fun c hc => by
      rw [ByteColumns.point_column]
      obtain ⟨x, y, z, ε, h⟩ := six_ne (f := f) (E := fun j => ByteColumns.digit k minus P j c)
        (G := fun h => ByteColumns.entry (halfSigns w) H h c)
        (e := fun j => negIf (minus (j / 2)) (pick (fun i => (nth (tbl j) (2 * i), nth (tbl j) (2 * i + 1)))
          ((k (j / 2) + 2 ^ 192) >>> 1) (.bit (topP (j % 2) c).1) (sels (lowP (j % 2) c))))
        (g := fun h => pick (tab h) (halfSigns w) (.bit (topG h c).1) (sels (lowG h c)))
        (fun j hj => negIf_jac (pick_val (low := lowP (j % 2) c) (top := topP (j % 2) c)
          (tab := fun i => (nth (tbl j) (2 * i), nth (tbl j) (2 * i + 1))) _ fun i hi => by
          rw [show tableOf (lowP (j % 2) c) (topP (j % 2) c) = tableOf (lowP (j % 2) 0) (topP (j % 2) 0) from rfl,
            ent _ (by omega) i hi, mul_smul]
          exact hT j hj i hi) _)
        (fun h hh => pick_val (low := lowG h c) (top := topG h c) (tab := tab h) _ fun i hi =>
          jac_one_aff.2 ⟨_, _, hG h hh i hi, rfl, rfl⟩) (n c hc)
      exact ⟨x, y, z, ε, h⟩) rfl ByteColumns.point_sofar
    fun i hi => .of (fun e => m i hi (8, true) (.tail _ (.head _)) (by rw [← e]; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; module))
      fun e => m i hi (8, false) (.head _) (by rw [← e]; simp only [sgn, ite_true, Bool.false_eq_true, ite_false]; module)
  rw [fromTables, Int.cast_ofNat, e] at hz
  exact mul_ne_zero h h4 ((mul_assoc ..).trans hz)

/-- STATUS: P-384 on eight lanes of doubles, numbers of half the length: for two points of the curve and the stored tables,
the model gives `Z = 0` only if one of the relations of `ByteColumns.rels` holds among the points and the half of `G`. -/
theorem coreHalf_undecided {p : ℕ → P384.F × P384.F} (hP : ∀ t < 2, IsAff (P t) (p t).1 (p t).2)
    (hz : nth (coreHalf half (entryAt (doubleTables oddWords 2)) k minus w p) 2 = 0) :
    ∃ H, (2 : ℤ) • H = P384.G ∧ ∃ r ∈ ByteColumns.rels windows k minus (halfSigns w), ByteColumns.point P H r = 0 := by
  obtain ⟨H, hH, h2⟩ := exists_halfG
  have st : ∀ l < 8, InPlane ((2 : ℤ) ^ (2 * (l % 4)) • P (l / 4)) (states p l) := fun l hl => by
    obtain ⟨k₀, r⟩ := run_spec (hP (l / 4) (by omega)) (follows_run _ _)
    obtain ⟨H, K, S, eta, e, r⟩ := r (2 * (l % 4)) (by omega)
    exact ⟨H, K, S, eta, _, e, r⟩
  refine ⟨H, h2, fromTables_undecided (fun t ht => (hP t ht).ne_zero) hH.ne_zero (tables_spec fun h hh => ⟨?_, ?_⟩)
    (fun h hh i hi => ?_) hz⟩
  · have := st (2 * h) (by omega)
    rwa [show 2 * (2 * h % 4) = 4 * (h % 2) by omega, show 2 * h / 4 = h / 2 by omega] at this
  · have := st (2 * h + 1) (by omega)
    rwa [show 2 * ((2 * h + 1) % 4) = 2 + 4 * (h % 2) by omega, show (2 * h + 1) / 4 = h / 2 by omega, pow_add,
      mul_smul] at this
  · have := holds_of_areCombs hH odd_check h hh i
    interval_cases h <;> exact this hi

end NistP.Models.P384Avx512f.Half
