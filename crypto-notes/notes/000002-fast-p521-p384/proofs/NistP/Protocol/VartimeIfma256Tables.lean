import NistP.Protocol.VartimeBackends384
import NistP.Cores.P384Ifma256.Model.Table

/-!
# P-384, four IFMA lanes: the functions for public inputs, with the tables of the caller's points

The variable-time routines make their tables as the constant-time multiplication does: doublings on the
slope plane, then the odd multiples of four points over one denominator. The four points are
`2^(96 j) P` for `a G + b P`, and `P, 16 P, Q, 16 Q` for half-size numbers.
-/
namespace NistP.Vartime
open Curve Models Models.Vartime Models.Vartime.P384Ifma256 NistP.P384Ifma256 OverScript Sched

/-- The tables of `2^(n j)` times the point `p j`, `j < 4`: 8 x-coordinates and 8 y-coordinates for each, then
the factors of the denominator. -/
def planeTables (p : ℕ → F × F) (n : ℕ → ℕ) : List F :=
  table.eval (triples.map fun t => co (p t.2.2).1 (p t.2.2).2 (n t.2.2 + t.1) t.2.1)

def planeEntry (T : List F) (j i : ℕ) : F × F := (T.getD (16 * j + i) 0, T.getD (16 * j + 8 + i) 0)

/-- For `a G + b P` these are the tables of the constant-time multiplication. -/
example (x y : F) : planeTables (fun _ => (x, y)) (96 * ·) = tableChain.eval [x, y] :=
  (tableChain_eval x y).symm

private theorem lanes_eval (p : ℕ → F × F) (n : ℕ → ℕ) (K : ℕ → F) :
    let c := fun j => co (p j).1 (p j).2 (n j)
    lanesChain.eval [c 0 0, c 0 1, c 0 2, c 0 3, K 0, c 1 0, c 1 1, c 1 2, c 1 3, K 1,
      c 2 0, c 2 1, c 2 2, c 2 3, K 2, c 3 0, c 3 1, c 3 2, c 3 3, K 3] = planeTables p n := by
  have : lanesChain = ⟨20, lanesChain.apps.dropLast ++ [(table, (lanesChain.apps.getLastD default).2)],
      (List.range table.outs.length).map fun i => .var (52 + i)⟩ := by decide +kernel
  intro c
  rw [this, planeTables, eval_last]
  · refine congrArg table.eval ?_
    simp [c, lanesChain, lanesChain.apps0, Chain.run, Expr.eval, dbl_co, triples, List.range_succ]
  · simp [c, lanesChain, lanesChain.apps0, Chain.run, Expr.eval, dbl_co]

private theorem planeTables_over (ho : ∀ Q : Pt', Q ≠ 0 → addOrderOf Q = P384.n) {P : ℕ → Pt'}
    {p : ℕ → F × F} (h : ∀ j < 4, IsAff (P j) (p j).1 (p j).2) (n : ℕ → ℕ) {T : List F}
    (hT : T = planeTables p n) : T.getD 64 0 * T.getD 66 0 ≠ 0 ∧ ∀ j < 4, ∀ i < 8,
      Over ((((2 * i + 1 : ℕ) : ℤ) * 2 ^ n j) • P j) (T.getD 64 0 * T.getD 66 0)
        (T.getD (16 * j + i) 0) (2 * T.getD (16 * j + 8 + i) 0) := by
  choose K hK using fun j : Fin 4 => onPlane ho (h j j.2) (n j)
  obtain ⟨g, key⟩ := lanes_correct ho (Q := fun j => (2 : ℤ) ^ n j • P j) (hK 0) (hK 1) (hK 2) (hK 3)
  have hP : ∀ j < 4, ((List.range 4).map fun j => (2 : ℤ) ^ n j • P j).getD j 0 =
      (2 : ℤ) ^ n j • P j := by
    intro j hj; simp [List.getD_eq_getElem?_getD, hj]
  generalize ((List.range 4).map fun j => (2 : ℤ) ^ n j • P j) = Ps at hP key
  have ev' := lanes_eval p n fun j => [K 0, K 1, K 2, K 3].getD j 0
  simp only [List.getD_cons_zero, List.getD_cons_succ] at ev'
  erw [ev', ← hT] at key
  have hl : T.length = 68 := by rw [hT, planeTables, Slp.eval, List.length_map]; decide +kernel
  have e : ∀ i < 68, (T ++ g).getD i 0 = T.getD i 0 := fun i hi => getD_prefix _ _ (hl ▸ hi) _
  simp only [All, tableClaims, List.forall_mem_cons, Fact.Holds, ev] at key
  obtain ⟨k1, -, -, k4⟩ := key
  rw [e _ (by omega), e _ (by omega)] at k1
  refine ⟨k1, fun j hj i hi => ?_⟩
  have := k4 _ (List.mem_flatMap.2 ⟨j, List.mem_range.2 hj, List.mem_map.2 ⟨i, List.mem_range.2 hi, rfl⟩⟩)
  simp only [ev, Lin.eval, hP j hj] at this
  rw [e _ (by omega), e _ (by omega), e _ (by omega), e _ (by omega)] at this
  simpa [mul_smul] using this

/-- STATUS: P-384, four IFMA lanes: doublings on the slope plane and the program for tables give the first eight
odd multiples of `2^(n j) P j` for four finite points, over one denominator. -/
theorem planeTables_ok {P : ℕ → P384.Point} {p : ℕ → F × F} (h : ∀ j < 4, IsAff (P j) (p j).1 (p j).2)
    (n : ℕ → ℕ) {T : List F} (hT : T = planeTables p n) : ∀ j < 4, ∀ i < 8,
      Rep.jac ((((2 * i + 1 : ℕ) : ℤ) * 2 ^ n j) • P j) (planeEntry T j i).1 (planeEntry T j i).2
        (T.getD 64 0 * T.getD 66 0) := by
  have ea : (-3 : F) = ((a : ℤ) : F) := by simp
  have eb : ((P384.b : ℕ) : F) = ((b : ℤ) : F) := by simp; rfl
  have k : ∀ Q : P384.Point, Q ≠ 0 → addOrderOf Q = P384.n := fun _ => P384.addOrderOf_eq
  revert P
  unfold Curve.Point at *
  generalize (-3 : F) = a', ((P384.b : ℕ) : F) = b' at *
  subst ea eb
  intro P h j hj i hi
  obtain ⟨nz, t⟩ := planeTables_over k h n hT
  exact (t j hj i hi).jac P384.two_ne' nz

def mul2Tables (P : P384.Point) : List F := planeTables (fun _ => coords P) (96 * ·)

def halfTables (P Q : P384.Point) : List F :=
  planeTables (fun j => both (coords P) (coords Q) (j / 2)) fun j => 4 * (j % 2)

def p384Ifma256Two (a b : P384.S) (P : P384.Point) : Fast P384 :=
  let T := mul2Tables P
  triple (coreMul2 (planeEntry T) (entryAt (wordTables mul2Words 2)) (T.getD 64 0) (T.getD 66 0)
    a.val b.val)

def p384Ifma256Four (k₀ k₁ k₂ k₃ : ℤ) (good : Bool) (P Q : P384.Point) : Fast P384 :=
  let T := halfTables P Q
  guarded (· ≤ P384.n)
    (coreHalf (planeEntry T) (entryAt (wordTables halfWords 2)) (T.getD 64 0) (T.getD 66 0))
    k₀ k₁ k₂ k₃ good

/-- STATUS: P-384, four IFMA lanes: with the field-level models of the two variable-time sums, the making of
their tables included, and the stored tables of `G`, the models of the
seven functions for public inputs equal their specifications, for any proposals for short pairs and
under the conditions of `publicApi` on complete sums, inversion, signatures and prepared points. -/
theorem p384Ifma256_publicApi_tables (hint : P384.S → Hint) (sh : Shell P384) :
    PublicApi p384Ifma256Two p384Ifma256Four (fun s e => oddSetup (hint e) s e) sh := by
  refine p384Ifma256_publicApi hint sh (tab := fun P => planeEntry (mul2Tables P))
    (tab' := fun P Q => planeEntry (halfTables P Q)) (fun P hP j hj i hi => ?_)
    fun P hP Q hQ j hj i hi => ?_
  · have en : ∀ j < 4, ∀ i < 8, (tableOf (partTeeth j 0).1 (partTeeth j 0).2).entry i =
        ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (96 * j) := by decide +kernel
    rw [en j hj i hi]
    exact planeTables_ok (P := fun _ => P) (fun _ _ => isAff_coords hP) _ rfl j hj i hi
  · have en : ∀ j < 4, ∀ i < 8, (tableOf (halfTeeth (j % 2) 0).1 (halfTeeth (j % 2) 0).2).entry i =
        ((2 * i + 1 : ℕ) : ℤ) * 2 ^ (4 * (j % 2)) := by decide +kernel
    rw [en j hj i hi]
    refine planeTables_ok (P := fun j => both P Q (j / 2)) (fun j hj => ?_)
      (p := fun j => both (coords P) (coords Q) (j / 2)) (fun j => 4 * (j % 2)) rfl j hj i hi
    interval_cases j
    exacts [isAff_coords hP, isAff_coords hP, isAff_coords hQ, isAff_coords hQ]

end NistP.Vartime
