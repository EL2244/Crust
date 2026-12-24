import NistP.Small.Macro
/-! # From Computes to Promise, at one choice of inputs -/
namespace NistP.Small.Aeneas
variable [Routines]
open Classical NistP.SmallBase Expect
open Isa (W)
open NistP.SmallBase.Trace (real RTree)
variable {C : Curve} {D : Dump} {K : Consts} {ι ι' : ℕ → List ℕ}

/-- The trees read inputs below rawBase only. -/
theorem program_congr {R : C.S} (k : K.Of C R) (room : 4 * (K.shape 0).count * (K.shape 0).columns < 10000) {α δ} (S : Trace.Sig α δ) {ι ι' : ℕ → δ} (s : ∀ h < rawBase, ι' h = ι h) (i) (hi : i < 19) :
    program { S with inp := ι' } K i = program { S with inp := ι } K i := by
  have e (h : ℕ) (c : h < 100000 := by omega) : ι' h = ι h := s h (by unfold rawBase; omega)
  have pt (l : List (ℕ × δ)) (h : ∀ x ∈ l, x.1 ≤ 1000) : points { S with inp := ι' } K l = points { S with inp := ι } K l ∧ found { S with inp := ι' } K l = found { S with inp := ι } K l :=
    ⟨List.map_congr_left fun x hx => by have := h x hx; simp only [e (100 + 2 * x.1), e (101 + 2 * x.1)]; rfl,
      List.flatMap_congr fun x hx => by have := h x hx; simp only [e (100 + 2 * x.1), e (101 + 2 * x.1)]⟩
  have pk (i) (hi : i < 4) (u) : ∀ x ∈ picks S K i u, x.1 ≤ 1000 := by
    unfold picks; split; · simp
    simp only [List.forall_mem_map, List.mem_range]
    exact fun j hj => (Nat.div_le_of_le_mul (Nat.mul_comm .. ▸ hj.le)).trans (k.few i hi)
  have st (i) (hi : i < 4) : ∀ x ∈ starts S K i, x.1 ≤ 1000 := by unfold starts; split <;> simp [k.few i hi]
  have p1 (j) (i u) : picks { S with inp := j } K i (signs { S with inp := j } K i u) = picks S K i (signs S K i u) := rfl
  have p2 (j) (i) : starts { S with inp := j } K i = starts S K i := rfl
  have sm (i) (hi : i < 4) (u) : sum { S with inp := ι' } K i u = sum { S with inp := ι } K i u := by
    simp only [sum, factor, pair, p1, p2, (pt _ (pk i hi _)).1, (pt _ (st i hi)).1, e 24, e (24 + 1), e 26, e (26 + 1), e 12]; rfl
  have lk (i) (hi : i < 4) (u) : looked { S with inp := ι' } K i u = looked { S with inp := ι } K i u :=
    (pt _ (List.forall_mem_append.2 ⟨pk i hi _, st i hi⟩)).2
  have ld (h) (c : h < 2) : load { S with inp := ι' } K h = load { S with inp := ι } K h := by simp only [load, e h]; rfl
  have nd (i) (hi : i < 4) (u y) : multipleNeeds { S with inp := ι' } K i u y = multipleNeeds { S with inp := ι } K i u y := by
    simp only [multipleNeeds, factorNeeds, under, sm i hi, lk i hi, e 12]; rfl
  have tm (i) (hi : i < 4) (y) : times { S with inp := ι' } K i y = times { S with inp := ι } K i y := by
    simp only [times, Expect.guard, Expect.multiple, under, ld 0 (by decide), sm i hi, nd i hi]; rfl
  have gv (n) (hn : n ≤ 2) : given { S with inp := ι' } K n = given { S with inp := ι } K n := List.map_congr_left fun j hj => by
    have := List.mem_range.1 hj
    have : n * (K.shape 0).count * (K.shape 0).columns ≤ 2 * (K.shape 0).count * (K.shape 0).columns := by gcongr
    have : 4 * (K.shape 0).count * (K.shape 0).columns = 2 * (2 * (K.shape 0).count * (K.shape 0).columns) := by ring
    simp only [e (1000 + j), e (1000 + (n * (K.shape 0).count * (K.shape 0).columns + j))]
  obtain rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl :
    i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 7 ∨ i = 9 ∨ i = 10 ∨ i = 11 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 18 ∨ i = 8 := by omega
  all_goals simp only [program]
  · split; · simp only [Whole.key, ld 0 (by decide)]; rfl
    exact tm 1 (by simp) _
  · split; · simp only [Whole.shared, factor, ld 0 (by decide), e 12, e 16, e 17]; rfl
    split; · exact tm 2 (by simp) _
    rename_i z
    have g : K.chain.tables ≤ 1000 := by
      have := (k.method z).1.2.2.1
      split at this; · omega
      rcases this.1 with ⟨a, -⟩ | ⟨a, -⟩ <;> omega
    have wp (u) : windowPicks { S with inp := ι' } K u = windowPicks { S with inp := ι } K u := by simp only [windowPicks, e 11]; rfl
    have sq (u) : squared { S with inp := ι' } K u = squared { S with inp := ι } K u := by simp only [squared, e 16]; rfl
    have ch (u) : Expect.choice { S with inp := ι' } K u = Expect.choice { S with inp := ι } K u := by simp only [Expect.choice, sq, e 17]; rfl
    have b1 (u) : ∀ x ∈ windowPicks { S with inp := ι } K u, x.1 ≤ 1000 := by
      simp only [windowPicks, List.forall_mem_map, List.mem_range]
      exact fun j hj => (Nat.div_le_of_le_mul (Nat.mul_comm .. ▸ hj.le)).trans g
    have b2 (u) : ∀ x ∈ Expect.choice { S with inp := ι } K u, x.1 ≤ 1000 := by unfold Expect.choice; split <;> simp
    have wd (u) : windowed { S with inp := ι' } K u = windowed { S with inp := ι } K u := by
      simp only [windowed, wp, ch, (pt _ (b1 _)).1, (pt _ (b2 _)).1, pair, e 24, e (24 + 1)]
    simp only [byMethod, ld 0 (by decide), wd, wp, ch, sq, (pt _ (List.forall_mem_append.2 ⟨b1 _, b2 _⟩)).2]; rfl
  · split; · simp only [Whole.sign, ld 0 (by decide), ld 1 (by decide), e 12]; rfl
    simp only [Expect.sign, Expect.guard, Expect.multiple, under, ld 0 (by decide), ld 1 (by decide), sm 1 (by simp), nd 1 (by simp), e 12]; rfl
  · simp only [scalars, ld 0 (by decide), ld 1 (by decide), e 12]; rfl
  · simp only [prepared, digits, e 12, e 11]; rfl
  · simp only [preparedSum, gv 2 le_rfl, pair, e 30, e (30 + 1)]; rfl
  · simp only [onceKey, sm 2 (by simp), lk 2 (by simp), e 11]; rfl
  · simp only [onceG, gv 1 one_le_two, pair, e 20, e (20 + 1), e 22, e (22 + 1), e 30, e (30 + 1)]; rfl
  · simp only [curveTest, offNeeds, off, left, entered, e 10, e 11, e 13]; rfl
  · simp only [onceComb, once, List.map_cons, List.map_nil, e 40, e 41, e 42, e 43, e 12]; rfl
  · simp only [onceDigits, digits, e 12]; rfl
  · exact tm 3 (by simp) _
  · simp only [bothDigits, digits, e 12, e 11]; rfl
  · simp only [Expect.bothSum, gv 1 one_le_two, pair, p1, (pt _ (pk 2 (by decide) _)).1, lk 2 (by simp), e (if K.windows = 0 then 11 else 13) (by split <;> omega), e 24, e (24 + 1), e 26, e (26 + 1)]; rfl
  · split; · simp only [openSum, jacobian, List.map_cons, List.map_nil, Nat.reduceAdd, Nat.add_zero, e 44, e 45, e 46, e 16, e 17, e 18]; rfl
    split; swap; · rfl
    simp only [routineSum, e 11, e 12, e 16, e 17, e 18]; rfl
  · split; swap; · rfl
    simp only [pointCheck, lies, liesNeeds, away, e 13, e 16, e 17]; rfl
  · split; · rfl
    simp only [windowTables, tablesOf, List.map_cons, List.map_nil, e 40, e 41, e 42, e 43, e 12]; rfl
  · split; · simp only [openPair, e 11, e 12, e 16, e 17, e 18]; rfl
    split; swap; · rfl
    simp only [timesKey, e 11, e 16, e 17, e 18]; rfl
  · simp only [Expect.compare, e 10, e 20, e 22]; rfl

theorem promise_at {R : ℕ} {X : Format C.p} {i} (ok : D.Ok C R) (hi : i < 19) {y}
    (h1 : ∀ r, (∀ ι', (∀ h < rawBase, ι' h = ι h) → (treeOf D.consts i (real C.p (ideal C R) ι')).Holds (ideal C R) r) → Shows X y (D.wantOf i) r)
    (h2 : ∀ h ∈ refusable i, Bad D (ι h) → Shows X y (D.refusing i) ([1] :: .replicate ((D.refusing i).length - 1) [0])) :
    (Meets C D.consts ι i → ∃ r, Shows X y (D.run i).want r ∧ Says C D.consts ι i r) ∧
    (i = 3 → ∀ a b, ι 0 = values a → ι 1 = values b → a.length = C.bytes → b.length = C.bytes → ¬ (InRange C a ∧ InRange C b) → Shows X y [.data 0 [0]] [[1]]) := by
  simp only [Dump.wantOf, treeOf, if_pos (show i < 100 by omega)] at h1
  exact promise_one ok false (fun _ h => let ⟨r, a, b⟩ := h ι fun _ _ => rfl
    ⟨r, h1 r fun _ s => program_congr (ok.of false) ok.1.2.2.2.2.2.2.2.2.2.2.2.2.2.1 (real C.p (ideal C R) ι) s i hi ▸ a, b⟩) fun h hh _ a b => h2 h (by unfold refusable; split_ifs at hh ⊢ <;> first | exact hh | cases hh) ⟨a, b⟩

theorem _root_.NistP.Small.Computes.promise {R : ℕ} {X : Format C.p} {i x y} (ok : D.Ok C R) (hi : i < 19) (h : Computes C D R X i x y) : Promise C D X i x y := fun ι G =>
  have := h ι (by rwa [Dump.givenOf, if_pos (by omega)])
  promise_at ok hi this.1 fun h hh b => this.2 h hh (by unfold Spoilt; rwa [if_neg (by omega)])

end NistP.Small.Aeneas
