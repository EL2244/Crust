import NistP.Models.P384Ifma128.Join
import NistP.Formulas.Shipped.EightEntriesFirst
import NistP.Formulas.Shipped.EightEntriesPair
import NistP.Formulas.Shipped.PairEnd
import NistP.Scalar.CombData.P384Ifma128Base

/-!
# P-384, IFMA on 128-bit registers: `[k]G` on field elements

Two lanes of four rows of eight table entries; lane `l`, row `f` reads the signs at bit offset `f + 4 l`.
-/
namespace NistP.Models.P384Ifma128
open NistP.Formulas NistP.Sched

section Model
variable {F : Type*} [CommRing F]

/-- The eight entries at bit offset `j`, as `[x₀, y₀, .., x₇, y₇]`. -/
def rowEntries (tx ty : ℕ → ℕ → F) (u j : ℕ) : List F :=
  (List.range 8).flatMap fun m => look tx ty u m (top m j) (low m j)

/-- A lane, from its rows `3, 2, 1, 0`: `[X, N, F]`. -/
def lane (r : ℕ → List F) : List F :=
  pair_end.prog.eval
    ([2, 1, 0].foldl (fun s f => eight_entries_pair.prog.eval (s ++ r f)) (eight_entries_first.prog.eval (r 3)))

/-- The comb, without the replacement of the two exceptional scalars. -/
def comb (tx ty : ℕ → ℕ → F) (u : ℕ) : List F :=
  join 4 (lane fun f => rowEntries tx ty u f) (lane fun f => rowEntries tx ty u (f + 4))

/-- The model of `[k]G`; `ex i`, `ey i` are the stored points of the two exceptional scalars. -/
def coreBase (tx ty : ℕ → ℕ → F) (ex ey : ℕ → F) (k : ℕ) : List F :=
  patch exceptional ex ey k (comb tx ty (k + offset))

end Model

attribute [local irreducible] Schedule.reg Slp.eval

variable {H : P384.Point} {T : ℕ → ℕ → P384.Point} {tx ty : ℕ → ℕ → P384.F}

/-- The steps from `s` on look up the entries at bit offset `j` and add them to two sums of four. -/
def IsRow (s j : ℕ) : Prop :=
  (∀ m < 8, p384_ifma128_base.steps[s + m]? = some (.look m (top m j) (low m j))) ∧
  (∀ i < 6, p384_ifma128_base.steps[s + 8 + i]? = some (.add (s + 2 * i) (s + 2 * i + 1)))

instance (s j : ℕ) : Decidable (IsRow s j) := by unfold IsRow; infer_instance

section Rows
variable {u s j : ℕ} (hs : p384_ifma128_base.Safe T u) (ht : ∀ m < 8, ∀ i < 32, IsAff (T m i) (tx m i) (ty m i))
  (hr : IsRow s j)
include hs ht hr

local notation "ρ" => Schedule.reg p384_ifma128_base T u

theorem row_points : ∃ (P : ℕ → P384.Point) (x y : ℕ → P384.F),
    rowEntries tx ty u j = [x 0, y 0, x 1, y 1, x 2, y 2, x 3, y 3, x 4, y 4, x 5, y 5, x 6, y 6, x 7, y 7] ∧
    (∀ m < 8, Rep.aff (P m) (x m) (y m)) ∧ (∀ i < 4, AddOk (P (2 * i)) (P (2 * i + 1))) ∧
    AddOk (P 0 + P 1) (P 2 + P 3) ∧ AddOk (P 4 + P 5) (P 6 + P 7) ∧
    ρ (s + 12) = P 0 + P 1 + (P 2 + P 3) ∧ ρ (s + 13) = P 4 + P 5 + (P 6 + P 7) := by
  have a := fun i hi => Schedule.reg_add hs (hr.2 i hi) (by omega) (by omega)
  refine ⟨fun m => ρ (s + m), fun m => (look tx ty u m (top m j) (low m j)).getD 0 0,
    fun m => (look tx ty u m (top m j) (low m j)).getD 1 0, rfl, fun m hm => ?_,
    fun i hi => (a i (by omega)).2, ?_⟩
  · obtain ⟨x, y, e, h⟩ := look_aff (u := u) (t := top m j) (l := low m j) (ht m hm)
    simp only [e, Schedule.reg_look (hr.1 m hm)]; exact h
  · have a0 : ρ (s + 8) = ρ (s + 0) + ρ (s + 1) := (a 0 (by omega)).1
    have a1 : ρ (s + 9) = ρ (s + 2) + ρ (s + 3) := (a 1 (by omega)).1
    have a2 : ρ (s + 10) = ρ (s + 4) + ρ (s + 5) := (a 2 (by omega)).1
    have a3 : ρ (s + 11) = ρ (s + 6) + ρ (s + 7) := (a 3 (by omega)).1
    rw [← a0, ← a1, ← a2, ← a3]
    exact ⟨(a 4 (by omega)).2, (a 5 (by omega)).2, (a 4 (by omega)).1, (a 5 (by omega)).1⟩

theorem first_spec : ∃ xA NA xB NB F, eight_entries_first.prog.eval (rowEntries tx ty u j) = [xA, NA, xB, NB, F] ∧
    Rep.jacN (ρ (s + 12)) xA NA F ∧ Rep.jacN (ρ (s + 13)) xB NB F := by
  obtain ⟨P, x, y, e, h, a, b, c, e1, e2⟩ := row_points hs ht hr
  obtain ⟨_, _, _, _, _, e'⟩ := eight_entries_first.shape (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) (x 3) (y 3) (x 4) (y 4) (x 5) (y 5) (x 6) (y 6) (x 7) (y 7)
  refine ⟨_, _, _, _, _, e ▸ e', ?_⟩
  rw [e1, e2, ← add_assoc, ← add_assoc]
  exact eight_entries_first.correct h₂ h₃ (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) e'
    (a 0 (by decide)).ne (a 0 (by decide)).ne_neg
    (a 1 (by decide)).ne (a 1 (by decide)).ne_neg
    (a 2 (by decide)).ne (a 2 (by decide)).ne_neg
    (a 3 (by decide)).ne (a 3 (by decide)).ne_neg
    b.ne (fun e => b.ne_neg (by rw [e]; abel)) c.ne (fun e => c.ne_neg (by rw [e]; abel))

theorem pair_spec {A B : P384.Point} {xA NA xB NB F : P384.F} (hA : Rep.jacN A xA NA F) (hB : Rep.jacN B xB NB F)
    (ok : AddOk A B) (k1 : AddOk (A + B) (ρ (s + 12))) (k2 : AddOk (A + B) (ρ (s + 13))) :
    ∃ xA' NA' xB' NB' F',
      eight_entries_pair.prog.eval ([xA, NA, xB, NB, F] ++ rowEntries tx ty u j) = [xA', NA', xB', NB', F'] ∧
      Rep.jacN (A + B + ρ (s + 12)) xA' NA' F' ∧ Rep.jacN (A + B + ρ (s + 13)) xB' NB' F' := by
  obtain ⟨P, x, y, e, h, a, b, c, e1, e2⟩ := row_points hs ht hr
  obtain ⟨_, _, _, _, _, e'⟩ := eight_entries_pair.shape xA NA xB NB F (x 0) (y 0) (x 1) (y 1) (x 2) (y 2) (x 3) (y 3) (x 4) (y 4) (x 5) (y 5) (x 6) (y 6) (x 7) (y 7)
  refine ⟨_, _, _, _, _, e ▸ e', ?_⟩
  rw [e1] at k1; rw [e2] at k2
  rw [e1, e2]
  simp only [← add_assoc] at k1 k2 ⊢
  exact eight_entries_pair.correct h₂ h₃ hA hB (h 0 (by decide)) (h 1 (by decide)) (h 2 (by decide)) (h 3 (by decide)) (h 4 (by decide)) (h 5 (by decide)) (h 6 (by decide)) (h 7 (by decide)) e' ok.ne ok.ne_neg
    (a 0 (by decide)).ne (a 0 (by decide)).ne_neg
    (a 1 (by decide)).ne (a 1 (by decide)).ne_neg
    (a 2 (by decide)).ne (a 2 (by decide)).ne_neg
    (a 3 (by decide)).ne (a 3 (by decide)).ne_neg
    b.ne (fun e => b.ne_neg (by rw [e]; abel)) c.ne (fun e => c.ne_neg (by rw [e]; abel))
    k1.ne (fun e => k1.ne_neg (by rw [e]; abel)) k2.ne (fun e => k2.ne_neg (by rw [e]; abel))

end Rows

theorem lane_spec {u b j : ℕ} (hs : p384_ifma128_base.Safe T u)
    (ht : ∀ m < 8, ∀ i < 32, IsAff (T m i) (tx m i) (ty m i))
    (hr : ∀ r < 4, IsRow (b + 15 * r) (3 - r + j))
    (h0 : p384_ifma128_base.steps[b + 14]? = some (.add (b + 12) (b + 13)))
    (hc : ∀ r < 3, p384_ifma128_base.steps[b + 15 * r + 29]? =
      some (.col (b + 15 * r + 14) (b + 15 * r + 27) (b + 15 * r + 28))) :
    ∃ X N F, (lane fun f => rowEntries tx ty u (f + j)) = [X, N, F] ∧
      Rep.jacN (p384_ifma128_base.reg T u (b + 59)) X N F := by
  obtain ⟨_, _, _, _, _, e0, a0, b0⟩ := first_spec hs ht (hr 0 (by decide))
  obtain ⟨r0, k0⟩ := Schedule.reg_add hs h0 (by omega) (by omega)
  obtain ⟨r1, i1, j1, k1⟩ := Schedule.reg_col hs (hc 0 (by decide)) (by omega) (by omega) (by omega)
  obtain ⟨r2, i2, j2, k2⟩ := Schedule.reg_col hs (hc 1 (by decide)) (by omega) (by omega) (by omega)
  obtain ⟨r3, i3, j3, k3⟩ := Schedule.reg_col hs (hc 2 (by decide)) (by omega) (by omega) (by omega)
  simp only [Nat.add_assoc, Nat.reduceMul, Nat.reduceAdd] at r1 i1 j1 k1 r2 i2 j2 k2 r3 i3 j3 k3
  obtain ⟨_, _, _, _, _, e1, a1, b1⟩ := pair_spec hs ht (hr 1 (by decide)) a0 b0 k0 (r0 ▸ i1) (r0 ▸ j1)
  erw [← r0] at a1 b1
  obtain ⟨_, _, _, _, _, e2, a2, b2⟩ := pair_spec hs ht (hr 2 (by decide)) a1 b1 k1 (r1 ▸ i2) (r1 ▸ j2)
  erw [← r1] at a2 b2
  obtain ⟨_, _, _, _, _, e3, a3, b3⟩ := pair_spec hs ht (hr 3 (by decide)) a2 b2 k2 (r2 ▸ i3) (r2 ▸ j3)
  erw [← r2] at a3 b3
  simp only [lane, List.foldl_cons, List.foldl_nil]
  erw [e0, e1, e2, e3, r3]
  exact (pair_end.shape _ _ _ _ _).imp fun _ => Exists.imp fun _ => Exists.imp fun _ e' =>
    ⟨e', pair_end.correct h₂ h₃ a3 b3 e' k3.ne k3.ne_neg⟩

/-- STATUS: P-384, IFMA on 128-bit registers, `[k]G`: with tables of the multiples of `H = G / 2` that the schedule names, the comb gives
Jacobian coordinates of `k G` for every `1 ≤ k < n` but two. -/
theorem comb_correct (hH : (2 : ℤ) • H = P384.G) (hT : p384_ifma128_base.TablesOk H T)
    (ht : ∀ m < 8, ∀ i < 32, IsAff (T m i) (tx m i) (ty m i)) {k : ℕ} (h0 : 0 < k) (hk : k < P384.n)
    (he : k ∉ exceptional) :
    ∃ X Y Z, comb tx ty (k + offset) = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z := by
  obtain ⟨hres, hs⟩ := (Certified.fixedBase P384 p384_ifma128_base.certified) H T hH hT k h0 hk
  have hs : p384_ifma128_base.Safe T (k + offset) := hs (by
    show k + offset ∉ _
    have : p384_ifma128_base.except = exceptional.map (· + offset) := by decide +kernel
    rw [this]; simpa using he)
  rw [Schedule.result_eq] at hres
  have hres : p384_ifma128_base.reg T (k + offset) 124 = k • P384.G := (one_smul ℤ _).symm.trans hres
  obtain ⟨_, _, _, eA, hA⟩ := lane_spec (b := 0) (j := 0) hs ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  obtain ⟨_, _, _, eB, hB⟩ := lane_spec (b := 60) (j := 4) hs ht (by decide +kernel) (by decide +kernel) (by decide +kernel)
  have d := fun i (hi : i < 4) => (Schedule.reg_dbl hs
    ((by decide +kernel : ∀ i < 4, p384_ifma128_base.steps[120 + i]? = some (.dbl (119 + i))) i hi) (by omega)).1
  obtain ⟨r, ok⟩ := Schedule.reg_add (i := 124) (a := 59) (b := 123) hs (by decide +kernel) (by decide) (by decide)
  have e : p384_ifma128_base.reg T (k + offset) 123 = 2 ^ 4 • p384_ifma128_base.reg T (k + offset) 119 := by
    erw [d 3 (by decide), d 2 (by decide), d 1 (by decide), d 0 (by decide)]; module
  rw [← hres, r, e]
  rw [e] at ok
  have eA : (lane fun f => rowEntries tx ty (k + offset) f) = _ := eA
  rw [comb, eA, eB]
  exact join_correct hA hB 4 ok

/-- STATUS: P-384, IFMA on 128-bit registers: the model of `[k]G` gives Jacobian coordinates of `k G` with `Z ≠ 0` for
every `1 ≤ k < n`, if the tables and the two stored points are right. -/
theorem coreBase_correct (hH : (2 : ℤ) • H = P384.G) (hT : p384_ifma128_base.TablesOk H T)
    (ht : ∀ m < 8, ∀ i < 32, IsAff (T m i) (tx m i) (ty m i)) {ex ey : ℕ → P384.F}
    (hx : ∀ i < 2, IsAff (exceptional.getD i 0 • P384.G) (ex i) (ey i))
    {k : ℕ} (h0 : 0 < k) (hk : k < P384.n) :
    ∃ X Y Z, coreBase tx ty ex ey k = [X, Y, Z] ∧ Rep.jac (k • P384.G) X Y Z :=
  patch_correct hx (comb_correct hH hT ht h0 hk)

end NistP.Models.P384Ifma128
