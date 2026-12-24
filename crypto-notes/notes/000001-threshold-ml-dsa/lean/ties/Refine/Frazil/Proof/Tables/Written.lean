import Refine.Frazil.Proof.Tables.Laws
/-! # The written tables follow the rules of section 4 -/
namespace Refine.Frazil.Tables.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Result Rust frazil frazil.tables.data
open frazil.tables (Table)
open _root_.MoulinTables _root_.MoulinTables.Coin

/-- A list filled with zeros to length n. -/
def pad (n : ℕ) (l : List ℕ) : List ℕ := l ++ List.replicate (n - l.length) 0
/-- All rules, on the lists of the model. -/
def WrittenOk (r : Row) (r₁ r₂ : List U8) (c₁ c₂ : ℕ × List (U64 × U8)) (ds : List (ℕ × List (U64 × U8))) (top : ℕ × List (U64 × U8)) : Prop :=
  (deal (pad 16 (Moment.wideList r)) r.t₁ 8).map List.flatten = some (nats r₁) ∧
  (deal (pad 32 (Moment.narrowList r)) 59 16).map List.flatten = some (nats r₂) ∧
  pairs c₁.2 = aliasOf (pad 16 (Moment.wideList r)) (r.t₁ - 1) ∧ pairs c₂.2 = aliasOf (pad 32 (Moment.narrowList r)) 58 ∧
  List.Forall₂ (fun T x => x.2.length ≤ 2 ^ x.1.1 - 1 + 1 ∧ pairs T.2 = aliasOf (pad (2 ^ x.1.1 - 1 + 1) x.2) x.1.2) ds (r.digits.zip ((lowData r).map (·.1))) ∧
  (Moment.wideList r).length ≤ 16 ∧ (Moment.narrowList r).length ≤ 32 ∧ (highData r).length ≤ r.top + 1 ∧
  pairs top.2 = aliasOf (pad (r.top + 1) (highData r) ++ List.replicate r.k₀ 0) 44
instance (r r₁ r₂ c₁ c₂ ds top) : Decidable (WrittenOk r r₁ r₂ c₁ c₂ ds top) := by unfold WrittenOk; infer_instance

theorem three_written : WrittenOk .three THREE_ROWS_1.val THREE_ROWS_2.val (47, THREE_CELLS_1.val) (58, THREE_CELLS_2.val)
    [(27, THREE_DIGIT_1.val), (32, THREE_DIGIT_2.val), (37, THREE_DIGIT_3.val)] (44, THREE_TOP.val) := by decide +kernel
theorem two_written : WrittenOk .two TWO_ROWS_1.val TWO_ROWS_2.val (47, TWO_CELLS_1.val) (58, TWO_CELLS_2.val)
    [(27, TWO_DIGIT_1.val), (31, TWO_DIGIT_2.val), (35, TWO_DIGIT_3.val), (40, TWO_DIGIT_4.val)] (44, TWO_TOP.val) := by decide +kernel
theorem small_written : WrittenOk .twoSmall SMALL_ROWS_1.val SMALL_ROWS_2.val (46, SMALL_CELLS_1.val) (58, SMALL_CELLS_2.val)
    [(27, SMALL_DIGIT_1.val), (31, SMALL_DIGIT_2.val), (35, SMALL_DIGIT_3.val), (39, SMALL_DIGIT_4.val)] (44, SMALL_TOP.val) := by decide +kernel

theorem ofFn_pad {n : ℕ} (f : Fin n → ℕ) (l : List ℕ) (hl : l.length ≤ n) (h : ∀ j : Fin n, f j = l.getD j 0) :
    List.ofFn f = pad n l := by
  refine List.ext_getElem (by simp [pad]; omega) fun i h1 h2 => ?_
  have hi1 : i < n := by simpa using h1
  rw [List.getElem_ofFn, h ⟨i, hi1⟩]
  simp only [pad, List.getD_eq_getElem?_getD]
  by_cases hi : i < l.length
  · rw [List.getElem_append_left hi, List.getElem?_eq_getElem hi, Option.getD_some]
  · rw [List.getElem_append_right (by omega), List.getElem_replicate, List.getElem?_eq_none (by omega), Option.getD_none]

theorem digits_written (r : Row) : ∀ (ds : List (ℕ × ℕ)) (s : ℕ) (xs : List (List ℕ × ℕ × ℕ)) e e' (Ts : List Table),
    Chain (circleQ r) s ds xs e e' →
    List.Forall₂ (fun T x => x.2.length ≤ 2 ^ x.1.1 - 1 + 1 ∧ pairs T.2 = aliasOf (pad (2 ^ x.1.1 - 1 + 1) x.2) x.1.2) (Ts.map read)
      (ds.zip (xs.map (·.1))) →
    List.Forall₂ (fun T x => cellsOf T = aliasOf (List.ofFn (r.digitMasses x.2 x.1.1 x.1.2)) x.1.2) Ts (ds.zip ((ds.map (·.1)).scanl (· + ·) s))
  | [], _, _, _, _, [], _, _ => by simp
  | [], _, _, _, _, _ :: _, _, h => by simp at h
  | _ :: _, _, [], _, _, _, c, _ => c.elim
  | _ :: _, _, _ :: _, _, _, [], _, h => by simp at h
  | d :: ds, s, x :: xs, e, e', T :: Ts, c, h => by
    obtain ⟨⟨l, h1⟩, h⟩ := List.forall₂_cons.1 h
    simp only [List.map_cons, List.scanl_cons, List.zip_cons_cons]
    refine .cons ?_ (digits_written r ds (s + d.1) xs _ _ Ts c.2.2 h)
    show cellsOf T = aliasOf (List.ofFn (r.digitMasses s d.1 d.2)) d.2
    rw [digit_masses c, ofFn_pad _ x.1 l fun _ => rfl]
    exact h1

theorem written_of {k : tables.Constants} {r : Row} {r₁ r₂ c₁ c₂ ds top} (h : WrittenOk r r₁ r₂ c₁ c₂ ds top)
    (e : k.rows.val.map (·.val) = [r₁, r₂] ∧ k.cells.val.map read = [c₁, c₂] ∧ k.digits.val.map read = ds ∧ read k.top = top) :
    (deal (List.ofFn r.wideMasses) r.t₁ 8).map List.flatten = some (nats (k.rows.val[0]!).val) ∧
    (deal (List.ofFn r.narrowMasses) 59 16).map List.flatten = some (nats (k.rows.val[1]!).val) ∧
    k.cells.val.map cellsOf = [aliasOf (List.ofFn r.wideMasses) (r.t₁ - 1), aliasOf (List.ofFn r.narrowMasses) 58] ∧
    List.Forall₂ (fun T x => cellsOf T = aliasOf (List.ofFn (r.digitMasses x.2 x.1.1 x.1.2)) x.1.2) k.digits.val (r.digits.zip (starts r)) ∧
    cellsOf k.top = aliasOf (List.ofFn r.highMasses ++ List.replicate r.k₀ 0) 44 := by
  obtain ⟨h1, h2, h3, h4, h5, l1, l2, l3, h6⟩ := h
  obtain ⟨e1, e2, rfl, rfl⟩ := e
  rw [ofFn_pad _ _ l1 (Moment.wide_eq r), ofFn_pad _ _ l2 (Moment.narrow_eq r), ofFn_pad _ _ l3 (fun j => congrFun (highMasses_eq r) j)]
  obtain ⟨x, y, ex, rfl, rfl⟩ : ∃ x y, k.rows.val = [x, y] ∧ x.val = r₁ ∧ y.val = r₂ := by
    obtain ⟨x, l, ex, rfl, e3⟩ := List.map_eq_cons_iff.1 e1
    obtain ⟨y, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e3
    exact ⟨x, y, ex, rfl, rfl⟩
  obtain ⟨a, b, ea, rfl, rfl⟩ : ∃ a b, k.cells.val = [a, b] ∧ read a = c₁ ∧ read b = c₂ := by
    obtain ⟨x, l, ex, rfl, e3⟩ := List.map_eq_cons_iff.1 e2
    obtain ⟨y, rfl, rfl⟩ := List.map_eq_singleton_iff.1 e3
    exact ⟨x, y, ex, rfl, rfl⟩
  refine ⟨by rw [ex]; exact h1, by rw [ex]; exact h2, ?_, digits_written r _ 1 _ _ _ _ (rowOk r).2.1 h5, h6⟩
  rw [ea, List.map_cons, List.map_cons, List.map_nil]
  exact congrArg₂ (fun u v => [u, v]) h3 h4

theorem written_holds : Written
  | .Three => spec_mono three_spec fun _ h => written_of three_written h
  | .Two => spec_mono two_spec fun _ h => written_of two_written h
  | .Small => spec_mono small_spec fun _ h => written_of small_written h

end Refine.Frazil.Tables.Proof
