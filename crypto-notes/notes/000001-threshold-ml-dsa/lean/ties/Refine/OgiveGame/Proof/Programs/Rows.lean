import Refine.OgiveGame.Statement
/-! # Rows, the key check and the count -/
noncomputable section
namespace Refine.Ogive.Play
open Classical Finset Function Common

theorem mul_same : mul = _root_.Ogive.mul := by funext a b; rw [mul, _root_.Ogive.mul]
theorem RL_same : RL = _root_.Ogive.RL := by rw [RL, _root_.Ogive.RL]
theorem RS_same : RS = _root_.Ogive.RS := by rw [RS, _root_.Ogive.RS]
theorem passes_iff (ρ : Row) (x : Pair) : ρ.Passes x ↔ (model ρ).Passes x := by
  have e {n : ℕ} (v : Vec n ℤ) (l) : Common.part v l = fun k => v (finProdFinEquiv (l, k)) := rfl
  simp only [Row.Passes, _root_.Ogive.Row.Passes, selfProduct, e, model]
theorem rows_same : rows.map model = _root_.Ogive.rows := by
  simp [rows, model, Row.ofThree, Row.ofPairs, Row.c, _root_.Ogive.rows, Ogive.Three.rows, Ogive.Three.line,
    Ogive.Pairs.rows]
theorem series_eq (z : ℕ) : ∀ j ≤ 19, (List.range' (20 - j) j).foldr (fun m p => RL / m - mul p z) (RL / 20) = Ogive.series z j
  | 0, _ => by rw [List.range'_zero, List.foldr_nil, Ogive.series, RL_same]
  | j + 1, h => by
    rw [List.range'_succ, List.foldr_cons, show 20 - (j + 1) + 1 = 20 - j by omega, series_eq z j (by omega), show 20 - (j + 1) = 19 - j by omega,
      Ogive.series, RL_same, mul_same]
theorem count_eq (ρ : Row) (h : ρ.g = 3 ∨ ρ.g = 4) (y c X) (e : Noise) : ρ.count y c X e = (model ρ).count (e.g1, e.g2, e.k) y c X := by
  have k : ρ.KAP = Ogive.KAP ρ.g := by rcases h with h | h <;> simp [Row.KAP, Ogive.KAP, h]
  have s (z) := series_eq z 19 le_rfl
  rw [show 20 - 19 = 1 from rfl] at s
  have c : ρ.C0 = (model ρ).C0 ∧ ρ.K1 = (model ρ).K1 ∧ ρ.M0 = (model ρ).M0 ∧ ρ.K2 = (model ρ).K2 := by
    simp only [Row.C0, Row.K1, Row.M0, Row.K2, _root_.Ogive.Row.C0, _root_.Ogive.Row.K1, _root_.Ogive.Row.M0,
      _root_.Ogive.Row.K2, RL_same, RS_same, model, and_self]
  rw [Row.count, _root_.Ogive.Row.count, Row.total, _root_.Ogive.Row.total]
  dsimp only
  rw [s, k, c.1, c.2.1, c.2.2.1, c.2.2.2, mul_same, _root_.Ogive.Row.slope, _root_.Ogive.Row.root, _root_.Ogive.Row.square, Int.sqrt,
    show (model ρ).g = ρ.g from rfl]
  have e (a : ℤ) : a >>> (48 : ℤ) = a / 2 ^ 48 ∧ a >>> (59 : ℤ) = a / 2 ^ 59 := 
    ⟨(Int.shiftRight_natCast_right a 48).trans (Int.shiftRight_eq_div_pow a 48), (Int.shiftRight_natCast_right a 59).trans (Int.shiftRight_eq_div_pow a 59)⟩
  simp only [e, Int.shiftRight_eq_div_pow, Nat.cast_pow, Nat.cast_ofNat]
theorem rows_hold : Rows := ⟨rows_same, fun ρ hρ hn => ⟨passes_iff ρ,
  count_eq ρ ((by decide : ∀ ρ ∈ rows, ρ.n ≠ 0 → ρ.g = 3 ∨ ρ.g = 4) ρ hρ hn)⟩⟩

theorem size_eq (S : ℕ) : size S = ((List.range' 1 16).filter fun i => S.testBit (i - 1)).length :=
  congrArg _ (List.filter_congr fun i hi => by
    have := List.mem_range'_1.1 hi
    by_cases c : S.testBit (i - 1) <;> simp [has, c]; omega)
theorem fitting : Fitting := fun ρ hρ f hf Qa => by
  have z : (zeros 64).length = 64 := List.length_replicate
  cases f with
  | three =>
    have n := hf.1 rfl
    exact ⟨⟨ρ, ρ.n, 2, ∅, ⟨0, Nat.pos_of_ne_zero n⟩, Qa, [], zeros 64, []⟩,
      ⟨⟨hρ, (if_pos rfl).mpr ⟨n, rfl, le_rfl, Nat.le_succ 2, rfl⟩⟩, z⟩, rfl, rfl⟩
  | pairs slots =>
    have n : ρ.n = 0 := by simpa using hf
    have t : setOf ({0, 1} : Finset (Fin 4)) = 3 := by decide
    refine ⟨⟨ρ, 4, 2, {0, 1}, 0, Qa, [], zeros 64, []⟩, ⟨⟨hρ, (if_neg (by cases slots <;> simp [Setup.τ, formOf])).mpr ?_⟩, z⟩, rfl, rfl⟩
    simp only [Setup.τ, Terms.other, t, Within, has, size_eq]
    exact ⟨n, by decide⟩
end Refine.Ogive.Play
