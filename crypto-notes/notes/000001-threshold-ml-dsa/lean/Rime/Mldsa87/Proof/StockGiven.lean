import Rime.Mldsa87.Proof.Dealt
import Rime.Mldsa87.Proof.Forge
import Rime.Mldsa87.Proof.StockRelabel
import Rime.Proof.Figures.StockGiven
open Common
noncomputable section
namespace Rime.Mldsa87.Constants.Stock
open Classical Finset Function Shared.Games
open scoped ENNReal
open Rime.Constants.Stock (given_even unif_pair)
abbrev Code := Vec 7 (Fin 5) × Vec 8 (Fin 5)
def point (c : Code) : Pair := (fun i => -2 + (c.1 i).val, fun i => -2 + (c.2 i).val)
theorem point_injective : Injective point := fun c c' e => by
  ext i
  · have := congrFun (congrArg Prod.fst e) i
    simp only [point] at this; omega
  · have := congrFun (congrArg Prod.snd e) i
    simp only [point] at this; omega
theorem stockKey_eq : stockKey = (unif Code).map point := by
  rw [unif_pair, PMF.map_bind]
  simp only [PMF.map_comp]
  show PMF.bind (PMF.map _ _) _ = _
  rw [PMF.bind_map]
  congr 1
  funext a
  show PMF.bind (PMF.map _ _) _ = _
  rw [PMF.bind_map]
  rfl
theorem kept_lt (X : Strings) (m j : ℕ) : (X.kept m).getD j 0 < 15 := by
  by_cases h : j < (X.kept m).length
  · rw [List.getD_eq_getElem _ _ h]
    simpa using (List.mem_filter.1 (List.getElem_mem h)).2
  · rw [List.getD_eq_default _ _ (not_lt.1 h)]; omega
theorem bounded_range (X : Strings) (y : Pair) (h : stockPiece X = some y) : ∃ c, y = point c := by
  rw [stockPiece] at h
  split_ifs at h
  obtain rfl := Option.some.inj h
  refine ⟨(fun k => ⟨4 - (X.kept (k.val / 256)).getD (k.val % 256) 0 % 5, by omega⟩,
    fun k => ⟨4 - (X.kept (7 + k.val / 256)).getD (k.val % 256) 0 % 5, by omega⟩), ?_⟩
  ext k <;> simp only [point] <;> omega
theorem bounded_some : ∃ X, (stockPiece X).isSome := by
  refine ⟨fun _ _ => 0, ?_⟩
  rw [stockPiece, if_pos]
  · rfl
  intro m _
  have : blocks (fun _ _ => 0) m = fun _ _ => 0 := rfl
  have h : byte 0 = [0, 0] := by decide
  simp only [kept_eq, this, quad, List.ofFn_const, List.length_flatMap, List.map_replicate, List.sum_replicate, h]
  decide
def digit (c : Code) (m j : ℕ) : Fin 5 :=
  if m < 7 then c.1 ⟨(256 * m + j) % 1792, by omega⟩ else c.2 ⟨(256 * (m - 7) + j) % 2048, by omega⟩
theorem digit_fst (c : Code) (k : Fin (7 * 256)) : digit c (k.val / 256) (k.val % 256) = c.1 k := by
  have := k.2
  rw [digit, if_pos (by omega)]
  exact congrArg c.1 (Fin.ext (show (256 * (k.val / 256) + k.val % 256) % 1792 = k.val by omega))
theorem digit_snd (c : Code) (k : Fin (8 * 256)) : digit c (7 + k.val / 256) (k.val % 256) = c.2 k := by
  have := k.2
  rw [digit, if_neg (by omega)]
  exact congrArg c.2 (Fin.ext (show (256 * (7 + k.val / 256 - 7) + k.val % 256) % 2048 = k.val by omega))
def turnBy (a b : Fin 5) : Equiv.Perm (Fin 15) := Equiv.addRight ⟨a.val + 5 - b.val, by omega⟩
theorem act_turn (a b : Fin 5) {x : ℕ} (hx : x < 15) (h : (2 : ℤ) - (x % 5 : ℕ) = -2 + a.val) :
    (2 : ℤ) - (act (turnBy a b) x % 5 : ℕ) = -2 + b.val := by
  have ha := a.2
  have hb := b.2
  rw [act, dif_pos hx, turnBy, Equiv.coe_addRight, Fin.val_add]
  simp only
  omega
theorem bounded_move (c c' : Code) :
    ∃ f : Strings → Strings, Injective f ∧ ∀ X, stockPiece X = some (point c) → stockPiece (f X) = some (point c') := by
  obtain ⟨f, fi, hf⟩ := even_kept fun m j => turnBy (digit c m j) (digit c' m j)
  refine ⟨f, fi, fun X h => ?_⟩
  rw [stockPiece] at h ⊢
  split_ifs at h with hl
  have h := Option.some.inj h
  rw [if_pos fun m hm => by rw [hf X m hm, relabel_length]; exact hl m hm]
  congr 1
  ext k <;> have := k.2 <;> simp only
  · rw [hf X _ (by omega), relabel_getD _ (lt_of_lt_of_le (by omega) (hl _ (by omega))), digit_fst, digit_fst]
    exact act_turn _ _ (kept_lt ..) (congrFun (congrArg Prod.fst h) k)
  · rw [hf X _ (by omega), relabel_getD _ (lt_of_lt_of_le (by omega) (hl _ (by omega))), digit_snd, digit_snd]
    exact act_turn _ _ (kept_lt ..) (congrFun (congrArg Prod.snd h) k)
theorem given_eq : PieceDist.uniform.given = PieceDist.uniform.exact :=
  (given_even stockPiece 0 point_injective bounded_range bounded_some bounded_move).trans stockKey_eq.symm
end Rime.Mldsa87.Constants.Stock
