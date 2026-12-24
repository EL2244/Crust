import Rime.Witness.Live.Samp
import Rime.Witness.Stock.Rows
open Common
namespace Rime.Live
set_option maxRecDepth 100000
theorem live_listed {ρ : Row} (h : ρ ∈ liveRows) : ρ ∈ allowed := h
theorem live_of_take {ρ : Row} (h : ρ ∈ rows.take 2) : ρ ∈ liveRows := allowed_of_listed (List.mem_of_mem_take h)
theorem bounded_of {X : Strings} {b : ℕ → ℕ → ℕ} (h : ∀ m < 11, (X.kept m).take 256 = (List.range 256).map (b m)) {y : Pair}
    (e₁ : ∀ k, 4 - (b (k.val / 256) (k.val % 256) : ℤ) = y.1 k) (e₂ : ∀ k, 4 - (b (5 + k.val / 256) (k.val % 256) : ℤ) = y.2 k) :
    stockPiece X = some y := by
  have get (m) (hm : m < 11) (j) (hj : j < 256) : (X.kept m).getD j 0 = b m j := by
    have := congrArg (·[j]?) (h m hm)
    simp only [List.getElem?_take, if_pos hj, List.getElem?_map, List.getElem?_range hj, Option.map_some] at this
    rw [List.getD_eq_getElem?_getD, this, Option.getD_some]
  rw [stockPiece, if_pos fun m hm => ?_]
  · refine congrArg some (Prod.ext (funext fun k => ?_) (funext fun k => ?_)) <;> have := k.2
    · rw [← e₁, ← get _ (by omega) _ (by omega)]
    · rw [← e₂, ← get _ (by omega) _ (by omega)]
  · have := congrArg List.length (h m hm)
    rw [List.length_take, List.length_map, List.length_range] at this; omega
def stockZero : Strings := fun _ _ => 68
theorem bounded_zero : stockPiece stockZero = some 0 := bounded_of (b := fun _ _ => 4) (by decide +kernel) (fun _ => rfl) fun _ => rfl
theorem flat₄ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 6, 7, 9, 10] [4, 4, 5, 5, 6, 6, 7, 8, 9, 11] := by decide +kernel
theorem flat₅ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10] [4, 5, 5, 5, 6, 6, 7, 8, 9] := by decide +kernel
theorem flat₆ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 7, 7, 9, 10] [4, 5, 5, 5, 6, 6, 7, 8, 9, 12] := by decide +kernel
theorem flat₇ : Flat [4, 4, 4, 4, 5, 5, 5, 6, 7, 8, 9, 11] [4, 5, 5, 5, 6, 6, 7, 8, 10] := by decide +kernel
theorem nonce₀ : ∃ X, gaussianSample (32 * 222800000, 1) (222800000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem nonce₁ : ∃ X, gaussianSample (32 * 225500000, 1) (225500000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem nonce₂ : ∃ X, gaussianSample (32 * 228200000, 1) (228200000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem nonce₃ : ∃ X, gaussianSample (32 * 230900000, 1) (230900000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₁⟩
theorem nonce₄ : ∃ X, gaussianSample (32 * 161200000, 1) (161200000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₄⟩
theorem nonce₅ : ∃ X, gaussianSample (32 * 166900000, 1) (166900000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₄⟩
theorem nonce₆ : ∃ X, gaussianSample (32 * 170700000, 1) (170700000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₂⟩
theorem nonce₇ : ∃ X, gaussianSample (32 * 128000000, 1) (128000000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₅⟩
theorem nonce₈ : ∃ X, gaussianSample (32 * 133900000, 1) (133900000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₆⟩
theorem nonce₉ : ∃ X, gaussianSample (32 * 107200000, 1) (107200000, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (by decide +kernel) (by decide +kernel) flat₇⟩
theorem nonce_zero : ∀ ρ ∈ stockRows, ∃ X, gaussianSample (32 * ρ.V, 1) (ρ.V, 1) X = some 0 := by
  simp only [stockRows, rows, List.drop, List.take, List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  exact ⟨nonce₀, nonce₁, nonce₂, nonce₃, nonce₄, nonce₅, nonce₆, nonce₇, nonce₈, nonce₉⟩
end Rime.Live
