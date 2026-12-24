import MoulinHelped.Model.Selection
/-! # Blame by decoding ends by itself

The selector runs blame by decoding for one pass more than the set has parties. Each pass that goes on names a further party, so the
last pass is never needed, and each larger number of passes gives the same verdict. -/
open MoulinMajority
noncomputable section
namespace MoulinHelped
open Classical Finset
variable {G : Setup} (ρ : ℕ) (p : Selector G)

/-- At a value that does not fit, each polynomial misses a point. -/
theorem off_ne_nil {x : Party G → Vals} {s : List (Party G)} {v : Party G → Twin} (h : misfitValue ρ x s = some v) (c : ℕ → Twin) :
    off ρ v c s ≠ [] := by
  unfold misfitValue at h
  split_ifs at h with hk
  obtain rfl := Option.some.inj h
  intro ho
  have hs : fit G.point s.toFinset (G.f ρ) (fun i => x i (Nat.find hk)) = none := Nat.find_spec hk
  rw [off, List.filter_eq_nil_iff] at ho
  have hc : ∃ c : ℕ → Twin, ∀ j ∈ s.toFinset, x j (Nat.find hk) = curve (G.f ρ) c (G.point j) :=
    ⟨c, fun i hi => Eq.symm (by simpa using ho i (List.mem_toFinset.1 hi))⟩
  generalize Nat.find hk = k at hs hc
  unfold fit at hs
  rw [dif_pos hc] at hs
  cases hs

/-- More passes than unnamed parties all give the same verdict. -/
theorem blameByDecoding_passes (S : List (Party G)) (x : Party G → Vals) :
    ∀ (n m : ℕ) (named : List (Party G)), (S.filter (· ∉ named)).length < n → (S.filter (· ∉ named)).length < m →
      blameByDecoding ρ p S x n named = blameByDecoding ρ p S x m named
  | 0, _, _, h, _ => by omega
  | _, 0, _, _, h => by omega
  | n + 1, m + 1, named, hn, hm => by
    simp only [blameByDecoding]
    cases hv : misfitValue ρ x (S.filter (· ∉ named)) with
    | none => rfl
    | some v =>
      simp only [Option.elim]
      split
      · rename_i c _
        split_ifs
        · rfl
        · have lt : (S.filter (· ∉ named ++ off ρ v c (S.filter (· ∉ named)))).length < (S.filter (· ∉ named)).length := by
            obtain ⟨i, hi⟩ := List.exists_mem_of_ne_nil _ (off_ne_nil ρ hv c)
            have e : S.filter (· ∉ named ++ off ρ v c (S.filter (· ∉ named))) = (S.filter (· ∉ named)).filter (· ∉ off ρ v c (S.filter (· ∉ named))) := by
              rw [List.filter_filter]; exact List.filter_congr fun a _ => by simp [Bool.and_comm]
            rw [e]
            exact List.length_filter_lt_length_iff_exists.2 ⟨i, (List.mem_filter.1 hi).1, by simpa using hi⟩
          exact blameByDecoding_passes S x n m _ (by omega) (by omega)
      · rfl

/-- The passes that the selector allows are enough: each larger number gives the same verdict. -/
theorem blameByDecoding_enough (S : List (Party G)) (x : Party G → Vals) (named : List (Party G)) (k : ℕ) :
    blameByDecoding ρ p S x (S.length + 1 + k) named = blameByDecoding ρ p S x (S.length + 1) named :=
  have := List.length_filter_le (fun i => decide (i ∉ named)) S
  blameByDecoding_passes ρ p S x _ _ named (by omega) (by omega)
end MoulinHelped
