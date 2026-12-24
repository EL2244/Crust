import Pingo.Scores.Statement.Fixed
import Rime.Witness.Live.SampBase

/-! # Pingo: the sampler of the nonce can give zero on the rows on a ramp -/
namespace Pingo.Honest.Keyed.Coded
open Rime.Live Rime.Lemmas.Sampler
open Pingo.Squares (variance)
/-- The two variances of a row. -/
def widths (r : Coin.Row) : ℕ × ℕ := ((variance r false).toNat, (variance r true).toNat)
/-- Their values on the rows on a ramp. -/
def listed : List (ℕ × ℕ) := ((Coin.rows.filter (·.key = .ramp)).map widths).dedup
set_option Elab.async false
theorem listed_eq : listed = [(2645000000, 76420094), (4408333333, 131095094), (3451562500, 102048219), (1889285714, 52987951),
    (1972321428, 55916522), (1534027777, 41102038), (1062019230, 29143170), (812132352, 22234799)] := by decide +kernel
theorem table0 : ∀ v ∈ [(2645000000, 76420094)], Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by decide +kernel
theorem table1 : ∀ v ∈ [(4408333333, 131095094)], Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by decide +kernel
theorem table2 : ∀ v ∈ [(3451562500, 102048219)], Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by decide +kernel
theorem table3 : ∀ v ∈ [(1889285714, 52987951)], Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by decide +kernel
theorem table4 : ∀ v ∈ [(1972321428, 55916522)], Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by decide +kernel
theorem table5 : ∀ v ∈ [(1534027777, 41102038)], Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by decide +kernel
theorem table6 : ∀ v ∈ [(1062019230, 29143170)], Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by decide +kernel
theorem table7 : ∀ v ∈ [(812132352, 22234799)], Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by decide +kernel
theorem tables : ∀ v ∈ listed, Even (v.1, 1) (ladder v.1 1) ∧ Even (v.2, 1) (ladder v.2 1) := by
  rewrite [listed_eq]
  intro v m
  simp only [List.mem_cons, List.not_mem_nil, or_false] at m
  rcases m with m | m | m | m | m | m | m | m
  exacts [table0 v (List.mem_singleton.2 m), table1 v (List.mem_singleton.2 m), table2 v (List.mem_singleton.2 m), table3 v (List.mem_singleton.2 m),
    table4 v (List.mem_singleton.2 m), table5 v (List.mem_singleton.2 m), table6 v (List.mem_singleton.2 m), table7 v (List.mem_singleton.2 m)]
theorem flats : ∀ m ∈ (listed.map fun v => (ladder v.1 1, ladder v.2 1)).dedup, Flat m.1 m.2 := by decide +kernel
attribute [local irreducible] listed ladder Rime.Live.Even Flat Rime.gaussianSample
theorem listed_zero (v : ℕ × ℕ) (m : v ∈ listed) : ∃ X, Rime.gaussianSample (v.1, 1) (v.2, 1) X = some 0 :=
  ⟨_, samp_of _ _ _ _ (tables v m).1 (tables v m).2 (flats (ladder v.1 1, ladder v.2 1) (List.mem_dedup.2 (List.mem_map.2 ⟨v, m, rfl⟩)))⟩
theorem samples_zero {r : Coin.Row} (row : r ∈ Coin.rows) (ramp : r.key = .ramp) :
    ∃ X, Rime.gaussianSample ((variance r false).toNat, 1) ((variance r true).toNat, 1) X = some 0 :=
  listed_zero (widths r) (by
    unfold listed
    exact List.mem_dedup.2 (List.mem_map.2 ⟨r, List.mem_filter.2 ⟨row, decide_eq_true ramp⟩, rfl⟩))
end Pingo.Honest.Keyed.Coded
