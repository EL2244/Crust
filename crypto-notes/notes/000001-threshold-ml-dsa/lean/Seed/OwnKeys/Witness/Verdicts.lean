import Seed.OwnKeys.Statement.Scheme
/-! # The test by sealing again is needed for one verdict -/
noncomputable section
namespace Seed.OwnKeys.Witness.Verdicts
open Classical Finset

instance : Fact (Nat.Prime 3) := ⟨by norm_num⟩
abbrev B := ZMod 3
def x : Fin 2 → B := ![1, 2]
def k : Kem Unit B Unit Unit Unit B := ⟨fun _ => ((), ()), fun _ _ => ((), 0), fun _ _ => 0⟩
def H : Hashes 2 B B Unit Unit Unit Unit := ⟨fun _ => 0, fun _ => (), fun _ => 0, fun y => (y.2, ()), fun _ => 0⟩
def tb : Table 2 B Unit := ⟨0, fun _ => some ((), 0), 1⟩
/-- Two slots at threshold 1 with valid tags and the shares 0 and 1. -/
def b : Sealed 2 B B Unit Unit := (![some ((), 0, 0), some ((), 1, 0)], 0, ())
def only (i : Fin 2) (j : Fin 2) : Option B := if j = i then some 0 else none
theorem fit : Fit x tb := ⟨by decide, by decide, by decide⟩
theorem key (i j : Fin 2) : keyFrom k H tb b (only i) j = if j = i then some 0 else none := by
  fin_cases i <;> fin_cases j <;> simp [keyFrom, only, Passes, k, H, tb, b]
theorem verdict (i : Fin 2) (test : B → B → Prop) : judge x H tb () b (keyFrom k H tb b (only i)) false test =
    if test (![0, 1] i) (![0, 2] i) then .accept (![0, 2] i) else .refuse := by
  have e : keyFrom k H tb b (only i) = fun j => if j = i then some 0 else none := funext (key i)
  have y : (fun j => (if j = i then some (0 : B) else none).bind (shareFrom H () b j)) =
      fun j => if j = i then some (![0, 1] i) else none := by
    funext j; fin_cases i <;> fin_cases j <;> simp [shareFrom, H, b]
  have g : (univ.filter fun j : Fin 2 => (if j = i then some ((![0, 1] : Fin 2 → B) i) else none).isSome) = {i} := by
    ext j; by_cases h : j = i <;> simp [h]
  have lo : lowest 1 ({i} : Finset (Fin 2)) = {i} := by
    ext j; by_cases h : j = i <;> simp [lowest, h, filter_singleton]
  have s : ¬ ∃ j, (b.1 j).isSome ≠ (tb.entry j).isSome := by
    rintro ⟨j, h⟩; fin_cases j <;> simp [b, tb] at h
  have m : b.2.1 - (H.mask ((), (![0, 1] : Fin 2 → B) i)).1 = ![0, 2] i := by fin_cases i <;> simp [b, H] <;> decide
  have y' := fun j => congrFun y j
  simp only [judge, e, y', g, if_neg s, show tb.t = 1 from rfl, card_singleton, le_refl, if_true, lo, atZero,
    sum_singleton, erase_singleton, prod_empty, one_smul, Option.getD_some, m]
/-- Control: readers that skip the test accept two messages, with no collision of a tag or a digest. -/
theorem split : Fit x tb ∧ judge x H tb () b (keyFrom k H tb b (only 0)) false (fun _ _ => True) = .accept 0 ∧
    judge x H tb () b (keyFrom k H tb b (only 1)) false (fun _ _ => True) = .accept 2 ∧
    (∀ g, ¬ TagMet x k H tb () b g) ∧ ¬ DigestMet H (only 0) (only 1) := by
  refine ⟨fit, by simp [verdict], by simp [verdict], ?_, ?_⟩
  · rintro g ⟨j, κ, κ', s, ⟨σ, M, e, -, -, h1, h2, h3⟩, -⟩
    obtain ⟨r, -, h⟩ := Option.bind_eq_some_iff.1 h2
    split_ifs at h
    obtain ⟨c, -, h⟩ := Option.map_eq_some_iff.1 h
    exact h3 (h.symm.trans h1.symm)
  · rintro ⟨j, r, hr, r', hr', hne, -⟩
    fin_cases j <;> simp [only] at hr hr'
/-- With the test both readers refuse these bytes. -/
theorem refused (i : Fin 2) : read x k H tb () b (only i) false = .refuse := by
  rw [read, verdict, if_neg]
  intro h
  have h0 := congrFun (congrArg Prod.fst h) 0
  have h1 := congrFun (congrArg Prod.fst h) 1
  simp [sealWith, poly, tb, b, k, H] at h0 h1
  exact absurd (h0.symm.trans h1) (by decide)
end Seed.OwnKeys.Witness.Verdicts
