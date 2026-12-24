import Refine.MoulinMajorityFull.Proof.KeyMakingRunsTest
open Moulin
noncomputable section
namespace Refine.MoulinMajorityFull.Key
open Finset Shared.Games Moulin.Proof MoulinMajority Refine.MoulinMajorityFull.Prog Refine.MoulinMajorityFull.Circ
variable {pts : Bool → ℕ → Fp} {ys : Ys} {m m' : Prog}

theorem candsOf_eq (e : ℕ → Fp) (tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp) (y : ℕ → ℕ → Fp) (a : ℕ → ℕ)
    (ha : ∀ i < 2, (foundOf (tv, gs, gatesDone pv y)).getD i 0 = a i ∧ a i < 6) (i : ℕ) (hi : i < 2) :
    candsOf e (tv, gs, gatesDone pv y) i = candNum e (a i) (pv (a i)) := by
  obtain ⟨h1, h2⟩ := ha i hi
  simp only [candsOf, candNum, h1, gatesDone, if_pos h2]

theorem keyTest_steps (r : Row) {C C' : ℕ → MoulinMajority.Num Fp} {X X' : ℕ → Fp} (hC : ∀ i < 2, C i = C' i) (hX : ∀ i < 2, X i = X' i)
    {q : Program Fp (ℕ → Fp)} (h : Steps pts ys m m' [keyTestC r C' X'] [q]) :
    Steps pts ys m m' [keyTestC r C X] [keyTestRest r C (below 2 (after m.count ys))] := by
  obtain ⟨-, hb, -⟩ := steps_one.1 h
  have ef : (keyTestC r C' X').first = (keyTestC r C X).first := by
    simp only [keyTestC_eq]
    show ((List.range 2).map fun i => (⟨[], X' i + (C' i).val, none⟩ : Relation Fp)) = (List.range 2).map fun i => ⟨[], X i + (C i).val, none⟩
    apply List.map_congr_left; intro i hi; rw [hC i (List.mem_range.1 hi), hX i (List.mem_range.1 hi)]
  rw [ef] at hb
  have ht := Boards.tell (n := 2) (P := []) (u := fun i => X i + (C i).val) hb (by rw [keyTestC_eq]; rfl)
  rw [keyTestC_eq]
  exact Steps.bind ht trivial _

theorem testSegs_eq (r : Row) (e tv : ℕ → Fp) (gs : (ℕ → Fp) × Fp) (pv : ℕ → ℕ → Fp) (pvy : ℕ → Ys → ℕ → Fp)
    (hpv : ∀ i, pvy i ys = pv i) (y : ℕ → ℕ → Fp) (a : ℕ → ℕ)
    (ha : ∀ i < 2, (foundOf (tv, gs, gatesDone pv y)).getD i 0 = a i ∧ a i < 6) (o : ℕ → Fp) :
    (List.range 4).map (testSegsOf r (candsOf e (tv, gs, gatesDone pv y)) o) =
      testSegs e a pvy o (fun i => if i = 0 then r.cap0 else r.cap1) ys 4 := by
  unfold testSegs
  apply List.map_congr_left
  intro n hn
  have hn : n / 2 < 2 := by have := List.mem_range.1 hn; omega
  rw [testSegsOf, candsOf_eq e tv gs pv y a ha _ hn, hpv, ← segments_eq]
  congr 1
end Refine.MoulinMajorityFull.Key
