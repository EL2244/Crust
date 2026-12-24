import MoulinHelped.Witness.PackedCoordinator.PairLiars
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Pair
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof

theorem seat7_C : seat7 ∈ nine.corrupt := by rw [nine_C]; decide
theorem seat8_C : seat8 ∈ nine.corrupt := by rw [nine_C]; decide
theorem nine_C' : nine.corrupt = {seat7, seat8} := nine_C

theorem read_eq (key : KeyInfo) (h : RoundLog nine) (b2 : Party nine → Message nine) (v2 : View nine)
    (hfl : h.rounds[1]? = some (b2, v2)) (hfl2 : h.rounds[2]? = none) (said : Party nine → Response nine)
    (b : Party nine → Message nine) (hb : ∀ i ∉ nine.corrupt, (b i).covered = (said i).body.covered)
    (hbC : ∀ i ∈ nine.corrupt, (b i).covered = shows key said b2 i) {s : ℕ} (hs : s < 2) (g : ℕ) :
    h.read (tn key) 3 b g s = 1 := by
  have ho : (tn key).parties = univ := S9_all
  have hrest : ∀ s, (∑ a ∈ univ \ nine.corrupt, (weight nine.point univ a (slotAt s) * (b a).covered g).1) +
      (if s = 0 then 0 else (outputs (tn key) (fun i g' => (b2 i).toCoordinator (((tn key).slots - 1) * g' + s - 1))
        (coverOf (tn key) {} 3 g)).1) = restAt key said b2 s g := fun s => by
    unfold restAt toldAt wt
    congr 1
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Prod.fst_mul, hb a (mem_sdiff.1 ha).2]
  have h7 : (weight nine.point univ seat7 (slotAt s) * (b seat7).covered g).1 =
      wt seat7 s * at7 (1 - restAt key said b2 0 g) (1 - restAt key said b2 1 g) := by
    rw [Prod.fst_mul, hbC _ seat7_C]; rfl
  have h8 : (weight nine.point univ seat8 (slotAt s) * (b seat8).covered g).1 =
      wt seat8 s * at8 (1 - restAt key said b2 0 g) (1 - restAt key said b2 1 g) := by
    rw [Prod.fst_mul, hbC _ seat8_C]; simp only [shows, if_neg (by decide : seat8 ≠ seat7), if_true]; rfl
  unfold RoundLog.read
  rw [hfl, hfl2, ho]
  simp only [Option.elim_some, Option.elim_none, through, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Prod.fst_sum]
  rw [← Finset.sum_sdiff (subset_univ nine.corrupt), nine_C', Finset.sum_pair (by decide), h7, h8]
  have hr := hrest s
  rw [nine_C'] at hr
  obtain ⟨c0, c1⟩ := cramer (1 - restAt key said b2 0 g) (1 - restAt key said b2 1 g)
  interval_cases s
  · rw [← hr] at c0 ⊢; linear_combination c0
  · rw [← hr] at c1 ⊢; linear_combination c1

theorem squared_of (key : KeyInfo) (h : RoundLog nine) (b2 : Party nine → Message nine) (v2 : View nine)
    (hfl : h.rounds[1]? = some (b2, v2)) (hfl2 : h.rounds[2]? = none) (said : Party nine → Response nine)
    (b : Party nine → Message nine) (hb : ∀ i ∉ nine.corrupt, (b i).covered = (said i).body.covered)
    (hbC : ∀ i ∈ nine.corrupt, (b i).covered = shows key said b2 i) : h.SquaresOk (tn key) b := by
  intro g _ s hs
  rw [read_eq key h b2 v2 hfl hfl2 said b hb hbC (show s < 2 from hs) g]
  exact ⟨one_ne_zero, ⟨1, (one_mul 1).symm⟩⟩
end MoulinHelped.Packed.CoordinatorWitness.Pair
