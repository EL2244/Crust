import MoulinMajority.Witness.PackedControls.GameCoverRead3
import MoulinMajority.Witness.PackedControls.GameCoverSigns
open Moulin
noncomputable section
namespace MoulinMajority.Packed.Ablation.Game.Cover
open Classical Finset Function Polynomial Moulin.Proof
open MoulinMajority.Packed.Ablation.Walk (saidC)

theorem rootOf_eq' (a : Fp[X]) (ha : a.natDegree ≤ 2) (hc : a.eval (xs bad) ≠ 0) (sq : Party Gc → Fp)
    (hsq : ∀ j, j ≠ bad → sq j = a.eval (xs j) ^ 2) : rootOf sq (a.eval (xs bad)) = a := by
  have h : ∃ p : Fp[X], p.natDegree ≤ 2 ∧ (∀ j, j ≠ bad → p.eval (xs j) ^ 2 = sq j) ∧ p.eval (xs bad) = a.eval (xs bad) :=
    ⟨a, ha, fun j hj => (hsq j hj).symm, rfl⟩
  rw [rootOf, dif_pos h]
  obtain ⟨hd, hs, hb⟩ := Classical.choose_spec h
  refine roots 2 _ _ (univ.image xs) (xs bad) hd ha ?_ (fun x hx => ?_) hb (by rw [hb]; exact hc)
  · rw [card_image_of_injective _ xs_inj, card_univ, Fintype.card_fin]; simp [Gc]
  · obtain ⟨j, -, rfl⟩ := mem_image.1 hx
    rw [eval_pow, eval_pow]
    by_cases hj : j = bad
    · subst hj; rw [hb]
    · rw [hs j hj, hsq j hj]

theorem read_a' {γ : ℕ → Broadcast Gc} {o : Party Gc → PartyState Gc} {N : ℕ} (T : TrueUpTo tc γ o N) (hN : 2 ≤ N) {e s : ℕ}
    (he : e < Packed.roots tc) (hs : s < tc.slots) (h0 : (pointsOf tc o false bad (rest tc false + e)).1 ≠ 0) (sq : Party Gc → Fp)
    (hsq : ∀ j, j ≠ bad → sq j = (pointsOf tc o false j (rest tc false + e)).1 ^ 2) :
    (rootOf sq (pointsOf tc o false bad (rest tc false + e)).1).eval ((slotAt s : ℕ) : Fp) =
      aAt tc (values tc (pointsOf tc o)) e s := by
  have e1 : rootOf sq (pointsOf tc o false bad (rest tc false + e)).1 =
      rootOf (fun j => (pointsOf tc o false j (rest tc false + e)).1 ^ 2) (pointsOf tc o false bad (rest tc false + e)).1 := by
    have ht := tcPack
    have hx : rest tc false + e < place tc false (N + 1) := by
      have lt : rest tc false + e < top tc false := by
        rw [top_false, start_11]; unfold Packed.roots at he; omega
      have h3 : rest tc false + e < place tc false 3 := by rw [place_three]; unfold top at lt; simp at lt; omega
      exact h3.trans_le (place_mono tc false (by omega))
    obtain ⟨φ, ⟨c, hc⟩, hφ⟩ := Tru.place_deg ht T hN false hx
    have hall : ∀ j : Party Gc, j ∈ holders tc false := fun j => Tru.mem_seats.2 (by simp [tc, Task.parties, Gc_on_zero])
    have hp : ∀ j : Party Gc, (pointsOf tc o false j (rest tc false + e)).1 = (poly2 fun m => (c m).1).eval (xs j) := fun j => by
      rw [hφ j (hall j), hc, curve_fst, tc_d, poly2_eval]; rfl
    have h0' : (poly2 fun m => (c m).1).eval (xs bad) ≠ 0 := by rw [← hp bad]; exact h0
    rw [hp bad, rootOf_eq' _ (poly2_natDegree _) h0' sq fun j hj => by rw [hsq j hj, hp j],
      rootOf_eq' _ (poly2_natDegree _) h0' _ fun j _ => by rw [hp j]]
  rw [e1]
  exact read_a T hN he hs h0

theorem delta_true {γ : ℕ → Broadcast Gc} {o : Party Gc → PartyState Gc} {N : ℕ} (T : TrueUpTo tc γ o N) (hN : 3 ≤ N) (S : Shaped tc γ)
    {e s : ℕ} (he : e < Packed.roots tc) (hs : s < tc.slots) :
    deltaAt tc (values tc (pointsOf tc o)) e s =
      (sqrtLow (aAt tc (values tc (pointsOf tc o)) e s * aAt tc (values tc (pointsOf tc o)) e s))⁻¹ := by
  have ht := tcPack
  unfold deltaAt
  rw [Tru.given_plain ht T (n := 3) (g := Packed.roots tc + e) le_rfl hN (by simp [gives]; omega) hs]
  unfold Tru.putAt
  simp only [Bool.false_eq_true, if_false]
  rw [if_neg (by omega), Nat.add_sub_cancel_left]
  have hx : (showsAt tc (γ 3) 3)[e]? = some ⟨[(plainValue tc e, plainValue tc e)], 0, 0⟩ := by
    rw [showsAt_three]; simp [List.getElem?_range he]
  have hcov : width tc * (mixing tc + tied tc) ≤ coverOf tc (γ 3) 3 e := by unfold coverOf ahead; simp
  rw [Tru.read_show ht T (by omega) S (by simp) (.inr rfl) (by omega) hs hx, Tru.tie_zero ht _ s hcov, sub_zero]
  simp [onPoints, aAt, read]

theorem signsRead_true {γ : ℕ → Broadcast Gc} {o : Party Gc → PartyState Gc} (T : TrueUpTo tc γ o 17) (S : Shaped tc γ)
    (hb : ℕ → Party Gc → Message Gc) (hb3 : ∀ j, j ≠ bad → hb 3 j = saidC tc bareCopy γ o 3 j)
    (h0 : ∀ e < Packed.roots tc, (pointsOf tc o false bad (rest tc false + e)).1 ≠ 0) {n : ℕ} (hn : n < 62716 * tc.attempts) :
    signsRead hb (o bad) n = signsOf tc (values tc (pointsOf tc o)) n := by
  obtain ⟨he, hs, -⟩ := (Prog.placed Gc tc tcPack (sizes Gc tc tcPack)).1 n hn
  have hx := read_a' T (by omega) he hs (h0 _ he) (fun j => ((hb 3 j).covered (aOf tc n)).1) fun j hj => by
    rw [hb3 j hj, shown3 (by simp [tc, Task.parties, Gc_on_zero]) he]
    simp [onPoints, eval, pointsOf, plainValue, cell, pow_two]
  unfold signsRead signsOf signAt
  dsimp only
  rw [show (points tc bad (o bad) false (rest tc false + aOf tc n)).1 = (pointsOf tc o false bad (rest tc false + aOf tc n)).1
    from rfl, hx, delta_true T (by omega) S he hs]
end MoulinMajority.Packed.Ablation.Game.Cover
