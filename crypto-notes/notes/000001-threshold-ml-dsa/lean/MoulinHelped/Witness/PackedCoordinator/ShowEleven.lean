import MoulinHelped.Witness.PackedCoordinator.ShowBuildTwo
open Common MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {T : Table G} {δ : Party G → ℕ → Pair} {i : Party G} {Δ : Vals}

theorem read_moved (h : RoundLog G) (b : Party G → Message G) (hi : i ∈ t.parties) (n j s : ℕ) :
    h.read t n (fun a => if a = i then { b a with covered := (b a).covered + Δ } else b a) j s =
      h.read t n b j s + (MoulinMajority.weight G.point t.parties i (slotAt s)).1 * (Δ j).1 := by
  simp only [RoundLog.read]
  have e : through G.point t.parties (fun a => ((if a = i then { b a with covered := (b a).covered + Δ } else b a) : Message G).covered)
      (slotAt s) = through G.point t.parties (fun a => (b a).covered) (slotAt s) + MoulinMajority.weight G.point t.parties i (slotAt s) • Δ := by
    simp only [through]
    rw [← Finset.add_sum_erase _ _ hi, ← Finset.add_sum_erase _ _ hi, if_pos rfl]
    have hrest : ∑ x ∈ t.parties.erase i, MoulinMajority.weight G.point t.parties x (slotAt s) •
        ((if x = i then { b x with covered := (b x).covered + Δ } else b x) : Message G).covered =
        ∑ x ∈ t.parties.erase i, MoulinMajority.weight G.point t.parties x (slotAt s) • (b x).covered :=
      Finset.sum_congr rfl fun x hx => by rw [if_neg (Finset.ne_of_mem_erase hx)]
    rw [hrest, smul_add]
    abel
  rw [e]
  simp only [Pi.add_apply, Pi.smul_apply, Prod.fst_add, smul_eq_mul, Prod.fst_mul]
  ring

theorem word_moved (hi : i ∈ t.parties) (x : ℕ) :
    ((γM t r T δ i Δ 11).word x).1 = ((Wit.γOf t r T δ 11).word x).1 +
      (MoulinMajority.weight G.point t.parties i (slotAt (x % t.slots))).1 * (Δ (x / t.slots)).1 := by
  have hγ : Wit.γOf t r T δ 11 = Wit.replyOf t r (Wit.build t r T δ 10).1 (Wit.build t r T δ 10).2 11 := by
    rw [Wit.γOf, Wit.build_fst_le t r T δ le_rfl (show 11 ≤ 17 by omega), Wit.build_fst_new]
  rw [γM_fin (by omega) (by omega), hγ, show 11 - 1 = 10 from rfl, buildM_low 10 le_rfl]
  simp only [replyM, Wit.replyOf, if_true, pastM_eq, RoundLog.clear, ofP]
  have hs : saidM t (Wit.build t r T δ 10).1 (Wit.build t r T δ 10).2 i 11 Δ 11 = fun a => if a = i then
      { said t (Wit.build t r T δ 10).1 (Wit.build t r T δ 10).2 11 a with
        covered := (said t (Wit.build t r T δ 10).1 (Wit.build t r T δ 10).2 11 a).covered + Δ }
      else said t (Wit.build t r T δ 10).1 (Wit.build t r T δ 10).2 11 a := by
    funext a; simp only [saidM, true_and]
  rw [hs, read_moved _ _ hi]
end MoulinHelped.Packed.CoordinatorWitness.Show
