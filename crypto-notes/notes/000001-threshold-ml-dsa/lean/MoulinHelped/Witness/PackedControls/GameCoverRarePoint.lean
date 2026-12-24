import MoulinHelped.Witness.Packed.Lucky
import MoulinHelped.Witness.PackedControls.GameCoverFacts
import MoulinHelped.Witness.PackedControls.GameCoverSigns
import MoulinHelped.Witness.PackedControls.GameCoverTrue
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover.Rare
open Classical Finset Function Shared.Games Moulin.Proof Common
open Moulin.Engine (nth)
open MoulinHelped.Packed.Ablation.Walk (buildS own₀C buildS_keys saidC)

theorem entry_keys {G : Setup} (t : Task G) (i : Party G) {o o' : PartyState G} (h : o.streams = o'.streams) (b : Bool) (j : Party G) :
    entry t i o b j = entry t i o' b j := by
  unfold entry poly; rw [h]

theorem handed_bad (δ : Party Gc → ℕ → Pair) (T : Table Gc) {p : ℕ} (hp : p < (count tc false).1) :
    (oT bareCopy T δ bad).received false bad p = outputs tc (fun i => entry tc i (own₀C T Kc (dRound δ) i) false bad) p := by
  have ht := tcPack
  obtain ⟨h2, h3⟩ := Find.place_two tc false
  have e1 : (oT bareCopy T δ bad).received false bad p = ((bB tc rc T Kc (dRound δ) 2).2 bad).received false bad p :=
    stageB_handed ht (k := 3) (N := 18) (by omega) (by omega) bad false (by rw [h3]; exact hp)
  have e2 : ((bB tc rc T Kc (dRound δ) 2).2 bad).received false bad p = Walk.dueS (saidC tc bareCopy) (bareGives tc)
      (bB tc rc T Kc (dRound δ) 2).1 (bB tc rc T Kc (dRound δ) 1).2 2 false bad p := by
    have := buildB_due (t := tc) (r := rc) (T := T) (K := Kc) (δ := dRound δ) (n := 1) ht.packed false bad (g := p)
      (by show p < gives tc false 2; unfold gives; rw [if_pos rfl]; exact hp)
    simp only [show (1 + 1 : ℕ) = 2 from rfl, h2, zero_add] at this
    exact this
  rw [e1, e2, dueB_two ht hu_tc false bad, Wit.due_two ht]
  refine congrFun (congrArg (outputs tc) (funext fun i => ?_)) p
  simp only [Find.dealSent, if_neg ht.packed]
  exact entry_keys tc i (buildS_keys tc rc T Kc (dRound δ) 0 (saidC tc bareCopy) (bareGives tc) 18 i) false bad

theorem bad_mem : bad ∈ Gc.corrupt := Finset.mem_singleton_self _
theorem seats_tc : dealtTo tc false = List.finRange Gc.n := by
  show ((univ : Finset (Party Gc)).sort (· ≤ ·)) = _; exact Fin.sort_univ Gc.n
theorem told_mod (i : Party Gc) (g : ℕ) : toldParties tc false i g = toldParties tc false i (g % 5) := by
  have h : openParties tc false g = openParties tc false (g % 5) := by
    unfold openParties; rw [seats_tc, ← List.rotate_mod _ g, List.length_finRange]; rfl
  unfold toldParties; rw [h]

theorem through_one {ι : Type} {x : ι → ℕ} {s : Finset ι} (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) (hs : s.Nonempty)
    (e : ℕ) : through x s (fun _ => (1 : Twin)) e = 1 := by
  have h1 := sum_weight_pow hx h128 (m := 0) (card_pos.2 hs) e
  simp only [pow_zero, mul_one] at h1
  simp only [through, ← sum_smul, h1, one_smul]

theorem point_inj : Set.InjOn Gc.point (univ : Finset (Party Gc)) := fun a _ b _ h => Fin.ext (by simpa [Gc] using h)
theorem point_le (a : Party Gc) : Gc.point a ≤ 128 := by have := a.isLt; simp only [Gc] at this ⊢; omega

theorem told_len (i : Party Gc) (g : ℕ) : (toldParties tc false i g).length ≤ 2 := by
  have hO : (openParties tc false g).length ≤ 2 := by
    unfold openParties; rw [List.length_take]
    exact (min_le_left _ _).trans (by rw [seats_tc, List.length_finRange]; rfl)
  unfold toldParties
  dsimp only
  split_ifs <;> first | exact hO | exact List.length_erase_le.trans hO | (rw [List.length_tail]; omega)
theorem dBad_nonempty (g : ℕ) : ((dealtTo tc false).toFinset.erase bad \ (toldParties tc false bad g).toFinset).Nonempty := by
  have h1 : #((dealtTo tc false).toFinset.erase bad) = 4 := by
    rw [card_erase_of_mem (by rw [seats_tc, List.mem_toFinset]; exact List.mem_finRange _), seats_tc,
      List.toFinset_card_of_nodup (List.nodup_finRange _), List.length_finRange]; rfl
  have h2 : #(toldParties tc false bad g).toFinset ≤ 2 := (List.toFinset_card_le _).trans (told_len bad g)
  have h3 := le_card_sdiff (toldParties tc false bad g).toFinset ((dealtTo tc false).toFinset.erase bad)
  exact card_pos.1 (by omega)

theorem keys_bad (δ : Party Gc → ℕ → Pair) (T : Table Gc) (j : Party Gc) : (oT bareCopy T δ bad).streams j = (1, 1) := by
  rw [show (oT bareCopy T δ bad).streams = (own₀C T Kc (dRound δ) bad).streams from
    buildS_keys tc rc T Kc (dRound δ) 0 (saidC tc bareCopy) (bareGives tc) 18 bad]
  simp [own₀C, bad_mem, Kc]

theorem nth_one {g : ℕ} (hg : g < 2 ^ 21) : nth (1 : Fin (2 ^ 21) → Twin) g = 1 := by
  unfold nth; rw [dif_pos hg]; rfl

theorem bad_point (δ : Party Gc → ℕ → Pair) (T : Table Gc) {p : ℕ} (hp : p < (count tc false).1) (hg : p / width tc < 2 ^ 21) :
    (points tc bad (oT bareCopy T δ bad) false p).1 =
      (outputs tc (fun i => entry tc i (own₀C T Kc (dRound δ) i) false bad) p).1 + (outputs tc (fun _ => (1 : Vals)) p).1 := by
  have hseat : bad ∈ dealtTo tc false := by rw [seats_tc]; exact List.mem_finRange _
  have h11 : p < place tc false 11 := lt_of_lt_of_le hp (by rw [← (Find.place_two tc false).2]; exact place_mono tc false (by omega))
  simp only [points, if_pos hseat, cut, if_pos h11, Pi.add_apply, Prod.fst_add, if_pos hp, handed_bad δ T hp]
  refine congrArg (_ + ·) (congrArg Prod.fst (sum_congr rfl fun j _ => congrArg (_ * ·) ?_))
  show (if j = bad then poly tc bad (oT bareCopy T δ bad) false (Gc.point bad) else
    nth (((oT bareCopy T δ bad).streams j).2 (.point false))) (p / width tc) = 1
  split_ifs with hj
  · unfold poly
    simp only [keys_bad, Prod.fst_one, Pi.one_apply, nth_one hg]
    exact through_one (point_inj.mono (subset_univ _)) (fun a _ => point_le a) (dBad_nonempty _) _
  · simp only [keys_bad, Prod.snd_one, Pi.one_apply, nth_one hg]
end MoulinHelped.Packed.Ablation.Game.Cover.Rare
