import Ml87.Glaze.Joined.Proof.Runs.Complete
import Ml87.Glaze.Joined.Statement.Runs
-- A copy of `Glaze.Joined.Proof.Runs.Controls` at the constants of ML-DSA-87.
/-! # Controls on the argument -/
noncomputable section
namespace Glaze.Game.Joined
open Function Classical
open Finset hiding image
open Joined.Relation

theorem twoLeavesShow : TwoLeavesShow := fun _ _ _ _ _ _ hp k hk k' hk' x hx x' hx' => by
  rw [(page_on hp).leaf k hk, (page_on hp).leaf k' hk', hx, hx']
  exact funext fun _ => sub_sub_sub_cancel_right ..

theorem slack_ne : ∀ L ∈ lines, ((bitWeight (2 * L.slack) 0 : ℤ) : Score) ≠ 0 := by decide +kernel
/-- The laws other than the score and the law on bit 182 do not read this bit. -/
theorem value_congr (L : Line) (t : Spoken) (o : Score) {v v' β β' : ℕ → Score} (hv : ∀ n < 833, n ≠ 785 → v' n = v n) (hβ : ∀ i < 215, i ≠ 182 → β' i = β i) (l : Law)
    (nb : l ≠ .bit 182) (ns : l ≠ .score) : Relation.value L { t with shown.o := o } v' β' l = Relation.value L t v β l := by
  have E (a n : ℕ) (h : a + n ≤ 785 := by norm_num) : ∀ i : Fin n, v' (a + i) = v (a + i) := fun i => hv _ (by omega) (by omega)
  have R (first n : ℕ) (x : ℤ) (h : first + n ≤ 182 := by norm_num) : weigh β' first n x = weigh β first n x :=
    sum_congr rfl fun i hi => by have := mem_range.1 hi; rw [hβ _ (by omega) (by omega)]
  have S (n : ℕ) (f f' : ℕ → Score) (h : ∀ i < n, f i = f' i) : ∑ i ∈ range n, f i = ∑ i ∈ range n, f' i := sum_congr rfl fun i hi => h i (mem_range.1 hi)
  have T : turned v' t.shown.O = turned v t.shown.O := funext fun i => by simp only [turned, E 272 257]
  have V (n : ℕ) (h : n < 785 := by omega) : v' n = v n := hv n (by omega) (by omega)
  have H (i : ℕ) (h : i < 182 := by omega) : β' i = β i := hβ i (by omega) (by omega)
  rcases l with i | _ | _ | _ | _ | _ | (_ | _) | _ | _ | j | _ | _ | _ | _ | j | j | j <;> simp only [Relation.value]
  · rw [hv _ (by omega) fun e => nb (congrArg Law.bit (Fin.ext (by show i.val = 182; omega)))]
  · simp only [E 272 257, R 0 17]
  · rw [S 63 _ _ fun i _ => H (17 + i)]
  · rw [S 32 _ _ fun i _ => H (17 + (31 + i)), V 270]
  · rw [S 31 _ _ fun i _ => congrArg _ (H (17 + i)), V 270, V 271]
  · rw [S 32 _ _ fun i _ => congrArg _ (H (17 + (31 + i))), V 134, V 270]
  · rw [S 63 _ _ fun i _ => congrArg _ (H (17 + i)), V 133, R 80 13]
  · rw [S 63 _ _ fun i _ => congrArg _ (H (17 + i)), V 133, R 93 13]
  · simp only [fun j : Fin 128 => V j, V 132, R 106 17]
  · rw [V 132, R 106 17, R 123 17]
  · rw [T, E 136 128]
  · rw [T, V 268]
  · rw [S 128 _ _ fun i _ => congrArg₂ _ (V i) (V (136 + i)), V 132, V 268, V 269, R 162 20]
  · rw [V 269, R 140 22]
  · exact absurd rfl ns
  · simp only [E 529 4, E 264 4]
  · simp only [E 128 4, fun j : Fin 128 => V j]
  · simp only [E 533 70, E 272 257]
theorem freeMask : FreeMask := fun L hL t w h o => by
  let d : Score := (t.bits (Fin.ofNat _ 182)).toNat
  have unit : (bitWeight (2 * L.slack) 0 : ℤ) * (1 - 2 * d) ≠ 0 := mul_ne_zero (slack_ne L hL) (by
    unfold d; cases t.bits (Fin.ofNat _ 182) <;> decide)
  refine ⟨w (spot 785) + (o - t.shown.o) / ((bitWeight (2 * L.slack) 0 : ℤ) * (1 - 2 * d)), fun l nb => ?_⟩
  generalize hu : w (spot 785) + _ = u
  have hv (n) (lt : n < 833) (ne : n ≠ 785) : update w (spot 785) u (spot n) = w (spot n) :=
    update_of_ne (fun e => ne (by rw [← number_spot lt, e, number_spot (by norm_num)])) ..
  have hβ (i) (lt : i < 215) (ne : i ≠ 182) : readBit { t with shown.o := o } (fun n => update w (spot 785) u (spot n)) i = readBit t (fun n => w (spot n)) i := by
    simp only [readBit, hv (603 + i) (by omega) (by omega)]
  have old := (eval_form ..).symm.trans (h l)
  rw [eval_form]
  by_cases ns : l = .score
  swap
  · exact (value_congr L t o hv hβ l nb ns).trans old
  subst ns
  have top : readBit { t with shown.o := o } (fun n => update w (spot 785) u (spot n)) (182 + 0) = readBit t (fun n => w (spot n)) (182 + 0) + (1 - 2 * d) * (u - w (spot 785)) := by
    show d + (1 - 2 * d) * update w (spot 785) u (spot 785) = d + (1 - 2 * d) * w (spot 785) + _
    rw [update_self]; ring
  have rest : ∑ k ∈ range 32, ((bitWeight (2 * L.slack) (k + 1) : ℤ) : Score) * readBit { t with shown.o := o } (fun n => update w (spot 785) u (spot n)) (182 + (k + 1)) =
      ∑ k ∈ range 32, ((bitWeight (2 * L.slack) (k + 1) : ℤ) : Score) * readBit t (fun n => w (spot n)) (182 + (k + 1)) :=
    sum_congr rfl fun i hi => by rw [hβ _ (by have := mem_range.1 hi; omega) (by omega)]
  have key : (bitWeight (2 * L.slack) 0 : ℤ) * (1 - 2 * d) * (u - w (spot 785)) = o - t.shown.o := by rw [← hu, add_sub_cancel_left, mul_div_cancel₀ _ unit]
  simp only [Relation.value, weigh] at old ⊢
  rw [sum_range_succ'] at old ⊢
  rw [hv 133 (by norm_num) (by norm_num), hv 269 (by norm_num) (by norm_num), hv _ (by omega) (by omega), top, rest]
  linear_combination old - key

end Glaze.Game.Joined
