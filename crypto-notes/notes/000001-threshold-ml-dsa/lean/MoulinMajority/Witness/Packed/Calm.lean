import MoulinMajority.Proof.Packed.FlowAll
import MoulinMajority.Witness.Packed.True
import MoulinMajority.Witness.Packed.View
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {rH : ℕ → Broadcast G} {T : Table G} {δ : Row → ℕ → Pair}

theorem runK_own_succ (Vw : ℕ → View G) (n : ℕ) (j : Party G) : (runK t T δ Vw (n + 1) j).own =
    (heard (runK t T δ Vw n j) (Vw n).broadcast ((Vw n).priv j) (dithAfter δ (runK t T δ Vw n j))).own := by
  simp only [runK]; split <;> rfl

theorem runK_named (n : ℕ) (j : Party G) : (runK t T δ (viewK t rH T (dithOf t δ)) n j).own.1.named = fun _ => none := by
  induction n with
  | zero => simp only [runK]; split <;> rfl
  | succ n ih =>
    rw [runK_own_succ]; simp only [heard]
    split_ifs
    · funext i; simp [viewK]
    · exact ih

theorem build_other (n m : ℕ) (hm : n < m) : (build t rH T (dithOf t δ) n).1 m = rH m := by
  induction n with
  | zero => rfl
  | succ n ih => rw [build_fst_succ t rH T _ n m (by omega), ih (by omega)]

theorem runK_handed (ht : Ok t) {n : ℕ} (hn : n ≤ 17) (hg : Goes t (γOf t rH T (dithOf t δ)) (n - 1)) (j : Party G) :
    (runK t T δ (viewK t rH T (dithOf t δ)) n j).own.1.received = ((build t rH T (dithOf t δ) n).2 j).received := by
  induction n with
  | zero => simp only [runK]; split <;> rfl
  | succ n ih =>
    have e1 : (runK t T δ (viewK t rH T (dithOf t δ)) (n + 1) j).own.1.received =
        t.receives n (runK t T δ (viewK t rH T (dithOf t δ)) n j).own.1.received
          ((viewK t rH T (dithOf t δ) n).priv j).received := by
      rw [runK_own_succ]
      have hd := runK_dg t T δ (viewK t rH T (dithOf t δ)) n j
      have hl : (runK t T δ (viewK t rH T (dithOf t δ)) n j).transcript.past.length = n := by
        rw [hd]; simp [DK, LK_length]
      show (runK t T δ (viewK t rH T (dithOf t δ)) n j).transcript.task.receives _ _ _ = _
      rw [hl, hd]; rfl
    rw [e1, ih (by omega) (hg.mono (by omega))]
    show _ = t.receives (n + 1 - 1) _ _
    rw [Nat.add_sub_cancel]
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · rw [Task.hands_zero, Task.hands_zero]
    · have hd : ∀ b, due t (γOf t rH T (dithOf t δ)) (oOf t rH T (dithOf t δ)) (n + 1) b j =
          due t (build t rH T (dithOf t δ) (n + 1)).1 (build t rH T (dithOf t δ) n).2 (n + 1) b j := fun b =>
        (due_stage ht causal (by omega) hn (by simpa using hg) b j).trans (by rw [Nat.add_sub_cancel])
      show t.receives n _ ((viewK t rH T (dithOf t δ) n).priv j).received = t.receives n _ (fun b i => if i = j then
        due t (build t rH T (dithOf t δ) (n + 1)).1 (build t rH T (dithOf t δ) n).2 (n + 1) b j else 0)
      simp only [viewK, hd]

theorem runK_dith {n : ℕ} (hn : 2 ≤ n) (j : Party G) :
    (runK t T δ (viewK t rH T (dithOf t δ)) n j).own.2 = dithOf t δ j := by
  induction n, hn using Nat.le_induction with
  | base =>
    have h1 : (runK t T δ (viewK t rH T (dithOf t δ)) 1 j).own.2 = 0 := by
      rw [runK_own_succ]; simp only [heard, dithAfter, runK_dg, DK, List.length_reverse, LK_length]
      rw [if_neg (by omega)]; simp only [runK]; split <;> rfl
    rw [runK_own_succ]
    simp only [heard, dithAfter, runK_dg, DK, List.length_reverse, LK_length, runK_seat, dithOf, true_and, h1]
  | succ n hn ih =>
    rw [runK_own_succ]; simp only [heard, dithAfter, runK_dg, DK, List.length_reverse, LK_length]
    rw [if_neg (by omega), ih]

theorem ownT_keys {n : ℕ} {j : Party G} (hj : j ∉ G.corrupt) :
    (ownT T (runK t T δ (viewK t rH T (dithOf t δ)) n j)).streams = (own₀ T (dithOf t δ) j).streams := by
  funext i
  simp only [ownT, runK_named, Option.getD_none, runK_seat, own₀, honestT]
  by_cases hi : i ∈ G.corrupt
  · simp [hi, hj]; rfl
  · simp [hi, hj]
end MoulinMajority.Packed.Wit
