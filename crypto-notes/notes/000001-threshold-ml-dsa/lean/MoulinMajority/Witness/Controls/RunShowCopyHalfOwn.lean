import MoulinMajority.Witness.Controls.RunShowCopyHalfDefs
open MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable (t : Task G3) (T : Table G3) (δ : Party G3 → ℕ → Pair) (r : ℕ → Broadcast G3)

theorem afterC_one (hk : t.slots = 0) (j : Party G3) :
    ∃ k, Witness.after t j (LC t T δ r 1) = .send { body := fun o => { deal := fun b => t.plan.entry t j o b } } k := by
  rcases t with _ | ⟨S, key, K, _ | k, w⟩ | _
  all_goals first | exact ⟨_, rfl⟩ | exact absurd hk (Nat.succ_ne_zero _)

theorem runAtC_own_succ (n : ℕ) (j : Party G3) : (runAtC t T δ r (n + 1) j).own =
    (Witness.heard (runAtC t T δ r n j) (VC t T δ r n).broadcast ((VC t T δ r n).priv j) (walkDith δ (runAtC t T δ r n j))).own := by
  simp only [runAtC]; split <;> rfl

theorem runAtC_len (n : ℕ) (j : Party G3) : (runAtC t T δ r n j).transcript.past.length = n := by
  rw [runAtC_dg]; simp [DC, LC_length]

theorem runAtC_own_zero (j : Party G3) : (runAtC t T δ r 0 j).own = (⟨fun _ => none, 0, ∅⟩, 0) := by
  obtain ⟨k, hk⟩ := member_first t j
  simp only [runAtC, hk]; rfl

theorem VC_named (n : ℕ) (j : Party G3) : ((VC t T δ r n).priv j).named = fun _ => none := by
  funext i; simp [VC, honest, formReply, show G3.corrupt = ∅ from rfl]

theorem runAtC_own_one (hk : t.slots = 0) (j : Party G3) : (runAtC t T δ r 1 j).own = (⟨fun _ => none, 0, ∅⟩, 0) := by
  rw [runAtC_own_succ]
  simp only [Witness.heard, runAtC_len, runAtC_own_zero, walkDith, VC_named]
  simp [runAtC_dg, DC, Task.hands_plain hk]

theorem runAtC_own_two (hk : t.slots = 0) (j : Party G3) : (runAtC t T δ r 2 j).own =
    (⟨fun _ => none, ((VC t T δ r 1).priv j).received, ∅⟩, if j ∈ t.rounders ∧ t.attempts ≠ 0 then δ j else 0) := by
  rw [runAtC_own_succ]
  simp only [Witness.heard, runAtC_own_one t T δ r hk, walkDith, runAtC_seat, runAtC_dg]
  simp [DC, LC_length, Task.hands_plain hk]

theorem runAtC_own_more (hk : t.slots = 0) (j : Party G3) : ∀ n, 2 ≤ n → (runAtC t T δ r n j).own = (runAtC t T δ r 2 j).own
  | 0, h => absurd h (by omega)
  | 1, h => absurd h (by omega)
  | 2, _ => rfl
  | n + 3, _ => by
    rw [runAtC_own_succ]
    simp only [Witness.heard, runAtC_len, walkDith]
    rw [runAtC_own_more hk j (n + 2) (by omega), runAtC_own_two t T δ r hk j]
    simp [runAtC_dg, DC, Task.hands_plain hk]

theorem own_ge_twoC (hk : t.slots = 0) {n : ℕ} (hn : 2 ≤ n) (j : Party G3) : ownT T (runAtC t T δ r n j) = ownC t T δ j := by
  have ho := (runAtC_own_more t T δ r hk j n hn).trans (runAtC_own_two t T δ r hk j)
  simp only [ownT, ho, runAtC_seat, ownC, ownOf, dC, show G3.corrupt = ∅ from rfl, notMem_empty, if_false,
    Option.getD_none]
  congr 1
  funext b i
  show (nextBody t (ownC t T δ) (LC t T δ r 1) i).deal b j = _
  obtain ⟨k', hk'⟩ := afterC_one t T δ r hk i
  simp only [nextBody, hk']
  rfl
end MoulinMajority.Ablation.Game
