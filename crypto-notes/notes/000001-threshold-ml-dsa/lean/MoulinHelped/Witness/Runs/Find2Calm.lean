import Shared.Games.Gadget.SmGadget
import Moulin.Proof.Chain.EndAll
import Moulin.Proof.Signer.Whole.AlgRingRoot
import Moulin.Proof.Signer.Whole.Base
import MoulinHelped.Witness.Runs.CalmOf
import MoulinHelped.Witness.Runs.CorruptLock
import MoulinHelped.Witness.Runs.OwnAt
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

def namedAt (j : Party G) : Party G → Option (PairStreams × PairStreams) := fun i =>
  if i ∈ G.corrupt ∨ (match t with | .keygen _ => true | _ => false) = true ∨ i ∈ t.receivers ∨ j ∈ t.receivers then
    ((V t T δ r 0).priv j).named i else none

theorem runAt_own_oneG (j : Party G) (hk : t.slots = 0 := by first | rfl | assumption) :
    (runAt t T δ r 1 j).own = (⟨namedAt t T δ r j, 0, ∅⟩, 0) := by
  rw [runAt_own_succ]
  simp only [heard, runAt_len, runAt_own_zero, dithAfter, if_true, runAt_seat, runAt_t, Task.hands_plain hk]
  simp only [Prod.mk.injEq]
  refine ⟨?_, by simp⟩
  simp only [show ¬ ((0 : ℕ) = 1) from by omega, if_false]
  rfl

theorem runAt_own_twoG (j : Party G) (hk : t.slots = 0 := by first | rfl | assumption) : (runAt t T δ r 2 j).own =
    (⟨namedAt t T δ r j, ((V t T δ r 1).priv j).received, ∅⟩, if j ∈ t.rounders ∧ t.attempts ≠ 0 then δ t.roundingRow else 0) := by
  rw [runAt_own_succ]
  simp only [heard, runAt_own_oneG t T δ r j hk, dithAfter, runAt_seat, runAt_len, runAt_t, Task.hands_plain hk]
  simp

theorem runAt_own_moreG (j : Party G) (n : ℕ) (hn : 2 ≤ n) (hk : t.slots = 0 := by first | rfl | assumption) :
    (runAt t T δ r n j).own = (runAt t T δ r 2 j).own := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    rw [runAt_own_succ]
    simp only [heard, runAt_len, dithAfter, runAt_t, Task.hands_plain hk, h0, h1, if_false, false_and]
    rw [ih, runAt_own_twoG t T δ r j hk]

theorem own_ge_twoC (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) {n : ℕ} (hn : 2 ≤ n) (j : Party G)
    (hk : t.slots = 0 := by first | rfl | assumption) : ownT T (runAt t T δ r n j) = own' t T δ j := by
  have ho := (runAt_own_moreG t T δ r j n hn hk).trans (runAt_own_twoG t T δ r j hk)
  simp only [ownT, ho, runAt_seat, own', ownOf, dithOf]
  congr 1
  funext i
  by_cases hi : i ∈ G.corrupt
  · obtain ⟨h1, h2⟩ := hT j i hi
    simp [namedAt, V, honest, formReply, hi, h1, h2]; rfl
  · cases t <;> simp [namedAt, V, honest, formReply, hi]
  funext b i
  simp only [V, honest, formReply, nextBody_one t T δ r _ i hk]
  rfl

theorem entry_earlyC (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) {n : ℕ} {i : Party G} {m : Outgoing G (PartyState G)}
    {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)} (hm : after t i (L t T δ r n) = .send m k)
    (hk : t.slots = 0 := by first | rfl | assumption) :
    (m.body (ownT T (runAt t T δ r n i))).entry i = (m.body (own' t T δ i)).entry i := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · obtain ⟨k', hk'⟩ := after_zero t T δ r i; rw [hk'] at hm; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm; rfl
    · obtain ⟨k', hk'⟩ := after_one t T δ r i; rw [hk'] at hm; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm; rfl
  · rw [own_ge_twoC t T δ r hT h i hk]

theorem calm_of_firstC (hT : ∀ j c, c ∈ G.corrupt → T j c = 0 ∧ T c j = 0) (hnew : t.receivers = ∅) {N : ℕ} (κ : Party G → PrepResult G)
    (hd : ∀ j ∈ hon t, after t j (L t T δ r N) = .done (κ j))
    (hmin : ∀ n < N, ∀ j ∈ hon t, ∀ κ', after t j (L t T δ r n) ≠ .done κ') (hk : t.slots = 0 := by first | rfl | assumption) :
    CalmC t T δ r N := by
  have hev : ∀ n i m k, after t i (L t T δ r n) = .send m k → Calm1 (t.parties ∪ t.receivers) m := by
    intro n i m k h
    have := Every.after (every_member t i t.plan) ((L t T δ r n).map fun r => (r, r.list))
    simp only [after] at h; rw [h] at this; exact this.1
  refine ⟨fun n hn j hj => ?_, fun n hn i hi j hj mi ki mj kj hi' hj' => ?_, fun n hn i hi m k hm j => ?_⟩
  · obtain ⟨m, k, h⟩ := after_fly_of t T δ r hn (hd j hj) (hmin n hn j hj)
    have h1 := hev n j m k h
    rw [hnew, union_empty] at h1
    exact ⟨m, k, h, h1.1, h1.2.1⟩
  · have hs := congrArg shape hi'
    have hs' := congrArg shape hj'
    simp only [after, shape_after, same_member t i j t.plan] at hs
    simp only [after, shape_after] at hs'
    rw [hs'] at hs
    simp only [shape, PartySteps.send.injEq] at hs
    exact (congrArg Outgoing.echo hs.1).symm
  · rw [(hev n i m k hm).2.2 _ j i]
    exact entry_earlyC t T δ r hT hm
end MoulinHelped.Witness
