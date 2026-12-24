import Quantum.Proof.BuiltOwn
import Quantum.Proof.WalkChainRuleCut
import MoulinHelped.Proof.Packed.FindAny
import MoulinHelped.Witness.Runs.ReadyAll
import MoulinHelped.Witness.Runs.Starts
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (t : Task G) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G)

theorem after_zero (j : Party G) : ∃ k, after t j (L t T δ r 0) = .send {} k := ⟨_, rfl⟩

theorem after_one (j : Party G) (hk : t.slots = 0 := by first | rfl | assumption) :
    ∃ k, after t j (L t T δ r 1) = .send { body := fun o => { deal := fun b => t.plan.entry t j o b } } k := by
  obtain ⟨K, hK, hK'⟩ := Find.member_first t j
  obtain ⟨K', e⟩ := hK' (V t T δ r 0).broadcast (V t T δ r 0).broadcast.list
  refine ⟨K', ?_⟩
  have hL : L t T δ r 1 = [(V t T δ r 0).broadcast] := rfl
  simp only [after, hL, hK, List.map_cons, List.map_nil, PartySteps.after_fly_cons, PartySteps.after_nil, e, Find.dealSent, if_pos hk]

theorem nextBody_one (o : Party G → PartyState G) (j : Party G) (hk : t.slots = 0 := by first | rfl | assumption) :
    nextBody t o (L t T δ r 1) j = { deal := fun b => t.plan.entry t j (o j) b } := by
  obtain ⟨k, e⟩ := after_one t T δ r j hk
  simp only [nextBody, e]

theorem runAt_own_succ (n : ℕ) (j : Party G) : (runAt t T δ r (n + 1) j).own =
    (heard (runAt t T δ r n j) (V t T δ r n).broadcast ((V t T δ r n).priv j) (dithAfter δ (runAt t T δ r n j))).own := by
  simp only [runAt]; split <;> rfl

theorem runAt_len (n : ℕ) (j : Party G) : (runAt t T δ r n j).transcript.past.length = n := by
  rw [runAt_dg]; simp [D, L_length]

theorem runAt_t (n : ℕ) (j : Party G) : (runAt t T δ r n j).transcript.task = t := by rw [runAt_dg]; rfl

theorem runAt_own_zero (j : Party G) : (runAt t T δ r 0 j).own = (⟨fun _ => none, 0, ∅⟩, 0) := by
  obtain ⟨k, -, hr⟩ := runAt_zero t T δ r j; rw [hr]; rfl

theorem V_named (hC : G.corrupt = ∅) (n : ℕ) (j : Party G) : ((V t T δ r n).priv j).named = fun _ => none := by
  funext i; simp [V, honest, formReply, hC]

theorem runAt_own_one (hC : G.corrupt = ∅) (j : Party G) (hk : t.slots = 0 := by first | rfl | assumption) :
    (runAt t T δ r 1 j).own = (⟨fun _ => none, 0, ∅⟩, 0) := by
  rw [runAt_own_succ]
  simp only [heard, runAt_len, runAt_own_zero, dithAfter, V_named t T δ r hC, runAt_t, Task.hands_plain hk]
  simp

theorem runAt_own_two (hC : G.corrupt = ∅) (j : Party G) (hk : t.slots = 0 := by first | rfl | assumption) : (runAt t T δ r 2 j).own =
    (⟨fun _ => none, ((V t T δ r 1).priv j).received, ∅⟩, if j ∈ t.rounders ∧ t.attempts ≠ 0 then δ t.roundingRow else 0) := by
  rw [runAt_own_succ]
  simp only [heard, runAt_own_one t T δ r hC j hk, dithAfter, runAt_seat, runAt_len, runAt_t, Task.hands_plain hk]
  simp

theorem runAt_own_more (hC : G.corrupt = ∅) (j : Party G) (n : ℕ) (hn : 2 ≤ n) (hk : t.slots = 0 := by first | rfl | assumption) :
    (runAt t T δ r n j).own = (runAt t T δ r 2 j).own := by
  induction n, hn using Nat.le_induction with
  | base => rfl
  | succ n hn ih =>
    have h0 : n ≠ 0 := by omega
    have h1 : n ≠ 1 := by omega
    rw [runAt_own_succ]
    simp only [heard, runAt_len, dithAfter, runAt_t, Task.hands_plain hk, h0, h1, if_false, false_and]
    rw [ih, runAt_own_two t T δ r hC j hk]

theorem own_ge_two (hC : G.corrupt = ∅) {n : ℕ} (hn : 2 ≤ n) (j : Party G) (hk : t.slots = 0 := by first | rfl | assumption) :
    ownT T (runAt t T δ r n j) = own' t T δ j := by
  have ho := (runAt_own_more t T δ r hC j n hn hk).trans (runAt_own_two t T δ r hC j hk)
  simp only [ownT, ho, runAt_seat, own', ownOf, dithOf, hC, notMem_empty, if_false, Option.getD_none]
  congr 1
  funext b i
  simp only [V, honest, formReply, nextBody_one t T δ r _ i hk]
  rfl

theorem entry_early (hC : G.corrupt = ∅) {n : ℕ} {i : Party G} {m : Outgoing G (PartyState G)} {k : Broadcast G → (Party G → MoulinMajority.Vals) → PreCommit G (PrepResult G)}
    (hm : after t i (L t T δ r n) = .send m k) (hk : t.slots = 0 := by first | rfl | assumption) :
    (m.body (ownT T (runAt t T δ r n i))).entry i = (m.body (own' t T δ i)).entry i := by
  rcases Nat.lt_or_ge n 2 with h | h
  · interval_cases n
    · obtain ⟨k', hk'⟩ := after_zero t T δ r i; rw [hk'] at hm; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm; rfl
    · obtain ⟨k', hk'⟩ := after_one t T δ r i; rw [hk'] at hm; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm; rfl
  · rw [own_ge_two t T δ r hC h i hk]
end MoulinHelped.Witness
