import MoulinHelped.Witness.Controls.RunShowCopyHalfOwn
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common
variable (t : Task G3) (T : Table G3) (δ : Party G3 → ℕ → Pair) (r : ℕ → Broadcast G3)

theorem keys_runAtC (hk : t.slots = 0) (n : ℕ) (j : Party G3) (hn : n ≤ 1) :
    (ownT T (runAtC t T δ r n j)).streams = (ownC t T δ j).streams := by
  have ho : (runAtC t T δ r n j).own = (⟨fun _ => none, 0, ∅⟩, 0) := by
    interval_cases n
    · exact runAtC_own_zero t T δ r j
    · exact runAtC_own_one t T δ r hk j
  funext i
  simp [ownT, ho, runAtC_seat, ownC, ownOf, show G3.corrupt = ∅ from rfl]

theorem sent_eq (hk : t.slots = 0) {n : ℕ} {j : Party G3} {m : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3)}
    (hf : Witness.after t j (LC t T δ r (n + 1)) = .send m k) :
    m.body (ownT T (runAtC t T δ r (n + 1) j)) = nextBody t (ownC t T δ) (LC t T δ r (n + 1)) j := by
  simp only [nextBody, hf]
  rcases Nat.lt_or_ge (n + 1) 2 with h | h
  · obtain rfl : n = 0 := by omega
    obtain ⟨k', hk'⟩ := afterC_one t T δ r hk j
    rw [hk'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
    have hkeys := keys_runAtC t T δ r hk 1 j le_rfl
    have he (o o' : PartyState G3) (ho : o.streams = o'.streams) (b : Bool) (i : Party G3) :
        t.plan.entry t j o b i = t.plan.entry t j o' b i := by
      unfold Plan.entry PartyState.curve; rw [ho]
    show ({ deal := fun b => t.plan.entry t j (ownT T (runAtC t T δ r 1 j)) b } : Message G3) =
      { deal := fun b => t.plan.entry t j (ownC t T δ j) b }
    congr 1; funext b i; exact he _ _ hkeys b i
  · rw [own_ge_twoC t T δ r hk h j]
end MoulinHelped.Ablation.Game
