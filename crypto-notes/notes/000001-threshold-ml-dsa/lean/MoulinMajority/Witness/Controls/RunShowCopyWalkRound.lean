import MoulinMajority.Witness.Controls.RunShowCopyHalfSent
import MoulinMajority.Witness.Controls.RunShowCopyHalfStep
import MoulinMajority.Witness.Controls.RunShowCopyWalkStart
open Common.Hop MoulinMajority.Witness
noncomputable section
namespace MoulinMajority.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem HalfC.next {t : Task G3} {T : Table G3} {δ : Party G3 → ℕ → Pair} {r : ℕ → Broadcast G3} {c : Party G3 → ℕ} {n : ℕ}
    {w : World G3} (hne : t.parties.Nonempty) (h : HalfC t T δ r c n t.parties w) : HalfC t T δ r c (n + 1) ∅ w :=
  ⟨fun j hj => by simpa [hj] using h.runs j hj, h.only, h.named, fun _ => h.table (.inr hne),
    fun hn => absurd (.inl (by omega)) hn, fun i hi m hm => h.tags i hi m (by simpa [hi] using hm)⟩

abbrev bodies (T : Table G3) (δ : Party G3 → ℕ → Pair) (n : ℕ) : Party G3 → Message G3 :=
  nextBody t3 (ownC t3 T δ) (LC t3 T δ walkR n)

theorem val_round (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair)
    (fin : Moulin.Fp → World G3 × (U1 G3).σ → ENNReal) (s : (U1 G3).σ) {N n : ℕ} (hn : n < N)
    (hcalm : CalmC t3 T δ walkR N) {w : World G3} (hw : HalfC t3 T δ walkR cIdx n ∅ w) (hlen : w.runs.length = 3)
    (hfly : ∀ j, ∃ m k, Witness.after t3 j (LC t3 T δ walkR (n + 1)) = .send m k) (k : ℕ) :
    ∃ w', HalfC t3 T δ walkR cIdx (n + 1) ∅ w' ∧ w'.runs.length = 3 ∧ w'.committed = w.committed ∧
      Hop.val (stepC mem lock Task.plan (copyMode T δ)) fin (walkRounds (k + 1) n (bodies T δ n)) (w, s) =
      Hop.val (stepC mem lock Task.plan (copyMode T δ)) fin (walkRounds k (n + 1) (bodies T δ (n + 1))) (w', s) := by
  have hold (j : Party G3) : j ∈ t3.parties := by simp [t3_old]
  have h0 (j : Party G3) (w₀ : World G3) (hl : w₀.runs.length = 3) : n = 0 → (walkR 0).nonces j = .inl (cIdx j) ∧
      ∀ j' i, (walkR 0).nonces j' = .inl i → i < w₀.runs.length := by
    intro _
    refine ⟨by simp [walkR, cIdx], fun j' i h => ?_⟩
    simp only [walkR, if_true, Sum.inl.injEq] at h
    rw [hl, ← h]; exact j'.2
  obtain ⟨m1, k1, hf1⟩ := hfly s1'
  obtain ⟨m0, k0, hf0⟩ := hfly s0
  obtain ⟨m2, k2, hf2⟩ := hfly s2
  obtain ⟨w1, he1, hw1, hl1, hp1⟩ := step_halfC t3 T δ walkR mem lock Task.plan
    (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) s cIdx cIdx_inj hn hcalm hw (hold s1') (notMem_empty _)
    (h0 s1' w hlen) hf1
  obtain ⟨w2, he2, hw2, hl2, hp2⟩ := step_halfC t3 T δ walkR mem lock Task.plan
    (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) s cIdx cIdx_inj hn hcalm hw1 (hold s0) (by decide)
    (h0 s0 w1 (hl1.trans hlen)) hf0
  obtain ⟨w3', he3, hw3, hl3, hp3⟩ := step_halfC t3 T δ walkR mem lock Task.plan
    (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) s cIdx cIdx_inj hn hcalm hw2 (hold s2) (by decide)
    (h0 s2 w2 (hl2.trans (hl1.trans hlen))) hf2
  have hall : insert s2 (insert s0 (insert s1' (∅ : Finset (Party G3)))) = t3.parties := by
    rw [t3_old]; decide
  refine ⟨w3', HalfC.next ⟨s0, hold s0⟩ (hall ▸ hw3), hl3.trans (hl2.trans (hl1.trans hlen)),
    hp3.trans (hp2.trans hp1), ?_⟩
  have he1' : stepC mem lock Task.plan (copyMode T δ) (.reply 1 (walkReply n (bodies T δ n)) (walkPriv n (bodies T δ n) s1'))
      (w, s) = _ := he1
  have he2' : stepC mem lock Task.plan (copyMode T δ) (.reply 0 (walkReply n (bodies T δ n)) (walkPriv n (bodies T δ n) s0))
      (w1, s) = _ := he2
  have he3' : stepC mem lock Task.plan (copyMode T δ) (.reply 2 (walkReply n (bodies T δ n)) (walkPriv n (bodies T δ n) s2))
      (w2, s) = _ := he3
  simp only [walkRounds]
  rw [val_ask, he1', avg_pmf_pure]
  dsimp only
  rw [val_ask, he2', avg_pmf_pure]
  dsimp only
  rw [val_ask, he3', avg_pmf_pure]
  dsimp only
  congr 2
  funext j
  rcases seat3_cases j with rfl | rfl | rfl
  · exact sent_eq t3 T δ walkR rfl hf0
  · exact sent_eq t3 T δ walkR rfl hf1
  · exact sent_eq t3 T δ walkR rfl hf2
end MoulinMajority.Ablation.Game
