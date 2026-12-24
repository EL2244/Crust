import MoulinHelped.Witness.Controls.RunShowCopyWalkRound
import MoulinHelped.Witness.Controls.RunShowLockAnswer
open Common.Hop MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Ablation.Game
open Classical Finset Function Shared.Games Moulin.Proof Common

theorem stepC_skip (mem : Member) (lock : Bool) (T : Table G3) (δ : Party G3 → ℕ → Pair) (x : Move G3) (w : World G3)
    (s : (U1 G3).σ)
    (h : answerC mem lock Task.plan (copyMode T δ) x (skipW w) =
      (fun y => (y.1, skipW y.2)) <$> answerC mem lock Task.plan (copyMode T δ) x w) :
    stepC mem lock Task.plan (copyMode T δ) x (skipW w, s) =
      (stepC mem lock Task.plan (copyMode T δ) x (w, s)).map fun y => (y.1, skipW y.2.1, y.2.2) := by
  unfold stepC
  dsimp only
  rw [h, StateT.run_map]
  simp only [PMF.monad_map_eq_map, PMF.map_comp]
  rfl

theorem hears_halfC {T : Table G3} {δ : Party G3 → ℕ → Pair} {N n : ℕ} (hn : n < N) (hcalm : CalmC t3 T δ walkR N)
    {D' : Finset (Party G3)} {w : World G3} (hw : HalfC t3 T δ walkR cIdx n D' w) {j : Party G3} (hj : j ∈ t3.parties)
    (hjD : j ∉ D') {f : PreCommit G3 (PrepResult G3)}
    (h : w.hears (cIdx j) (VC t3 T δ walkR n).broadcast ((VC t3 T δ walkR n).priv j) = some (.inr f)) :
    f = Witness.after t3 j (LC t3 T δ walkR (n + 1)) := by
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  obtain ⟨m₀, k₀, hm₀, -, -⟩ := hcalm.fly n hn j hj
  have htake := take_halfC t3 T δ walkR cIdx hn hcalm hw hj hjD hm₀
  simp only [World.hears, ha, bind, Option.bind, pure] at h
  rw [htake] at h
  simp only [Option.some.injEq] at h
  split_ifs at h
  all_goals cases h
  rw [afterC_succ, hm₀]; simp [PartySteps.after_nil]
theorem step_halfC_skip (T : Table G3) (δ : Party G3 → ℕ → Pair) (s : (U1 G3).σ) {N n : ℕ} (hn : n < N)
    (hcalm : CalmC t3 T δ walkR N) {D' : Finset (Party G3)} {w : World G3} (hw : HalfC t3 T δ walkR cIdx n D' w)
    {j : Party G3} (hj : j ∈ t3.parties) (hjD : j ∉ D')
    (h0 : n = 0 → (walkR 0).nonces j = .inl (cIdx j) ∧ ∀ j' i, (walkR 0).nonces j' = .inl i → i < w.runs.length)
    {m : Outgoing G3 (PartyState G3)} {k : Broadcast G3 → (Party G3 → MoulinMajority.Vals) → PreCommit G3 (PrepResult G3)}
    (hf : Witness.after t3 j (LC t3 T δ walkR (n + 1)) = .send m k) (hm : ¬ m.step matches .commit) :
    ∃ w', stepC (memberC false true true) true Task.plan (copyMode T δ)
        (.reply (cIdx j) (VC t3 T δ walkR n).broadcast ((VC t3 T δ walkR n).priv j)) (skipW w, s) =
      PMF.pure (.sent (m.body (ownT T (runAtC t3 T δ walkR (n + 1) j))), skipW w', s) ∧
      HalfC t3 T δ walkR cIdx n (insert j D') w' ∧ w'.runs.length = w.runs.length ∧ w'.committed = w.committed := by
  obtain ⟨w', hst, hH, hl, hp⟩ := step_halfC t3 T δ walkR (memberC false true true) true Task.plan
    (mode' Task.plan (U1 G3) false (·.redraw Task.plan) 0) s cIdx cIdx_inj hn hcalm hw hj hjD h0 hf
  have ha := hw.runs j hj; rw [if_neg hjD] at ha
  have hfl : ∀ f, w.hears (cIdx j) (VC t3 T δ walkR n).broadcast ((VC t3 T δ walkR n).priv j) = some (.inr f) → FirstNoLock f := by
    intro f hh m' k' he
    rw [hears_halfC hn hcalm hw hj hjD hh, hf] at he
    obtain ⟨rfl, rfl⟩ := PartySteps.send.inj he
    exact hm
  refine ⟨w', ?_, hH, hl, hp⟩
  have hst' : stepC (memberC false true true) true Task.plan (copyMode T δ)
      (.reply (cIdx j) (VC t3 T δ walkR n).broadcast ((VC t3 T δ walkR n).priv j)) (w, s) = _ := hst
  rw [stepC_skip _ _ T δ _ w s (answer_skip _ _ T δ w _ _ _ _ ha hfl), hst', PMF.pure_map]
theorem val_round_skip (T : Table G3) (δ : Party G3 → ℕ → Pair)
    (fin : Moulin.Fp → World G3 × (U1 G3).σ → ENNReal) (s : (U1 G3).σ) {N n : ℕ} (hn : n < N)
    (hcalm : CalmC t3 T δ walkR N) {w : World G3} (hw : HalfC t3 T δ walkR cIdx n ∅ w) (hlen : w.runs.length = 3)
    (hfly : ∀ j, ∃ m k, Witness.after t3 j (LC t3 T δ walkR (n + 1)) = .send m k)
    (hnl : ∀ j m k, Witness.after t3 j (LC t3 T δ walkR (n + 1)) = .send m k → ¬ m.step matches .commit) (k : ℕ) :
    ∃ w', HalfC t3 T δ walkR cIdx (n + 1) ∅ w' ∧ w'.runs.length = 3 ∧ w'.committed = w.committed ∧
      Hop.val (stepC (memberC false true true) true Task.plan (copyMode T δ)) fin (walkRounds (k + 1) n (bodies T δ n))
        (skipW w, s) =
      Hop.val (stepC (memberC false true true) true Task.plan (copyMode T δ)) fin (walkRounds k (n + 1)
        (bodies T δ (n + 1))) (skipW w', s) := by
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
  obtain ⟨w1, he1, hw1, hl1, hp1⟩ := step_halfC_skip T δ s hn hcalm hw (hold s1') (notMem_empty _)
    (h0 s1' w hlen) hf1 (hnl _ _ _ hf1)
  obtain ⟨w2, he2, hw2, hl2, hp2⟩ := step_halfC_skip T δ s hn hcalm hw1 (hold s0) (by decide)
    (h0 s0 w1 (hl1.trans hlen)) hf0 (hnl _ _ _ hf0)
  obtain ⟨w3', he3, hw3, hl3, hp3⟩ := step_halfC_skip T δ s hn hcalm hw2 (hold s2) (by decide)
    (h0 s2 w2 (hl2.trans (hl1.trans hlen))) hf2 (hnl _ _ _ hf2)
  have hall : insert s2 (insert s0 (insert s1' (∅ : Finset (Party G3)))) = t3.parties := by
    rw [t3_old]; decide
  refine ⟨w3', HalfC.next ⟨s0, hold s0⟩ (hall ▸ hw3), hl3.trans (hl2.trans (hl1.trans hlen)),
    hp3.trans (hp2.trans hp1), ?_⟩
  have he1' : stepC (memberC false true true) true Task.plan (copyMode T δ)
      (.reply 1 (walkReply n (bodies T δ n)) (walkPriv n (bodies T δ n) s1')) (skipW w, s) = _ := he1
  have he2' : stepC (memberC false true true) true Task.plan (copyMode T δ)
      (.reply 0 (walkReply n (bodies T δ n)) (walkPriv n (bodies T δ n) s0)) (skipW w1, s) = _ := he2
  have he3' : stepC (memberC false true true) true Task.plan (copyMode T δ)
      (.reply 2 (walkReply n (bodies T δ n)) (walkPriv n (bodies T δ n) s2)) (skipW w2, s) = _ := he3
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
end MoulinHelped.Ablation.Game
