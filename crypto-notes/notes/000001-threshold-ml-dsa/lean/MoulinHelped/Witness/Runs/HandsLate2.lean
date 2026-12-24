import MoulinHelped.Witness.Runs.CalmTop
import MoulinHelped.Witness.Runs.HandsFrom
import MoulinHelped.Witness.Runs.HandsLate
open Moulin.Engine
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {G : Setup} (g : Oracles) (T : Table G) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast G) (Sh : Finset (Party G)) (key : KeyInfo) (ρ : ℕ)

def handOwn (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (s₀ : State G) (j : Party G) : OutputShares :=
  handKeep Sh key ρ (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)) s₀
def handNo (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (j : Party G) : ℕ :=
  (entryAt (.reshare Sh key ρ) T δ r P n j (κ j)).runNo
def handQ₀ (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ) (κ : Party G → PrepResult G) (j : Party G) : PostCommit G (Option ReadyBatch) :=
  handQ Sh key ρ j (handNo T δ r Sh key ρ P n κ j)

theorem lq_zero_hand (S : Finset (Party G)) (own : Party G → OutputShares) (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ)
    (κ : Party G → PrepResult G) (j : Party G) :
    lateAtS g (.reshare Sh key ρ) S own (handQ₀ T δ r Sh key ρ P n κ) 0 j = ([], handQ₀ T δ r Sh key ρ P n κ j) := by
  obtain ⟨f, k, hf, -⟩ := handQ_fly Sh key ρ j (handNo T δ r Sh key ρ P n κ j)
  simp only [lateAtS, handQ₀, hf]; rfl

theorem lhalf_zero_hand (E S : Finset (Party G)) (hSE : S ⊆ E) (P : List (SessionId G × (Party G → OutputShares))) (n : ℕ)
    (κ : Party G → PrepResult G) (s₀ s : State G) (c : ℕ)
    (hs : s.runs = s₀.runs ++ ((E.sort (· ≤ ·)).map (handRun0 T δ r Sh key ρ P n κ s₀))) (hc : s₀.runs.length = c)
    {own : Party G → OutputShares} (hown : ∀ j ∈ S, own j = handOwn T δ r Sh key ρ P n κ s₀ j) :
    LHalfS g (.reshare Sh key ρ) S own (handNo T δ r Sh key ρ P n κ)
      (D (.reshare Sh key ρ) T δ r (n + 1)) (handQ₀ T δ r Sh key ρ P n κ) (numberedS E c) 0 ∅ s := by
  refine ⟨fun j hj => ?_, fun i _ m hm f k hf hie => ?_, fun i _ m hm key' sh h => ?_, fun i _ m hm key' h => ?_⟩
  · have hmem : j ∈ E.sort (· ≤ ·) := (mem_sort _).2 (hSE hj)
    simp only [notMem_empty, if_false, hs, numberedS, ← hc]
    rw [List.getElem?_append_right (by omega), Nat.add_sub_cancel_left, List.getElem?_map, List.getElem?_idxOf hmem]
    simp only [Option.map_some, lrunS, lqS, lq_zero_hand, hown j hj]; rfl
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    obtain ⟨f', k', hf', he⟩ := handQ_fly Sh key ρ i (handNo T δ r Sh key ρ P n κ i)
    simp only [lqS, lq_zero_hand, handQ₀, hf'] at hf; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hf
    rw [he] at hie; simp at hie
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    simp [lq_zero_hand] at h
  · simp only [notMem_empty, if_false, Nat.le_zero] at hm; subst hm
    simp [lq_zero_hand] at h

structure HandLate (g : Oracles) (key : KeyInfo) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2))
    (κ : Party (trio 2) → PrepResult (trio 2)) (w : World (trio 2)) (s : State (trio 2)) : Prop where
  calm : LCalmS g (th key) ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
    (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) 6
  store : ∀ j ∈ (trio 2).members 1, ∃ m ≤ 5, ∃ no sh, Ask.store { key with runNo := no, committee := 1 } sh ∈
    (lateAtS g (th key) ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
      (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) m j).1

theorem lrunS_seat {G : Setup} (g : Oracles) (t : Task G) (S : Finset (Party G)) (own : Party G → OutputShares) (no : Party G → ℕ)
    (D₀ : Transcript G) (q₀ : Party G → PostCommit G (Option ReadyBatch)) :
    ∀ n j, (lrunS g t S own no D₀ q₀ n j).party = j ∧ (lrunS g t S own no D₀ q₀ n j).transcript.task = D₀.task
  | 0, j => by
    simp only [lrunS]
    exact ⟨(settleRunS_fields _ _).1, by rw [(settleRunS_fields _ _).2.1]⟩
  | n + 1, j => by
    simp only [lrunS]
    exact ⟨(settleRunS_fields _ _).1.trans (lrunS_seat g t S own no D₀ q₀ n j).1,
      by rw [(settleRunS_fields _ _).2.1]; rfl⟩

theorem hand_stores_of (hP : Pins) {g : Oracles} {key : KeyInfo} {T : Table (trio 2)} {δ : Row → ℕ → Pair}
    {r : ℕ → Broadcast (trio 2)} {κ : Party (trio 2) → PrepResult (trio 2)} {w : World (trio 2)} {s : State (trio 2)}
    (hδ : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (hl : HandLate g key T δ r κ w s) (w' : World (trio 2)) :
    HandStores g key w' { s with runs := s.runs ++ ((univ.sort (· ≤ ·)).map
      (handRun0 T δ r ((trio 2).members 0) key 1 w.committed (3 - 1) κ s)) } := by
  have hs0 := lhalf_zero_hand g T δ r ((trio 2).members 0) key 1 univ ((trio 2).members 1) (subset_univ _) w.committed 2 κ s
    { s with runs := s.runs ++ ((univ.sort (· ≤ ·)).map (handRun0 T δ r ((trio 2).members 0) key 1 w.committed (3 - 1) κ s)) }
    s.runs.length rfl rfl fun _ _ => rfl
  obtain ⟨ys, s₆, hp, hs₆, -⟩ := late_roundsS g δ (th key) ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
    (handNo T δ r ((trio 2).members 0) key 1 w.committed 2 κ) (D (th key) T δ r (2 + 1))
    (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) T hP hδ (numberedS univ s.runs.length)
    ((numberedS_inj univ _).mono (Finset.coe_subset.2 (subset_univ _))) hl.calm w' false 6 0 _ (by omega) hs0
  refine ⟨ys, (w', (s₆, false)), hp, fun j hj => ⟨?_, ?_⟩⟩
  · obtain ⟨m, hm, no, sh, hst⟩ := hl.store j hj
    exact ⟨no, _, hs₆.recs j hj m (by simp only [notMem_empty, if_false]; omega) _ sh hst⟩
  · have hr := hs₆.runs j hj
    obtain ⟨h1, h2⟩ := lrunS_seat g (th key) ((trio 2).members 1) (handOwn T δ r ((trio 2).members 0) key 1 w.committed 2 κ s)
      (handNo T δ r ((trio 2).members 0) key 1 w.committed 2 κ) (D (th key) T δ r (2 + 1))
      (handQ₀ T δ r ((trio 2).members 0) key 1 w.committed 2 κ) (if j ∈ (∅ : Finset (Party (trio 2))) then 0 + 6 + 1 else 0 + 6) j
    exact ⟨_, List.mem_of_getElem? hr, (trio 2).members 0, h1, h2⟩

theorem hands_values (hP : Pins)
    (hk : ∃ (g : Oracles) (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)) (N : ℕ)
      (κ : Party (trio 2) → PrepResult (trio 2)) (wd : Party (trio 2) → MoulinMajority.Vals) (M : ℕ) (key : KeyInfo),
      KeyEarlyOn 0 T δ r N κ ∧ KeyLateOn g 0 T δ r N κ wd M key)
    (hh : ∀ g key xs w s, KeysAt2 g key xs w s → ∃ (T : Table (trio 2)) (δ : Row → ℕ → Pair) (r : ℕ → Broadcast (trio 2)),
      (∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support) ∧
      (∀ j, (r 0).nonces j = .inl (3 + j.val) ∧ ∀ j' i, (r 0).nonces j' = .inl i → i < 9) ∧
      ∀ κ : Party (trio 2) → PrepResult (trio 2), (∀ j, after (th key) j (L (th key) T δ r 3) = .done (κ j)) →
        HandLate g key T δ r κ w s) : Hands :=
  hands_from hP hk fun g key xs w s hks => by
    obtain ⟨T, δ, r, hδ, hr, hl⟩ := hh g key xs w s hks
    exact ⟨T, δ, r, hδ, hr, fun κ hκ w' => hand_stores_of hP hδ (hl κ hκ) w'⟩

theorem exists_dith : ∃ δ : Row → ℕ → Pair, ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support :=
  ⟨fun row => (PMF.support_nonempty _).some, fun row => (PMF.support_nonempty _).some_mem⟩

theorem KeyEarlyOn.of {G : Setup} (hC : G.corrupt = ∅) {ρ : ℕ} {T : Table G} {δ : Row → ℕ → Pair} {r : ℕ → Broadcast G} {N : ℕ}
    {κ : Party G → PrepResult G} (dith : ∀ row : Row, δ row ∈ (nth <$> each 64 fun _ => dither row).support)
    (long : 1 < N) (done : ∀ j ∈ G.members ρ, after (.keygen ρ) j (L (.keygen ρ) T δ r N) = .done (κ j))
    (first : ∀ n < N, ∀ j ∈ G.members ρ, ∀ κ', after (.keygen ρ) j (L (.keygen ρ) T δ r n) ≠ .done κ')
    (nonce : ∀ j ∈ G.members ρ, (r 0).nonces j = .inl (numbered (Task.keygen ρ : Task G) 0 j) ∧
      ∀ j' i, (r 0).nonces j' = .inl i → i < #(G.members ρ)) : KeyEarlyOn ρ T δ r N κ :=
  ⟨dith, long, calm_of_first (.keygen ρ) T δ r hC rfl κ done first, done, nonce⟩
end MoulinHelped.Witness
