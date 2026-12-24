import MoulinMajority.Proof.ResharingField
import MoulinMajority.Witness.Runs.HandNf
import MoulinMajority.Witness.Runs.HandNfK
import MoulinMajority.Witness.Runs.HandNfW
import MoulinMajority.Witness.Runs.HandsBKeys
open MoulinMajority.ResharingField
noncomputable section
namespace MoulinMajority.Witness
open Classical Finset Function MoulinMajority Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem fit_zero_some {ι : Type} (x : ι → ℕ) (s : Finset ι) (f : ℕ) : ∃ c, fit x s f (fun _ => (0 : Vals)) = some c :=
  fit_of_curve (x := x) (s := s) (c := 0) fun j _ => by simp [curve]

theorem fit_zero_at {ι : Type} (x : ι → ℕ) (s : Finset ι) (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) (f : ℕ) (hf : f + 1 ≤ #s)
    {l : ι → Vals} (hl : ∀ j ∈ s, l j = 0) {c : ℕ → Vals} (h : fit x s f l = some c) : c 0 = 0 :=
  fit_unique (x := x) hx h128 hf h (c' := 0) (fun j hj => by rw [hl j hj]; simp [curve]) 0 (Nat.zero_le _)

theorem fitSum_zero_w (n : ℕ × ℕ) (v : Vals) (hv : skip n v = 0) : ResharingField.fitSum n 0 v = 0 := by
  simp [ResharingField.fitSum, hv, ResharingField.wide_zero]; exact ResharingField.narrow_zero

def sent1 {G : Setup} (t : Task G) (j : Party G) : Outgoing G OutputShares where
  body o := { entry := fun _ => if j ∈ t.parties then o .checkCoin else 0 }
  echo := t.parties
  lists := decide (j ∈ t.parties)

def sent0 {G : Setup} (t : Task G) (j : Party G) : Outgoing G OutputShares where
  body o := { sum := if j ∈ t.parties then cut (2960, 1312) (weightIn t.parties j • heldH t j o + o .pad) else 0 }

theorem trio2_inj (ρ : ℕ) : Set.InjOn (trio 2).point ((trio 2).members ρ : Set (Party (trio 2))) := by
  intro a ha b hb h
  have ha' : a.val / 3 = ρ := by
    have := Finset.mem_coe.1 ha; simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  have hb' : b.val / 3 = ρ := by
    have := Finset.mem_coe.1 hb; simp only [Setup.members, Finset.mem_filter, Finset.mem_univ, true_and] at this; exact this
  have h' : a.val % 3 = b.val % 3 := by simpa [trio] using h
  apply Fin.ext; omega

theorem trio2_le (ρ : ℕ) : ∀ a ∈ (trio 2).members ρ, (trio 2).point a ≤ 128 := by
  intro a _; simp only [trio]; have := Nat.mod_lt a.val (show 3 > 0 by norm_num); omega

theorem nofail_zero' {g : Oracles} {key : KeyInfo} {w : World (trio 2)} {s : State (trio 2)} (δ : Row → ℕ → Pair)
    (κ : Party (trio 2) → PrepResult (trio 2)) (hκ : ∀ j, after (th key) j (L (th key) T₀ δ handReplies 3) = .done (κ j))
    (hv : ((passedAfter w.committed (rid₀ (th key) T₀ δ handReplies)).lookup (rid₀ (th key) T₀ δ handReplies)).getD 0 = 0) :
    HandNoFail g key T₀ δ handReplies κ w s := by
  have hne : (th key).receivers ≠ ∅ := fun h => by
    have : (⟨3, by decide⟩ : Party (trio 2)) ∈ (th key).receivers := by show _ ∈ (trio 2).members 1; decide
    rw [h] at this; exact notMem_empty _ this
  have hκ' : ∀ j, κ j = handKept (th key) := fun j => by
    have := hκ j; rw [after_three_hand (th key) hne T₀ δ handReplies j] at this; exact (PartySteps.done.inj this).symm
  have hown := handOwn_zero (G := trio 2) rfl ((trio 2).members 0) key 1 δ handReplies w.committed κ hκ' hv s
  have h₀ : ∀ j, EveryL Calm1H Served (handQ₀ T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ j) :=
    fun j => everyH_handQ _ _ _ j _
  have hns := not_lateSpread (th key) g univ (handOwn T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s)
    (handQ₀ T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ) h₀
  set own := handOwn T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s with hown_def
  set q₀ := handQ₀ T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ with hq₀_def
  have hown' : ∀ j x, own j x = if j ∈ (trio 2).members 0 ∧ x = Output.key then (s.share (Task.reshare ((trio 2).members 0) key 1) j).getD 0 else 0 := hown
  have hlq : ∀ n j, lqS g (th key) univ own q₀ n j =
      (walkLog g (q₀ j) ((List.range n).map fun m => heardAtS g (th key) univ own q₀ m j)).2 := fun n j => by
    show (lateAtS g (th key) univ own q₀ n j).2 = _; rw [lateAtS_walk]
  have hq : ∀ j, q₀ j = (fun _ => none) <$> resharing (th key) j key 1 (handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ j) :=
    fun j => rfl
  have h1 : ∀ j, ∃ k, lqS g (th key) univ own q₀ 1 j = .send (sent1 (th key) j) k := fun j => by
    rw [hlq, hq]; exact walk_h1 g (th key) key 1 _ j _
  choose k1 hk1 using h1
  have h0 : ∀ j, ∃ k, lqS g (th key) univ own q₀ 0 j = .send (sent0 (th key) j) k := fun j => by
    rw [hlq, hq]; simp only [List.range_zero, List.map_nil, walkLog, resharing, exchange, Functor.map]
    exact ⟨_, rfl⟩
  choose k0 hk0 using h0
  have hl1 : ∀ j, (heardAtS g (th key) univ own q₀ 1 j).2 = 0 := fun j => by
    funext i
    simp only [heardAtS, lateGotS, lateViewS, if_neg (hns 1), hk1]
    rw [if_pos ⟨mem_univ _, hns 1⟩]
    simp [sent1, hown']
  have hf1 : (th key).f + 1 ≤ #((th key).parties) := by show (3 - 1) / 2 + 1 ≤ #((trio 2).members 0); decide
  obtain ⟨c1, hc1⟩ := fit_zero_some (trio 2).point (th key).parties (th key).f
  have hc10 : c1 0 = 0 := fit_zero_at _ _ (trio2_inj 0) (trio2_le 0) _ hf1 (fun _ _ => rfl) hc1
  have hfit1 : ∀ j, fit (trio 2).point (th key).parties (th key).f (heardAtS g (th key) univ own q₀ 1 j).2 = some c1 :=
    fun j => by rw [hl1 j]; exact hc1
  have h2 : ∀ j, ∃ k, lqS g (th key) univ own q₀ 2 j = .send (sent2 (th key) j (ResharingField.wide (c1 0))) k := fun j => by
    rw [hlq, hq]; exact walk_h2 g (th key) key 1 _ j _ _ (hfit1 j)
  choose k2 hk2 using h2
  have hl2 : ∀ j, (heardAtS g (th key) univ own q₀ 2 j).2 = 0 := fun j => by
    funext i
    simp only [heardAtS, lateGotS, lateViewS, if_neg (hns 2), hk2]
    rw [if_pos ⟨mem_univ _, hns 2⟩]
    simp only [sent2, hc10, ResharingField.wide_zero]
    split_ifs
    · refine fitSum_zero_w _ _ ?_
      unfold heldH; split_ifs with ho
      · rw [skip_cat]; funext k; simp [hown']
      · funext k; simp [skip, hown']
    · rfl
  have hfN : (trio 2).f 1 + 1 ≤ #((th key).receivers) := by show (3 - 1) / 2 + 1 ≤ #((trio 2).members 1); decide
  obtain ⟨cx, hcx⟩ := fit_zero_some (trio 2).point (th key).parties (th key).f
  have hcx0 : cx 0 = 0 := fit_zero_at _ _ (trio2_inj 0) (trio2_le 0) _ hf1 (fun _ _ => rfl) hcx
  obtain ⟨cy, hcy⟩ := fit_zero_some (trio 2).point (th key).receivers ((trio 2).f 1)
  have hcy0 : cy 0 = 0 := fit_zero_at _ _ (trio2_inj 1) (trio2_le 1) _ hfN (fun _ _ => rfl) hcy
  have hterm : ∀ x, skip (2944, 1280) ((sent0 (th key) x).body (own x)).sum = 0 := fun x => by
    funext i
    simp only [sent0]
    split_ifs with hx
    · simp [skip, cut, heldH, hx, cat, hown']
    · simp [skip]
  have hskip_sum : ∀ (S : Finset (Party (trio 2))) (f : Party (trio 2) → Vals),
      skip (2944, 1280) (∑ x ∈ S, f x) = ∑ x ∈ S, skip (2944, 1280) (f x) := by
    intro S f; funext i; simp only [skip, Finset.sum_apply]; ext <;> simp [Prod.fst_sum, Prod.snd_sum]
  have hsum : ∀ j, skip (2944, 1280) (heardAtS g (th key) univ own q₀ 0 j).1.sum = 0 := fun j => by
    simp only [heardAtS, lateViewS, honest, formReply, hk0]
    rw [hskip_sum]; simp [hterm]
  refine ⟨fun n hn j => ?_, fun j hj => ?_⟩
  · interval_cases n
    · rw [hk0 j]; intro h; cases h
    · rw [hk1 j]; intro h; cases h
    · rw [hk2 j]; intro h; cases h
  · rw [hlq, hq]
    refine walk_h3 g (th key) key 1 _ j hj _ _ _ (hfit1 j) (by rw [hl2 j]; exact hcx) (by rw [hl2 j]; exact hcy) ?_
    rw [hcx0, hcy0, hc10, ResharingField.wide_zero, sub_zero, fitSum_zero_w _ _ (hsum j)]
end MoulinMajority.Witness
