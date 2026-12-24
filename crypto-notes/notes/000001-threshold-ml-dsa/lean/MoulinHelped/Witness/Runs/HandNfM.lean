import MoulinHelped.Proof.Fast.AlgTag
import MoulinHelped.Witness.Runs.HandNf
import MoulinHelped.Witness.Runs.HandNfK
import MoulinHelped.Witness.Runs.HandNfW
import MoulinHelped.Witness.Runs.HandsBKeys
open MoulinMajority
noncomputable section
namespace MoulinHelped.Witness
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
open Moulin.Proof.Box (Ora X)

theorem fit_zero_some {ι : Type} (x : ι → ℕ) (s : Finset ι) (f : ℕ) : ∃ c, fit x s f (fun _ => (0 : Vals)) = some c :=
  fit_of_curve (x := x) (s := s) (c := 0) fun j _ => by simp [curve]

theorem fit_zero_at {ι : Type} (x : ι → ℕ) (s : Finset ι) (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) (f : ℕ) (hf : f + 1 ≤ #s)
    {l : ι → Vals} (hl : ∀ j ∈ s, l j = 0) {c : ℕ → Vals} (h : fit x s f l = some c) : c 0 = 0 :=
  fit_unique (x := x) hx h128 hf h (c' := 0) (fun j hj => by rw [hl j hj]; simp [curve]) 0 (Nat.zero_le _)

theorem fit_const_at {ι : Type} (x : ι → ℕ) (s : Finset ι) (hx : Set.InjOn x s) (h128 : ∀ a ∈ s, x a ≤ 128) (f : ℕ)
    (hf : f + 1 ≤ #s) {l : ι → Vals} {v : Vals} (hl : ∀ j ∈ s, l j = v) : ∃ c, fit x s f l = some c ∧ c 0 = v := by
  obtain ⟨c0, hc0⟩ := Deg.const f v
  have hcurve : ∀ j ∈ s, l j = curve f c0 (x j) := fun j hj => (hl j hj).trans (hc0 _)
  obtain ⟨c, hc⟩ := fit_of_curve (x := x) (s := s) hcurve
  refine ⟨c, hc, (fit_unique (x := x) hx h128 hf hc hcurve 0 (Nat.zero_le _)).trans ?_⟩
  have e : v = curve f c0 0 := hc0 0
  rw [e]; simp [curve, sum_range_succ']

def sent0 {G : Setup} (t : Task G) (ρ : ℕ) (j : Party G) : Outgoing G OutputShares where
  body o := { sum := (if j ∈ t.parties then cut (5912, 2608) (weightIn t.parties j • o .key + o .pad)
    else cat (5912, 2608) 0 (cut (16, 32) (weightIn ((t.receivers.sort (· ≤ ·)).take (2 * G.f ρ + 1)).toFinset j • triples o + o .pad))) }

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

theorem weighedBy_zero (y : ℕ → Check.Kp × Kq) : combineBy 0 y = 0 := by
  simp [combineBy]

theorem zero_rounds_gen {G : Setup} (g : Oracles) (Sh : Finset (Party G)) (key : KeyInfo) (ρ : ℕ) (own : Party G → OutputShares)
    (no : Party G → ℕ) (q₀ : Party G → PostCommit G (Option ReadyBatch))
    (hq : ∀ j, q₀ j = (fun _ => none) <$> resharing (.reshare Sh key ρ : Task G) j key ρ (no j)) (hne : G.members ρ ≠ ∅)
    (hinj : Set.InjOn G.point (G.members ρ : Set (Party G))) (hle : ∀ a ∈ G.members ρ, G.point a ≤ 128) (hf : G.f ρ + 1 ≤ #(G.members ρ))
    (hzero : ∀ j ∈ G.members ρ, own j = 0) :
    let t : Task G := .reshare Sh key ρ
    let d := (lateViewS t (G.members ρ) own (lqS g t (G.members ρ) own q₀ 0)).broadcast.sum
    ∀ j ∈ G.members ρ, (∀ n < 6, lqS g t (G.members ρ) own q₀ n j ≠ .fail) ∧
      (lateAtS g t (G.members ρ) own q₀ 5 j).1 = [.store { key with runNo := no j, committee := ρ } (heldH d)] ∧
      (lateAtS g t (G.members ρ) own q₀ 6 j).1 = [.report { key with runNo := no j, committee := ρ }] := by
  intro t d
  have h₀ : ∀ j, EveryL Calm1H Served (q₀ j) := fun j => by rw [hq]; exact EveryL.map _ (everyH_handing t j key ρ (no j))
  have hns := not_lateSpread t g (G.members ρ) own q₀ h₀
  have hlq : ∀ n j, lqS g t (G.members ρ) own q₀ n j =
      (walkLog g (q₀ j) ((List.range n).map fun m => heardAtS g t (G.members ρ) own q₀ m j)).2 := fun n j => by
    show (lateAtS g t (G.members ρ) own q₀ n j).2 = _; rw [lateAtS_walk]
  have htS : t.testers = G.members ρ := by unfold Task.testers; exact if_neg hne
  have hfS : t.degree true + 1 ≤ #(t.testers) := by rw [htS]; exact hf
  have hinj' : Set.InjOn G.point (t.testers : Set (Party G)) := by rw [htS]; exact hinj
  have hle' : ∀ a ∈ t.testers, G.point a ≤ 128 := by rw [htS]; exact hle
  have h0 : ∀ j, ∃ k, lqS g t (G.members ρ) own q₀ 0 j = .send (sent0 t ρ j) k := fun j => by
    rw [hlq, hq]; simp only [List.range_zero, List.map_nil, walkLog, resharing, exchange, Functor.map]
    exact ⟨_, rfl⟩
  choose k0 hk0 using h0
  have hd_def : d = (lateViewS t (G.members ρ) own (lqS g t (G.members ρ) own q₀ 0)).broadcast.sum := rfl
  have hd : restH d = 0 := by
    have e : d = ∑ j ∈ t.dealers.toFinset, ((sent0 t ρ j).body (own j)).sum := by
      simp only [hd_def, lateViewS, honest, formReply, hk0]; rfl
    have hD : t.dealers.toFinset = Sh := sort_toFinset _ _
    rw [e, hD]
    funext k
    simp only [restH, skip, Finset.sum_apply, Prod.fst_sum, Prod.snd_sum, Pi.zero_apply]
    refine Prod.ext ?_ ?_
    · show ∑ c ∈ Sh, (((sent0 t ρ c).body (own c)).sum (5912 + k)).1 = 0
      exact Finset.sum_eq_zero fun j hj => by have hj' : j ∈ t.parties := hj; simp [sent0, if_pos hj', cut]
    · show ∑ c ∈ Sh, (((sent0 t ρ c).body (own c)).sum (2608 + k)).2 = 0
      exact Finset.sum_eq_zero fun j hj => by have hj' : j ∈ t.parties := hj; simp [sent0, if_pos hj', cut]
  have hcat1 (x y : Vals) : element (cat (8, 16) x y) 1 = element y 0 := element_cat_succ x y 0
  have hlist : ∀ n j, ∀ i ∈ G.members ρ, ∀ f k, lqS g t (G.members ρ) own q₀ n i = .send f k →
      (heardAtS g t (G.members ρ) own q₀ n j).2 i = (f.body (own i)).entry i := by
    intro n j i hi f k hf
    simp only [heardAtS, lateGotS, lateViewS, if_neg (hns n)]
    rw [if_pos ⟨hi, hns n⟩, hf]
  have h1 : ∀ j ∈ G.members ρ, ∃ k, lqS g t (G.members ρ) own q₀ 1 j =
      .send (listH t j 2 key.keyNo (heldH d) (restH d) (entryCoin 7)) k := fun j hj => by
    rw [hlq, hq]; exact walk_h1 g t key ρ _ j hj _
  choose k1 hk1 using h1
  have hl1 : ∀ j, ∀ i ∈ t.testers, (heardAtS g t (G.members ρ) own q₀ 1 j).2 i = 0 := fun j i hi => by
    rw [htS] at hi
    rw [hlist 1 j i hi _ _ (hk1 i hi)]
    simp [listH, htS, hi, hzero i hi, entryCoin, element_zero, narrow_zero]
  have hf1 : ∀ j, ∃ c, fit G.point t.testers (t.degree true) (heardAtS g t (G.members ρ) own q₀ 1 j).2 =
      some c ∧ c 0 = 0 := fun j => fit_const_at _ _ hinj' hle' _ hfS (hl1 j)
  choose c1 hc1 hc10 using hf1
  have h2 : ∀ j ∈ G.members ρ, ∃ k, lqS g t (G.members ρ) own q₀ 2 j =
      .send (listH t j 3 key.keyNo (heldH d) (restH d) (entryKey (heldH d) moreH (wide (c1 j 0)))) k := fun j hj => by
    rw [hlq, hq]; exact walk_h2 g t key ρ _ j hj _ _ (hc1 j)
  choose k2 hk2 using h2
  set v3 := entryKey (heldH d) moreH 0 (0 : OutputShares) with hv3
  have hl2 : ∀ j, ∀ i ∈ t.testers, (heardAtS g t (G.members ρ) own q₀ 2 j).2 i = v3 := fun j i hi => by
    rw [htS] at hi
    rw [hlist 2 j i hi _ _ (hk2 i hi)]
    simp only [listH, htS, if_pos hi, hzero i hi, hc10 i, wide_zero]
    exact hv3.symm
  have hf2 : ∀ j, ∃ c, fit G.point t.testers (t.degree true) (heardAtS g t (G.members ρ) own q₀ 2 j).2 =
      some c ∧ c 0 = v3 := fun j => fit_const_at _ _ hinj' hle' _ hfS (hl2 j)
  choose c2 hc2 hc20 using hf2
  have hv31 : element v3 1 = 0 := by
    rw [hv3, entryKey, hcat1, element_cat_zero, weighedBy_zero]; simp [element_zero]
  have h3 : ∀ j ∈ G.members ρ, ∃ k, lqS g t (G.members ρ) own q₀ 3 j =
      .send (listH t j 4 key.keyNo (heldH d) (restH d) (entryGap (heldH d) (restH d) (wide (c1 j 0)) (c2 j 0))) k :=
    fun j hj => by rw [hlq, hq]; exact walk_h3 g t key ρ _ j hj _ _ _ (hc1 j) (hc2 j)
  choose k3 hk3 using h3
  have hl3 : ∀ j, ∀ i ∈ t.testers, (heardAtS g t (G.members ρ) own q₀ 3 j).2 i = 0 := fun j i hi => by
    rw [htS] at hi
    rw [hlist 3 j i hi _ _ (hk3 i hi)]
    simp only [listH, htS, if_pos hi, hzero i hi, hc10 i, hc20 i, wide_zero, entryGap, hv31, hd, weighedBy_zero,
      element_zero, Pi.zero_apply]
    simp [narrow_zero]
  have hf3 : ∀ j, ∃ c, fit G.point t.testers (t.degree true) (heardAtS g t (G.members ρ) own q₀ 3 j).2 =
      some c ∧ c 0 = 0 := fun j => fit_const_at _ _ hinj' hle' _ hfS (hl3 j)
  choose c3 hc3 hc30 using hf3
  have h4 : ∀ j ∈ G.members ρ, ∃ k, lqS g t (G.members ρ) own q₀ 4 j =
      .send (listH t j 5 key.keyNo (heldH d) (restH d) (entryTest (restH d) (wide (c3 j 0)))) k :=
    fun j hj => by rw [hlq, hq]; exact walk_h4 g t key ρ _ j hj _ _ _ _ (hc1 j) (hc2 j) (hc3 j)
  choose k4 hk4 using h4
  have hl4 : ∀ j, ∀ i ∈ t.testers, (heardAtS g t (G.members ρ) own q₀ 4 j).2 i = 0 := fun j i hi => by
    rw [htS] at hi
    rw [hlist 4 j i hi _ _ (hk4 i hi)]
    simp only [listH, htS, if_pos hi, hzero i hi, hc30 i, wide_zero, entryTest, hd, element_zero, Pi.zero_apply]
    simp [narrow_zero]
  have hf4 : ∀ j, ∃ c, fit G.point t.testers (t.degree true) (heardAtS g t (G.members ρ) own q₀ 4 j).2 =
      some c ∧ c 0 = 0 := fun j => fit_const_at _ _ hinj' hle' _ hfS (hl4 j)
  choose c4 hc4 hc40 using hf4
  intro j hj
  have h5 := walk_h5 g t key ρ (no j) j hj
    (heardAtS g t (G.members ρ) own q₀ 0 j) _ _ _ _ (hc1 j) (hc2 j) (hc3 j) (hc4 j) (by rw [hc40 j, wide_zero])
  obtain ⟨k5, hk5⟩ := h5
  have hw5 : lateAtS g t (G.members ρ) own q₀ 5 j = ([.store { key with runNo := no j, committee := ρ } (heldH d)], .send { echo := t.receivers } k5) := by
    rw [lateAtS_walk, hq]; exact hk5
  refine ⟨fun n hn => ?_, by rw [hw5], ?_⟩
  · interval_cases n
    · rw [hk0 j]; intro h; cases h
    · rw [hk1 j hj]; intro h; cases h
    · rw [hk2 j hj]; intro h; cases h
    · rw [hk3 j hj]; intro h; cases h
    · rw [hk4 j hj]; intro h; cases h
    · show (lateAtS g t (G.members ρ) own q₀ 5 j).2 ≠ _; rw [hw5]; intro h; cases h
  · rw [lateAtS_walk, hq]
    exact congrArg Prod.fst (walk_h6 g t key ρ _ j hj _ _ _ _ _ _ (hc1 j) (hc2 j) (hc3 j) (hc4 j) (by rw [hc40 j, wide_zero]))

theorem zero_rounds {g : Oracles} {key : KeyInfo} {w : World (trio 2)} {s : State (trio 2)} (δ : Row → ℕ → Pair)
    (κ : Party (trio 2) → PrepResult (trio 2)) (hκ : ∀ j, after (th key) j (L (th key) T₀ δ handReplies 3) = .done (κ j))
    (hv : ((passedAfter w.committed (rid₀ (th key) T₀ δ handReplies)).lookup (rid₀ (th key) T₀ δ handReplies)).getD 0 = 0) :
    let own := handOwn T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ s
    let q₀ := handQ₀ T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ
    let key' (j : Party (trio 2)) : KeyInfo := { key with runNo := handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ j, committee := 1 }
    let d := (lateViewS (th key) ((trio 2).members 1) own (lqS g (th key) ((trio 2).members 1) own q₀ 0)).broadcast.sum
    ∀ j ∈ (trio 2).members 1, (∀ n < 6, lqS g (th key) ((trio 2).members 1) own q₀ n j ≠ .fail) ∧
      (lateAtS g (th key) ((trio 2).members 1) own q₀ 5 j).1 = [.store (key' j) (heldH d)] ∧
      (lateAtS g (th key) ((trio 2).members 1) own q₀ 6 j).1 = [.report (key' j)] := by
  intro own q₀ key' d
  have hne : (th key).receivers ≠ ∅ := fun h => by
    have : (⟨3, by decide⟩ : Party (trio 2)) ∈ (th key).receivers := by show _ ∈ (trio 2).members 1; decide
    rw [h] at this; exact notMem_empty _ this
  have hκ' : ∀ j, κ j = handKept (th key) := fun j => by
    have := hκ j; rw [after_three_hand (th key) hne T₀ δ handReplies j] at this; exact (PartySteps.done.inj this).symm
  have hown' : ∀ j x, own j x = if j ∈ (trio 2).members 0 ∧ x = Output.key then (s.share (Task.reshare ((trio 2).members 0) key 1) j).getD 0 else 0 :=
    handOwn_zero (G := trio 2) rfl ((trio 2).members 0) key 1 δ handReplies w.committed κ hκ' hv s
  have hzero : ∀ j ∈ (trio 2).members 1, own j = 0 := fun j hj => funext fun x => by
    rw [hown']; refine if_neg fun h => ?_
    have h0 := h.1; simp only [Setup.members, mem_filter, mem_univ, true_and] at h0 hj; omega
  exact zero_rounds_gen g ((trio 2).members 0) key 1 own (handNo T₀ δ handReplies ((trio 2).members 0) key 1 w.committed 2 κ) q₀
    (fun _ => rfl) (by decide) (trio2_inj 1) (trio2_le 1) (by decide) hzero

theorem nofail_zero' {g : Oracles} {key : KeyInfo} {w : World (trio 2)} {s : State (trio 2)} (δ : Row → ℕ → Pair)
    (κ : Party (trio 2) → PrepResult (trio 2)) (hκ : ∀ j, after (th key) j (L (th key) T₀ δ handReplies 3) = .done (κ j))
    (hv : ((passedAfter w.committed (rid₀ (th key) T₀ δ handReplies)).lookup (rid₀ (th key) T₀ δ handReplies)).getD 0 = 0) :
    HandNoFail g key T₀ δ handReplies κ w s := fun n hn j hj => (zero_rounds (g := g) δ κ hκ hv j hj).1 n hn

end MoulinHelped.Witness
