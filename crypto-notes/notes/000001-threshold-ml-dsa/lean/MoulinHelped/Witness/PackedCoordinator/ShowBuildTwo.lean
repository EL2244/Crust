import MoulinHelped.Witness.Packed.True
import MoulinHelped.Witness.PackedCoordinator.ShowBuild
open Common
noncomputable section
namespace MoulinHelped.Packed.CoordinatorWitness.Show
open Classical Finset MoulinHelped Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {T : Table G} {δ : Party G → ℕ → Pair} {i : Party G} {Δ : MoulinMajority.Vals}

theorem said_congr' (ht : Ok t) (causal : Causal) {k : ℕ} (hk : 1 ≤ k) {γ γ' : ℕ → Broadcast G} {o o' : Party G → PartyState G}
    (hγ : ∀ e < k, γ e = γ' e) (hkeys : ∀ j, (o j).streams = (o' j).streams) (hdith : ∀ j, (o j).dither = (o' j).dither)
    (hh : ∀ j b x, x < place t b k → (o j).received b j x = (o' j).received b j x) (hg : Goes t γ (k - 1)) (j : Party G) :
    said t γ o k j = said t γ' o' k j := by
  unfold said
  rw [sentAt_congr j hγ]
  exact causal G t ht _ j k _ _ ((goes_congr fun e he => hγ e (by omega)).1 hg) (hkeys j) (fun _ => hdith j) (hh j)
theorem saidM_congr {γ γ' : ℕ → Broadcast G} {o o' : Party G → PartyState G} {k : ℕ} (h : ∀ j, said t γ o k j = said t γ' o' k j)
    (j : Party G) : saidM t γ o i 11 Δ k j = saidM t γ' o' i 11 Δ k j := by
  simp only [saidM, h j]

theorem buildM_keys (hk : t.slots ≠ 0) (n : ℕ) (j : Party G) : ((buildM t r T δ i Δ n).2 j).streams = (Wit.own₀ T δ j).streams := by
  rw [buildM_snd hk]; exact Wit.build_keys t r T δ n j
theorem buildM_dith (hk : t.slots ≠ 0) (n : ℕ) (j : Party G) : ((buildM t r T δ i Δ n).2 j).dither = δ j := by
  rw [buildM_snd hk]; exact Wit.build_dith t r T δ n j
theorem buildM_handed (hk : t.slots ≠ 0) {n n' : ℕ} (hn : n ≤ n') (b : Bool) (j : Party G) {x : ℕ} (hx : x < place t b (n + 1)) :
    ((buildM t r T δ i Δ n').2 j).received b j x = ((buildM t r T δ i Δ n).2 j).received b j x := by
  rw [buildM_snd hk, buildM_snd hk]; exact Wit.build_handed r T δ hk hn b j hx

theorem saidM_stage (ht : Ok t) (causal : Causal) {n : ℕ} (h1 : 1 ≤ n) (hn : n ≤ 17)
    (hg : Goes t (γM t r T δ i Δ) (n - 1)) (j : Party G) :
    saidM t (γM t r T δ i Δ) (oM t r T δ i Δ) i 11 Δ n j =
      saidM t (buildM t r T δ i Δ (n - 1)).1 (buildM t r T δ i Δ (n - 1)).2 i 11 Δ n j := by
  refine saidM_congr (fun j => said_congr' ht causal h1 (fun e he => buildM_fst_le t r T δ i Δ (by omega) (by omega))
    (fun j => (buildM_keys ht.packed 17 j).trans (buildM_keys ht.packed (n - 1) j).symm)
    (fun j => (buildM_dith ht.packed 17 j).trans (buildM_dith ht.packed (n - 1) j).symm)
    (fun j b x hx => buildM_handed ht.packed (by omega) b j (by rwa [Nat.sub_add_cancel h1])) hg j) j

theorem γM_fin {n : ℕ} (h1 : 1 ≤ n) (h17 : n ≤ 17) :
    γM t r T δ i Δ n = replyM t r i Δ (buildM t r T δ i Δ (n - 1)).1 (buildM t r T δ i Δ (n - 1)).2 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [γM, buildM_fst_le t r T δ i Δ le_rfl h17, buildM_fst_new, Nat.add_sub_cancel]
theorem past_congr {γ γ' : ℕ → Broadcast G} {o o' : Party G → PartyState G}
    (hs : ∀ k, 1 ≤ k → k ≤ 3 → said t γ o k = said t γ' o' k) (hr : ∀ e, 1 ≤ e → e ≤ 3 → γ e = γ' e) :
    past t γ o = past t γ' o' := by
  simp only [past, List.map_cons, List.map_nil, hs 1 le_rfl (by omega), hs 2 (by omega) (by omega), hs 3 (by omega) le_rfl,
    hr 1 le_rfl (by omega), hr 2 (by omega) (by omega), hr 3 (by omega) le_rfl]

theorem pastM_stage (ht : Ok t) (causal : Causal) {n : ℕ} (hn : 3 ≤ n) (hn17 : n ≤ 17) :
    pastM t (γM t r T δ i Δ) (oM t r T δ i Δ) i 11 Δ = pastM t (buildM t r T δ i Δ n).1 (buildM t r T δ i Δ n).2 i 11 Δ := by
  rw [pastM_eq, pastM_eq]
  refine past_congr (fun k h1 h3 => funext fun j => said_congr' ht causal h1
    (fun e he => buildM_fst_le t r T δ i Δ (m := e) (n := n) (by omega) hn17)
    (fun j => (buildM_keys ht.packed 17 j).trans (buildM_keys ht.packed n j).symm)
    (fun j => (buildM_dith ht.packed 17 j).trans (buildM_dith ht.packed n j).symm)
    (fun j b x hx => (buildM_handed ht.packed (show k - 1 ≤ 17 by omega) b j (by rwa [Nat.sub_add_cancel h1])).trans
      (buildM_handed ht.packed (show k - 1 ≤ n by omega) b j (by rwa [Nat.sub_add_cancel h1])).symm)
    (Wit.goes_low _ (by omega)) j) fun e h1 h3 => buildM_fst_le t r T δ i Δ (m := e) (n := n) (by omega) hn17

theorem dueM_low (hk : t.slots ≠ 0) {e : ℕ} (he : e ≤ 10) (he11 : e ≠ 11) (b : Bool) (j : Party G) :
    dueM t (γM t r T δ i Δ) (oM t r T δ i Δ) i 11 Δ e b j = due t (Wit.γOf t r T δ) (Wit.oOf t r T δ) e b j := by
  have hγ : ∀ e', e' ≤ 10 → γM t r T δ i Δ e' = Wit.γOf t r T δ e' := fun e' h => γM_low h
  have hsd : ∀ k, k ≤ 10 → said t (γM t r T δ i Δ) (oM t r T δ i Δ) k = said t (Wit.γOf t r T δ) (Wit.oOf t r T δ) k :=
    fun k hk' => funext fun j => by unfold said; rw [sentAt_congr j fun e' he' => hγ e' (by omega), oM_eq hk]
  unfold dueM due
  rw [pastM_eq, saidM_off he11, hsd e he, past_congr (fun k h1 h3 => hsd k (by omega)) fun e' h1 h3 => hγ e' (by omega)]

theorem movedUpTo (ht : Ok t) (causal : Causal) (hs : Sized t) (hF : FieldsOk t r) (hg : Goes t (γM t r T δ i Δ) 16) :
    MovedUpTo t (γM t r T δ i Δ) (oM t r T δ i Δ) i 11 Δ 17 := by
  have hk := ht.packed
  have hr3 := hF.2.1
  have hg10 : Goes t (Wit.γOf t r T δ) 9 := (goes_congr fun e he => (γM_low (by omega))).1 (hg.mono (by omega))
  have htrue := Wit.true_succ ht causal hs hr3 (N := 9) (by omega) hg10
  have hsaid : ∀ n, 1 ≤ n → n ≤ 17 → ∀ j, saidM t (γM t r T δ i Δ) (oM t r T δ i Δ) i 11 Δ n j =
      saidM t (buildM t r T δ i Δ (n - 1)).1 (buildM t r T δ i Δ (n - 1)).2 i 11 Δ n j :=
    fun n h1 hn j => saidM_stage ht causal h1 hn (hg.mono (by omega)) j
  refine ⟨fun a _ b _ _ => ?_, fun e h2 he b j hj x hx => ?_, fun j hj x hx => ?_, fun e h2 he => ?_, fun h3 => ?_,
    fun h11 x hx => ?_⟩
  · rw [oM_eq hk]; simp only [Wit.oOf, Wit.build_keys, Wit.own₀, Prod.swap]
  · by_cases h10 : e ≤ 10
    · rw [dueM_low (i := i) (Δ := Δ) hk h10 (by omega) b j, oM_eq hk]
      exact htrue.handed e h2 h10 b j hj x hx
    · rw [gives_high (show 11 ≤ e by omega)] at hx; omega
  · rw [dueM_low (i := i) (Δ := Δ) hk (show 2 ≤ 10 by omega) (by omega) true j, oM_eq hk]
    exact htrue.handedQ j hj x hx
  · rw [γM_fin (by omega) he]
    simp only [replyM]
    exact ⟨sum_congr rfl fun j _ => by rw [hsaid e (by omega) he j], fun j _ => by rw [hsaid e (by omega) he j]⟩
  · rw [test_three, γM_fin (by omega) (by omega)]
    exact hr3
  · rw [γM_fin (by omega) (by omega)]
    simp only [replyM, if_true]
    rw [pastM_stage ht causal (show 3 ≤ 10 by omega) (by omega)]
    have hs11 : saidM t (γM t r T δ i Δ) (oM t r T δ i Δ) i 11 Δ 11 =
        saidM t (buildM t r T δ i Δ 10).1 (buildM t r T δ i Δ 10).2 i 11 Δ 11 := funext fun j => hsaid 11 (by omega) (by omega) j
    rw [← hs11]
theorem γM_list (hk : t.slots ≠ 0) {e : ℕ} (he : e = 12 ∨ e = 14 ∨ e = 16) :
    (γM t r T δ i Δ e).list = (Wit.γOf t r T δ e).list := by
  have h1 : 1 ≤ e := by omega
  have h17 : e ≤ 17 := by omega
  have hγ : Wit.γOf t r T δ e = Wit.replyOf t r (Wit.build t r T δ (e - 1)).1 (Wit.build t r T δ (e - 1)).2 e := by
    obtain ⟨m, rfl⟩ : ∃ m, e = m + 1 := ⟨e - 1, by omega⟩
    rw [Wit.γOf, Wit.build_fst_le t r T δ le_rfl h17, Wit.build_fst_new, Nat.add_sub_cancel]
  rw [γM_fin h1 h17, hγ]
  funext j
  simp only [replyM, Wit.replyOf, saidM_off (show e ≠ 11 by omega), said, buildM_snd hk,
    sentAt_list he (buildM t r T δ i Δ (e - 1)).1 (Wit.build t r T δ (e - 1)).1 j]

end MoulinHelped.Packed.CoordinatorWitness.Show
