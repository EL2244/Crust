import MoulinMajority.Witness.Packed.Build
open Common
noncomputable section
namespace MoulinMajority.Packed.Wit
open Classical Finset MoulinMajority Moulin.Proof Shared.Games
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {T : Table G} {δ : Party G → ℕ → Pair}

theorem goes_low (γ : ℕ → Broadcast G) {n : ℕ} (h : n ≤ 2) : Goes t γ n := by
  intro e he
  unfold Test
  split_ifs <;> first | trivial | omega

theorem stage_handed (ht : Ok t) {k N : ℕ} (hk : 1 ≤ k) (hN : k - 1 ≤ N) (j : Party G) (b : Bool) {x : ℕ} (hx : x < place t b k) :
    ((build t r T δ N).2 j).received b j x = ((build t r T δ (k - 1)).2 j).received b j x :=
  build_handed r T δ ht.packed hN b j (by rwa [Nat.sub_add_cancel hk])

theorem said_of (ht : Ok t) (causal : Causal) {k : ℕ} (hk : 1 ≤ k) (γ : ℕ → Broadcast G) (o : Party G → PartyState G)
    (hγ : ∀ e < k, γ e = (build t r T δ (k - 1)).1 e) (hkeys : ∀ j, (o j).streams = (own₀ T δ j).streams)
    (hdith : ∀ j, (o j).dither = δ j) (hh : ∀ j b x, x < place t b k → (o j).received b j x = ((build t r T δ (k - 1)).2 j).received b j x)
    (hg : Goes t γ (k - 1)) (j : Party G) :
    said t γ o k j = said t (build t r T δ (k - 1)).1 (build t r T δ (k - 1)).2 k j := by
  unfold said
  rw [sentAt_congr j hγ]
  refine causal G t ht _ j k _ _ ((goes_congr fun e he => hγ e (by omega)).1 hg) ?_ (fun _ => ?_) (hh j)
  · rw [hkeys, build_keys]
  · rw [hdith, build_dith]

theorem said_stage (ht : Ok t) (causal : Causal) {k N N' : ℕ} (hk : 1 ≤ k) (hN : k - 1 ≤ N) (hN' : k - 1 ≤ N')
    (hg : Goes t (build t r T δ N).1 (k - 1)) (j : Party G) :
    said t (build t r T δ N).1 (build t r T δ N').2 k j = said t (build t r T δ (k - 1)).1 (build t r T δ (k - 1)).2 k j :=
  said_of ht causal hk _ _ (fun e he => build_fst_le t r T δ (by omega) hN) (fun j => build_keys t r T δ N' j)
    (fun j => build_dith t r T δ N' j) (fun j b x hx => stage_handed ht hk hN' j b hx) hg j

theorem past_stage (ht : Ok t) (causal : Causal) {N N' : ℕ} (hN : 3 ≤ N) (hN' : 2 ≤ N') :
    past t (build t r T δ N).1 (build t r T δ N').2 = past t (build t r T δ 3).1 (build t r T δ 2).2 := by
  have hs : ∀ k, 1 ≤ k → k ≤ 3 → said t (build t r T δ N).1 (build t r T δ N').2 k =
      said t (build t r T δ 3).1 (build t r T δ 2).2 k := fun k h1 h3 => funext fun j =>
    (said_stage ht causal h1 (by omega) (by omega) (goes_low _ (by omega)) j).trans
      (said_stage ht causal h1 (by omega) (by omega) (goes_low _ (by omega)) j).symm
  simp only [past, List.map_cons, List.map_nil, hs 1 le_rfl (by omega), hs 2 (by omega) (by omega), hs 3 (by omega) le_rfl,
    build_fst_le t r T δ (show 1 ≤ 3 by omega) hN, build_fst_le t r T δ (show 2 ≤ 3 by omega) hN,
    build_fst_le t r T δ (show 3 ≤ 3 by omega) hN]

theorem gives_two (h h' : RoundLog G) (b : Party G → Message G) : h.gives t 2 b = h'.gives t 2 b := by
  funext d j; simp [RoundLog.gives]

theorem due_stage (ht : Ok t) (causal : Causal) {n : ℕ} (hn2 : 2 ≤ n) (hn : n ≤ 17) (hg : Goes t (γOf t r T δ) (n - 1))
    (b : Bool) (j : Party G) : due t (γOf t r T δ) (oOf t r T δ) n b j = due t (build t r T δ n).1 (build t r T δ (n - 1)).2 n b j := by
  have hg' : Goes t (build t r T δ n).1 (n - 1) :=
    (goes_congr (n := n - 1) (γ := γOf t r T δ) fun e he => build_fst_le t r T δ (show e ≤ n by omega) hn).1 hg
  have hs : said t (γOf t r T δ) (oOf t r T δ) n = said t (build t r T δ n).1 (build t r T δ (n - 1)).2 n := funext fun j =>
    (said_stage ht causal (by omega) (by omega) (by omega) hg j).trans
      (said_stage ht causal (by omega) (by omega) (by omega) hg' j).symm
  unfold due
  rw [hs]
  rcases (show n = 2 ∨ 3 ≤ n by omega) with rfl | h3
  · exact congrFun (congrFun (gives_two _ _ _) b) j
  · unfold γOf oOf
    rw [past_stage ht causal (show 3 ≤ 17 by omega) (show 2 ≤ 17 by omega), past_stage ht causal h3 (by omega)]

theorem true_succ (ht : Ok t) (causal : Causal) (hs : Sized t)
    (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates) {N : ℕ} (hN : N + 1 ≤ 17)
    (hg : Goes t (γOf t r T δ) N) : TrueUpTo t (γOf t r T δ) (oOf t r T δ) (N + 1) := by
  have hk := ht.packed
  have hfin : ∀ n, 1 ≤ n → n ≤ 17 → (γOf t r T δ) n = replyOf t r (build t r T δ (n - 1)).1 (build t r T δ (n - 1)).2 n := by
    intro n h1 h17
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    rw [γOf, build_fst_le t r T δ le_rfl h17, build_fst_new, Nat.add_sub_cancel]
  have hsaid : ∀ n, 1 ≤ n → n ≤ N + 1 → ∀ j, said t (γOf t r T δ) (oOf t r T δ) n j =
      said t (build t r T δ (n - 1)).1 (build t r T δ (n - 1)).2 n j := fun n h1 hn j =>
    said_stage ht causal h1 (by omega) (by omega) (hg.mono (by omega)) j
  have hdue : ∀ n, 2 ≤ n → n ≤ 17 → Goes t (γOf t r T δ) (n - 1) → ∀ b j, ∀ x < gives t b n,
      (oOf t r T δ j).received b j (place t b n + x) = due t (γOf t r T δ) (oOf t r T δ) n b j x := by
    intro n h2 hn hgn b j x hx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : (oOf t r T δ j).received b j (place t b (m + 1) + x) = ((build t r T δ 17).2 j).received b j (place t b (m + 1) + x) := rfl
    rw [e, build_handed r T δ hk (show m + 1 ≤ 17 by omega) b j (by rw [place_succ t b (m + 1)]; omega),
      build_due r T δ hk b j hx, due_stage ht causal h2 hn hgn b j, Nat.add_sub_cancel]
  refine ⟨fun i _ j _ _ => ?_, fun n h2 hn b j _ x hx => congrArg Prod.fst (hdue n h2 (by omega) (hg.mono (by omega)) b j x hx),
    fun j _ x hx => ?_,
    fun n h2 hn => ?_, fun h3 => ?_, fun h11 x _ => ?_⟩
  · simp only [oOf, build_keys, own₀, Prod.swap]
  · have hx' : x < gives t true 2 := by
      have := hs.counts.2.2.1; have e : gives t true 2 = (count t true).1 := if_pos rfl; omega
    have := hdue 2 le_rfl (by omega) (goes_low _ (by omega)) true j x hx'
    rw [place_two, zero_add] at this
    rw [this]
  · rw [hfin n (by omega) (by omega)]
    simp only [replyOf]
    exact ⟨sum_congr rfl fun j _ => by rw [hsaid n (by omega) hn j], fun j _ => by rw [hsaid n (by omega) hn j]⟩
  · unfold Test
    rw [if_pos rfl, hfin 3 (by omega) (by omega)]
    exact hr3
  · rw [hfin 11 (by omega) (by omega)]
    have hp : past t (γOf t r T δ) (oOf t r T δ) = past t (build t r T δ 10).1 (build t r T δ 10).2 := by
      unfold γOf oOf
      rw [past_stage ht causal (show 3 ≤ 17 by omega) (show 2 ≤ 17 by omega),
        past_stage ht causal (show 3 ≤ 10 by omega) (show 2 ≤ 10 by omega)]
    have hs11 : said t (γOf t r T δ) (oOf t r T δ) 11 = said t (build t r T δ 10).1 (build t r T δ 10).2 11 :=
      funext fun j => hsaid 11 (by omega) h11 j
    simp only [replyOf, if_true]
    rw [hp, hs11]

theorem goes_all (ht : Ok t) (causal : Causal) (run : TrueRun) (hs : Sized t)
    (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates)
    (hun : ¬ Unlucky t (values t (pointsOf t (oOf t r T δ)))) : ∀ N ≤ 17, Goes t (γOf t r T δ) N := by
  intro N
  induction N with
  | zero => intro _; exact goes_low _ (by omega)
  | succ N ih =>
    intro hN
    rcases (show N + 1 ≤ 2 ∨ 2 ≤ N by omega) with h | h
    · exact goes_low _ h
    · have htrue := true_succ ht causal hs hr3 hN (ih (by omega))
      have := (run G t ht _ _ (N + 1) (by omega) htrue hun).2.1
      rwa [Nat.min_eq_left hN] at this

theorem true_all (ht : Ok t) (causal : Causal) (run : TrueRun) (hs : Sized t)
    (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates)
    (hun : ¬ Unlucky t (values t (pointsOf t (oOf t r T δ)))) : TrueUpTo t (γOf t r T δ) (oOf t r T δ) 17 :=
  true_succ ht causal hs hr3 (N := 16) (by omega) (goes_all ht causal run hs hr3 hun 16 (by omega))
end MoulinMajority.Packed.Wit
