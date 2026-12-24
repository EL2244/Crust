import MoulinHelped.Proof.Packed.FindRunAll
import MoulinHelped.Witness.PackedControls.GameCoverStage
open MoulinMajority
noncomputable section
namespace MoulinHelped.Packed.Ablation.Game.Cover
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Packed.Ablation.Walk (buildS own₀C saidC replyS dueS pastS buildS_fst_le buildS_fst_new buildS_keys buildS_dith buildS_handed)
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {T : Table G} {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair}

theorem give_congr {d : Bool} {n : ℕ} {y y' : ℕ → Moulin.Fp} (g : ℕ) (j : Party G) (h : ∀ s < n, y s = y' s) :
    givenPoint t d n y g j = givenPoint t d n y' g j := by
  unfold givenPoint
  apply congrArg Prod.fst
  unfold through
  refine sum_congr rfl fun x hx => ?_
  rcases x with s | z
  · rw [mem_disjSum] at hx
    simp only [Sum.elim_inl, h s (by simpa using hx)]
  · rfl

variable (t r T K δ) in
abbrev γB : ℕ → Broadcast G := (bB t r T K δ 18).1
variable (t r T K δ) in
abbrev oB : Party G → PartyState G := (bB t r T K δ 18).2

theorem dueB_stage (ht : Ok t) (hu : ∀ j, j ∈ t.parties) {n : ℕ} (T2S : n = 3 → TrueUpTo t (γB t r T K δ) (oB t r T K δ) 2 ∧ Shaped t (γB t r T K δ))
    (hn2 : 2 ≤ n) (hn : n ≤ 17) (hg : Goes t (γB t r T K δ) (n - 1)) (b : Bool) (j : Party G) {x : ℕ} (hx : x < gives t b n) :
    (dueS (saidC t bareCopy) (bareGives t) (bB t r T K δ n).1 (bB t r T K δ (n - 1)).2 n b j x).1 =
      (due t (γB t r T K δ) (oB t r T K δ) n b j x).1 := by
  have hg' : Goes t (bB t r T K δ n).1 (n - 1) :=
    (goes_congr (n := n - 1) fun e he => (buildS_fst_le t r T K δ 0 _ _ (show e ≤ n by omega) (show n ≤ 18 by omega)).symm).2 hg
  have hs : saidC t bareCopy (bB t r T K δ n).1 (bB t r T K δ (n - 1)).2 n = saidC t bareCopy (γB t r T K δ) (oB t r T K δ) n :=
    funext fun j => (saidB_stage ht (by omega) (by omega) (by omega) hg' j).trans
      (saidB_stage ht (by omega) (by omega) (by omega) hg j).symm
  rcases (show n = 2 ∨ n = 3 ∨ 4 ≤ n by omega) with rfl | rfl | h4
  · have e2 : saidC t bareCopy (γB t r T K δ) (oB t r T K δ) 2 = said t (γB t r T K δ) (oB t r T K δ) 2 := saidC_ne hu (by decide)
    simp only [dueS, bareGives, if_neg (show (2 : ℕ) ≠ 3 by decide), due, hs, e2, RoundLog.gives, if_true]
  · cases b
    · have hr : ∀ e < Packed.roots t, ∀ s < t.slots, bareRead t (saidC t bareCopy (γB t r T K δ) (oB t r T K δ) 3) e s =
          Tru.readAt t (γB t r T K δ) (oB t r T K δ) 3 e s := fun e he s hs => bareRead_three ht (T2S rfl).1 le_rfl (T2S rfl).2 he hs
      have hx' : x < 2 * Packed.roots t := by simpa [gives] using hx
      simp only [dueS, bareGives, if_true, hs, gives3, ofP, Bool.false_eq_true, if_false, due, RoundLog.gives,
        show (3 : ℕ) ≠ 2 by decide]
      refine give_congr x j fun s hs' => ?_
      split_ifs with h
      · rw [hr x h s hs']; rfl
      · rw [hr (x - Packed.roots t) (by omega) s hs']; rfl
    · simp [gives] at hx
  · have ne : n ≠ 3 := by omega
    have en : saidC t bareCopy (γB t r T K δ) (oB t r T K δ) n = said t (γB t r T K δ) (oB t r T K δ) n := saidC_ne hu ne
    have hp : (pastS (saidC t bareCopy) (bB t r T K δ n).1 (bB t r T K δ (n - 1)).2).read t =
        (past t (γB t r T K δ) (oB t r T K δ)).read t := by
      rw [pastS_read hu, pastT_stage ht (show 3 ≤ n by omega) (show 2 ≤ n - 1 by omega), pastT_stage ht (show 3 ≤ 18 by omega)
        (show 2 ≤ 18 by omega)]
    simp only [dueS, bareGives, if_neg ne, due, hs, en]
    unfold RoundLog.gives
    rw [hp]

theorem dueB_two (ht : Ok t) (hu : ∀ j, j ∈ t.parties) (b : Bool) (j : Party G) :
    dueS (saidC t bareCopy) (bareGives t) (bB t r T K δ 2).1 (bB t r T K δ 1).2 2 b j = due t (γB t r T K δ) (oB t r T K δ) 2 b j := by
  have hs : saidC t bareCopy (bB t r T K δ 2).1 (bB t r T K δ 1).2 2 = saidC t bareCopy (γB t r T K δ) (oB t r T K δ) 2 :=
    funext fun j => (saidB_stage ht (by omega) (by omega) (by omega) (Wit.goes_low _ (by omega)) j).trans
      (saidB_stage ht (by omega) (by omega) (by omega) (Wit.goes_low _ (by omega)) j).symm
  have e2 : saidC t bareCopy (γB t r T K δ) (oB t r T K δ) 2 = said t (γB t r T K δ) (oB t r T K δ) 2 := saidC_ne hu (by decide)
  simp only [dueS, bareGives, if_neg (show (2 : ℕ) ≠ 3 by decide), due, hs, e2, RoundLog.gives, if_true]

theorem saidC_sum (hu : ∀ j, j ∈ t.parties) (γ : ℕ → Broadcast G) (o : Party G → PartyState G) (n : ℕ) (j : Party G) :
    (saidC t bareCopy γ o n j).sum = (said t γ o n j).sum ∧ (saidC t bareCopy γ o n j).entry = (said t γ o n j).entry := by
  by_cases h : n = 3
  · subst h
    simp only [saidC, if_pos (hu j)]
    show ((bareSent t γ j 3).body (o j)).sum = ((sentAt t γ j 3).body (o j)).sum ∧
      ((bareSent t γ j 3).body (o j)).entry = ((sentAt t γ j 3).body (o j)).entry
    rw [bareSent_three, sentAt_three]; exact ⟨rfl, rfl⟩
  · rw [saidC_ne hu h]; exact ⟨rfl, rfl⟩

theorem fin_reply (ht : Ok t) {n : ℕ} (h1 : 1 ≤ n) (h17 : n ≤ 17) :
    γB t r T K δ n = replyS t r (saidC t bareCopy) (bB t r T K δ (n - 1)).1 (bB t r T K δ (n - 1)).2 n := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [γB, buildS_fst_le t r T K δ 0 _ _ le_rfl (show m + 1 ≤ 18 by omega), buildS_fst_new, Nat.add_sub_cancel]

theorem trueB_succ (ht : Ok t) (hu : ∀ j, j ∈ t.parties) (hK : ∀ i j, K i j = (K j i).swap) (hs : Sized t)
    (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates) {N : ℕ} (hN : N + 1 ≤ 17) (hg : Goes t (γB t r T K δ) N)
    (T2S : 3 ≤ N + 1 → TrueUpTo t (γB t r T K δ) (oB t r T K δ) 2 ∧ Shaped t (γB t r T K δ)) :
    TrueUpTo t (γB t r T K δ) (oB t r T K δ) (N + 1) := by
  have hk := ht.packed
  have hsaid : ∀ n, 1 ≤ n → n ≤ N + 1 → ∀ j, saidC t bareCopy (γB t r T K δ) (oB t r T K δ) n j =
      saidC t bareCopy (bB t r T K δ (n - 1)).1 (bB t r T K δ (n - 1)).2 n j := fun n h1 hn j =>
    saidB_stage ht h1 (by omega) (by omega) (hg.mono (by omega)) j
  have hdue : ∀ n, 2 ≤ n → n ≤ N + 1 → ∀ b j, ∀ x < gives t b n,
      ((oB t r T K δ j).received b j (place t b n + x)).1 = (due t (γB t r T K δ) (oB t r T K δ) n b j x).1 := by
    intro n h2 hn b j x hx
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    have e : (oB t r T K δ j).received b j (place t b (m + 1) + x) = ((bB t r T K δ 18).2 j).received b j (place t b (m + 1) + x) := rfl
    rw [e, buildS_handed r T K δ 0 _ _ hk (show m + 1 ≤ 18 by omega) b j (by rw [place_succ t b (m + 1)]; omega),
      buildB_due hk b j hx]
    have := dueB_stage ht hu (fun h3 => T2S (by omega)) h2 (by omega) (hg.mono (by omega)) b j hx
    rwa [Nat.add_sub_cancel] at this
  refine ⟨fun i _ j _ _ => ?_, fun n h2 hn b j _ x hx => hdue n h2 hn b j x hx, fun j _ x hx => ?_,
    fun n h2 hn => ?_, fun h3 => ?_, fun h11 x _ => ?_⟩
  · simp only [oB, buildS_keys, own₀C]
    by_cases hi : i ∈ G.corrupt ∨ j ∈ G.corrupt
    · rw [if_pos hi, if_pos (by tauto), hK]
    · rw [if_neg hi, if_neg (by tauto)]; rfl
  · have hx' : x < gives t true 2 := by
      have := hs.counts.2.2.1; have e : gives t true 2 = (count t true).1 := if_pos rfl; omega
    have e : (oB t r T K δ j).received true j x = ((bB t r T K δ 18).2 j).received true j (place t true 2 + x) := by
      rw [place_two, zero_add]
    rw [e, buildS_handed r T K δ 0 _ _ hk (show 2 ≤ 18 by omega) true j (by rw [place_succ t true 2]; omega),
      buildB_due hk true j hx', dueB_two ht hu]
  · rw [fin_reply ht (by omega) (by omega)]
    simp only [replyS]
    exact ⟨sum_congr rfl fun j _ => by rw [← hsaid n (by omega) hn j, (saidC_sum hu _ _ n j).1],
      fun j _ => by rw [← hsaid n (by omega) hn j, (saidC_sum hu _ _ n j).2]⟩
  · unfold Test
    rw [if_pos rfl, fin_reply ht (by omega) (by omega)]
    exact hr3
  · rw [fin_reply ht (by omega) (by omega)]
    have hs11 : saidC t bareCopy (bB t r T K δ 10).1 (bB t r T K δ 10).2 11 = said t (γB t r T K δ) (oB t r T K δ) 11 :=
      funext fun j => (hsaid 11 (by omega) h11 j).symm.trans (congrFun (saidC_ne hu (by decide)) j)
    have hp : (pastS (saidC t bareCopy) (bB t r T K δ 10).1 (bB t r T K δ 10).2).read t =
        (past t (γB t r T K δ) (oB t r T K δ)).read t := by
      rw [pastS_read hu, pastT_stage ht (show 3 ≤ 10 by omega) (show 2 ≤ 10 by omega), pastT_stage ht (show 3 ≤ 18 by omega)
        (show 2 ≤ 18 by omega)]
    simp only [replyS, if_true, hs11, RoundLog.clear, hp]

theorem goesB_all (ht : Ok t) (hu : ∀ j, j ∈ t.parties) (hK : ∀ i j, K i j = (K j i).swap) (hs : Sized t)
    (hr3 : #(r 3).audited = t.audits ∧ (r 3).audited ⊆ range t.candidates)
    (hun : ¬ Unlucky t (values t (pointsOf t (oB t r T K δ)))) : ∀ N ≤ 17, Goes t (γB t r T K δ) N := by
  have T2 : TrueUpTo t (γB t r T K δ) (oB t r T K δ) 2 :=
    trueB_succ ht hu hK hs hr3 (N := 1) (by omega) (Wit.goes_low _ (by omega)) (fun h => absurd h (by omega))
  have test3 : Test t (γB t r T K δ) 3 := by
    unfold Test; rw [if_pos rfl, fin_reply ht (by omega) (by omega)]; exact hr3
  have S : Shaped t (γB t r T K δ) := shapes G t ht _ test3
  intro N
  induction N with
  | zero => intro _; exact Wit.goes_low _ (by omega)
  | succ N ih =>
    intro hN
    rcases (show N + 1 ≤ 2 ∨ 2 ≤ N by omega) with h | h
    · exact Wit.goes_low _ h
    · have htrue := trueB_succ ht hu hK hs hr3 hN (ih (by omega)) (fun _ => ⟨T2, S⟩)
      have := (trueRun G t ht _ _ (N + 1) (by omega) htrue hun).2.1
      rwa [Nat.min_eq_left hN] at this
end MoulinHelped.Packed.Ablation.Game.Cover
