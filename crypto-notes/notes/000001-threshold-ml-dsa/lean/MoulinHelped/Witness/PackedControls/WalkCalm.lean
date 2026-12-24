import MoulinHelped.Witness.PackedControls.WalkTrue
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {C : Copy} {ρ : Task G → Plan} {t : Task G} {T : Table G} {r : ℕ → Broadcast G}
  {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair} {bump : ℕ → Party G → Bool → MoulinMajority.Vals} {Gv : Gives G}

theorem common_eta (c : Broadcast G) (hs : c.sum = 0) (hl : c.list = 0) :
    ({ c with sum := 0, list := fun _ => 0, word := c.word } : Broadcast G) = c := by
  cases c; simp only at hs hl; subst hs hl; rfl
theorem sentAt_spread' (γ : ℕ → Broadcast G) (i : Party G) (n : ℕ) : (sentAt t γ i n).spread = false := by
  obtain l | rfl | rfl | ⟨l, l'⟩ | rfl | rfl | rfl | rfl | rfl | rfl | rfl | l := flight_cases n
  · rw [sentAt_one l]
  · rfl
  · rfl
  · rw [sentAt_show l l']
  all_goals first | rfl | (rw [sentAt_lock l])
theorem sentAt_echo_sub' (γ : ℕ → Broadcast G) {i : Party G} (hi : i ∈ t.parties) (n : ℕ) : (sentAt t γ i n).echo ⊆ t.parties := by
  rw [sentAt_echo]
  split_ifs
  · unfold echo; split_ifs
    · exact subset_rfl
    · exact singleton_subset_iff.2 hi
  · exact empty_subset _

theorem reply_LW (γ : ℕ → Broadcast G) {n e : ℕ} (h1 : 1 ≤ e) (he : e ≤ n) : (⟨t, (LW γ n).reverse⟩ : Transcript G).reply e = γ e := by
  simp only [Transcript.reply, List.reverse_reverse, LW, List.getD_eq_getElem?_getD, List.getElem?_map,
    List.getElem?_range' (show e - 1 < n by omega)]
  simp only [Option.map_some, Option.getD_some]
  congr 1; omega

theorem γC_zero (hq : Quiet r) : γC t r T K δ bump Gv C 0 = γC t r T K δ bump Gv C 1 := by
  have e0 : γC t r T K δ bump Gv C 0 = r 0 := buildS_fst_le t r T K δ bump _ Gv (m := 0) (n := 0) le_rfl (by omega)
  have e1 : γC t r T K δ bump Gv C 1 = replyS t r (saidC t C) (buildS t r T K δ bump (saidC t C) Gv 0).1
      (buildS t r T K δ bump (saidC t C) Gv 0).2 1 := by
    rw [γC, buildS_fst_le t r T K δ bump _ Gv (m := 1) (n := 1) le_rfl (by omega)]
    exact buildS_fst_new t r T K δ bump _ Gv 0
  rw [e0, e1, hq.1]
  have hs : ∀ j, saidC t C (buildS t r T K δ bump (saidC t C) Gv 0).1 (buildS t r T K δ bump (saidC t C) Gv 0).2 1 j = {} :=
    fun j => by simp only [saidC, C.one, ite_self]
  have hr : replyS t r (saidC t C) (buildS t r T K δ bump (saidC t C) Gv 0).1 (buildS t r T K δ bump (saidC t C) Gv 0).2 1 =
      { r 1 with sum := 0, list := fun _ => 0, word := (r 1).word } := by
    simp [replyS, hs]
  rw [hr, common_eta _ hq.2.1 hq.2.2]

theorem reply_true (hq : Quiet r) {n e : ℕ} (hn : 1 ≤ n) (he : e ≤ n) :
    (⟨t, (LW (γC t r T K δ bump Gv C) n).reverse⟩ : Transcript G).reply e = γC t r T K δ bump Gv C e := by
  rcases Nat.eq_zero_or_pos e with rfl | he0
  · rw [γC_zero hq]
    simp only [Transcript.reply, List.reverse_reverse, LW, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_range' (show 0 - 1 < n by omega)]
    rfl
  · exact reply_LW _ he0 he

theorem gots_LW (γ : ℕ → Broadcast G) (n : ℕ) : Transcript.gots (⟨t, (LW γ n).reverse⟩ : Transcript G) = (LW γ n).map fun r => (r, r.list) := by
  simp [Transcript.gots]

theorem after_true (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hq : Quiet r) {n : ℕ} (hn : n < 18) (j : Party G) :
    ∃ k, afterW C ρ t j (LW (γC t r T K δ bump Gv C) n) = .send (C.sent t (γC t r T K δ bump Gv C) j (n + 1)) k := by
  have hd := (C.stages G t ok (ρ t) j ⟨t, (LW (γC t r T K δ bump Gv C) n).reverse⟩ rfl).1
  simp only [List.length_reverse, LW_length] at hd
  have hgo' : Goes t (⟨t, (LW (γC t r T K δ bump Gv C) n).reverse⟩ : Transcript G).reply n := by
    rcases Nat.eq_zero_or_pos n with rfl | hn0
    · intro e he; exact test_other (by omega)
    · exact (goes_congr fun e he => (reply_true hq hn0 he).symm).1 (hgo.mono (by omega))
  obtain ⟨⟨k, hk⟩, -⟩ := hd hn hgo'
  refine ⟨k, ?_⟩
  rw [afterW, ← gots_LW, hk]
  rcases Nat.eq_zero_or_pos n with rfl | hn0
  · rw [C.one, C.one]
  · rw [C.congr t _ (γC t r T K δ bump Gv C) j (n + 1) fun e he => reply_true hq hn0 (by omega)]

theorem list_true (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) {n : ℕ} (hn : n ≤ 17) {i : Party G} (hi : i ∈ t.parties) :
    (γC t r T K δ bump Gv C (n + 1)).list i = (histC C t r T K δ bump Gv (n + 1) i).entry i := by
  have e : γC t r T K δ bump Gv C (n + 1) = replyS t r (saidC t C) (buildS t r T K δ bump (saidC t C) Gv n).1
      (buildS t r T K δ bump (saidC t C) Gv n).2 (n + 1) := by
    rw [γC, buildS_fst_le t r T K δ bump _ Gv (m := n + 1) (n := n + 1) le_rfl (by omega)]
    exact buildS_fst_new t r T K δ bump _ Gv n
  rw [e]
  show ((if i ∈ t.parties then (C.sent t (buildS t r T K δ bump (saidC t C) Gv n).1 i (n + 1)).body _ else {}) : Message G).entry i = _
  rw [if_pos hi, said_stage C ok hgo (by omega) (by omega) le_rfl (by omega) _ (fun e he =>
    (buildS_fst_le t r T K δ bump _ Gv (m := e) (n := n) (by omega) (by omega)).symm) hi]

theorem calm_true (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hq : Quiet r)
    (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0) :
    Calm C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 18 := by
  have hsent : ∀ n < 18, ∀ j m k, afterW C ρ t j (LW (γC t r T K δ bump Gv C) n) = .send m k →
      m = C.sent t (γC t r T K δ bump Gv C) j (n + 1) := fun n hn j m k h => by
    obtain ⟨k', hk'⟩ := after_true (ρ := ρ) ok hgo hq hn j
    rw [hk'] at h; exact (PartySteps.send.inj h).1.symm
  refine ⟨fun n hn j hj => ?_, fun j hj m k h => ?_, fun n hn i hi j hj mi ki mj kj hmi hmj hie => ?_,
    fun n hn i hi m k hm hl j => ?_⟩
  · obtain ⟨k, hk⟩ := after_true (ρ := ρ) ok hgo hq hn j
    have hs := C.shape t (γC t r T K δ bump Gv C) j (n + 1)
    refine ⟨_, k, hk, hs.2.2.1.trans (sentAt_spread' _ _ _), ?_⟩
    rw [hs.1]; exact sentAt_echo_sub' _ (mem_sdiff.1 ((mem_hon t).1 hj)).1 _
  · rw [hsent 0 (by omega) j m k h, C.one]
  · rw [hsent n hn i mi ki hmi, (C.shape _ _ _ _).1, sentAt_echo]
    rw [hsent n hn j mj kj hmj, (C.shape _ _ _ _).1, sentAt_echo] at hie
    split_ifs at hie ⊢ with hc
    · unfold echo; split_ifs
      · exact (mem_sdiff.1 ((mem_hon t).1 hi)).1
      · exact mem_singleton_self _
    · simp at hie
  · have hio : i ∈ t.parties := (mem_sdiff.1 ((mem_hon t).1 hi)).1
    rw [hsent n hn i m k hm, body_true ρ T ok hgo hδ0 hi (by omega), list_true ok hgo (by omega) hio]
    simp only [histC, saidC, if_pos hio]
    exact C.entry t _ i (n + 1) _ j i
end MoulinHelped.Packed.Ablation.Walk
