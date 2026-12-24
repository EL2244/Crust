import MoulinHelped.Witness.PackedControls.WalkBuild
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
variable {G : Setup} {t : Task G} {r : ℕ → Broadcast G} {T : Table G} {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair}
  {bump : ℕ → Party G → Bool → MoulinMajority.Vals} {Gv : Gives G} (C : Copy) {δh : Party G → ℕ → Pair}

theorem hub_build (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hGv : GvAlike Gv) (hδ : ∀ j ∈ G.corrupt, δh j = δ j)
    {hb : ℕ → Party G → Message G} {N : ℕ} (hN : N ≤ 18) (hhb : ∀ e, 1 ≤ e → e ≤ N → ∀ j ∈ t.parties \ G.corrupt, hb e j = histC C t r T K δ bump Gv e j) : ∀ n ≤ N,
    (hubBuild C t r K δh bump Gv hb n).1 = (buildS t r T K δ bump (saidC t C) Gv n).1 ∧
      ∀ j ∈ G.corrupt, (hubBuild C t r K δh bump Gv hb n).2 j = (buildS t r T K δ bump (saidC t C) Gv n).2 j
  | 0, _ => ⟨rfl, fun j hj => by simp only [hubBuild, buildS, own₀C, hj, or_true, if_true, hδ j hj]⟩
  | n + 1, hn => by
    obtain ⟨h1, h2⟩ := hub_build ok hgo hGv hδ hN hhb n (by omega)
    have hs : ∀ (γ : ℕ → Broadcast G), (∀ e ≤ n, γ e = (buildS t r T K δ bump (saidC t C) Gv n).1 e) → ∀ m, 1 ≤ m → m ≤ n + 1 →
        ∀ j, saidH t C hb γ (hubBuild C t r K δh bump Gv hb n).2 m j =
          saidC t C γ (buildS t r T K δ bump (saidC t C) Gv n).2 m j := by
      intro γ hγ m hm hmn j
      by_cases hj : j ∈ t.parties \ G.corrupt
      · simp only [saidH, if_pos hj]
        rw [hhb m hm (by omega) j hj]
        simp only [saidC, if_pos (mem_sdiff.1 hj).1]
        refine (said_stage C ok hgo hm (by omega) hmn (by omega) γ (fun e he => (hγ e (by omega)).trans ?_) (mem_sdiff.1 hj).1).symm
        exact (buildS_fst_le t r T K δ bump _ Gv (by omega : e ≤ n) (by omega : n ≤ 18)).symm
      · simp only [saidH, if_neg hj, saidC]
        split_ifs with ho
        · rw [h2 j (by by_contra hc; exact hj (mem_sdiff.2 ⟨ho, hc⟩))]
        · rfl
    have hpast : ∀ (γ : ℕ → Broadcast G), (∀ e ≤ n, γ e = (buildS t r T K δ bump (saidC t C) Gv n).1 e) → ∀ m < 3, m + 1 < n + 1 →
        (pastS (saidH t C hb) γ (hubBuild C t r K δh bump Gv hb n).2).rounds[m]? =
          (pastS (saidC t C) γ (buildS t r T K δ bump (saidC t C) Gv n).2).rounds[m]? := by
      intro γ hγ m hm hmn
      simp only [pastS]
      interval_cases m <;> simp only [List.map_cons, List.map_nil, List.getElem?_cons_zero, List.getElem?_cons_succ] <;>
        congr 2 <;> funext j <;> exact hs γ hγ _ (by omega) (by omega) j
    have e1 : ∀ j, saidH t C hb (buildS t r T K δ bump (saidC t C) Gv n).1
        (hubBuild C t r K δh bump Gv hb n).2 (n + 1) j =
        saidC t C (buildS t r T K δ bump (saidC t C) Gv n).1 (buildS t r T K δ bump (saidC t C) Gv n).2 (n + 1) j :=
      hs _ (fun _ _ => rfl) (n + 1) (by omega) le_rfl
    have hr : replyS t r (saidH t C hb) (buildS t r T K δ bump (saidC t C) Gv n).1
        (hubBuild C t r K δh bump Gv hb n).2 (n + 1) =
        replyS t r (saidC t C) (buildS t r T K δ bump (saidC t C) Gv n).1 (buildS t r T K δ bump (saidC t C) Gv n).2 (n + 1) := by
      by_cases h11 : n + 1 = 11
      · have ep : pastS (saidH t C hb) (buildS t r T K δ bump (saidC t C) Gv n).1
            (hubBuild C t r K δh bump Gv hb n).2 =
            pastS (saidC t C) (buildS t r T K δ bump (saidC t C) Gv n).1 (buildS t r T K δ bump (saidC t C) Gv n).2 := by
          have f : ∀ m, 1 ≤ m → m ≤ 3 → saidH t C hb (buildS t r T K δ bump (saidC t C) Gv n).1
              (hubBuild C t r K δh bump Gv hb n).2 m =
              saidC t C (buildS t r T K δ bump (saidC t C) Gv n).1 (buildS t r T K δ bump (saidC t C) Gv n).2 m :=
            fun m hm hm3 => funext (hs _ (fun _ _ => rfl) m hm (by omega))
          simp only [pastS, List.map_cons, List.map_nil, f 1 le_rfl (by omega), f 2 (by omega) (by omega), f 3 (by omega) le_rfl]
        simp only [replyS, e1, ep]
        rw [← h11]
        rw [show saidH t C hb (buildS t r T K δ bump (saidC t C) Gv n).1
            (hubBuild C t r K δh bump Gv hb n).2 (n + 1) = _ from funext e1]
      · simp only [replyS, e1, h11, if_false]
    have h1' : (hubBuild C t r K δh bump Gv hb (n + 1)).1 = (buildS t r T K δ bump (saidC t C) Gv (n + 1)).1 := by
      show Function.update (hubBuild C t r K δh bump Gv hb n).1 (n + 1)
          (replyS t r (saidH t C hb) (hubBuild C t r K δh bump Gv hb n).1
            (hubBuild C t r K δh bump Gv hb n).2 (n + 1)) = _
      rw [h1, hr]; rfl
    have hγ' : ∀ e ≤ n, (buildS t r T K δ bump (saidC t C) Gv (n + 1)).1 e = (buildS t r T K δ bump (saidC t C) Gv n).1 e :=
      fun e he => buildS_fst_succ t r T K δ bump _ Gv n e (by omega)
    refine ⟨h1', fun j hj => ?_⟩
    show fillS t bump (saidH t C hb) Gv (hubBuild C t r K δh bump Gv hb (n + 1)).1
        (hubBuild C t r K δh bump Gv hb n).2 (n + 1) j =
      fillS t bump (saidC t C) Gv (buildS t r T K δ bump (saidC t C) Gv (n + 1)).1 (buildS t r T K δ bump (saidC t C) Gv n).2 (n + 1) j
    rw [h1']
    have hd : n ≠ 0 → ∀ b, dueS (saidH t C hb) Gv (buildS t r T K δ bump (saidC t C) Gv (n + 1)).1
        (hubBuild C t r K δh bump Gv hb n).2 (n + 1) b j =
        dueS (saidC t C) Gv (buildS t r T K δ bump (saidC t C) Gv (n + 1)).1 (buildS t r T K δ bump (saidC t C) Gv n).2 (n + 1) b j := by
      intro hn0 b
      unfold dueS
      rw [show saidH t C hb (buildS t r T K δ bump (saidC t C) Gv (n + 1)).1
          (hubBuild C t r K δh bump Gv hb n).2 (n + 1) =
          saidC t C (buildS t r T K δ bump (saidC t C) Gv (n + 1)).1 (buildS t r T K δ bump (saidC t C) Gv n).2 (n + 1) from
        funext (hs _ hγ' (n + 1) (by omega) le_rfl)]
      exact congrFun (congrFun (hGv _ _ (n + 1) _ (by omega) fun m hm hmn => hpast _ hγ' m hm hmn) b) j
    by_cases hn1 : n = 0
    · subst hn1
      simp only [fillS, h2 j hj, zero_add, Nat.sub_self, Task.hands_zero]
    simp only [fillS, h2 j hj, hd hn1]
end MoulinHelped.Packed.Ablation.Walk
