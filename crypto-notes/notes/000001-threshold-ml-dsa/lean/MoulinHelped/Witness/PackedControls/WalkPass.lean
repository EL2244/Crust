import MoulinHelped.Witness.PackedControls.WalkRounds
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Ablation.Walk
open Classical Finset Function Shared.Games Moulin.Proof Common
open MoulinHelped.Ablation.Game (Member answerC stepC)
variable {G : Setup} {U : Above G} {C : Copy} {ρ : Task G → Plan} {t : Task G} {T : Table G} {r : ℕ → Broadcast G}
  {K : Party G → Party G → PairStreams × PairStreams} {δ : Party G → ℕ → Pair} {bump : ℕ → Party G → Bool → MoulinMajority.Vals} {Gv : Gives G}

theorem reply18 (μ : Mode G (Laws U)) (s : U.σ) (ok : Ok t) (hgo : Goes t (γC t r T K δ bump Gv C) 17) (hq : Quiet r)
    (hδ0 : ∀ j ∈ hon t, j ∉ t.rounders → δ j = 0) {w : World G} {j : Party G} (hj : j ∈ hon t)
    (ha : w.runs[num t j]? = some (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j))
    (htags : ∀ i ∈ hon t, ∀ s k, afterW C ρ t i (LW (γC t r T K δ bump Gv C) 17) = .send s k → i ∈ s.echo →
      (i, (⟨t, (LW (γC t r T K δ bump Gv C) 17).reverse⟩ : Transcript G),
        (s.body (ownT T (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 i))).entry) ∈ w.tags)
    (hlook : w.tables.lookup (ridC t (γC t r T K δ bump Gv C)) = some T) :
    stepC C.mem true ρ μ (.reply (num t j) (γC t r T K δ bump Gv C 18) (pC C t r T K δ bump Gv 18 j)) (w, s) =
      PMF.map (fun r => (r.1.1, r.1.2, r.2)) ((w.settle μ (num t j)
        (Witness.heard (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j) (γC t r T K δ bump Gv C 18)
          (pC C t r T K δ bump Gv 18 j) (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2)
        (if j ∈ t.holders then .done (ended t (γC t r T K δ bump Gv C)) else .fail)).run s) := by
  have hcalm := calm_true (ρ := ρ) (T := T) ok hgo hq hδ0
  obtain ⟨k17, hk17⟩ := after_true (ρ := ρ) ok hgo hq (n := 17) (by omega) j
  have hwait := runC_wait C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ hk17 (by omega)
  have htake : (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).take w.tags
      (fun i => (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.past.length = 2 ∧
        w.KeysDiffer (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j) i)
      (γC t r T K δ bump Gv C 18) (pC C t r T K δ bump Gv 18 j) =
      some (.inr (k17 (γC t r T K δ bump Gv C 18) (γC t r T K δ bump Gv C 18).list)) := by
    obtain ⟨m', k', hm', hs, hsub⟩ := hcalm.fly 17 (by omega) j hj
    rw [hk17] at hm'; obtain ⟨rfl, rfl⟩ := PartySteps.send.inj hm'
    refine take_ok _ _ _ _ _ hwait.1 hwait.2 hs (fun hl => ?_) (honestP.bad _ j) fun i hi hiC => ⟨?_, ?_⟩
    · rw [runC_seat, hcalm.entry 17 (by omega) j hj _ k17 hk17 (.inl hl) j]
    · rintro ⟨h2, -⟩; rw [runC_dg_len] at h2; omega
    · have hio : i ∈ hon t := (mem_hon t).2 (mem_sdiff.2 ⟨hsub (mem_of_mem_erase hi), hiC⟩)
      obtain ⟨mi, ki, hmi, -, -⟩ := hcalm.fly 17 (by omega) i hio
      have hie : i ∈ mi.echo := hcalm.echo 17 (by omega) i hio j hj mi ki _ k17 hmi hk17 (mem_of_mem_erase hi)
      refine ⟨_, htags i hio mi ki hmi hie, rfl, (runC_dg C ρ t T _ _ δ 17 j).symm, ?_⟩
      dsimp only
      rw [runC_seat, hcalm.entry 17 (by omega) i hio mi ki hmi (.inr ⟨i, hie⟩) j]
  have hnon : (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.past.length = 0 →
      (γC t r T K δ bump Gv C 18).nonces (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).party =
        .inl (num t j) ∧ ∀ j' i, (γC t r T K δ bump Gv C 18).nonces j' = .inl i → i < w.runs.length := fun h => by
    rw [runC_dg_len] at h; omega
  have hdg : (⟨(runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.task, γC t r T K δ bump Gv C 18 ::
      (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.past⟩ : Transcript G) =
      ⟨t, (LW (γC t r T K δ bump Gv C) 18).reverse⟩ := by
    rw [runC_dg]; simp [LW_succ]
  rw [reply_eqC C.mem true ρ μ T 0 w s (num t j) _ _ _ ha htake hnon (fun I hI hl => ?_) (fun hc => ?_)]
  · have hnoted : w.noted ⟨(runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.task, γC t r T K δ bump Gv C 18 ::
        (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.past⟩ T = w := by
      rw [hdg]; unfold World.noted; rw [rid_LW]; simp [hlook]
    have hd : (if (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.past.length = 1 ∧
        (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).party ∈
          (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.task.rounders ∧
        (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).transcript.task.attempts ≠ 0 then 0
        else (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2) =
        (runC C ρ t T (γC t r T K δ bump Gv C) (pC C t r T K δ bump Gv) δ 17 j).own.2 := by
      rw [if_neg (by rw [runC_dg_len]; omega)]
    have hend : k17 (γC t r T K δ bump Gv C 18) (γC t r T K δ bump Gv C 18).list =
        if j ∈ t.holders then .done (ended t (γC t r T K δ bump Gv C)) else .fail := by
      have hd18 := (C.stages G t ok (ρ t) j ⟨t, (LW (γC t r T K δ bump Gv C) 18).reverse⟩ rfl).2.1
      simp only [List.length_reverse, LW_length] at hd18
      have hgo' : Goes t (⟨t, (LW (γC t r T K δ bump Gv C) 18).reverse⟩ : Transcript G).reply 17 :=
        (goes_congr fun e he => (reply_true hq (by omega) (by omega)).symm).1 hgo
      have h1 := (hd18 le_rfl hgo').1
      rw [gots_LW, ← afterW, afterW_succ, hk17] at h1
      simp only [PartySteps.after_fly_cons, PartySteps.after_nil] at h1
      rw [h1, ended_congr (reply_true hq (by omega) (by omega)) (reply_true hq (by omega) (by omega))
        (reply_true hq (by omega) (by omega))]
    rw [hnoted, hd, hend]
  · exfalso
    rw [hdg, rid_LW] at hI; cases hI
    rw [hlook] at hl; simp at hl
  · exfalso
    rw [runC_dg_len] at hc; omega

variable {γ : ℕ → Broadcast G} {p : ℕ → Party G → Private G} {v : Party G → ℕ → Pair}
theorem WorldAt.run_at {w : World G} (hw : WorldAt C ρ t T γ p v 17 w) {j : Party G} (hj : j ∈ hon t) :
    w.runs[num t j]? = some (runC C ρ t T γ p v 17 j) := by
  rw [hw.runs, List.getElem?_map, show (hon t)[num t j]? = some j from List.getElem?_idxOf hj]; rfl
theorem WorldAt.tags17 {w : World G} (hw : WorldAt C ρ t T γ p v 17 w) : ∀ i ∈ hon t, ∀ s k,
    afterW C ρ t i (LW γ 17) = .send s k → i ∈ s.echo →
      (i, (⟨t, (LW γ 17).reverse⟩ : Transcript G), (s.body (ownT T (runC C ρ t T γ p v 17 i))).entry) ∈ w.tags :=
  fun i hi s k hs hie => hw.tags i hi 17 le_rfl s k (by rw [gotsTo_eq]; exact hs) hie
end MoulinHelped.Packed.Ablation.Walk
