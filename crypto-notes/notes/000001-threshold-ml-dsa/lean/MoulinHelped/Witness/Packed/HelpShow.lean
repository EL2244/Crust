import MoulinHelped.Witness.Packed.AtLock
open MoulinHelped.Witness
noncomputable section
namespace MoulinHelped.Packed.Wit
open Classical Finset Function MoulinHelped Shared.Games Moulin.Proof Common
variable {g : Oracles} {z : Play five} {key : KeyInfo}

theorem help_first (hk : KeyFive g five z key) : ∃ (T : Table five) (δ : Row → ℕ → Pair) (ys : List (Move five))
    (w₂ : World five), Goes (tk key) (γOf (tk key) (hubK (tk key) z.1.runs.length) T (dithOf (tk key) δ)) 17 ∧
    Witness.Path Task.plan g z ys (w₂, z.2) ∧
    HalfK (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ) (numberedC (tk key) z.1.runs.length) 1 ∅ w₂ := by
  obtain ⟨h5, hhome, -, hst, hrep, hfit, ⟨hroom1, hroom2, hroom3⟩, hnamed, -, -⟩ := hk
  have ht : Ok (tk key) := tp_pack hhome
  have hs : Sized (tk key) := sizes _ _ ht
  obtain ⟨δ, hδ⟩ := exists_dith
  obtain ⟨T, hT⟩ := lucky ht hs (shifts sizes) (hubK (tk key) z.1.runs.length) (dithOf (tk key) δ)
  have hg := goes_all ht causal trueRun hs (hubK_aud _ _) hT 17 le_rfl
  have hold : (tk key).parties = univ := by show five.members key.committee = _; rw [hhome, five_on0]
  have htakes : ∀ j ∈ hon (tk key), (later five g).takes (tk key) j z.2 = true := by
    intro j hj
    obtain ⟨v, hv⟩ := hst j (by rw [five_on0]; exact mem_sdiff.2 ⟨mem_univ _, (mem_sdiff.1 hj).2⟩)
    show (z.2.1.share (.batch (five.members key.committee) key ⟨4, 2, 3, {1, 2, 3}⟩) j).isSome = true
    simp only [State.share]
    rw [if_pos (by rw [hhome, five_on0]; exact mem_univ _), Option.isSome_map]
    exact List.find?_isSome.2 ⟨_, hv, by simp⟩
  have hcard := hon_tp_card hhome
  have hoc : #((tk key).parties ∪ (tk key).receivers) = 5 := by
    rw [hold]; show #(univ ∪ ∅ : Finset (Fin 5)) = 5; simp
  obtain ⟨w₁, hp₁, hr₁, -, htb₁, hpa₁⟩ := startsK g (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ)
    pins hδ (tp_ok hhome) z.2 htakes ((hon (tk key)).sort (· ≤ ·)) z.1 (sort_nodup _ _) (fun j hj => (mem_sort _).1 hj)
    (by rw [length_sort, hcard]; rw [hoc] at hroom1; omega)
    (fun j _ _ => by rw [hroom2]; show 0 < five.maxBatches; decide)
  have hun : w₁.tables.lookup (ridK (tk key) (vw (tk key) (hubK (tk key) z.1.runs.length) T δ)) = none := by
    rw [htb₁]
    exact lookup_none' _ _ fun p hp he => hroom3 p.1 (List.mem_map_of_mem hp) (by rw [he]; rfl)
  have hw₁ := first_halfK (tk key) T δ _ z.1 w₁ hr₁ hnamed hun
  have hlen₁ : w₁.runs.length = z.1.runs.length + 4 := by rw [hr₁]; simp [hcard]
  obtain ⟨xs, w₂, hp₂, hw₂, -, -, -⟩ := roundsK g (tk key) T δ _ pins hδ (viewK_honest _ _ _ _)
    (numberedC (tk key) z.1.runs.length) (numberedC_inj _ _) (card_pos.1 (by rw [hcard]; norm_num))
    (calmK ht (hubK_ok _ _) hg) z.2 1 0 w₁ (by omega) hw₁
    (fun m _ hm j _ => let ⟨k, hk⟩ := after_runK ht (hubK_ok _ _) (show m + 1 < 18 by omega) (hg.mono (by omega)) j; ⟨_, k, hk⟩)
    (fun _ _ j hj => by
      rw [vw_nonces]
      refine ⟨by simp [hubK, hj], fun j' i h => ?_⟩
      by_cases hj' : j' ∈ hon (tk key)
      · simp [hubK, hj'] at h
        subst h
        have := List.idxOf_lt_length_of_mem ((mem_sort (· ≤ ·)).2 hj')
        rw [length_sort, hcard] at this
        rw [hlen₁]; simp only [numberedC]; omega
      · simp [hubK, hj'] at h)
  exact ⟨T, δ, _, w₂, hg, Path.append g hp₁ hp₂, by simpa using hw₂⟩

theorem help_shows : ShowsLifts five g := by
  intro z key hk
  have hhome := hk.2.1
  obtain ⟨T, δ, ys, w₂, hg, hp, hw⟩ := help_first hk
  have ht := tp_pack hhome
  have hs3 : s3 ∈ hon (tk key) := (hon_five hhome).2 (by decide)
  have hr := hw.runs s3 hs3
  simp only [notMem_empty, if_false] at hr
  obtain ⟨k, hk1⟩ := after_runK ht (hubK_ok _ _) (T := T) (δ := δ) (show 1 < 18 by omega) (hg.mono (by omega)) s3
  obtain ⟨hwait, hhead⟩ := runK_wait (tk key) T δ _ hk1 (fun h => absurd h (by omega))
  refine ⟨ys, (w₂, z.2), _, _, hp, hr, by rw [runK_dg]; rfl, ?_, ?_, ?_⟩
  · rw [runK_seat, tk_holders hhome]; simp [three, s3]
  · rw [runK_seat, mem_C]; decide
  · have hcond : (runK (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ) 1 s3).wait.isSome ∧
        (runK (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ) 1 s3).transcript.task.attempts ≠ 0 ∧
        (runK (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ) 1 s3).transcript.past ≠ [] ∧
        ∀ y ∈ (runK (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ) 1 s3).log.head?,
          ¬ y.1.step matches .commit := by
      refine ⟨by simp [hwait], by rw [runK_dg]; simp [DK, tk, tp, Task.attempts], by rw [runK_dg]; simp [DK, LK], ?_⟩
      intro y hy
      rw [hhead, Option.mem_some_iff] at hy
      subst hy
      simp [sentAt_step]
    set a := runK (tk key) T δ (vw (tk key) (hubK (tk key) z.1.runs.length) T δ) 1 s3 with ha
    refine ⟨(Response.disclosed (w₂.own a).streams a.own.2,
      { w₂ with runs := w₂.runs.set (numberedC (tk key) z.1.runs.length s3) ({ a with wait := none } : PrepRun five) },
      z.2), ?_, rfl⟩
    simp only [step, answer, hr]
    split_ifs with h
    · exact (PMF.mem_support_map_iff _ _ _).2 ⟨_, (PMF.mem_support_pure_iff _ _).2 rfl, rfl⟩
    · exact absurd hcond h
end MoulinHelped.Packed.Wit
