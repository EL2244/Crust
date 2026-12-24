import DealtWrap.LowFirst.Proof.Read
/-! # The last step of loading -/
noncomputable section
namespace DealtWrap.LowFirst
open Common Finset Classical Function DealtWrap.Protocol
open scoped ENNReal
set_option synthInstance.maxSize 4096
attribute [local irreducible] lock check
variable {S : Setting}

theorem Inv.finish {g : Ctx S} {N n : ℕ} {j : Ideal S} (i : Inv g N n j) {m l G} (e : j.1.sets m = some G) (hl : l ∈ honest G.members)
    (no : ¬ G.holds) (ld : Loaded j.1.log m G) : Inv g N n ({ j.1 with log := j.1.log.finish m l }, j.2) := by
  have grow (k) : j.1.log.ready k ⊆ (j.1.log.finish m l).ready k := by
    by_cases c : k = m
    · subst c; simp only [Log.finish, update_self]; exact subset_insert ..
    · simp only [Log.finish, update_of_ne c]; exact Subset.rfl
  refine { i with sets := fun k G' h => ?_, ready := fun k x hx => ?_, records := fun a x y hy => ?_, tries := fun a G' h x hx => ?_ }
  · exact { i.sets k G' h with }
  · by_cases c : k = m
    · subst c
      simp only [Log.finish, update_self] at hx
      rcases mem_insert.1 hx with rfl | hx
      exacts [⟨G, e, hl, no, ld⟩, i.ready _ _ hx]
    · simp only [Log.finish, update_of_ne c] at hx
      exact i.ready _ _ hx
  · obtain ⟨r1, r2, r3, r4, r5⟩ := i.records a x y hy
    exact ⟨r1, r2, r3, fun G' h => ⟨(r4 G' h).1, (r4 G' h).2.imp_right fun q => grow _ q⟩, r5⟩
  · exact { i.tries a G' h x hx with }

theorem answers_ready (rd : Reads) (l : Party S) (m : SetNo S) (κ : Nine) : Answers (.ready l m κ) := by
  intro g N good n j i F F' one H
  have sets (h) : (j.real g h).1.sets m = (j.1.sets m).map fun G => Ring.real g ⟨G, j.1.log.vector m, h.1 m⟩ := by
    simp only [Ideal.real, Ideal.ring, Option.map_map]; rfl
  have log (h) : (j.real g h).1.log = j.1.log := rfl
  have stay (hr : ∀ h, realHost g (.ready l m κ) (j.real g h) = .pure (false, j.real g h))
      (hi : idealHost g (.ready l m κ) j = .pure (false, j)) :
      mean (j.reals g) (fun u => mean (realHost g (.ready l m κ) u) F) ≤
        mean (idealHost g (.ready l m κ) j) F' + Ψ j + (Call.ready l m κ).cost * δ S N := by
    have := idle i H false
    rw [mean_reals] at this ⊢
    simpa only [hr, hi, mean_pure] using this
  rcases e : j.1.sets m with _ | G
  · refine stay (fun h => ?_) ?_
    · simp only [realHost, under, answer, sets, e, Option.map_none, lawWith_pure, PMF.pure_map]
    · simp only [idealHost, under, simulate, e, lawWith_pure, PMF.pure_map]
  by_cases v : j.1.log.vector m l = none
  · refine stay (fun h => ?_) ?_
    · simp only [realHost, under, answer, sets, e, Option.map_some, log, v, ne_eq, not_true, if_false, lawWith_pure, PMF.pure_map]
    · simp only [idealHost, under, simulate, e, v, ne_eq, not_true, if_false, lawWith_pure, PMF.pure_map]
  obtain ⟨D, hD⟩ := Option.ne_none_iff_exists'.1 v
  obtain ⟨-, G', hG, hl, no⟩ := i.vectors _ _ D hD
  cases e.symm.trans hG
  have run := rd.run g good (p := call (.tag m κ)) (k := 1) (n := n + 4) ⟨le_rfl, fun _ => trivial⟩ i
    (F := fun r => if r.1 = G.dg then F (true, { r.2.1 with log := r.2.1.log.finish m l }, r.2.2) else F (false, r.2))
    (F' := fun r => if r.1 = G.dg then F' (true, { j.1 with table := r.2, log := j.1.log.finish m l }, j.2)
      else F' (false, j.withTable r.2)) (fun r => by split_ifs <;> exact one _) fun r hr i' => by
    have i'' := i'.mono n _ _ (Nat.le_add_right ..)
    dsimp only
    split_ifs with c
    · have ld : Loaded j.1.log m G := by
        by_contra x
        exact (i'.sets m G e).shut no x κ (c ▸ tab_holds (lawWith_call tab _ _ ▸ hr))
      have := H true _ (i''.finish e hl no ld)
      rw [mean_reals] at this ⊢
      exact this
    · exact H false _ i''
  refine le_trans (le_of_eq ?_) (run.trans (add_le_add (add_le_add (le_of_eq ?_) le_rfl) (mul_le_mul' (by norm_num [Call.cost, Call.isOracle]) le_rfl)))
  · rw [mean_reals, mean_reals]
    refine congrArg _ (funext fun h => ?_)
    simp only [realHost, under, answer, sets, e, Option.map_some, log, ne_eq, v, not_false_eq_true, if_true, mean_map,
      mean_lawWith_call_seq, lawWith_call, mean_lawWith_pure]
    refine congrArg _ (funext fun r => ?_)
    split_ifs with c c' c'
    exacts [rfl, absurd c c', absurd c' c, rfl]
  · simp only [idealHost, under, simulate, e, ne_eq, v, not_false_eq_true, if_true, mean_map, mean_lawWith_seq,
      lawWith_call, mean_lawWith_pure]
    refine Eq.trans ?_ ((congrArg (mean · _) (low_look g _ (.tag m κ) j.1.table j.2)).trans (mean_map ..)).symm
    refine congrArg _ (funext fun r => ?_)
    dsimp only
    split_ifs <;> rfl
end DealtWrap.LowFirst
