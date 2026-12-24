import RobustTables.Proof.Sound.RoundsWalk

/-! # Progress: the chains after a request -/
noncomputable section
namespace RobustTables.Sound.Rounds
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm
open MoulinCores (Chal bits Valid)
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {ε : ℝ}
  {w : X.Walk} {toss : Toss} {D : List Fp} {n : ℕ} {new : List Chal} {m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags}

/-- If the errors of a dispute are zero, the open elements outside bodies sum to the true terms. -/
theorem sums_eq {S : Finset p.Party} {h : ℕ} {t o : p.Party → X.Opens} (shut : ∀ j, below h (o j) = o j) (e : below h (∑ j ∈ S, (t j - below h (o j))) = 0) :
    (∑ j ∈ S, t j).1 = ∑ j ∈ S, (o j).1 ∧ (∀ l, (∑ j ∈ S, t j).2.1 l = ∑ j ∈ S, (o j).2.1 l) ∧
      (∀ i, (∑ j ∈ S, t j).2.2.1 i = ∑ j ∈ S, (o j).2.2.1 i) ∧ ∀ i l, (∑ j ∈ S, t j).2.2.2.1 i l = ∑ j ∈ S, (o j).2.2.2.1 i l := by
  simp only [shut, sum_sub_distrib] at e
  have e1 : (∑ j ∈ S, t j).1 - (∑ j ∈ S, o j).1 = 0 := congrArg (·.1) e
  have e2 : (∑ j ∈ S, t j).2.1 - (∑ j ∈ S, o j).2.1 = 0 := congrArg (·.2.1) e
  have e3 : (∑ j ∈ S, t j).2.2.1 - (∑ j ∈ S, o j).2.2.1 = 0 := congrArg (·.2.2.1) e
  have e4 : (∑ j ∈ S, t j).2.2.2.1 - (∑ j ∈ S, o j).2.2.2.1 = 0 := congrArg (·.2.2.2.1) e
  rw [sub_eq_zero] at e1 e2 e3 e4
  refine ⟨?_, fun l => ?_, fun i => ?_, fun i l => ?_⟩
  · rw [e1, Prod.fst_sum]
  · rw [e2, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
  · rw [e3, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply]
  · rw [e4, Prod.snd_sum, Prod.snd_sum, Prod.snd_sum, Prod.fst_sum, Finset.sum_apply, Finset.sum_apply]
/-- The errors of a dispute on the record `w` are zero. -/
def Clear (C' : Finset p.Party) (key : Key) (g : X.Fixed) (w : X.Walk) (s : X.State) : Prop := below w.height (∑ j ∈ w.view.list.signers,
  (terms C' s.2.1.desk (values key s.2.2) (g.secrets w.view.list) w.view w.chals j - below w.height (w.opens j))) = 0
theorem toss_true (ts : TermSums) (fine : X.Fine C C' ε) (h : Walking C C' key g Z toss D w u) (e : Clear C' key g w u.2) :
    toss = u.2.2.2.coins w.view.list.coin := by
  have T := (ts p X ε C' key u.2.2.1.desk u.2.2.2 g w.view w.chals fine.ok fine.card h.form.card h.within).1
  exact fine.ok.rings.enc (h.coin.symm.trans ((sums_eq h.shut e).1.symm.trans T))
theorem numbers_true (ts : TermSums) (fine : X.Fine C C' ε) (h : Walking C C' key g Z toss D w u) (e : Clear C' key g w u.2) :
    ∀ k < done w.view, TrueAt key u.2.2.2 w.view w.chals k := by
  intro k hk
  have le := done_le w.view; have := h.within.1; have := h.within.2
  have T := (ts p X ε C' key u.2.2.1.desk u.2.2.2 g w.view w.chals fine.ok fine.card h.form.card h.within).2.1 ⟨k, by omega⟩ (by show k < _; omega)
  obtain ⟨n1, -, n3⟩ := h.numbers
  have := ((sums_eq h.shut e).2.2.1 ⟨k, by omega⟩).trans (n3 _)
  rw [List.getD_append _ _ _ _ (by show k < _; omega)] at this
  exact this.symm.trans T

/-- With zero errors the summed chain of an honest signer is its own. -/
theorem chain_true (ts : TermSums) (fine : X.Fine C C' ε) (h : Walking C C' key g Z toss D w u) (hh : w.height = done w.view)
    (c : Chained C C' g w u'.2.2.1.desk) (h' : Walking C C' key g Z toss (reply w toss D n m) (after w toss D n new m) u')
    (e : Clear C' key g (after w toss D n new m) u'.2) (lt : sent (more w.view toss (D, n)) < done (more w.view toss (D, n))) :
    ∀ j ∈ w.view.list.signers \ C, (after w toss D n new m).chain j = chainAt C' g u'.2.2.1.desk (more w.view toss (D, n)) w.height j := by
  intro j hj
  have hS := (mem_sdiff.1 hj).1
  obtain ⟨-, -, T3, T4, -⟩ := ts p X ε C' key u'.2.2.1.desk u'.2.2.2 g (more w.view toss (D, n)) (w.chals ++ new) fine.ok fine.card h'.form.card h'.within
  obtain ⟨-, E2, -, E4⟩ := sums_eq h'.shut e
  have s := sent_more w.view toss (D, n); have d := done_more w.view toss (D, n)
  have tt := toss_true ts fine h' e
  have nt := numbers_true ts fine h' e
  have short : done w.view < 16 := by
    have a1 := done_le (more w.view toss (D, n))
    have a2 : ((more w.view toss (D, n)).steps.map (·.2)).sum ≤ w.view.list.positions.length := h'.within.1
    have a3 : w.view.list.positions.length ≤ 16 := h'.within.2
    omega
  have gate (z : done w.view = 0) : (total w toss D n m).1 j = (chainAt C' g u'.2.2.1.desk w.view w.height j).1 := by
    have a1 : (total w toss D n m).1 j = ∑ i ∈ w.view.list.signers, ((after w toss D n new m).opens i).2.1 j := by
      simp only [after_gate, h.gates z, Pi.zero_apply, zero_add, total_gate]
    exact a1.trans ((E2 j).symm.trans (T3 (by omega) (by omega) tt j hS))
  have guard (k : j ∈ keepers w.view.list.signers) : (total w toss D n m).2.2.1 j =
      ((u'.2.2.1.desk.setting []).kit w.view (done w.view)).guardKey C' ((g.secrets w.view.list).2 (.ofNat 16 (done w.view))) j := by
    have a1 : (total w toss D n m).2.2.1 j = ∑ i ∈ w.view.list.signers, ((after w toss D n new m).opens i).2.2.2.1 (.ofNat 16 (done w.view)) j := by
      simp only [after_guard, h.guards (.ofNat 16 (done w.view)) (ofNat_val short).ge, zero_add, s, ofNat_val short, if_true, total_guard]
    have a2 := T4 lt nt j k
    rw [s] at a2
    exact a1.trans ((E4 _ j).symm.trans a2)
  have cj := c j hj
  rw [chainAt_more]
  show (if sent (more w.view toss (D, n)) = 0 then _ else _, if sent (more w.view toss (D, n)) < done (more w.view toss (D, n)) ∧ _ then _ else _, _) = _
  rw [s, d]
  by_cases z : done w.view = 0
  · rw [if_pos z] at cj
    have c1 : (w.chain j).2.1 = (chainAt C' g u'.2.2.1.desk w.view w.height j).2.1 := by
      rw [cj]; simp only [chainAt, Setting.chain, starts_zero z, List.map_nil, ite_self]
    have c2 : (w.chain j).2.2 = (chainAt C' g u'.2.2.1.desk w.view w.height j).2.2 := by
      rw [cj, hh, z]; rfl
    rw [if_pos z, gate z, c1, c2]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only; split
    · rename_i k; rw [guard k.2]
    · exact (List.append_nil _).symm
  · rw [if_neg z] at cj
    rw [if_neg z, cj]
    refine Prod.ext rfl (Prod.ext ?_ rfl)
    dsimp only; split
    · rename_i k; rw [guard k.2]
    · exact (List.append_nil _).symm

/-- A request that releases nothing keeps the chains. -/
theorem chained_still {W : Desk X.R} (c : Chained C C' g w W) (le : ¬ sent (more w.view toss (D, n)) < done (more w.view toss (D, n))) :
    Chained C C' g (after w toss D n new m) W := by
  intro j hj
  have cj := c j hj
  have s := sent_more w.view toss (D, n); have d := done_more w.view toss (D, n); have := done_le w.view
  show if done (more w.view toss (D, n)) = 0 then ((after w toss D n new m).chain j).2 = _ else _ = chainAt C' g W (more w.view toss (D, n)) w.height j
  have e : (after w toss D n new m).chain j = (if done w.view = 0 then (total w toss D n m).1 j else (w.chain j).1, (w.chain j).2) := by
    show (if sent (more w.view toss (D, n)) = 0 then _ else _, if sent (more w.view toss (D, n)) < done (more w.view toss (D, n)) ∧ _ then _ else _, _) = _
    rw [if_neg fun k : _ ∧ _ => le k.1, s]
  rw [e]
  split
  · rwa [if_pos (by omega)] at cj
  · rw [if_neg (by omega)] at cj
    rw [if_neg (by omega), chainAt_more, if_neg fun k => by omega, List.append_nil, ← cj]

end RobustTables.Sound.Rounds
