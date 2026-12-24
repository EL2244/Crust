import RobustTables.Witness.Names.Plan

/-! # The record of a list beside cheaters whose open elements are true -/
noncomputable section
namespace RobustTables.Witness.Names
open Common Common.KeyOnly SeedEngine MoulinTables MoulinTables.Wire Finset Function Classical Firm Sound Sound.Rounds
open MoulinCores (Chal)
namespace Walks
variable {p : Profile} {X : Firm p} {C C' : Finset p.Party} {Q : ℕ} {key : Key} {g : X.Fixed} {Z : X.Cheats} {u u' : Both' Z} {ε : ℝ}
  {w : X.Walk} {toss : Toss} {D : List Fp} {n : ℕ} {new : List Chal} {m : p.Party → (Terms X.R × (Fin 16 → Vec 5 Fq)) × Tags}

/-- A round in which all parties answer. -/
theorem round_all {S : Finset p.Party} {r : X.Round} {x} (h : Runs C C' Q key g Z (round S r).run u x u') :
    ∃ a, Runs C C' Q key g Z (order (.round S r)) u a u' ∧ ((∀ j ∈ S, a j ≠ none) → ∃ m, x = .ok m ∧ ∀ j ∈ S, a j = some (m j)) := by
  obtain ⟨a, v, h1, h2⟩ := path_run_lift_bind.1 h
  rcases path_run_bind.1 h2 with ⟨e, h3, rfl⟩ | ⟨_, v', h3, h4⟩
  · obtain ⟨rfl, ⟨e', n⟩ | ⟨e', -⟩⟩ := runs_raise h3
    · refine ⟨a, h1, fun ok => ?_⟩
      obtain ⟨j, hj⟩ := n
      simp only [Event.all, empty_union, mem_filter] at hj
      exact (ok j hj.1 hj.2).elim
    · cases e'
  · obtain ⟨rfl, -⟩ := runs_raise h3
    obtain ⟨rfl, rfl⟩ := h4
    refine ⟨a, h1, fun ok => ⟨_, rfl, fun j hj => ?_⟩⟩
    obtain ⟨y, e⟩ := Option.ne_none_iff_exists'.1 (ok j hj)
    rw [e]; rfl
/-- Pick leaves the record of the network alone. -/
theorem candidates_net {k : Public} {l : Listing p} {i : ℕ} {r} (h : Runs C C' Q key g Z (candidates k l toss i) u r u') : u'.1 = u.1 := by
  obtain ⟨y, v, h1, h2⟩ := path_bind.1 h
  obtain ⟨a, -, e⟩ := path_map.1 (runs_order.1 h1).1
  obtain ⟨mu, v', h3, h4⟩ := path_bind.1 h2
  obtain ⟨rfl, rfl⟩ := runs_digest h3
  obtain ⟨c, v'', h5, rfl, rfl⟩ := path_bind.1 h4
  obtain ⟨rfl, -⟩ := path_each_still (P := fun _ _ => True) (fun j x t hx => ⟨(runs_challengeOf hx).1, trivial⟩) h5
  exact (Prod.mk.inj e).2
/-- Pick leaves the record of the network alone. -/
theorem picks_net {k : Public} {l : Listing p} {L : List ℕ} {picks : List (ℕ × Option Chal)}
    (h : Runs C C' Q key g Z (L.mapM fun i => (fun r => (i, firstAdmitted fun j => (r.2 j).2)) <$> candidates k l toss i) u picks u') : u'.1 = u.1 :=
  (path_mapM (I := fun _ v => v.1 = u.1) (P := fun _ _ => True) (fun _ _ _ _ _ e hp => by
    obtain ⟨_, hq, -⟩ := path_map.1 hp
    exact ⟨(candidates_net hq).trans e, trivial⟩) h rfl).1

/-- If all open elements are true, the pads cancel and the errors are zero. -/
theorem clear_of {s : X.State} (h : ∀ j ∈ w.view.list.signers, w.opens j = below w.height (padded C C' key g s.2.1.desk s.2.2 w.view w.chals j)) :
    Clear C' key g w s := by
  have pads : ∑ j ∈ w.view.list.signers, ∑ l ∈ w.view.list.signers.erase j, signed j l (g.pairPads C j w.view l) = 0 := by
    rw [← SeedEngine.Proof.Pad.sum_signed w.view.list.signers fun e => ((trail w.view).map fun y => spread y (After.kept y (g.pads C y e))).sum]
    exact sum_congr rfl fun j _ => sum_congr rfl fun l _ => congrArg _ (After.gathered_eq j w.view fun y _ => g.pads C y s(j, l))
  rw [Clear, After.below_sum, sum_congr rfl (g := fun j => -below w.height (∑ l ∈ w.view.list.signers.erase j, signed j l (g.pairPads C j w.view l))) fun j hj => by
    rw [h j hj, After.below_sub, After.below_below, After.below_below, padded, After.below_add]; abel, sum_neg_distrib, ← After.below_sum, pads, After.below_zero, neg_zero]
/-- The open elements of a signer stay true over a request, if the terms outside its bodies are true. -/
theorem opens_after (h : Walking C C' key g Z toss D w u) (hh : w.height = done w.view) (b : Beside Z w.view.list u u') {j : p.Party} {m'}
    (o : w.opens j = below w.height (padded C C' key g u.2.2.1.desk u.2.2.2 w.view w.chals j))
    (e : (m j).1.1.1 = m'.1.1.1 ∧ (m j).1.1.2.1 = m'.1.1.2.1 ∧ (m j).1.1.2.2.1 = m'.1.1.2.2.1)
    (s : Stepped C C' key g u'.2.2.1.desk u'.2.2.2 (more w.view toss (D, n)) (w.chals ++ new) j m') :
    (after w toss D n new m).opens j = below (after w toss D n new m).height
      (padded C C' key g u'.2.2.1.desk u'.2.2.2 (after w toss D n new m).view (after w toss D n new m).chals j) := by
  rw [show (after w toss D n new m).height = w.height from rfl, show (after w toss D n new m).view = more w.view toss (D, n) from rfl,
    show (after w toss D n new m).chals = w.chals ++ new from rfl]
  have P := (paddedStep p X C C' key u'.2.2.1.desk u'.2.2.2 g j).2 w.view toss (D, n) w.chals new h.toss_eq h.length
  have a1 : (due w toss D n m j).1 = (due w toss D n (fun _ => m') j).1 := funext fun l => by rw [due_gate, due_gate, e.1]
  have a2 : (due w toss D n m j).2.1 = (due w toss D n (fun _ => m') j).2.1 := funext fun l => by rw [due_mask, due_mask, e.2.1]
  have a3 : (due w toss D n m j).2.2.1 = (due w toss D n (fun _ => m') j).2.2.1 := funext fun l => by rw [due_guard, due_guard, e.2.2]
  show w.opens j + spread (.step (more w.view toss (D, n))) ((due w toss D n m j).1, (due w toss D n m j).2.1, (due w toss D n m j).2.2.1, 0) = _
  rw [a1, a2, a3, P.1, After.below_add, padded_beside b, ← o, spread_due (m := fun _ => m') s, hh]
/-- With zero errors the summed chain of each signer is its own. -/
theorem chain_all (fine : X.Fine C C' ε) (h : Walking C C' key g Z toss D w u) (hh : w.height = done w.view)
    (c : Chained ∅ C' g w u'.2.2.1.desk) (h' : Walking C C' key g Z toss (reply w toss D n m) (after w toss D n new m) u')
    (e : Clear C' key g (after w toss D n new m) u'.2) (lt : sent (more w.view toss (D, n)) < done (more w.view toss (D, n))) :
    ∀ j ∈ w.view.list.signers, (after w toss D n new m).chain j = chainAt C' g u'.2.2.1.desk (more w.view toss (D, n)) w.height j := by
  intro j hS
  obtain ⟨-, -, T3, T4, -⟩ := termSums p X ε C' key u'.2.2.1.desk u'.2.2.2 g (more w.view toss (D, n)) (w.chals ++ new) fine.ok fine.card h'.form.card h'.within
  obtain ⟨-, E2, -, E4⟩ := sums_eq h'.shut e
  have s := sent_more w.view toss (D, n); have d := done_more w.view toss (D, n)
  have tt := toss_true termSums fine h' e
  have nt := numbers_true termSums fine h' e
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
  have cj := c j (by rwa [sdiff_empty])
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
/-- A request keeps the list. -/
theorem after_list : (after w toss D n new m).view.list = w.view.list := by unfold Rounds.after; dsimp only
/-- The record after a request is straight. -/
theorem straight_after {t : Twist X} {u : Here C key t} (z : Zero u.2)
    (o : ∀ j ∈ w.view.list.signers ∩ C, (after w toss D n new m).opens j = below (after w toss D n new m).height
      (padded C C' key g u.2.2.1.desk u.2.2.2 (after w toss D n new m).view (after w toss D n new m).chals j))
    (c : Chained ∅ C' g (after w toss D n new m) u.2.2.1.desk) (rc : Recalls C g (more w.view toss (D, n)) (w.chals ++ new) u.1.own) (s : t.seed = 0 ∨ w.height = 0) :
    Straight C C' key g t (after w toss D n new m) u :=
  ⟨z, fun j hj => o j (by rwa [after_list] at hj), c, rc, s⟩
/-- Chains that are true at all signers are true at the honest ones. -/
theorem chained_less {W : Desk X.R} (c : Chained ∅ C' g w W) : Chained C C' g w W := fun j hj => c j (by rw [sdiff_empty]; exact (mem_sdiff.1 hj).1)
end Walks

end RobustTables.Witness.Names
