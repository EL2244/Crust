import Ml87.Glaze.Groups.Proof.Pool.SimJoinValues
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimJoin` for keys on small groups.
/-! # The last hop at the step that joins a pool -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {i : Party Γ.ρ} {id : Sid}

theorem opL_join (sent S B) (a : Vault Γ × Below Γ) : opL ν C Qa k i sent (.join id S B) a =
    (topHost ν C Qa (.inl (.ask i sent (.join id S B))) a.2).bind fun r => if r.1 = true then
      (listing a.1.key i S B).bind fun d => (topHost ν C Qa (.inl (.ask i sent (.enter id (listOf d).leaves))) r.2).map fun r' =>
        (true, Vault.filled a.1 id (listOf d), r'.2)
      else .pure (false, a.1, r.2) := by
  simp only [opL, under, operating]
  rw [lawWith_via, operate_join]
  simp only [mid, lawWith_call, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  split_ifs
  · rw [PMF.map_bind]
    exact congrArg _ (funext fun d => PMF.map_comp ..)
  · exact PMF.pure_map ..
theorem opR_join (run pair sent x S B) (a : (Rounds Γ × Stand Γ) × Game₁ Γ) : opR ν C Qa Qs i run pair sent x (.join id S B) a =
    (lawWith (lowR ν C Qa Qs (some i)) (adapt true i pair sent (.inr (.join id S B)) a.1.1) (a.1.2, a.2)).bind fun r => if r.1.1 = true then
      (checkHost Qa Qs (.step i run (.inr (.join id S B))) r.2.2).bind fun y =>
        if y.1.elim .refused (·.1) = .done then
          (lawWith (lowR ν C Qa Qs (some i)) (adapt true i pair sent (.inr (.enter id fun _ => none)) r.1.2) (r.2.1, y.2)).map fun e =>
            (true, (e.1.2, e.2.1), e.2.2)
        else .pure (false, (r.1.2, r.2.1), y.2)
      else .pure (false, (r.1.2, r.2.1), r.2.2) := by
  simp only [opR, under, relay]
  rw [lawWith_seq, lawWith_map, lawWith_under, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨_ | _, ρ⟩, g, G⟩ := r
  · simp [PMF.pure_map]
  · simp only [Function.comp, if_true, Joined.stepping, move, bind_map_left, lawWith_call_seq, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    split_ifs
    · rw [lawWith_map, lawWith_map, lawWith_under, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    · exact PMF.pure_map ..
/-- The request is of a form that no party takes. -/
abbrev Void (S : Finset (Party Γ.ρ)) (B : Order Γ) : Prop := B.blocks = 0 ∨ #S ≠ B.line.T' ∨ 2 ^ 17 ≤ B.size
theorem left_join {run S B} {s : Left Γ ν} (h : Runs C Qa Qs s.log i run (.inr (.list id S B))) :
    left ν C Qa Qs k (.step i run (.inr (.list id S B))) s = if ¬ Void S B ∧ (s.ledger i).pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row then
      (opL ν C Qa k i (fun _ => true) (.join id S B) (s.vault i, s.2)).map fun r =>
        let y : Said₂ Γ := if r.1 = true then .listed ((r.2.2.2.1.seats i id).elim 0 (·.own)) else .inner .refused
        (some (y, []), (s.log.add (.step i run (.inr (.list id S B)) y []),
          update s.1.2 i (if r.1 = true then Ledger.joined (s.ledger i) id S B else s.ledger i, r.2.1)), r.2.2)
    else .pure (some (.inner .refused, []), (s.log.add (.step i run (.inr (.list id S B)) (.inner .refused) []), s.1.2), s.2) := by
  rw [left_step C Qa Qs k h]
  simp only [stepping]
  by_cases v : Void S B
  · rw [if_pos v, if_neg fun e => e.1 v]; simp [PMF.pure_map]
  simp only [v, if_false, not_false_eq_true, true_and]
  rw [lawWith_seq, lawWith_within, control_join]
  split_ifs
  · rw [PMF.map_comp, PMF.bind_map, PMF.map_bind]
    refine congrArg _ (funext fun r => ?_)
    obtain ⟨_ | _, v, b⟩ := r
    · simp [PMF.pure_map]
    · simp only [Function.comp, if_true, mid]
      rw [lawWith_map, lawWith_call, top_mid]
      simp only [upper, lawWith_pure, PMF.pure_map]
      cases b.2.1.seats i id <;> rfl
  · simp [PMF.pure_map]
theorem right_join {run S B} {t : Right Γ ν} (h : Runs C Qa Qs t.log i run (.inr (.list id S B))) :
    right ν C Qa Qs k (.step i run (.inr (.list id S B))) t = if ¬ Void S B ∧ (t.st i).1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row then
      (opR ν C Qa Qs i run (t.st i).1.2.2.pair (fun _ => true) (.inr (.join id S B)) (.join id S B) (((t.st i).2, t.stand), t.2)).map fun r =>
        let y : Said₂ Γ := if r.1 = true then .listed ((r.2.1.1 id).elim 0 (·.own)) else .inner .refused
        (some (y, []), (t.log.add (.step i run (.inr (.list id S B)) y []), update t.st i (((t.st i).1.1,
          if r.1 = true then Ledger.joined (t.st i).1.2.1 id S B else (t.st i).1.2.1, (t.st i).1.2.2), r.2.1.1), r.2.1.2), r.2.2)
    else .pure (some (.inner .refused, []), (t.log.add (.step i run (.inr (.list id S B)) (.inner .refused) []), t.1.2), t.2) := by
  by_cases v : Void S B
  · simp only [right, under, standing]
    rw [if_pos h, if_neg fun e => e.1 v, show outer i (.inr (.list id S B)) (t.1.2.1 i) = pure (.inner .refused, t.1.2.1 i) from if_pos v]
    simp [PMF.pure_map]
  rw [right_inner C Qa Qs k h (by simp) (sent := fun _ => true) (y := .inr (.join id S B))
    (f := fun r => if r.1 = .done then .listed ((r.2.2 id).elim 0 (·.own)) else .inner .refused) (if_neg v)]
  simp only [ahead, lawWith_pure, PMF.pure_bind, control_join, v, not_false_eq_true, true_and]
  split_ifs
  · rw [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    obtain ⟨_ | _, r⟩ := r <;> simp
  · simp [PMF.pure_map]
theorem Runs.cap {run S B} {w : Log (pooled Γ ν)} (h : Runs C Qa Qs w i run (.inr (.list id S B))) : ∑ p ∈ insert (id, B) (joins₂ w).toFinset, p.2.size ≤ Qa := by
  refine (sum_le_sum_of_subset (insert_subset_insert _ fun p hp => ?_)).trans h.2.1.1
  obtain ⟨e, he, a⟩ := List.mem_filterMap.1 (List.mem_toFinset.1 hp)
  refine List.mem_toFinset.2 (List.mem_filterMap.2 ⟨e, he, ?_⟩)
  split at a
  exacts [a, by cases a]
theorem order_eq {B B' : Order Γ} (h : B.bare = B'.bare) (file : B.sn = B'.sn → B.file = B'.file) : B = B' := by
  have := file (congrArg Order.sn h :)
  cases B; cases B'; cases h; cases this; rfl

theorem onJoin : OnJoin := by
  rintro Γ ν C Qa Qs k x - - hx s t R
  obtain ⟨i, run, id, S, B, rfl⟩ : ∃ i run id S B, x = .step i run (.inr (.list id S B)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    case step.inr => cases x <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx
    all_goals cases hx
  by_cases runs : Runs C Qa Qs s.log i run (.inr (.list id S B))
  swap
  · rw [left_refused C Qa Qs k runs, right_refused C Qa Qs k (R.log ▸ runs)]; exact Coupled.pure (.inr ⟨rfl, R⟩)
  have hi := runs.1
  have st := R.parties.stand i hi
  have led : (t.st i).1.2.1 = s.ledger i := by rw [st]
  have T := R.tables
  have coins : t.stand.ideal.1 = s.coin.coins := congrArg Prod.fst T.ideal
  rw [left_join runs, right_join (R.log ▸ runs)]
  by_cases go : ¬ Void S B ∧ (s.ledger i).pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row
  swap
  · rw [if_neg go, if_neg (led ▸ go)]; exact Coupled.pure (.inr ⟨rfl, R.logged _ _ _ _ runs.files⟩)
  rw [if_pos go, if_pos (led ▸ go)]
  refine Coupled.map ?_
  rw [opL_join, opR_join]
  have sub {l : Finset (Sid × Order Γ)} (h : l ⊆ (joins₂ s.log).toFinset) : ∑ p ∈ insert (id, B) l, p.2.size ≤ Qa :=
    (sum_le_sum_of_subset (insert_subset_insert _ h)).trans runs.cap
  by_cases ok : ∃ c ∈ s.coin.coins id, Takes c i S B.bare
  swap
  · have no : ∀ c ∈ s.coin.coins id, ¬ Takes c i S B.bare := fun c hc e => ok ⟨c, hc, e⟩
    rw [top_join_no hi _ no, low_join_no _ _ _ (by exact coins ▸ no), PMF.pure_bind, PMF.pure_bind]
    refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    simpa only [Bool.false_eq_true, if_false, Prod.mk.eta, update_eq_self] using R.logged i run (.list id S B) (.inner .refused) runs.files
  obtain ⟨c, hc, ok⟩ := ok
  obtain ⟨rfl, order, mem, -, new⟩ := _root_.id ok
  have free : s.up.seats i id = none := by_contra fun e => by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 e
    exact new ((R.seats.sat i id p hp).session hc).2.2.1
  obtain ⟨blocks, card, small⟩ : B.blocks ≠ 0 ∧ #c.set = B.line.T' ∧ B.size < 2 ^ 17 := by simpa only [Void, not_or, not_not, not_le] using go.1
  rw [top_join_yes hi _ ⟨sub fun _ h => List.mem_toFinset.2 (R.logs.upper.subset (List.mem_toFinset.1 h)), blocks, free⟩ hc ok,
    low_join_yes _ _ _ (by exact (congrFun coins id).trans hc) ok]
  have pads := pads_along (ν := ν) C Qa Qs id hi c.set B.quartets s.key.K { s.coin with coins := update s.coin.coins id (some (took c i)) }
    (s.sec, s.toss) { t.stand with ideal := (update t.stand.ideal.1 id (some (took c i)), t.stand.ideal.2) } t.2 ⟨s.key, rfl⟩
  simp only [show joined (s.key, s.sec, s.toss) = t.stand.table from T.pool.symm, ← T.hidden] at pads
  rw [PMF.bind_map, PMF.bind_map, show (t.st i).1.2.2.pair = _ by rw [st]]
  refine Coupled.bind' pads ?_
  rintro ⟨r, _⟩ ⟨r', _⟩ ⟨⟨key, hK⟩, rfl, rfl, le, pad⟩
  have R₁ := R.base key s.sec s.toss hK le.2.1 le.2.2.1 le.2.2.2 rfl (.refl _) R.seats.secrets rfl rfl rfl rfl rfl (.refl _)
    (fun _ _ _ _ _ e => .inl e) R.low_good
  have same (l) : ∀ p ∈ s.up.seats l id, p.order = B := fun p hp => order_eq (((R.seats.sat l id p hp).session hc).2.1.symm.trans order)
    (runs.files _ _ _ rfl (id, p.order) (R.logs.upper.subset (R.seats.sat l id p hp).honest.2.2.2.1))
  obtain ⟨q, hq⟩ : ∃ q, (t.cfg.shared id).or (some { set := c.set, order := B }) = some q := by
    cases t.cfg.shared id <;> exact ⟨_, rfl⟩
  obtain ⟨P, qB⟩ := R.found hc order (R.seats.no_list hc mem hi (by simp [free])) (R.seats.no_shares hc mem hi (by simp [free])) hq same
  have free₁ : (t.cfg.state i).2.1.pools id = none := by
    have := R.parties.pools i hi id
    rw [go.2.1] at this
    generalize (t.cfg.state i).2.1.pools id = o at this
    cases this; rfl
  simp only [Function.comp, if_true]
  rw [check_join ((R.logs.corrupt i).1.not.2 hi) (sub R.logs.joins) free₁ mem go.2.2.2 (q := q) (by simpa only [poolFor, card, small, and_self, if_true] using hq)
    P.set qB (by simp [P.joined, free]) (by simp [P.honest i hi, free]), PMF.bind_map, show (t.2.1.state i).2.2.key = (s.vault i).key by rw [(R.parties.key i hi).2]]
  refine Coupled.bind' (Coupled.refl _) ?_
  rintro d _ rfl
  simp only [Function.comp, Option.elim_some, if_true]
  rw [top_enter hi _ (p := firstSeat c.set B (padWith 0 fun g => signed c.set i (r g))) (by exact sit_self ..) rfl _
      (by exact (congrFun le.2.2.1 _).trans (by simpa [free] using (R.seats.cells i id).1)) (by simpa [free] using (R.seats.secrets.names id i).1),
    low_enter hi _ _ (update_self ..) (a := (key, s.sec, s.toss)) rfl, PMF.map_comp, PMF.map_comp]
  refine coupled_maps _ fun v hv => ?_
  refine (Classical.em _).imp_right fun good => ⟨by simp [Up.entered, sit_self, Seat.entered], ?_⟩
  have L := R.logged i run (.list id c.set B) (.listed v.1) runs.files
  have := R₁.entered (pads := padWith 0 fun g => signed c.set i (r' g)) (known := padWith 0 fun g => signed c.set i (r g)) (d := listOf d) (own := v.1) (m := v.2.1)
    (x := v.2.2) (w := s.log.add (.step i run (.inr (.list id c.set B)) (.listed v.1) []))
    (w₁ := t.cfg.log.add (.step i run (.inr (.join id c.set B)) .done [])) hi free hc order mem blocks (fun g => padWith_ge _ _)
    (fun n hn l hl => by
      have hl := mem_erase.1 hl
      have := pad ⟨n, hn⟩ l (mem_erase.2 ⟨hl.1, (mem_sdiff.1 hl.2).1⟩)
      rw [if_neg (mem_sdiff.1 hl.2).2] at this
      exact Option.ne_none_iff_exists'.2 ⟨_, this.2⟩)
    (funext fun n => by
      simp only [padsAt, firstSeat, padWith]
      split_ifs with h
      exacts [signed_split C id (pad ⟨n, h⟩), rfl])
    (fun n hn => by simp [listOf, padWith, hn]) (mem_firstLine hv).1 (mem_firstLine hv).2 same hq
    { (L.logged₁ i run (.join id c.set B) .done
        (insert_subset_insert (id, B) R.logs.joins |>.trans' (by simp [joins, Log.add, Right.cfg]) |>.trans (by simp [joins₂, Log.add, Left.log]))
        L.logs.answers).logs with upper := R.logs.upper.cons_cons _ } good
  simp only [Function.comp, if_true, Up.entered, sit_self, Option.elim_some, R.log, update_self]
  simp only [Left.entered, Right.entered, Up.entered, Right.st, update_self, update_idem] at this ⊢
  exact this

end Glaze.Game.Joined.Hybrid
