import Ml87.Glaze.Centred.Game.Proof.Pool.SimJoinValues
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimJoin` at the constants of ML-DSA-87.
/-! # The last hop at the step that joins a pool -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {k : Public} {i : Party Γ.ρ} {id : B32}

theorem opL_join (sent S B) (a : Vault Γ × Below Γ) : opL C Qa Qr k i sent (.join id S B) a =
    (topHost C Qa Qr (.inl (.ask i sent (.join id S B))) a.2).bind fun r => if r.1 = true then
      (listing a.1.key i S B).bind fun d => if (listOf d).Fit then
        (topHost C Qa Qr (.inl (.ask i sent (.enter id fun n => (listOf d n).map (·.1)))) r.2).map fun r' =>
          (true, Vault.filled a.1 id (listOf d), r'.2)
      else .pure (false, a.1, r.2) else .pure (false, a.1, r.2) := by
  simp only [opL, under, operating]
  rw [lawWith_via, operate_join]
  simp only [mid, lawWith_call, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  split_ifs
  · rw [PMF.map_bind]
    refine congrArg _ (funext fun d => ?_)
    split_ifs
    exacts [PMF.map_comp .., PMF.pure_map ..]
  · exact PMF.pure_map ..
theorem opR_join (run pair sent x S B) (a : (Rounds Γ × Stand Γ) × Game₁ Γ) : opR C Qa Qs i run pair sent x (.join id S B) a =
    (lawWith (lowR C Qa Qs (some i)) (adapt i pair sent (.inr (.join id S B)) a.1.1) (a.1.2, a.2)).bind fun r => if r.1.1 = true then
      (checkHost Qa Qs (.step i run (.inr (.join id S B))) r.2.2).bind fun y =>
        let g : Stand Γ := { r.2.1 with held := update r.2.1.held (id, i) fun n => (r.1.2 id).elim 0 fun p => (p.coins n).1 }
        if y.1.elim .refused (·.1) = .done then
          (lawWith (lowR C Qa Qs (some i)) (adapt i pair sent (.inr (.enter id fun _ => none)) r.1.2) (g, y.2)).map fun e =>
            (true, (e.1.2, e.2.1), e.2.2)
        else .pure (false, (r.1.2, g), y.2)
      else .pure (false, (r.1.2, r.2.1), r.2.2) := by
  simp only [opR, under, relay]
  rw [lawWith_seq, lawWith_map, lawWith_under, PMF.map_comp, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun r => ?_)
  obtain ⟨⟨_ | _, ρ⟩, g, G⟩ := r
  · simp [PMF.pure_map]
  · simp only [Function.comp, if_true, Glaze.Game.stepping, move, bind_map_left, lawWith_call_seq, PMF.map_bind]
    refine congrArg _ (funext fun y => ?_)
    split_ifs
    · rw [lawWith_map, lawWith_map, lawWith_under, PMF.map_comp, PMF.map_comp, PMF.map_comp]; rfl
    · exact PMF.pure_map ..
theorem left_join {run S B} {s : Left Γ} (h : Runs C Qa Qs Qr s.log i run (.inr (.pool1 id S B))) :
    left C Qa Qs Qr k (.step i run (.inr (.pool1 id S B))) s = if (s.ledger i).pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row then
      (opL C Qa Qr k i (fun _ => none) (.join id S B) (s.vault i, s.2)).map fun r =>
        let y : Said₂ Γ := if r.1 = true then .line ((r.2.2.2.1.seats i id).elim 0 (·.own)) else .inner .refused
        (some (y, []), (s.log.add (.step i run (.inr (.pool1 id S B)) y []),
          update s.1.2 i (if r.1 = true then Ledger.joined (s.ledger i) id S B else s.ledger i, r.2.1)), r.2.2)
    else .pure (some (.inner .refused, []), (s.log.add (.step i run (.inr (.pool1 id S B)) (.inner .refused) []), s.1.2), s.2) := by
  rw [left_step C Qa Qs Qr k h]
  simp only [stepping]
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
theorem right_join {run S B} {t : Right Γ} (h : Runs C Qa Qs Qr t.log i run (.inr (.pool1 id S B))) :
    right C Qa Qs Qr k (.step i run (.inr (.pool1 id S B))) t = if (t.st i).1.2.1.pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row then
      (opR C Qa Qs i run (t.st i).1.2.2.pair (fun _ => none) (.inr (.join id S B)) (.join id S B) (((t.st i).2, t.stand), t.2)).map fun r =>
        let y : Said₂ Γ := if r.1 = true then .line ((r.2.1.1 id).elim 0 (·.own)) else .inner .refused
        (some (y, []), (t.log.add (.step i run (.inr (.pool1 id S B)) y []), update t.st i (((t.st i).1.1,
          if r.1 = true then Ledger.joined (t.st i).1.2.1 id S B else (t.st i).1.2.1, (t.st i).1.2.2), r.2.1.1), r.2.1.2), r.2.2)
    else .pure (some (.inner .refused, []), (t.log.add (.step i run (.inr (.pool1 id S B)) (.inner .refused) []), t.1.2), t.2) := by
  rw [right_inner C Qa Qs Qr k h (by simp) (sent := fun _ => none) (y := .inr (.join id S B))
    (f := fun r => if r.1 = .done then .line ((r.2.2 id).elim 0 (·.own)) else .inner .refused) rfl]
  simp only [ahead, lawWith_pure, PMF.pure_bind, control_join]
  split_ifs
  · rw [PMF.map_comp]
    refine congrArg (PMF.map · _) (funext fun r => ?_)
    obtain ⟨_ | _, r⟩ := r <;> simp
  · simp [PMF.pure_map]

theorem onJoin : OnJoin := by
  rintro Γ C Qa Qs Qr k x - - hx s t R
  obtain ⟨i, run, id, S, B, rfl⟩ : ∃ i run id S B, x = .step i run (.inr (.pool1 id S B)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    case step.inr => cases x <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx
    all_goals cases hx
  by_cases runs : Runs C Qa Qs Qr s.log i run (.inr (.pool1 id S B))
  swap
  · rw [left_refused C Qa Qs Qr k runs, right_refused C Qa Qs Qr k (R.log ▸ runs)]; exact Coupled.pure (.inr ⟨rfl, R⟩)
  have hi := runs.1
  have st := R.parties.stand i hi
  have led : (t.st i).1.2.1 = s.ledger i := by rw [st]
  have T := R.tables
  rw [left_join runs, right_join (R.log ▸ runs)]
  by_cases go : (s.ledger i).pools id = none ∧ i ∈ S ∧ Γ.Δ.listed S B.row
  swap
  · rw [if_neg go, if_neg (led ▸ go)]; exact Coupled.pure (.inr ⟨rfl, R.logged ..⟩)
  rw [if_pos go, if_pos (led ▸ go)]
  refine Coupled.map ?_
  rw [opL_join, opR_join]
  have cap : Room Qa Qr (joins₂ s.log) id B := runs.2.1
  have sub {l : Finset (B32 × Order Γ)} (h : l ⊆ (joins₂ s.log).toFinset) : ∑ p ∈ insert (id, B) l, p.2.size ≤ Qa :=
    (sum_le_sum_of_subset (insert_subset_insert _ h)).trans cap.1
  have room : Room Qa Qr s.up.joins id B := ⟨sub fun _ h => List.mem_toFinset.2 (R.logs.upper.subset (List.mem_toFinset.1 h)),
    R.logs.upper.length_le.trans_lt cap.2⟩
  by_cases ok : ∃ c ∈ s.coin.coins id, c.set = S ∧ c.order = B ∧ i ∈ S ∧ i ∉ c.taken
  swap
  · have no : ∀ c ∈ s.coin.coins id, ¬ (c.set = S ∧ c.order = B ∧ i ∈ S ∧ i ∉ c.taken) := fun c hc e => ok ⟨c, hc, e⟩
    rw [top_join_no hi _ room no, low_join_no _ _ _ (by exact T.coins ▸ no), PMF.pure_bind, PMF.pure_bind]
    refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    simpa only [Bool.false_eq_true, if_false, Prod.mk.eta, update_eq_self] using R.logged i run (.pool1 id S B) (.inner .refused)
  obtain ⟨c, hc, rfl, rfl, mem, new⟩ := ok
  rw [top_join_yes hi _ room hc mem new, low_join_yes _ _ _ (by exact (congrFun T.coins id).trans hc) mem new, PMF.bind_bind, PMF.bind_bind]
  refine Coupled.bind' (coupled_support (Rel' := fun a b => a = b ∧ a ∈ (peek c.shares c.deal).support) (Coupled.refl _)
    fun a ha b e => ⟨e, ha⟩) ?_
  rintro u _ ⟨rfl, hu⟩
  have pads := pads_along C Qa Qs id hi c.set (c.order.size) s.key.K { s.coin with coins := update s.coin.coins id (some (took c i u)) }
    (s.sec, s.toss) { t.stand with ideal := { t.stand.ideal with coins := update t.stand.ideal.coins id (some (took c i u)) } } t.2
    ⟨s.key, rfl⟩
  simp only [show joined (s.key, s.sec, s.toss) = t.stand.table from T.pool.symm, ← T.hidden] at pads
  rw [PMF.bind_map, PMF.bind_map, show (t.st i).1.2.2.pair = _ by rw [st]]
  refine Coupled.bind' pads ?_
  rintro ⟨r, _⟩ ⟨r', _⟩ ⟨⟨key, hK⟩, rfl, rfl, le, pad⟩
  obtain ⟨a₁, a₂, -, -, a₅⟩ := R.seats.taken id c hc
  have free : s.up.seats i id = none := by_contra fun e => by
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 e
    obtain ⟨-, -, -, a, ha, -, -, b, -⟩ := R.seats.honest i id p hp
    exact new (Option.mem_unique hc ha ▸ b)
  obtain ⟨q, hq⟩ : ∃ q, (t.cfg.shared id).or (some { set := c.set, order := c.order }) = some q := by
    cases t.cfg.shared id <;> exact ⟨_, rfl⟩
  have hq' : q.set = c.set ∧ q.order = c.order ∧ i ∉ q.joined ∧ q.entries i = none := by
    rcases e : t.cfg.shared id with _ | q₀ <;> rw [e] at hq <;> cases hq
    · simp
    · obtain ⟨a, ha, b₁, b₂, -, b₄, b₅, -⟩ := R.pools.present id q e
      obtain rfl := Option.mem_unique hc ha
      exact ⟨b₁, b₂, by simp [b₄, free, hi], by simp [b₅, free, hi]⟩
  have free₁ : (t.cfg.state i).2.1.pools id = none := by
    have := R.parties.pools i hi id
    rw [go.1] at this
    generalize (t.cfg.state i).2.1.pools id = o at this
    cases this; rfl
  have RA (y y₁) := R.seated hi hc mem new (peek_eq hu) (u := u) (key := key) (known := knownOf i c.set r) (q := q)
    (coins := fun n => if h : n < c.order.size then u n i + signed c.set i (r' ⟨n, h⟩) else 0)
    (w := s.log.add (.step i run (.inr (.pool1 id c.set c.order)) y []))
    (w₁ := t.cfg.log.add (.step i run (.inr (.join id c.set c.order)) y₁ []))
    (by
      rcases e : c.shares with _ | v <;> rw [e] at hu
      exacts [mem_deal hu, peek_eq hu v rfl ▸ a₅ v e]) hK le.2.1 le.2.2
    (fun n hn l hl => by
      have hl := mem_erase.1 hl
      have := pad ⟨n, hn⟩ l (mem_erase.2 ⟨hl.1, (mem_sdiff.1 hl.2).1⟩)
      rw [if_neg (mem_sdiff.1 hl.2).2] at this
      exact Option.ne_none_iff_exists'.2 ⟨_, this.2⟩)
    (fun n hn => dif_neg (not_lt.2 hn))
    (fun e => funext fun n => by
      unfold knownOf; split_ifs with h
      · refine sum_eq_zero fun l hl => ?_
        have := pad ⟨n, h⟩ l hl
        rw [if_neg fun b => notMem_empty l (e ▸ mem_inter.2 ⟨mem_of_mem_erase hl, b⟩)] at this
        rw [show r ⟨n, h⟩ l = 0 from this.1]; simp
      · rfl)
    (fun n => by
      unfold knownOf; split_ifs with h
      exacts [by rw [signed_split C id (pad ⟨n, h⟩), add_assoc], rfl])
    { ((R.logged i run (.pool1 id c.set c.order) y).logged₁ i run (.join id c.set c.order) y₁
        (insert_subset_insert (id, c.order) R.logs.joins |>.trans' (by simp [joins, Log.add, Right.cfg]) |>.trans (by simp [joins₂, Log.add, Left.log]))
        (R.logged i run (.pool1 id c.set c.order) y).logs.answers).logs with upper := R.logs.upper.cons_cons _ } hq
  simp only [Function.comp, if_true]
  rw [check_join ((R.logs.corrupt i).1.not.2 hi) (sub R.logs.joins) free₁ mem go.2.2 (q := q) (by simpa only [poolFor, eq_true a₁, a₂, and_self, if_true] using hq)
    hq'.1 hq'.2.1 hq'.2.2.1 hq'.2.2.2, PMF.bind_map, show (t.2.1.state i).2.2.key = (s.vault i).key by rw [(R.parties.key i hi).2]]
  refine Coupled.bind' (Coupled.refl _) ?_
  rintro d _ rfl
  by_cases fit : (listOf d).Fit
  swap
  · simp only [Function.comp, if_neg fit, Option.elim_some, reduceCtorEq, if_false]
    refine Coupled.pure (.inr ⟨rfl, ?_⟩)
    simp only [Bool.false_eq_true, if_false, Prod.mk.eta, update_eq_self, update_self, Option.elim_some, R.log]
    exact RA (.inner .refused) .refused
  have nn (a : Fin 3) : s.sec.names (a, id, i) = none := by_contra fun e => by
    obtain ⟨p, hp, -⟩ := (R.seats.names a id i).1.1 e
    cases free.symm.trans hp
  simp only [Function.comp, if_pos fit, Option.elim_some, if_true]
  rw [top_enter hi _ (p := firstSeat c (knownOf i c.set r)) (by exact sit_self ..) rfl _ (by exact nn 0) (by exact nn 1),
    low_enter _ _ (update_self ..) (a := (key, s.sec, s.toss)) rfl, PMF.map_comp, PMF.map_comp]
  refine coupled_maps _ fun v _ => ?_
  by_cases fresh : s.up.board.bound (id, i, v.1.1) = none
  swap
  · exact .inl (.inl (.inr fresh))
  refine .inr ⟨by simp [sit_self, Seat.entered], ?_⟩
  have := (RA (.line v.1) .done).entered (sit_self ..) rfl (B := c.order) rfl (d := listOf d) (fun n hn => by simp [listOf, hn]) fresh
    v.2.1 v.2.2 (update_self ..) (by simp only [Right.seated, Right.st, update_self]; rfl)
  simp only [Function.comp, if_true, sit_self, Option.elim_some, R.log, update_self]
  simp only [Left.entered, Right.entered, Right.seated, Right.st, update_self, update_idem] at this ⊢
  exact this

end Glaze.Game.Hybrid
