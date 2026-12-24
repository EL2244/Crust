import Ml87.Glaze.Joined.Proof.Pool.SimAnswerRight
-- A copy of `Glaze.Joined.Proof.Pool.SimAnswer` at the constants of ML-DSA-87.
/-! # Answer keeps the relation -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {Qa Qs : ℕ} {k : Public} {i : Party Γ.ρ} {id : Sid} {s : Left Γ ν} {t : Right Γ ν}
  {run b : ℕ} {H : Held Γ} {ct : Dig} {n : ℕ} {x : Dig × Chal} {os : Party Γ.ρ → Score} {ℓ : Four} {ls : Party Γ.ρ → Four} {sent : Party Γ.ρ → Bool}

variable (C k) in
/-- The relation holds once party `i` has said `y` on the input `x`, with the ledger `l`. -/
def Answered (s : Log (pooled Γ ν) × (Party Γ.ρ → Own Γ)) (t : Log (pooled Γ ν) × (Party Γ.ρ → State₂ Γ) × Stand Γ) (i : Party Γ.ρ) (run : ℕ)
    (x : In₂ Γ) (y : Said Γ) (l : Ledger Γ) (a : Vault Γ × Below Γ) (a' : (Rounds Γ × Stand Γ) × Game₁ Γ) : Prop :=
  Rel C k ((s.1.add (.step i run (.inr x) (.inner y) []), update s.2 i (l, a.1)), a.2)
    ((t.1.add (.step i run (.inr x) (.inner y) []), update t.2.1 i (((t.2.1 i).1.1, l, (t.2.1 i).1.2.2), a'.1.1), a'.1.2), a'.2)
theorem Done.answered {r r'} (h : Done C k s t i r r') : r.1 = r'.1 ∧ Answered C k s.1 t.1 i run (.answer id b ls sent) r.1.1 r.1.2 r.2 r'.2 :=
  ⟨h.1, h.2.logged ..⟩
/-- All checks pass: the party over the check answers too. -/
theorem Rel.respond (h : Rel C k s t) (hi : i ∉ C) (cap : #(insert (id, b) (answers₂ s.log).toFinset) ≤ Qs) (hH : (s.ledger i).pools id = some H)
    (stage : H.stage b = .proved ct n x os ℓ) {p ω label} {Υ : Party Γ.ρ → Tie} (hp : s.up.seats i id = some p) (hω : s.toss.spins (id, b) = some ω)
    (ht : ∀ l ∈ before H.set i, s.toss.table (.tie p.seed l) = some (Υ l)) (own : ls i = ℓ)
    (link : p.links[H.order.number b n / 4]? = some (∑ j ∈ H.set, ls j)) (pass : ∀ l ∈ before H.set i, s.up.board.proved
      (p.toRound.node id l (H.order.number b n), (claimOf p.toRound ⟨H.order.number b n, l, ct, x, os l, ls l⟩ ω (Υ l)).shown) ≠ none)
    (fix : Fixed (reading (.label ct n (onSet H.set os) (onSet H.set ls))) label t.table) (pair) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Answered C k s.1 t.1 i run (.answer id b ls sent) (.response r.1) ((s.ledger i).staged id H b .used) r.2 r'.2) 1 0
      (opL ν C Qa k i sent (.respond id H.set (H.order.number b n) ct label x os ls) (s.vault i, s.2))
      (opR ν C Qa Qs i run pair sent (.inr (.answer id b ls)) (.respond id H.set (H.order.number b n) ct label x os ls) (((t.st i).2, t.stand), t.2)) := by
  obtain ⟨⟨_, _, _, st₁⟩, hH₁, rfl, rfl, rfl, st⟩ := h.parties.held₁ hi hH
  have st : st₁ b = .proved ct n x os ℓ := (stage ▸ st b : Stages (.proved ct n x os ℓ) _).eq nofun
  obtain ⟨tag, lt, -, -, -, real⟩ := h.seats.begun hi hH (b := b) (by simp [stage])
  obtain ⟨hn, real⟩ := real _ _ _ _ _ stage
  obtain ⟨E, hE⟩ := Option.ne_none_iff_exists'.1 real
  obtain ⟨p', c, L, u, q, τ, w, a, set, order, -⟩ := h.live_of hi hH tag
  obtain rfl := Option.mem_unique hp a.seat
  have hm : H.order.number b n < p.order.size := order ▸ num_lt _ lt hn
  have hω' : s.toss.spins (id, H.order.number b n / p.order.K) = some ω := by rw [← order, num_div _ hn]; exact hω
  let y (l) : Claimed Γ := ⟨H.order.number b n, l, ct, x, os l, ls l⟩
  obtain ⟨v, pr, e, grow, all⟩ := proving (Qa := Qa) (Qs := Qs) a.pool (S := before H.set i ∩ C) (y := y)
    (f := fun l => claiming ν C (roundOf C s i id p) (y l) t.stand >>= fun z => move (.ideal (some l) (.prove id (y l)
      ((t.stand.ideal.2.proved ((roundOf C s i id p).node id l (H.order.number b n), z.1.shown)).getD 0))))
    (r := fun l => (s.up.board.proved (p.toRound.node id l (H.order.number b n), (claimOf p.toRound (y l) ω (Υ l)).shown)).getD 0) fun l hl pr => by
      obtain ⟨pre, hC⟩ := mem_inter.1 hl
      have sees := a.sees (x := y l) h hm hω' (ht l pre)
      obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (pass l pre)
      have ok := a.cheater_proves (x := y l) h (set ▸ hl) hm (ht l pre) hr
      rw [lawWith_seq, Sees.claiming (q := { q with proved := pr }) ⟨sees.tag, sees.coins, update_self .., sees.order, sees.tossed, sees.lt, sees.spins, sees.tie⟩,
        PMF.pure_bind, move, lawWith_call, check_ideal _ _ (by rintro _ ⟨⟩; exact (h.logs.corrupt l).1.2 hC), h.tables.ideal]
      erw [hr, check_prove (x := y l) (q := { q with proved := pr }) (ω := ω) (ok := True) (update_self ..) a.tossed
        (a.set ▸ set ▸ (mem_filter.1 pre).1) (by rw [a.order]; exact hm) (by rw [a.order]; exact sees.spins) ((a.pooled.shares _).trans (congrArg _ hE))
        (iff_true_intro ⟨w, a.links, by simpa only [a.joined, mem_sdiff, y, hC, not_true, and_false, if_false, Option.getD_some] using ok⟩)]
      simp only [PMF.pure_map, decide_true, if_true, Game₁.put, update_idem]
  have h₁ := h.proved a.pool grow
  have e₁ := stepping_answer (Qa := Qa) (Qs := Qs) (run := run) (g := t.2.put id { q with proved := pr }) (fun e => hi ((h.logs.corrupt i).1.1 e))
    ((card_le_card (insert_subset_insert _ h.logs.answers)).trans cap) (Game₁.put_shared _) hH₁ st a.tossed a.links (by rw [a.order]; exact quartet_lt _ hm) own
    (Option.some.inj ((a.link _ (quartet_lt _ hm)).symm.trans link)) (fun l hl => by
      by_cases hC : l ∈ C
      · exact all l (mem_inter.2 ⟨hl, hC⟩)
      · exact grow _ (a.honest_proved (x := y l) h (mem_sdiff.2 ⟨set ▸ (mem_filter.1 hl).1, hC⟩) hm (pass l hl))) fix
  simp only [opR, under, relay, a.round, lawWith_seq]
  erw [e]
  rw [PMF.pure_bind, lawWith_map, e₁, opL_respond, opG_respond]
  simp only [PMF.map_comp]
  have key : (t.2.1.state i).2.2 = _ := (h.parties.key i hi).2
  refine Coupled.map (coupled_mono (h₁.masked (Qa := Qa) hi H.set label) ?_)
  rintro ⟨z, β⟩ ⟨_, _, T⟩ ⟨rfl, rfl, h₂⟩
  refine ⟨by simp only [Function.comp, Game₁.put, key], ?_⟩
  exact ((h₂.staged (x := .used) (x₁ := .used) hi hH hH₁ (.inl rfl) (h₂.parties.key i hi).2 rfl (fun _ e => e)
    (h₂.seats.begun hi hH (by simp [stage])).plain).logged i run (.answer id b ls sent) _).logged₁ i run (.answer id b ls) _
    h.logs.joins ((List.toFinset_cons ..).subset.trans ((insert_subset_insert _ h.logs.answers).trans (List.toFinset_cons ..).superset))
/-- The step over the check, on both sides. -/
theorem Rel.answer (h : Rel C k s t) (hi : i ∉ C) (cap : #(insert (id, b) (answers₂ s.log).toFinset) ≤ Qs) (pair) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Answered C k s.1 t.1 i run (.answer id b ls sent) r.1.1 r.1.2 r.2 r'.2) 1 0
      (lawWith (opL ν C Qa k i sent) (control k i run (.inr (.answer id b ls)) (s.ledger i)) (s.vault i, s.2))
      (lawWith (opR ν C Qa Qs i run pair sent (.inr (.answer id b ls))) (control k i run (.inr (.answer id b ls)) (s.ledger i))
        (((t.st i).2, t.stand), t.2)) := by
  rcases hH : (s.ledger i).pools id with _ | H
  · simp only [control, hH]; exact Coupled.pure (h.done hi _).answered
  rcases stage : H.stage b with _ | _ | _ | _ | ⟨ct, n, x, os, ℓ⟩ | _
  case proved =>
    obtain ⟨tag, lt, spins, -, -, real⟩ := h.seats.begun hi hH (b := b) (by simp [stage])
    have hn := (real _ _ _ _ _ stage).1
    obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 spins
    obtain ⟨p, c, L, u, q, τ, w, a, set, order, -⟩ := h.live_of hi hH tag
    choose! Υ ht _ using ((h.seats.sat i id p a.seat).checked (by have := a.five; omega)).2
    rw [← set] at ht
    have hm : H.order.number b n < p.order.size := order ▸ num_lt _ lt hn
    have hω' : s.toss.spins (id, H.order.number b n / p.order.K) = some ω := by rw [← order, num_div _ hn]; exact hω
    let y (l) : Claimed Γ := ⟨H.order.number b n, l, ct, x, os l, ls l⟩
    let v (l) := if l ∈ before H.set i then !sent l && s.up.board.proved (p.toRound.node id l (H.order.number b n), (claimOf p.toRound (y l) ω (Υ l)).shown) ≠ none
      else true
    have eL (g) : opL ν C Qa k i sent (.link id g) (s.vault i, s.2) = .pure (p.links[g]?, s.vault i, s.2) := by
      rw [opL_eq _ _ _ _ _ _ (by simp), operate, lawWith_map, Joined.ask, lawWith_call, callL_link hi a.seat a.five, PMF.pure_map, PMF.pure_map]
      cases p.links[g]? <;> rfl
    have eR (g) : opR ν C Qa Qs i run pair sent (.inr (.answer id b ls)) (.link id g) (((t.st i).2, t.stand), t.2) =
        .pure (p.links[g]?, ((t.st i).2, t.stand), t.2) := by
      simp only [opR_eq, relay, a.round, lawWith_pure, PMF.pure_map]; rfl
    simp only [control, hH, stage, forMembers]
    rw [lawWith_seq, lawWith_seq, op, lawWith_call, lawWith_call, eL, eR, PMF.pure_bind, PMF.pure_bind, lawWith_seq, lawWith_seq,
      lawWith_each_pure (v := v) fun l => ?_, lawWith_each_pure (v := v) fun l => ?_, PMF.pure_bind, PMF.pure_bind]
    · dsimp only
      split_ifs with ok
      swap
      · exact Coupled.pure (h.done_used hi hH (by rw [stage]) _).answered
      rw [← via_reading]
      refine h.reads (sure_reading _) fun label T h₁ fix => ?_
      simp only [lawWith_seq, op, lawWith_call]
      refine Coupled.bind' (h₁.respond hi cap hH stage a.seat hω ht ok.1 ok.2.1 (fun l hl => ?_) fix pair) fun z z' e => Coupled.pure ⟨by rw [e.1], e.2⟩
      exact of_decide_eq_true (Bool.and_eq_true_iff.1 ((if_pos hl).symm.trans (ok.2.2 l))).2
    · simp only [v]
      split_ifs with e
      · rw [op, lawWith_call, (a.sees (x := y l) h hm hω' (ht l e)).check a.round, h.tables.ideal]; rfl
      · rfl
    · simp only [v]
      split_ifs with e
      · rw [op, lawWith_call, opL_eq _ _ _ _ _ _ (by simp), operate, lawWith_map, Joined.ask, lawWith_call,
          callL_check (x := y l) hi a.seat a.five a.ready.tossed a.ready.sized hm hω' (ht l e), PMF.pure_map, PMF.pure_map]
      · rfl
  all_goals simp only [control, hH, stage]; exact Coupled.pure (h.done hi _).answered
theorem Runs.answers {w : Log (pooled Γ ν)} (h : Runs C Qa Qs w i run (.inr (.answer id b ls sent))) : #(insert (id, b) (answers₂ w).toFinset) ≤ Qs := by
  have := h.2.1
  simp only [model₂] at this
  unfold answers₂
  convert this using 5
  split
  · rfl
  · split
    · rename_i e; exact (e _ _ _ _ _ _ _ _ rfl).elim
    · rfl
theorem onAnswer : OnAnswer := by
  rintro Γ ν C Qa Qs k x - - hx s t h
  obtain ⟨i, run, id, b, ls, sent, rfl⟩ : ∃ i run id b ls sent, x = .step i run (.inr (.answer id b ls sent)) := by
    split at hx
    · exact ⟨_, _, _, _, _, _, rfl⟩
    · cases hx
  by_cases runs : Runs C Qa Qs s.log i run (.inr (.answer id b ls sent))
  · rw [left_step C Qa Qs k runs, right_inner C Qa Qs k (h.log ▸ runs) (by simp) (f := fun r => .inner r.1) rfl, Hybrid.stepping, lawWith_map, lawWith_within,
      show ahead i run (.inr (.answer id b ls)) t.stand = pure t.stand from rfl, lawWith_pure, PMF.pure_bind, PMF.map_comp, PMF.map_comp, h.ledger_eq runs.1]
    exact Coupled.map (coupled_mono (h.answer runs.1 runs.answers _) fun r r' e => .inr ⟨by simp only [Function.comp, e.1], by
      rw [← e.1]; exact e.2⟩)
  · rw [left_refused C Qa Qs k runs, right_refused C Qa Qs k (h.log ▸ runs)]
    exact Coupled.pure (.inr ⟨rfl, h⟩)

end Glaze.Game.Joined.Hybrid
