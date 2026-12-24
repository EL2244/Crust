import Ml87.Glaze.Centred.Game.Proof.Pool.SimAnswerRight
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimAnswer` at the constants of ML-DSA-87.
/-! # Answer keeps the relation -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {k : Public} {i : Party Γ.ρ} {id : B32} {s : Left Γ} {t : Right Γ}
  {run b : ℕ} {replies : Party Γ.ρ → Option ((Dig × ℕ × Score) × Four)} {H : Held Γ} {p : Seat Γ} {ct : Dig} {κ : ℕ} {c : Chal}
  {os : Party Γ.ρ → Score}

variable (C k) in
/-- The relation holds once party `i` has said `y` on the input `x`, with the ledger `l`. -/
def Answered (s : Log (scheme₂ Γ) × (Party Γ.ρ → Own Γ)) (t : Log (scheme₂ Γ) × (Party Γ.ρ → State₂ Γ) × Stand Γ) (i : Party Γ.ρ) (run : ℕ)
    (x : In₂ Γ) (y : Said Γ) (l : Ledger Γ) (a : Vault Γ × Below Γ) (a' : (Rounds Γ × Stand Γ) × Game₁ Γ) : Prop :=
  Rel C k ((s.1.add (.step i run (.inr x) (.inner y) []), update s.2 i (l, a.1)), a.2)
    ((t.1.add (.step i run (.inr x) (.inner y) []), update t.2.1 i (((t.2.1 i).1.1, l, (t.2.1 i).1.2.2), a'.1.1), a'.1.2), a'.2)
theorem Rel.refused (h : Rel C k s t) (hi : i ∉ C) (x) :
    Answered C k s.1 t.1 i run x .refused (s.ledger i) (s.vault i, s.2) (((t.st i).2, t.stand), t.2) := by
  have e : (((t.st i).1.1, s.ledger i, (t.st i).1.2.2), (t.st i).2) = t.st i := by rw [h.parties.stand i hi]
  unfold Answered
  rw [show update s.1.2 i _ = s.1.2 from update_eq_self .., show update t.1.2.1 i _ = t.1.2.1 from update_eq_self_iff.2 e]
  exact h.logged ..
/-- A check fails: the block is used up in the last hybrid and at the simulator. -/
theorem Rel.used (h : Rel C k s t) (hi : i ∉ C) (x) (hH : (s.ledger i).pools id = some H) (stage : H.stage b = .proved ct κ c os) :
    Answered C k s.1 t.1 i run x .refused ((s.ledger i).staged id H b .used) (s.vault i, s.2) (((t.st i).2, t.stand), t.2) := by
  obtain ⟨H₁, hH₁, -, -, -, st⟩ := h.parties.held₁ hi hH
  obtain ⟨p, -, -, -, -, -, fresh⟩ := h.seats.ledger i hi id H hH
  have st := st b
  rw [stage] at st
  obtain ⟨-, x', -, st⟩ := st
  have ne : H.stage b ≠ .fresh := by simp [stage]
  have := h.staged (x := .used) (x₁ := H₁.stage b) hi hH hH₁ (fresh b ne).1 (fresh b ne).2 (by simp [Stages, st]) (h.parties.key i hi).2 rfl
    (fun _ e => e) ((h.seats.vault i hi id H hH).2 b ne)
  rw [Ledger.staged_self hH₁, show update t.cfg.state i _ = t.cfg.state from update_eq_self ..] at this
  exact this.logged ..

/-- All checks pass: the party over the check answers too. -/
theorem Rel.respond (h : Rel C k s t) (hi : i ∉ C) (cap : #(insert (id, b) (answers₂ s.log).toFinset) ≤ Qs)
    (hH : (s.ledger i).pools id = some H) (stage : H.stage b = .proved ct κ c os) (hp : s.up.seats i id = some p) {ω sent}
    (drawn : ∀ l ∈ p.set.erase i, s.toss.twists (id, p.order.number b κ) = some ω)
    (a : Passed s i id p (p.order.number b κ) ct c os ω fun l => (sent l).getD 0) (pair) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Answered C k s.1 t.1 i run (.answer id b replies) (.response r.1) ((s.ledger i).staged id H b .used)
        r.2 r'.2) 1 0
      (opL C Qa Qr k i sent (.respond id H.set (p.order.number b κ) ct c os) (s.vault i, s.2))
      (opR C Qa Qs i run pair sent (.inr (.answer id b)) (.respond id H.set (p.order.number b κ) ct c os) (((t.st i).2, t.stand), t.2)) := by
  obtain ⟨H₁, hH₁, set₁, order₁, -, st⟩ := h.parties.held₁ hi hH
  obtain ⟨p', hp', -, set, size, tag, fresh⟩ := h.seats.ledger i hi id H hH
  obtain rfl : p' = p := Option.mem_unique hp' hp
  have ne : H.stage b ≠ .fresh := by simp [stage]
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (fresh b ne).1
  have seven := (tag x hx).1
  obtain ⟨co, L, r⟩ := h.seats.readyOf hp seven
  have st := st b
  rw [stage, size] at st
  obtain ⟨κK, x, shift, st⟩ := st
  have hn : p'.order.number b κ < p'.size := Order.number_lt _ (size ▸ (fresh b ne).2) κK
  obtain ⟨q, hq, u, hu, hx⟩ := _root_.id shift
  obtain ⟨co', hc, qset, blocks, qtag, joined, -, twists, -⟩ := h.pools.present id q hq
  obtain rfl : co' = co := Option.mem_unique hc r.coins
  have qset : q.set = p'.set := qset.trans r.set
  have hq' : p'.order.number b κ < q.order.size := by rwa [blocks, r.size]
  have qtag : q.tag ≠ none := by simp [qtag, r.tag]
  have bad (l) (hl : l ∈ C) : t.2.1.log.Corrupt l := (h.logs.corrupt l).1.2 hl
  have cheat {l} (hl : l ∈ p'.set ∩ C) : l ∈ p'.set.erase i := mem_erase.2 ⟨fun e => hi (e ▸ (mem_inter.1 hl).2), (mem_inter.1 hl).1⟩
  have round : (t.st i).2 id = some (roundOf C s i id p') := by rw [h.parties.stand i hi]; simp only [hp, Option.map_some]
  rw [qset] at hx
  set y := shiftOf C id p'.set (p'.order.number b κ) t.stand fun l => if l ∈ p'.set ∩ C then u l else 0 with hy
  have zero : gap H.set i x = 0 := funext fun l => by
    rw [gap, set, sum_congr rfl hx, h.shift_sum hp seven r hn a, ite_self]; rfl
  rw [zero, sub_zero] at st
  obtain ⟨v, pr, e, grow, all⟩ := proving (Qa := Qa) (Qs := Qs) (C := C) hq (S := p'.set ∩ C) (ω := ω) (ct := ct) (c := c) (z := t.stand)
    (seed := p'.seed) (o := fun l => os l + y l) (r := fun l w => (t.stand.ideal.proved ((id, l, (p'.lines l).1),
      (claimOf p' (p'.order.number b κ) ct c w (os l) ((sent l).getD 0)).shown)).getD 0) (h.tables.tossed ▸ r.tossed)
    (fun l hl => bad l (mem_inter.1 hl).2) qtag (qset ▸ inter_subset_left) hq' hu (fun l hl => (twists _).trans (drawn l (cheat hl)))
    fun l hl => by
      have := h.cheater_proves hp seven r hn a hq (fun l => if l ∈ p'.set ∩ C then u l else 0) hl
      rw [blocks, r.order]; rwa [if_pos hl, ← h.tables.proved] at this
  have h₁ := h.proved hq grow
  have e₁ := stepping_answer (Qa := Qa) (Qs := Qs) (run := run) (g := t.2.put id { q with proved := pr })
    (fun e => hi ((h.logs.corrupt i).1.1 e)) ((card_le_card (insert_subset_insert _ h.logs.answers)).trans cap) (Game₁.put_shared _) hH₁ st
    fun l hl => by
      rw [set₁, set] at hl; rw [order₁, size]
      by_cases hC : l ∈ C
      · rw [Pi.add_apply, hx l (mem_of_mem_erase hl)]; exact all l (mem_inter.2 ⟨mem_of_mem_erase hl, hC⟩)
      · obtain ⟨-, x', shift', pv⟩ := h.honest_proved r a hq hl hC
        rw [Pi.add_apply, shift.unique shift' q hq l (qset ▸ mem_of_mem_erase hl)]; exact grow _ pv
  have e₀ := offsets_drawn (Qa := Qa) (Qs := Qs) hq bad (fun l hl => (joined l).2 (.inr ⟨by rwa [r.set, ← qset], by simp [r.list]⟩)) hq' hu t.stand
  rw [qset] at e₀
  simp only [opR, under, relay, round, set, lawWith_seq, e₀, PMF.pure_bind]
  erw [e]
  rw [PMF.pure_bind, lawWith_map, e₁, opL_respond, opG_respond, set₁, set, order₁, size]
  simp only [PMF.map_comp]
  have key : (t.2.1.state i).2.2 = _ := (h.parties.key i hi).2
  refine Coupled.map (coupled_mono (h₁.masked (Qa := Qa) (Qr := Qr) (n := p'.order.number b κ) hi p'.set ct) ?_)
  rintro ⟨z, w⟩ ⟨_, _, T⟩ ⟨rfl, rfl, h₂⟩
  refine ⟨by simp only [Function.comp, Game₁.put, key], ?_⟩
  exact ((h₂.staged (x := .used) (x₁ := .used) hi hH hH₁ (fresh b ne).1 (fresh b ne).2 (by simp [Stages]) (h₂.parties.key i hi).2 rfl
    (fun _ e => e) ((h.seats.vault i hi id H hH).2 b ne)).logged i run (.answer id b replies) _).logged₁ i run (.answer id b) _
    h.logs.joins ((List.toFinset_cons ..).subset.trans ((insert_subset_insert _ h.logs.answers).trans (List.toFinset_cons ..).superset))
theorem Rel.gate (h : Rel C k s t) (hi : i ∉ C) (hH : (s.ledger i).pools id = some H) (stage : H.stage b = .proved ct κ c os)
    (hp : s.up.seats i id = some p) (three : 3 ≤ p.step) {l} (e : received i (t.st i) id b replies l ≠ none) :
    (p.trip (p.order.number b κ)).1 + ∑ m ∈ p.set.erase i, (received i (t.st i) id b replies m).getD 0 = p.links (p.order.number b κ) := by
  simp only [received, h.parties.stand i hi, hp, hH, Option.map_some, Option.bind_eq_bind, Option.bind_some, stage, roundOf,
    ((h.seats.lam id i).2 p hp three).2.2, triple] at e ⊢
  split_ifs at e ⊢ with g
  · rw [← g.2]; exact congrArg _ (sum_congr rfl fun m _ => by cases replies m <;> rfl)
  · exact absurd rfl e
/-- The step over the check, on both sides. -/
theorem Rel.answer (h : Rel C k s t) (row : Γ.Δ.OnRows) (hi : i ∉ C) (cap : #(insert (id, b) (answers₂ s.log).toFinset) ≤ Qs) (pair)
    {sent} (hs : sent = received i (t.st i) id b replies) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Answered C k s.1 t.1 i run (.answer id b replies) r.1.1 r.1.2 r.2 r'.2) 1 0
      (lawWith (opL C Qa Qr k i sent) (control k i run (.inr (.answer id b)) (s.ledger i)) (s.vault i, s.2))
      (lawWith (opR C Qa Qs i run pair sent (.inr (.answer id b))) (control k i run (.inr (.answer id b)) (s.ledger i))
        (((t.st i).2, t.stand), t.2)) := by
  rcases hH : (s.ledger i).pools id with _ | H
  · simp only [control, hH]; exact Coupled.pure ⟨rfl, h.refused hi _⟩
  rcases stage : H.stage b with _ | _ | _ | _ | ⟨ct, κ, c, os⟩ | _
  case proved =>
    obtain ⟨p, hp, -, set, size, tag, fresh⟩ := h.seats.ledger i hi id H hH
    have ne : H.stage b ≠ .fresh := by simp [stage]
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (fresh b ne).1
    have seven := (tag x hx).1
    obtain ⟨H₁, -, -, -, -, st⟩ := h.parties.held₁ hi hH
    have κK : κ < H.order.K := (stage ▸ st b : Stages C t i id H.set H.order b (.proved ct κ c os) _).1
    have hn : p.order.number b κ < p.size := Order.number_lt _ (size ▸ (fresh b ne).2) (size ▸ κK)
    obtain ⟨co, L, r⟩ := h.seats.readyOf hp seven
    obtain ⟨q, hq⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [Option.mem_def.1 hp] using (h.pools.absent id).1 e i
    obtain ⟨co', hc, -, blocks, qtag, -, -, twists, -⟩ := h.pools.present id q hq
    obtain rfl : co' = co := Option.mem_unique hc r.coins
    have hq' : p.order.number b κ < q.order.size := by rwa [blocks, r.size]
    have qtag : q.tag ≠ none := by simp [qtag, r.tag]
    have round : (t.st i).2 id = some (roundOf C s i id p) := by rw [h.parties.stand i hi]; simp only [Option.mem_def.1 hp, Option.map_some]
    obtain ⟨l₀, hl₀⟩ : (p.set.erase i).Nonempty := r.set ▸ h.seats.other C row hc (r.set ▸ (h.seats.honest i id p hp).2.1)
    let v (ω : Party Γ.ρ → Twist Γ.R) (l) := if l ∈ p.set.erase i then verdict s.up.board id p.toRound (p.order.number b κ) ct c l (ω l) (os l) (sent l)
      else true
    have same (l w) : verdict t.stand.ideal id (roundOf C s i id p) (p.order.number b κ) ct c l w (os l) (sent l) =
        verdict s.up.board id p.toRound (p.order.number b κ) ct c l w (os l) (sent l) := by
      cases sent l
      · rfl
      · simp only [verdict, h.tables.proved]; rfl
    have other (l) (hl : ¬ (l ∈ p.set.erase i ∧ sent l ≠ none)) (ω) : v ω l = decide (l ∉ p.set.erase i) := by
      by_cases e : l ∈ p.set.erase i
      · simp only [v, e, if_true, not_not.1 fun y => hl ⟨e, y⟩, verdict, not_true, decide_false]
      · simp only [v, e, if_false, not_false_eq_true, decide_true]
    have otherL (l) (hl : ¬ (l ∈ p.set.erase i ∧ sent l ≠ none)) : lawWith (opL C Qa Qr k i sent)
        (if l ∈ p.set.erase i then op (.check id (p.order.number b κ, l, ct, c, os l)) else pure true) (s.vault i, s.2) =
        .pure (decide (l ∉ p.set.erase i), s.vault i, s.2) := by
      split_ifs with e
      · rw [op, lawWith_call, opL_check hi hp seven r.tossed (r.sized ▸ hn), if_pos (not_not.1 fun y => hl ⟨e, y⟩)]; simp only [e, not_true, decide_false]
      · simp only [e, not_false_eq_true, decide_true, lawWith_pure]
    have otherR (l) (hl : ¬ (l ∈ p.set.erase i ∧ sent l ≠ none)) : lawWith (opR C Qa Qs i run pair sent (.inr (.answer id b)))
        (if l ∈ p.set.erase i then op (.check id (p.order.number b κ, l, ct, c, os l)) else pure true) (((t.st i).2, t.stand), t.2) =
        .pure (decide (l ∉ p.set.erase i), ((t.st i).2, t.stand), t.2) := by
      split_ifs with e
      · rw [op, lawWith_call, opR_check hq round (h.tables.tossed ▸ r.tossed) qtag hq', if_pos (not_not.1 fun y => hl ⟨e, y⟩)]
        simp only [e, not_true, decide_false]
      · simp only [e, not_false_eq_true, decide_true, lawWith_pure]
    simp only [control, hH, stage, lawWith_seq, forMembers, set]
    rw [size]
    by_cases reads : ∃ l, l ∈ p.set.erase i ∧ sent l ≠ none
    · rw [lawWith_each_lazy (twistLaw (s.toss.twists (id, p.order.number b κ)))
          (fun ω => (s.vault i, s.2.setTwists (update s.toss.twists (id, p.order.number b κ) (some ω)))) _ v _ ?_ ?_
          (fun l hl => ⟨otherL l hl, other l hl⟩) reads,
        lawWith_each_lazy (twistLaw (s.toss.twists (id, p.order.number b κ)))
          (fun ω => (((t.st i).2, t.stand), t.2.put id { q with twists := update q.twists (p.order.number b κ) (some ω) })) _ v _ ?_ ?_
          (fun l hl => ⟨otherR l hl, other l hl⟩) reads, PMF.bind_map, PMF.bind_map]
      · refine Coupled.bind' (Coupled.refl _) ?_
        rintro ω _ rfl
        have h₁ := h.twist hq (by simp [r.list]) (r.sized ▸ hn) ω
        simp only [Function.comp]
        split_ifs with ok
        · have pass (l) (hl : l ∈ p.set.erase i) := (if_pos hl).symm.trans (ok l)
          simp only [lawWith_seq, op, lawWith_call, ← set]
          refine Coupled.bind' (h₁.respond (replies := replies) hi cap hH stage hp (ω := ω) (fun _ _ => update_self ..)
            ⟨by subst hs; exact h.gate hi hH stage hp (by omega) reads.choose_spec.2, fun l hl => ?_⟩ pair) fun z z' e => Coupled.pure ⟨by rw [e.1], e.2⟩
          have := pass l hl
          revert this
          cases sent l
          · exact fun e => absurd e Bool.false_ne_true
          · exact of_decide_eq_true
        · exact Coupled.pure ⟨rfl, h₁.used hi _ hH stage⟩
      · intro ω l
        simp only [v]
        split_ifs with e
        · rw [op, lawWith_call, opR_check (q := { q with twists := update q.twists (p.order.number b κ) (some ω) }) (Game₁.put_shared _) round
            (h.tables.tossed ▸ r.tossed) qtag hq']
          split_ifs with y
          · rw [y]; rfl
          · simp only [update_self, peek, Option.elim_some, PMF.pure_map, update_idem, Game₁.put_put, same]
        · rfl
      · intro l hl
        simp only [v, hl.1, if_true]
        rw [op, lawWith_call, opR_check hq round (h.tables.tossed ▸ r.tossed) qtag hq', if_neg hl.2, twists]
        simp only [same]
      · intro ω l
        simp only [v]
        split_ifs with e
        · rw [op, lawWith_call, opL_check (u := s.2.setTwists (update s.toss.twists (id, p.order.number b κ) (some ω))) hi hp seven r.tossed
            (r.sized.symm ▸ hn : p.order.number b κ < s.toss.size id)]
          split_ifs with y
          · rw [y]; rfl
          · simp only [update_self, peek, Option.elim_some, PMF.pure_map, update_idem]
        · rfl
      · intro l hl
        simp only [v, hl.1, if_true]
        rw [op, lawWith_call, opL_check hi hp seven r.tossed (r.sized ▸ hn), if_neg hl.2]
    · rw [lawWith_each_pure fun l => otherL l fun e => reads ⟨l, e⟩, lawWith_each_pure fun l => otherR l fun e => reads ⟨l, e⟩,
        PMF.pure_bind, PMF.pure_bind, if_neg (show ¬ ∀ j, decide (j ∉ p.set.erase i) from fun e => of_decide_eq_true (e l₀) hl₀)]
      exact Coupled.pure ⟨rfl, h.used hi _ hH stage⟩
  all_goals simp only [control, hH, stage]; exact Coupled.pure ⟨rfl, h.refused hi _⟩
theorem onAnswer : OnAnswer := by
  rintro Γ C Qa Qs Qr k x row - hx s t h
  obtain ⟨i, run, id, b, replies, rfl⟩ : ∃ i run id b replies, x = .step i run (.inr (.answer id b replies)) := by
    split at hx
    · exact ⟨_, _, _, _, _, rfl⟩
    · cases hx
  by_cases runs : Runs C Qa Qs Qr s.log i run (.inr (.answer id b replies))
  · rw [left_step C Qa Qs Qr k runs, right_inner C Qa Qs Qr k (h.log ▸ runs) (by simp) (f := fun r => .inner r.1) rfl, Hybrid.stepping,
      lawWith_seq, h.receiving runs.1, PMF.pure_bind, lawWith_map, lawWith_within, show ahead i run (.inr (.answer id b)) t.stand = pure t.stand from rfl,
      lawWith_pure, PMF.pure_bind, PMF.map_comp,
      PMF.map_comp, show (t.st i).1.2.1 = s.ledger i by rw [h.parties.stand i runs.1]]
    exact Coupled.map (coupled_mono (h.answer row runs.1 runs.2.1 _ rfl) fun r r' e => .inr ⟨by simp only [Function.comp, e.1], by
      rw [← e.1]; exact e.2⟩)
  · rw [left_refused C Qa Qs Qr k runs, right_refused C Qa Qs Qr k (h.log ▸ runs)]
    exact Coupled.pure (.inr ⟨rfl, h⟩)

end Glaze.Game.Hybrid
