import Ml87.Glaze.Centred.Game.Proof.Pool.SimCommitTools
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimCommitProve` at the constants of ML-DSA-87.
/-! # Prove -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {Qa Qs Qr : ℕ} {k : Public} {s : Left Γ} {t : Right Γ}
abbrev Below.setProved (b : Below Γ) (P : Root Γ × Shown → Option ℤ) : Below Γ :=
  (b.1, { b.2.1 with board := { b.2.1.board with proved := P } }, b.2.2)
/-- An honest proof enters the board on both sides, and the check. -/
theorem Rel.honest_proof (h : Rel C k s t) {i id p q x} (hp : s.up.seats i id = some p) (seven : p.step = 7) (hq : t.cfg.shared id = some q)
    (z : FullClaim Γ) (link : z.link = (p.trip z.n).1) (hx : t.Shift C id z.n x) (ρ) :
    Rel C k (s.1, s.2.setProved (update s.up.board.proved ((id, i, p.own.1), z.shown) (some 0)))
      ((t.log, t.st, { t.stand with ideal := { t.stand.ideal with
          proved := update t.stand.ideal.proved ((id, i, p.own.1), z.shown) (some 0) } }),
        { t.cfg with shared := update t.cfg.shared id (some { q with
          proved := update q.proved (z.n, i, z.ct, z.c, z.o + x i) (some ρ) }) }, t.table) := by
  have sh (id' m y) (e : t.Shift C id' m y) : Right.Shift C ((t.log, t.st, { t.stand with ideal := { t.stand.ideal with
      proved := update t.stand.ideal.proved ((id, i, p.own.1), z.shown) (some 0) } }),
      { t.cfg with shared := update t.cfg.shared id (some { q with
        proved := update q.proved (z.n, i, z.ct, z.c, z.o + x i) (some ρ) }) }, t.table) id' m y :=
    e.mono rfl rfl rfl rfl fun q' hq' => by
      by_cases e : id' = id
      · subst e; obtain rfl := Option.mem_unique hq' hq; exact ⟨_, update_self .., rfl, fun _ h => h⟩
      · exact ⟨q', (update_of_ne e ..).trans hq', rfl, fun _ h => h⟩
  exact { h with
    logs := { h.logs with }
    tables := { h.tables with proved := congrArg (update · _ _) h.tables.proved }
    seats := { h.seats with
      rooted r y e := by
        by_cases e' : (r, y) = ((id, i, p.own.1), z.shown)
        · cases e'; exact ((h.seats.roots i id p hp).1 (by omega)).trans_ne (by simp)
        · exact h.seats.rooted r y fun a => e ((update_of_ne e' ..).trans a)
      sound r y v e hC := by
        by_cases e' : (r, y) = ((id, i, p.own.1), z.shown)
        · cases e'; exact absurd hC (h.seats.honest i id p hp).1
        · exact h.seats.sound r y v ((update_of_ne e' ..).symm.trans e) hC }
    parties := { h.parties with pools j hj id' := h.parties.pools_mono hj (sh id') }
    pools := {
      absent id' := by
        by_cases e : id' = id
        · subst e; simpa [hq] using h.pools.absent id'
        · simpa [e] using h.pools.absent id'
      present id' q' hq' := by
        by_cases e : id' = id
        · subst e
          obtain rfl := Option.mem_unique hq' (update_self ..)
          obtain ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.pools.present id' q hq
          refine ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, fun l hl p' hp' one z' hz => ?_⟩
          by_cases e' : ((id', l, p'.own.1), z'.shown) = ((id', i, p.own.1), z.shown)
          · simp only [FullClaim.shown, Prod.mk.injEq] at e'
            obtain ⟨⟨-, rfl, -⟩, b1, b2, b3, -, -, -, -, b4, b5, -⟩ := e'
            obtain rfl := Option.mem_unique hp' hp
            exact ⟨seven, by rw [b5, b1, link], x, sh _ _ _ (b1 ▸ hx), by simp [b1, b2, b3, b4]⟩
          · obtain ⟨b1, b2, y, hy, b3⟩ := a8 l hl p' hp' one z' fun a => hz ((update_of_ne e' ..).trans a)
            refine ⟨b1, b2, y, sh _ _ _ hy, ?_⟩
            simp only [update_apply]
            split_ifs
            exacts [by simp, b3]
        · obtain ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.pools.present id' q' ((update_of_ne e ..).symm.trans hq')
          refine ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, fun l hl p' hp' one z' hz => ?_⟩
          obtain ⟨b1, b2, y, hy, b3⟩ := a8 l hl p' hp' one z'
            fun a => hz ((update_of_ne (by simp [e]) ..).trans a)
          exact ⟨b1, b2, y, sh _ _ _ hy, b3⟩ } }
/-- The proof of an honest party in the last hybrid, once the shares are drawn. -/
theorem Rel.top_prove (h : Rel C k s t) {i id p c L n a} (hp : s.up.seats i id = some p) (seven : p.step = 7) (r : Ready C s id p c L)
    (hn : n < p.size) (ha : s.coin.real (id, n) = some a) (sent ct ch o ρ) :
    topHost C Qa Qr (.inl (.ask i sent (.prove id n ct ch o ρ))) s.2 = (peek (s.toss.twists (id, n)) (tossed Γ.ρ Γ.R)).map fun ω =>
      let b := s.2.setTwists (update s.toss.twists (id, n) (some ω))
      if ∃ e ∈ p.entries n, e.Proves (Γ.row p.order.row) (ω i) ch ρ
          (o - (a i - (if (p.set \ C).min = i then (c.named n c.last).1 + ∑ l ∈ p.set ∩ C, ((c.named n l).1 - a l) else 0) + (p.known n).1)) then
        (true, b.setProved (update s.up.board.proved ((id, i, p.own.1), (claimOf p n ct ch (ω i) o (p.trip n).1).shown) (some 0)))
      else (false, b) := by
  obtain ⟨hi, -, -, c', hc', -, -, taken, -⟩ := h.seats.honest i id p hp
  obtain rfl : c' = c := Option.mem_unique hc' r.coins
  simp only [top_ask C Qa Qr hi, asking, Ask.pool, show s.2.2.1.seats i id = _ from hp, seven, if_true, lawWith_seq]
  rw [lower_tossOut C i r.tossed ((show _ = p.size from r.sized) ▸ hn), PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun ω => ?_)
  simp only [Function.comp]
  rw [lower_share (c := c') (by exact r.coins) hi taken (r.size ▸ hn), show s.2.2.2.1.real (id, n) = _ from ha]
  simp only [peek, Option.elim_some, PMF.pure_map, PMF.pure_bind, lawWith_pure, r.set,
    eq_true (show ∃ e, s.2.2.1.board.bound (id, i, p.own.1) = some (some (some i, e)) from
      ⟨_, (h.seats.roots i id p hp).1 (by omega)⟩), true_and]
  rw [← show s.2.2.2.1.real (id, n) = _ from ha, update_eq_self]
  generalize (if (p.set \ C).min = i then (c'.named n c'.last).1 + ∑ l ∈ p.set ∩ C, ((c'.named n l).1 - a l) else 0) = d
  split_ifs with e <;> simp only [e, decide_true, decide_false]
theorem check_prove {i id n q u} {z : B32 → Option (Pool Γ)} (hq : z id = some q) (tag : q.tag ≠ none) (hi : i ∈ q.set)
    (hn : n < q.order.size) (hu : q.shares n = some u) (ct c o ρ T) :
    callG i (.inr (.prove id n ct c o ρ)) (z, T) = (peek (q.twists n) (tossed Γ.ρ Γ.R)).map fun ω =>
      let q' := { q with twists := update q.twists n (some ω) }
      if ∃ e ∈ (q.entries i).bind (· n), e.Proves (Γ.row q.order.row) (ω i) c ρ (o - u i) then
        (true, update z id (some { q' with proved := update q.proved (n, i, ct, c, o) (some ρ) }), T)
      else (false, update z id (some q'), T) := by
  simp only [callG_ask, check, poolFor, Ask.pool, hq, Option.elim_some, Pool.serve, tag, hi, hn, ne_eq, not_false_eq_true, and_self,
    if_true, lawWith_map, lawWith_seq, lawWith_cell, hu, PMF.bind_map, PMF.map_bind]
  refine congrArg _ (funext fun ω => ?_)
  simp only [Function.comp, peek, Option.elim_some, PMF.pure_bind, lawWith_pure, PMF.pure_map]
  rw [← hu, update_eq_self]
  split_ifs with e <;> simp only [e, decide_true, decide_false]
/-- The simulator reads a twist that the check holds. -/
theorem below_again {c seed l id n q ω} {z : Stand Γ} {g : Game₁ Γ} (tossed : z.tossed seed = some id) (hq : g.1.shared id = some q)
    (tag : q.tag ≠ none) (hn : n < q.order.size) (hω : q.twists n = some ω) :
    lawWith (checkHost Qa Qs) (below C c (.inl (.inr (.inr (.tossOut seed l n)))) z) g = .pure ((ω l, z), g) := by
  simp only [below, tossed, Option.elim_some, lawWith_seq, lawWith_map, move, lawWith_call]
  rw [check_ideal _ _ (by simp), check_twist _ hq tag hn, hω]
  simp only [peek, Option.elim_some, PMF.pure_map, PMF.pure_bind, Option.join_some, lawWith_pure]
  rw [← hω, update_eq_self, ← hq, update_eq_self]
/-- A refusal that uses the block up, with no step of the party over the check. -/
theorem Rel.done_used (h : Rel C k s t) {i id p b ct picks o} (hi : i ∉ C) (hp : (s.ledger i).pools id = some p)
    (hb : p.stage b = .scored ct picks o) (y) : Done C k s t i ((y, (s.ledger i).staged id p b .used), s.vault i, s.2)
      ((y, (s.ledger i).staged id p b .used), ((t.st i).2, t.stand), t.2) := by
  obtain ⟨p₁, hp₁, -, -, -, stage⟩ := h.parties.held₁ hi hp
  obtain ⟨-, -, -, -, -, -, used⟩ := h.seats.ledger i hi id p hp
  obtain ⟨tag, lt⟩ := used b (by simp [hb])
  obtain ⟨o₁, e, -⟩ : Stages C t i id p.set p.order b (.scored ct picks o) _ := hb ▸ stage b
  have := h.staged (x := .used) (x₁ := p₁.stage b) hi hp hp₁ tag lt (by simp [Stages, e]) (h.parties.key i hi).2 rfl (fun _ e => e)
    ((h.seats.vault i hi id p hp).2 b (by simp [hb]))
  rw [Ledger.staged_self hp₁] at this
  simp only [Prod.mk.eta, update_eq_self] at this
  exact ⟨rfl, this⟩
theorem follows_prove (row : Γ.Δ.OnRows) (i run id b n os) : Follows C Qa Qs Qr k (.step i run (.inr (.prove id b n os))) := by
  refine follows_within (y := .inr (.prove id b n os))
    (g := fun y β => if y = .refused then .inner .refused else
      .proved y ((β.2.1.seats i id).elim 0 fun p => if p.step = 7 then (p.trip (p.order.number b n)).1 else 0))
    (f := fun st y => if y = .refused then .inner .refused else .proved y ((st.2 id).elim 0 fun p => (p.coins (p.order.number b n)).link p.lam))
    (by simp) (fun o β => ?_) (fun _ => rfl) (fun _ => rfl) fun s t h hi => ?_
  · simp only [stepping, lawWith_seq]
    refine congrArg _ (funext fun r => ?_)
    simp only [Function.comp]
    split_ifs
    · rfl
    · simp only [lawWith_map, mid, lawWith_call, top_mid, upper, lawWith_pure, PMF.pure_map]
  simp only [control]
  rcases hp : (s.ledger i).pools id with _ | p
  · exact Coupled.pure ⟨h.done hi _, by simp⟩
  dsimp only
  rcases hb : p.stage b with _ | _ | _ | ⟨ct, picks, o⟩ | _ | _
  any_goals exact Coupled.pure ⟨h.done hi _, by simp⟩
  dsimp only
  rcases hc : picks n with _ | ch
  · exact Coupled.pure ⟨h.done_used hi hp hb _, by simp⟩
  dsimp only
  split_ifs with c
  swap
  · exact Coupled.pure ⟨h.done_used hi hp hb _, by simp⟩
  obtain ⟨⟨_, _, _, st₁⟩, hp₁, rfl, rfl, rfl, stage⟩ := h.parties.held₁ hi hp
  obtain ⟨o₁, c₁, sh⟩ : Stages C t i id p.set p.order b (.scored ct picks o) (st₁ b) := hb ▸ stage b
  obtain ⟨nK, x, hx, eo⟩ := sh n (by simp [hc])
  obtain ⟨key, vault⟩ := h.parties.key i hi
  obtain ⟨-, -, -, -, -, -, used⟩ := h.seats.ledger i hi id p hp
  obtain ⟨tag, lt⟩ := used b (by simp [hb])
  obtain ⟨p', hp', seven, set, size⟩ := h.seats.seat_of hi hp tag
  obtain ⟨c', L, r⟩ := h.seats.readyOf hp' seven
  obtain ⟨q, hq, qset, qsize, qtag, entries, twists, shares⟩ := h.pool_of hp' seven r
  have hn : p.order.number b n < p'.size := (Order.number_lt _ lt nK).trans_eq (congrArg Order.size size)
  have hqn : p.order.number b n < q.order.size := hn.trans_eq (congrArg Order.size qsize).symm
  have iS : i ∈ p'.set := (h.seats.honest i id p' hp').2.1
  obtain ⟨q', hq', u, hu, ex⟩ := hx
  obtain rfl := Option.mem_unique hq' hq
  obtain ⟨a, ha, rfl⟩ := Option.map_eq_some_iff.1 ((shares _).symm.trans hu)
  rw [qset] at ex
  set x' := shiftOf C id p'.set (p.order.number b n) t.stand fun l => if l ∈ p'.set ∩ C then (a + moved C s.up id p'.set (p.order.number b n)) l else 0
    with hx'
  have shift : t.Shift C id (p.order.number b n) x' := ⟨q', hq, _, hu, fun l _ => by rw [qset]⟩
  have round : (t.st i).2 id = some (roundOf C s i id p') := by rw [h.parties.stand i hi]; simp [hp']
  have window : (Γ.row p.order.row).InWindow (∑ j ∈ p.set, (os + x' - gap p'.set i x') j) := by
    simp only [Pi.add_apply, Pi.sub_apply, sum_add_distrib, sum_sub_distrib]
    rw [set, sum_gap (r.set ▸ h.seats.other C row r.coins (r.set ▸ iS)), add_sub_cancel_right,
      ← set]; exact c.2
  have first : (os + x' - gap p'.set i x') i = o₁ n := by rw [eo, ex i iS, Pi.sub_apply, gap_self, sub_zero, Pi.add_apply, c.1]
  have same : o₁ n - (a + moved C s.up id p'.set (p.order.number b n)) i = o n - (a i - (if (p'.set \ C).min = i then
      (c'.named (p.order.number b n) c'.last).1 + ∑ l ∈ p'.set ∩ C, ((c'.named (p.order.number b n) l).1 - a l) else 0) + (p'.known (p.order.number b n)).1) := by
    rw [eo, ex i iS, add_sub_assoc, h.shift_share hp' r hn, ← sub_eq_add_neg]
  simp only [op, lawWith_call_seq, opR_eq, relay, round]
  simp only [lawWith_seq]
  rw [opL_eq _ _ _ _ _ _ (by simp), show (roundOf C s i id p').set = p'.set from rfl, h.offsets Qa Qs r hn hq hu, PMF.pure_bind, ← hx',
    law_stepping _ _ (fun e => hi ((h.logs.corrupt i).1.1 e)) (by trivial), show (t.2.1.state i).1 = k from key]
  simp only [control, show (t.2.1.state i).2.1.pools id = _ from hp₁, c₁, hc, first, window, and_self, if_true, op, lawWith_call_seq,
    opG_eq, operate, Game.ask, lawWith_map, lawWith_call, callL]
  rw [h.top_prove hp' seven r hn ha, check_prove hq (by simp [qtag]) (qset ▸ iS) hqn hu, twists, entries, same,
    congrArg Order.row qsize]
  simp only [show (t.2.1.state i).2.2.drawn = (s.vault i).drawn from (congrArg Vault.drawn vault :), Option.bind_some, PMF.bind_map,
    PMF.map_bind, PMF.bind_bind, Function.comp_def]
  refine Coupled.bind' (Coupled.refl _) ?_
  rintro ω _ rfl
  have h₁ := h.twist hq (by simp [r.list]) (r.sized ▸ hn) ω
  have now := (h.seats.vault i hi id p hp).2 b (by simp [hb])
  have link (m) : ((roundOf C s i id p').coins m).link (roundOf C s i id p').lam = (p'.trip m).1 := by
    rw [((h.seats.lam id i).2 p' hp' (by omega)).2.2]; rfl
  generalize (if (p'.set \ C).min = i then (c'.named (p.order.number b n) c'.last).1 + ∑ l ∈ p'.set ∩ C, ((c'.named (p.order.number b n) l).1 - a l) else 0) = d
  by_cases ok : ∃ e ∈ p'.entries (p.order.number b n), e.Proves (Γ.row p'.order.row) (ω i) ch (((s.vault i).drawn (id, p.order.number b n)).elim 0 (·.1.1))
    (o n - (a i - d + (p'.known (p.order.number b n)).1))
  · simp only [ok, if_true, lawWith_pure, PMF.pure_map, PMF.pure_bind, reduceCtorEq, if_false, lawWith_seq]
    rw [below_again (id := id) (ω := ω) (by rw [h.tables.tossed]; exact r.tossed) (by exact update_self ..) (by simp [qtag])
      (by exact hqn) (by exact update_self ..)]
    simp only [lawWith_pure, PMF.pure_map, PMF.pure_bind, if_true, link]
    have shift₁ := shift.mono (t' := (t.1, { t.cfg with shared := update t.cfg.shared id (some { q' with
      twists := update q'.twists (p.order.number b n) (some ω) }) }, t.table)) rfl rfl rfl rfl fun q hq' => by
        obtain rfl := Option.mem_unique hq' hq; exact ⟨_, update_self .., rfl, fun _ h => h⟩
    have h₂ := h₁.honest_proof hp' seven (update_self ..) (claimOf p' (p.order.number b n) ct ch (ω i) (o n) (p'.trip (p.order.number b n)).1) rfl shift₁
      (((s.vault i).drawn (id, p.order.number b n)).elim 0 (·.1.1))
    simp only [Right.cfg, update_idem, ← ex i iS, ← eo] at h₂
    refine Coupled.pure ⟨done_staged (s := s) (t := t) h₂ hi hp hp₁ tag lt ?_ (by rw [vault]) rfl (fun _ e => e) now rfl rfl, ?_⟩
    · refine ⟨nK, x', shift.mono rfl rfl rfl rfl fun q hq'' => ?_, by rw [set]⟩
      obtain rfl := Option.mem_unique hq'' hq; exact ⟨_, update_self .., rfl, fun _ h => h⟩
    · simp only [reduceCtorEq, if_false, show s.2.2.1.seats i id = _ from hp', Option.elim_some, seven, if_true, link,
        show (roundOf C s i id p').order = p'.order from rfl]
  · simp only [ok, if_false, lawWith_pure, PMF.pure_map, PMF.pure_bind, Bool.false_eq_true, if_true]
    exact Coupled.pure ⟨done_staged h₁ hi hp hp₁ tag lt (by simp [Stages]) (by rw [vault]) rfl (fun _ e => e) now rfl rfl, by simp⟩
theorem onProve : OnProve := fun Γ _ _ _ _ _ x row _ hx => by
  dsimp only at hx; split at hx
  exacts [follows_prove row _ _ _ _ _ _, by cases hx]

end Glaze.Game.Hybrid
