import Ml87.Glaze.Groups.Proof.Pool.SimFrameStep
import Ml87.Glaze.Groups.Proof.Pool.SimFrameSeat
import Ml87.Glaze.Groups.Proof.Pool.SimFrameTill
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimFrameRead` for keys on small groups.
/-! # Reads of the oracles and of rotations keep the relation -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} (C : Finset (Party Γ.ρ)) (Qa Qs : ℕ) (k : Public)
abbrev Below.setOra (b : Below Γ) (T : Tab (Ora.Ans (Γ := Γ))) : Below Γ :=
  (b.1, b.2.1, b.2.2.1, { b.2.2.2.1 with ora := T }, b.2.2.2.2)
abbrev Below.setSpins (b : Below Γ) (W : Sid × ℕ → Option (Party Γ.ρ → Spin Γ.R)) : Below Γ :=
  (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, { b.2.2.2.2.2 with spins := W })

/-! ## Values -/
theorem top_hash (x : Bytes) (b : Below Γ) : topHost ν C Qa (.inr x) b =
    (peek (b.1 x) (Common.unif Out)).map fun v => (v, update b.1 x (some v), b.2) := by
  rw [topHost, ro_eq, PMF.map_comp]; rfl
theorem top_mid (x : Mid Γ) (b : Below Γ) : topHost ν C Qa (.inl x) b =
    (lawWith (lower C true true true) (upper ν C Qa x b.2.1) b.2.2).map fun r => (r.1.1, b.1, r.1.2, r.2) := by
  rw [topHost, flat, under, PMF.map_comp]; rfl
theorem lower_rest (x : Rest Γ) (u : CoinSt Γ × BaseSt Γ) : lower C true true true (.inr x) u =
    (base C true true (.inr x) u.2).map fun r => (r.1, u.1, r.2) := by
  simp only [lower, under, coinLayer]
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem top_ora (z : Ora Γ) (b : Below Γ) : topHost ν C Qa (.inl (.ora z)) b =
    (peek (b.2.2.2.1.ora z) z.law).map fun v => (v, b.setOra (update b.2.2.2.1.ora z (some v))) := by
  simp only [top_mid, upper, keyed]
  rw [lawWith_map, lawWith_call, lower_rest]
  simp only [base, keyHost, KeySt.readOra, ro_eq, PMF.map_comp]; rfl
/-- A value that reads the rotations of a block. -/
theorem toss_spin (s : TossSt Γ) (id b) : s.spin id b = (peek (s.spins (id, b)) (spun _ Γ.R (s.order id).K)).map fun ω =>
    (ω, { s with spins := update s.spins (id, b) (some ω) }) := by
  rw [TossSt.spin, ro_eq, PMF.map_comp]; rfl
/-- A rotation, and shifts, under the tag of a complete list. -/
theorem lower_turn {seed id b} (l) {u : CoinSt Γ × BaseSt Γ} (tag : u.2.2.2.tossed seed = some id) (hb : b < (u.2.2.2.order id).blocks) :
    lawWith (lower C true true true) (oracle (.turn seed l b)) u = (peek (u.2.2.2.spins (id, b)) (spun _ Γ.R (u.2.2.2.order id).K)).map fun ω =>
      ((ω l).1, u.1, u.2.1, u.2.2.1, { u.2.2.2 with spins := update u.2.2.2.spins (id, b) (some ω) }) := by
  refine (lowL_toss C _ u).trans ?_
  simp only [tossHost, tag, hb, if_true, toss_spin, PMF.map_comp]; rfl
theorem lower_shifts {seed id n} (l) {u : CoinSt Γ × BaseSt Γ} (tag : u.2.2.2.tossed seed = some id) (hn : n < (u.2.2.2.order id).size) :
    lawWith (lower C true true true) (oracle (.shifts seed l n)) u =
      (peek (u.2.2.2.spins (id, n / (u.2.2.2.order id).K)) (spun _ Γ.R (u.2.2.2.order id).K)).map fun ω => ((ω l).2 (n % (u.2.2.2.order id).K), u.1, u.2.1,
        u.2.2.1, { u.2.2.2 with spins := update u.2.2.2.spins (id, n / (u.2.2.2.order id).K) (some ω) }) := by
  refine (lowL_toss C _ u).trans ?_
  simp only [tossHost, tag, hn, if_true, toss_spin, PMF.map_comp]; rfl
theorem top_ask {i} (hi : i ∉ C) (sent x) (b : Below Γ) : topHost ν C Qa (.inl (.ask i sent x)) b =
    (lawWith (lower C true true true) (asking ν C Qa i sent x b.2.1) b.2.2).map fun r => (r.1.1, b.1, r.1.2, r.2) := by
  simp only [top_mid, upper, hi, not_false_eq_true, if_true]
theorem env_eq (y) (T : Tab (Hashes Γ)) : envHost Γ y T = (peek (T y) (laws y)).map fun v => (v, update T y (some v)) := ro_eq ..
theorem callG_oracle (i y) (u : Under Γ) : callG i (.inl y) u = (peek (u.2 y) (laws y)).map fun v => (v, u.1, update u.2 y (some v)) := by
  simp only [callG, under, Scheme.link]
  rw [lawWith_map, lawWith_call, env_eq, PMF.map_comp, PMF.map_comp]; rfl
theorem callG_ask (i x) (u : Under Γ) : callG i (.inr x) u =
    (lawWith (envHost Γ) (check (some i) x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem check_spin (c) {id b q} {z : Sid → Option (Pool Γ)} (hq : z id = some q) (tag : q.tossed ≠ none) (hb : b < q.order.blocks) (T) :
    lawWith (envHost Γ) (check c (.spin id b) z) T = (peek (q.spins b) (spun _ Γ.R q.order.K)).map fun ω =>
      ((some ω, update z id (some { q with spins := update q.spins b (some ω) })), T) := by
  have e : q.serve (M := Prog (Bytes ⊕ Ora Γ) (Hashes Γ)) sample (fun p _ => sample (indep fun _ => spinning Γ.R p.order.K))
      (fun p τ n => sample (p.sharing τ n)) c (.spin id b) = (fun r => (some r.1, { q with spins := r.2 })) <$>
        cell q.spins b (sample (spun _ Γ.R q.order.K)) := by
    cases c <;> exact if_pos ⟨tag, hb⟩
  simp only [check, poolFor, Ask.pool, hq, Option.elim_some, e, lawWith_map, lawWith_cell, PMF.map_comp]; rfl

/-! ## The relation -/
variable {C k} {s : Left Γ ν} {t t' : Right Γ ν}
theorem Rel.hash (h : Rel C k s t) {x v} (hv : ∀ w ∈ s.hash x, v = w) :
    Rel C k (s.1, update s.hash x (some v), s.2.2) (t.1, t.cfg, update t.table (.inl x) (some v)) where
  tables := { h.tables with
    hash y := by
      by_cases e : y = x
      · subst e; simp [Right.table, Left.hash]
      · simpa [e, Right.table, Left.hash] using h.tables.hash y
    ora z := by simpa [Right.table, Left.key] using h.tables.ora z
    tr y hy := by
      obtain ⟨o, ho, e⟩ := h.tables.tr y hy
      refine ⟨o, ?_, e⟩
      by_cases e : k.pk.encode = x
      · subst e; simp [hv o ho, Left.hash]
      · simpa [e, Left.hash] using ho }
  seats := { h.seats with sat i id p hp := { h.seats.sat i id p hp with } }
  parties := { h.parties with }
  pools := ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩
  __ := h
theorem Rel.ora (h : Rel C k s t) (z v) :
    Rel C k (s.1, s.2.setOra (update s.key.ora z (some v))) (t.1, t.cfg, update t.table (.inr z) (some v)) where
  tables := { h.tables with
    hash y := by simpa [Right.table, Left.hash] using h.tables.hash y
    ora y := by
      by_cases e : y = z
      · subst e; simp [Right.table, Left.key]
      · simpa [e, Right.table, Left.key] using h.tables.ora y
    pool := h.tables.pool.trans (funext fun y => by cases y <;> rfl) }
  seats := { h.seats with sat i id p hp := { h.seats.sat i id p hp with } }
  parties := { h.parties with }
  pools := ⟨h.pools.absent, fun id q hq => (h.pools.present id q hq).imp fun _ a => ⟨a.1, { a.2 with }⟩⟩
  __ := h
theorem update_ne_none {α β : Type} [DecidableEq α] {f : α → Option β} {a x : α} {v : β} (h : f x ≠ none) : update f a (some v) x ≠ none := by
  by_cases e : x = a
  · subst e; simp
  · rwa [update_of_ne e]
/-- The check changes one pool. -/
theorem Pools.put (h : Pools C s t) {s' : Left Γ ν} {id q q'} (hq : t.cfg.shared id = some q) (seats : s'.up.seats = s.up.seats)
    (shared : t'.cfg.shared = update t.cfg.shared id (some q')) (here : ∀ c ∈ s.coin.coins id, Pooled C s t id q c → ∃ c ∈ s'.coin.coins id, Pooled C s' t' id q' c)
    (other : ∀ id' ≠ id, ∀ q, ∀ c ∈ s.coin.coins id', Pooled C s t id' q c → ∃ c ∈ s'.coin.coins id', Pooled C s' t' id' q c) : Pools C s' t' where
  absent id' := by
    rw [shared, seats]
    by_cases e : id' = id
    · subst e; simpa [hq] using h.absent id'
    · simpa [e] using h.absent id'
  present id' p hp := by
    rw [shared] at hp
    by_cases e : id' = id
    · subst e
      obtain rfl := Option.mem_unique hp (update_self ..)
      obtain ⟨c, hc, P⟩ := h.present id' q hq
      exact here c hc P
    · obtain ⟨c, hc, P⟩ := h.present id' p ((update_of_ne e ..).symm.trans hp)
      exact other id' e p c hc P
theorem Rel.spin (h : Rel C k s t) {id b q} (hq : t.cfg.shared id = some q) (list : s.up.lists id ≠ none) (ω) :
    Rel C k (s.1, s.2.setSpins (update s.toss.spins (id, b) (some ω)))
      (t.1, { t.cfg with shared := update t.cfg.shared id (some { q with spins := update q.spins b (some ω) }) }, t.table) :=
  { h with
    tables := { h.tables with pool := h.tables.pool.trans (funext fun y => by cases y <;> rfl) }
    seats := { h.seats with
      sat i id p hp := { h.seats.sat i id p hp with }
      drawn id' m := ⟨(h.seats.drawn id' m).1, fun e => by
        by_cases e' : (id', m) = (id, b)
        · cases e'; exact list
        · exact (h.seats.drawn id' m).2 (by simpa [e'] using e)⟩
      ledger i hi id' H hH := (h.seats.ledger i hi id' H hH).imp fun _ a => ⟨a.1, a.2.1, a.2.2.1, a.2.2.2.1, a.2.2.2.2.1, a.2.2.2.2.2.1, a.2.2.2.2.2.2.1,
        fun b' e => let x := a.2.2.2.2.2.2.2 b' e; ⟨x.1, x.2.1, update_ne_none x.2.2.1, x.2.2.2⟩⟩ }
    parties := { h.parties with }
    pools := h.pools.put hq rfl rfl (fun c hc P => ⟨c, hc, { P with
        spins m := by
          by_cases e : m = b
          · subst e; simp
          · simpa [e] using P.spins m }⟩)
      fun id' e q c hc P => ⟨c, hc, { P with spins m := by simpa [e] using P.spins m }⟩ }

end Glaze.Game.Joined.Hybrid
