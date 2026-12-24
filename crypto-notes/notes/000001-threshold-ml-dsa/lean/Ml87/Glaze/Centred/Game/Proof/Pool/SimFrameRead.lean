import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameStep
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameSeat
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameTill
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimFrameRead` at the constants of ML-DSA-87.
/-! # Reads of the oracles and of a twist keep the relation -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
theorem peek_eq {α : Type} {o : Option α} {p : PMF α} {v : α} (h : v ∈ (peek o p).support) : ∀ w ∈ o, v = w := by
  rintro w rfl; simpa [peek] using h
theorem ro_eq {Z : Type} {V : Z → Type} [DecidableEq Z] (ν : (z : Z) → PMF (V z)) (z : Z) (T : Tab V) :
    ro ν z T = (peek (T z) (ν z)).map fun v => (v, update T z (some v)) := by
  rcases h : T z with _ | v
  · rw [ro_none ν h]; congr!
  · rw [ro_some ν h, peek, Option.elim_some, PMF.pure_map, ← h, update_eq_self]
theorem lawWith_cell {Q ι α σ : Type} {R : Q → Type} [DecidableEq ι] (h : (x : Q) → σ → PMF (R x × σ)) (t : ι → Option α) (n : ι)
    (p : PMF α) (s : σ) : lawWith h (cell t n (sample p)) s = (peek (t n) p).map fun v => ((v, update t n (some v)), s) := by
  rcases e : t n with _ | v
  · simp only [cell, e, peek, Option.elim_none, lawWith_map, lawWith_sample, PMF.map_comp]
    congr 1; funext v; simp only [Function.comp]; congr!
  · simp only [cell, e, peek, Option.elim_some, lawWith_pure, PMF.pure_map]; rw [← e, update_eq_self]
variable {Γ : Setting} (C : Finset (Party Γ.ρ)) (Qa Qs Qr : ℕ) (k : Public)
abbrev Below.setOra (b : Below Γ) (T : Tab (Ora.Ans (Γ := Γ))) : Below Γ :=
  (b.1, b.2.1, b.2.2.1, { b.2.2.2.1 with ora := T }, b.2.2.2.2)
abbrev Below.setTwists (b : Below Γ) (W : B32 × ℕ → Option (Party Γ.ρ → Twist Γ.R)) : Below Γ :=
  (b.1, b.2.1, b.2.2.1, b.2.2.2.1, b.2.2.2.2.1, { b.2.2.2.2.2 with twists := W })

/-! ## Values -/
theorem top_hash (x : Bytes) (b : Below Γ) : topHost C Qa Qr (.inr x) b =
    (peek (b.1 x) (Common.unif Out)).map fun v => (v, update b.1 x (some v), b.2) := by
  rw [topHost, ro_eq, PMF.map_comp]; rfl
theorem top_mid (x : Mid Γ) (b : Below Γ) : topHost C Qa Qr (.inl x) b =
    (lawWith (lower C true true true) (upper C Qa Qr x b.2.1) b.2.2).map fun r => (r.1.1, b.1, r.1.2, r.2) := by
  rw [topHost, flat, under, PMF.map_comp]; rfl
theorem lower_rest (x : Rest Γ) (u : CoinSt Γ × BaseSt Γ) : lower C true true true (.inr x) u =
    (base C true true (.inr x) u.2).map fun r => (r.1, u.1, r.2) := by
  simp only [lower, under, coinLayer]
  rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
theorem top_ora (z : Ora Γ) (b : Below Γ) : topHost C Qa Qr (.inl (.ora z)) b =
    (peek (b.2.2.2.1.ora z) z.law).map fun v => (v, b.setOra (update b.2.2.2.1.ora z (some v))) := by
  simp only [top_mid, upper, keyed]
  rw [lawWith_map, lawWith_call, lower_rest]
  simp only [base, keyHost, KeySt.readOra, ro_eq, PMF.map_comp]; rfl
/-- A twist under the tag of a complete list. -/
theorem lower_tossOut {seed id n} (l) {u : CoinSt Γ × BaseSt Γ} (tag : u.2.2.2.tossed seed = some id) (hn : n < u.2.2.2.size id) :
    lawWith (lower C true true true) (oracle (.tossOut seed l n)) u = (peek (u.2.2.2.twists (id, n)) (tossed Γ.ρ Γ.R)).map fun ω =>
      (ω l, u.1, u.2.1, u.2.2.1, { u.2.2.2 with twists := update u.2.2.2.twists (id, n) (some ω) }) := by
  simp only [oracle, toss]
  rw [lawWith_call, lower_rest]
  simp only [base, tossHost, tag, hn, if_true, ro_eq, PMF.map_comp]; rfl
theorem top_ask {i} (hi : i ∉ C) (sent x) (b : Below Γ) : topHost C Qa Qr (.inl (.ask i sent x)) b =
    (lawWith (lower C true true true) (asking C Qa Qr i sent x b.2.1) b.2.2).map fun r => (r.1.1, b.1, r.1.2, r.2) := by
  simp only [top_mid, upper, hi, not_false_eq_true, if_true]
theorem top_twist {i id p n} (hi : i ∉ C) (sent) {b : Below Γ} (hp : b.2.1.seats i id = some p) (seven : p.step = 7)
    (tag : b.2.2.2.2.2.tossed p.seed = some id) (hn : n < b.2.2.2.2.2.size id) :
    topHost C Qa Qr (.inl (.ask i sent (.twist id n))) b = (peek (b.2.2.2.2.2.twists (id, n)) (tossed Γ.ρ Γ.R)).map fun ω =>
      (some fun _ => ω i, b.setTwists (update b.2.2.2.2.2.twists (id, n) (some ω))) := by
  simp only [top_ask C Qa Qr hi, asking, Ask.pool, hp, seven, if_true]
  rw [lawWith_map, lower_tossOut C i tag hn]
  simp only [PMF.map_comp]; rfl
theorem env_eq (y) (T : Tab (Hashes Γ)) : envHost Γ y T = (peek (T y) (laws y)).map fun v => (v, update T y (some v)) := ro_eq ..
theorem callG_oracle (i y) (u : Under Γ) : callG i (.inl y) u = (peek (u.2 y) (laws y)).map fun v => (v, u.1, update u.2 y (some v)) := by
  simp only [callG, under, Scheme.link]
  rw [lawWith_map, lawWith_call, env_eq, PMF.map_comp, PMF.map_comp]; rfl
theorem callG_ask (i x) (u : Under Γ) : callG i (.inr x) u =
    (lawWith (envHost Γ) (check (some i) x u.1) u.2).map fun r => (r.1.1, r.1.2, r.2) := rfl
theorem check_twist (c) {id n q} {z : B32 → Option (Pool Γ)} (hq : z id = some q) (tag : q.tag ≠ none) (hn : n < q.order.size) (T) :
    lawWith (envHost Γ) (check c (.twist id n) z) T = (peek (q.twists n) (tossed Γ.ρ Γ.R)).map fun ω =>
      ((some ω, update z id (some { q with twists := update q.twists n (some ω) })), T) := by
  have e : q.serve (M := Prog (Bytes ⊕ Ora Γ) (Hashes Γ)) (sample (Common.unif _)) (fun _ _ => sample (indep fun _ => Γ.R.twist))
      (fun p => sample (sharing p.set p.order.row)) c (.twist id n) = (fun r => (some r.1, { q with twists := r.2 })) <$>
        cell q.twists n (sample (tossed Γ.ρ Γ.R)) := by
    cases c <;> exact if_pos ⟨tag, hn⟩
  simp only [check, poolFor, Ask.pool, hq, Option.elim_some, e, lawWith_map, lawWith_cell, PMF.map_comp]; rfl

/-! ## The relation -/
variable {C k} {s : Left Γ} {t t' : Right Γ}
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
  seats := { h.seats with }
  parties := { h.parties with }
  pools := { h.pools with }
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
  seats := { h.seats with }
  parties := { h.parties with }
  pools := { h.pools with }
  __ := h
/-- Shifts stay when the simulator keeps what they read, and the check keeps its sets and shares. -/
theorem Right.Shift.mono {id n x} (h : t.Shift C id n x) (coins : t'.stand.ideal.coins = t.stand.ideal.coins)
    (held : t'.stand.held = t.stand.held) (lists : t'.stand.lists = t.stand.lists) (bound : t'.stand.ideal.bound = t.stand.ideal.bound)
    (pools : ∀ q ∈ t.cfg.shared id, ∃ q' ∈ t'.cfg.shared id, q'.set = q.set ∧ ∀ u ∈ q.shares n, u ∈ q'.shares n) :
    t'.Shift C id n x := by
  obtain ⟨q, hq, u, hu, e⟩ := h
  obtain ⟨q', hq', set, sh⟩ := pools q hq
  refine ⟨q', hq', u, sh u hu, fun l hl => ?_⟩
  rw [set] at hl ⊢
  simpa only [shiftOf, Stand.leaf, coins, held, lists, bound] using e l hl
theorem Right.Shift.unique {id n x y} (h : t.Shift C id n x) (h' : t.Shift C id n y) : ∀ q ∈ t.cfg.shared id, ∀ l ∈ q.set, x l = y l := by
  obtain ⟨q, hq, u, hu, e⟩ := h
  obtain ⟨q', hq', u', hu', e'⟩ := h'
  obtain rfl := Option.mem_unique hq hq'
  obtain rfl := Option.mem_unique hu hu'
  intro q'' hq'' l hl
  obtain rfl := Option.mem_unique hq hq''
  rw [e l hl, e' l hl]
theorem Rel.twist (h : Rel C k s t) {id n q} (hq : t.cfg.shared id = some q) (list : s.up.lists id ≠ none) (hn : n < s.toss.size id) (ω) :
    Rel C k (s.1, s.2.setTwists (update s.toss.twists (id, n) (some ω)))
      (t.1, { t.cfg with shared := update t.cfg.shared id (some { q with twists := update q.twists n (some ω) }) }, t.table) := by
  have sh (id' m x) (e : t.Shift C id' m x) : Right.Shift C (t.1, { t.cfg with
      shared := update t.cfg.shared id (some { q with twists := update q.twists n (some ω) }) }, t.table) id' m x :=
    e.mono rfl rfl rfl rfl fun q' hq' => by
      by_cases e : id' = id
      · subst e; obtain rfl := Option.mem_unique hq' hq; exact ⟨_, update_self .., rfl, fun _ h => h⟩
      · exact ⟨q', (update_of_ne e ..).trans hq', rfl, fun _ h => h⟩
  exact { h with
    tables := { h.tables with pool := h.tables.pool.trans (funext fun y => by cases y <;> rfl) }
    seats := { h.seats with
      drawn id' m e := by
        by_cases e' : (id', m) = (id, n)
        · cases e'; exact ⟨list, hn⟩
        · exact h.seats.drawn id' m (by simpa [e'] using e) }
    parties := { h.parties with pools i hi id' := h.parties.pools_mono hi (sh id') }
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
          refine ⟨c, hc, a1, a2, a3, a4, a5, fun m => ?_, a7, fun l hl p hp one z hz => ?_⟩
          · by_cases e : m = n
            · subst e; simp
            · simpa [e] using a6 m
          · obtain ⟨b1, b2, x, hx, b3⟩ := a8 l hl p hp one z hz
            exact ⟨b1, b2, x, sh _ _ _ hx, b3⟩
        · obtain ⟨c, hc, a1, a2, a3, a4, a5, a6, a7, a8⟩ := h.pools.present id' q' ((update_of_ne e ..).symm.trans hq')
          refine ⟨c, hc, a1, a2, a3, a4, a5, fun m => by simpa [e] using a6 m, a7, fun l hl p hp one z hz => ?_⟩
          obtain ⟨b1, b2, x, hx, b3⟩ := a8 l hl p hp one z hz
          exact ⟨b1, b2, x, sh _ _ _ hx, b3⟩ } }

end Glaze.Game.Hybrid
