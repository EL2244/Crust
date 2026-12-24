import Ml87.Glaze.Groups.Proof.Pool.SimJoinPads
import Ml87.Glaze.Groups.Proof.Pool.SimMove
-- A copy of `Ml87.Glaze.Joined.Proof.Pool.SimJoinEnter` for keys on small groups.
/-! # The relation after a member joins a pool and enters its values -/
noncomputable section
namespace Glaze.Game.Joined.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest Matrix
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {ν : PMF (Option Trial)} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ ν} {t : Right Γ ν} {i : Party Γ.ρ} {id : Sid}

/-- What a member draws for the attempts of a pool, and what it enters. -/
abbrev Drawn := ℕ → Option (Entry × MeasureTheory.Measure (Vec 257))
abbrev Drawn.leaves (d : Drawn) (n : ℕ) : Option Leaf := (d n).map fun e => ⟨e.1, 0, 0⟩
def Ledger.joined (l : Ledger Γ) (id : Sid) (S : Finset (Party Γ.ρ)) (B : Order Γ) : Ledger Γ :=
  { l with pools := update l.pools id (some { set := S, order := B }) }
def Vault.filled (v : Vault Γ) (id : Sid) (d : Drawn) : Vault Γ := { v with listed := fun x => if x.1 = id then d x.2 else v.listed x }
/-- The session once `i` has taken its place, and the seat before and after it enters. -/
def took (c : Late Γ) (i : Party Γ.ρ) : Late Γ := { c with taken := insert i c.taken }
def firstSeat (S : Finset (Party Γ.ρ)) (B : Order Γ) (known : ℕ → Quartet) : Seat Γ := { set := S, order := B, coins := 0, late := true, known }
def Seat.entered (p : Seat Γ) (own : Listed) (d : Drawn) : Seat Γ :=
  { p with step := 1, own, entries := fun n => (d.leaves n).map (·.entry), key := (d.leaves 0).elim 0 (·.entry.κ) }
def Up.seated (u : Up Γ) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) : Up Γ := { u.sit i id p with joins := (id, p.order) :: u.joins }
/-- The board with the nodes and the key block of `i`. -/
def rooted (z : Board Γ) (i : Party Γ.ρ) (id : Sid) (own : Listed) : Board Γ := { z with
  bound := fun r => if r.1 = id ∧ r.2.1 = i ∧ own.nodes[r.2.2.1]? = some r.2.2.2 then (z.bound r).or (some (some (some i, ⟨hat 0, 0, fun _ => none⟩))) else z.bound r
  keyed := update z.keyed (id, i, own.key) ((z.keyed (id, i, own.key)).or (some (some (some i, 0, 0)))) }
def Up.entered (u : Up Γ) (i : Party Γ.ρ) (id : Sid) (p : Seat Γ) : Up Γ :=
  { Up.sit { u with board := rooted u.board i id p.own } i id p with clash := u.clash ∨ ∃ b, ∃ d ∈ p.own.nodes[b]?, Used u.board (id, i, b, d) }
def SecSt.drawn (z : SecSt Γ) (h : Name Γ) (x : B32) (d : Dig) : SecSt Γ := { z with
  names := update z.names h (some x), table := update z.table (h, x) (some d), made := update z.made h (some d)
  dup := z.dup ∨ z.table (h, x) = none ∧ ((h, d) ∈ z.accepted ∨ ∃ y, z.table (h, y) = some d) }
def Left.entered (s : Left Γ ν) (w : Log (pooled Γ ν)) (i : Party Γ.ρ) (id : Sid) (c : Late Γ) (p : Seat Γ) (d : Drawn) (own : Listed) (m : Four) (x : B32) :
    Left Γ ν := ((w, update s.1.2 i (Ledger.joined (s.ledger i) id p.set p.order, Vault.filled (s.vault i) id d)), s.hash,
  (s.up.seated i id p).entered i id (p.entered own d), { s.coin with coins := update s.coin.coins id (some (took c i)) },
  { s.key with own := update s.key.own (id, i) (some m) }, s.sec.drawn (id, i) x own.commit, s.toss)
def Right.entered (t : Right Γ ν) (w : Log (pooled Γ ν)) (w₁ : Log (scheme Γ)) (i : Party Γ.ρ) (id : Sid) (c : Late Γ) (r : Round Γ) (d : Drawn) (q : Pool Γ) :
    Right Γ ν := ((w, update t.st i (((t.st i).1.1, Ledger.joined (t.st i).1.2.1 id r.set r.order, (t.st i).1.2.2), update (t.st i).2 id (some r)), { t.stand with
      table := update t.stand.table (.tossCommit id i r.secret) (some r.own.commit)
      ideal := (update t.stand.ideal.1 id (some (took c i)), rooted t.stand.ideal.2 i id r.own) }),
  ⟨w₁, update t.cfg.state i ((t.cfg.state i).1, Ledger.joined (t.cfg.state i).2.1 id r.set r.order, Vault.filled (t.cfg.state i).2.2 id d),
    update t.cfg.shared id (some { q with joined := insert i q.joined, entries := update q.entries i (some d.leaves) })⟩, t.table)

/-- The pool of the check that a call to join finds or makes. -/
theorem Rel.found (R : Rel C k s t) {c B q} (hc : s.coin.coins id = some c) (order : c.order = B.bare) (nl : s.up.lists id = none) (ns : c.shares = none)
    (hq : (t.cfg.shared id).or (some { set := c.set, order := B }) = some q) (same : ∀ l, ∀ p ∈ s.up.seats l id, p.order = B) :
    Pooled C s t id q c ∧ q.order = B := by
  rcases e : t.cfg.shared id with _ | q₀ <;> rw [e] at hq <;> cases hq
  · have no := (R.pools.absent id).1 e
    exact ⟨⟨rfl, ⟨order.symm, by simp [no]⟩, by simp [no], by simp [no], by simp [nl], ⟨(R.seats.no_tag nl).symm, nofun⟩,
      fun b => (R.seats.no_spins nl b).symm, fun n => by rw [R.seats.no_real hc ns]; rfl, ⟨fun _ => rfl, by simp [ns]⟩, by simp [no]⟩, rfl⟩
  · obtain ⟨a, ha, P⟩ := R.pools.present id q e
    obtain rfl := Option.mem_unique hc ha
    obtain ⟨l, hl⟩ := not_forall.1 fun a => by cases e.symm.trans ((R.pools.absent id).2 a)
    obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 hl
    exact ⟨P, (P.order.2 l p hp).trans (same l p hp)⟩
theorem Rel.entered (R : Rel C k s t) {c B known d own m x q w w₁} {pads : ℕ → Quartet} (hi : i ∉ C) (free : s.up.seats i id = none) (hc : s.coin.coins id = some c)
    (order : c.order = B.bare) (mem : i ∈ c.set) (blocks : B.blocks ≠ 0) (k₁ : ∀ g, B.quartets ≤ g → known g = 0)
    (read : ∀ g < B.quartets, ∀ l ∈ (c.set \ C).erase i, s.key.hidden (.pads 0 id (min i l) (max i l) g) ≠ none)
    (hpads : pads = padsAt C s.key.hidden i id (firstSeat c.set B known)) (full : ∀ n < B.size, d n ≠ none) (len : own.nodes.length = B.blocks)
    (new : s.sec.table ((id, i), x) = none ∨ s.sec.table ((id, i), x) = some own.commit) (same : ∀ l, ∀ p ∈ s.up.seats l id, p.order = B)
    (hq : (t.cfg.shared id).or (some { set := c.set, order := B }) = some q)
    (logs : Logs C k w w₁ (s.up.seated i id (firstSeat c.set B known))) (good : ¬ (s.entered w i id c (firstSeat c.set B known) d own m x).Bad) :
    Rel C k (s.entered w i id c (firstSeat c.set B known) d own m x) (t.entered w w₁ i id c
      { set := c.set, order := B, coins := 0 + pads, pads, late := true, step := 1, ν := m, secret := x, own } d q) := by
  have S := R.seats
  have A := R.parties
  have T := R.tables
  have low {n} : ∀ p ∈ s.up.seats i id, p.step < n := by simp [free]
  have nl := S.no_list hc mem hi low
  have ns := S.no_shares hc mem hi low
  obtain ⟨P, qB⟩ := R.found hc order nl ns hq same
  obtain ⟨-, sealed, vouched⟩ := (S.taken id c hc).2.1 i hi free
  have nn : s.sec.names (id, i) = none := by simpa [free] using (S.secrets.names id i).1
  have unused (b e) (he : e ∈ own.nodes[b]?) : ¬ Used s.up.board (id, i, b, e) := fun u => good (.inl (.inr ⟨b, e, he, u⟩))
  generalize hs : s.entered w i id c (firstSeat c.set B known) d own m x = s'
  have self : s'.up.seats i id = some ((firstSeat c.set B known).entered own d) := hs ▸ sit_self ..
  have other (l id') (h : l = i → id' ≠ id) : s'.up.seats l id' = s.up.seats l id' := hs ▸ (sit_other h).trans (sit_other h)
  have away {l} (e : l ≠ i) := other l id fun a => absurd a e
  have ne {l id'} (h : l = i → id' ≠ id) : (id', l) ≠ (id, i) := fun e => by cases e; exact h rfl rfl
  have here : s'.coin.coins id = some (took c i) := hs ▸ update_self ..
  have led : s'.ledger i = Ledger.joined (s.ledger i) id c.set B := by subst hs; simp only [Left.ledger, Left.entered, update_self]; rfl
  have vault : s'.vault i = Vault.filled (s.vault i) id d := by subst hs; simp only [Left.vault, Left.entered, update_self]
  have E : Ext C i id s s' := by
    refine ⟨other, ?_, ?_, fun id' e => ?_, ?_, fun l id' e => ?_, ?_, ?_, fun r hr => ?_, fun r hr => ?_, ?_, ?_, ?_, fun l e => ?_, fun id' e => ?_⟩
    case refine_14 => rw [led, vault]; exact ⟨update_of_ne e .., fun n => ⟨if_neg e, rfl⟩⟩
    all_goals subst hs
    · exact List.subset_cons_self ..
    · rfl
    · exact ⟨rfl, update_of_ne e .., rfl, rfl, rfl⟩
    · exact ⟨rfl, rfl, rfl, rfl, rfl⟩
    · exact ⟨rfl, .rfl, update_of_ne (ne e) .., update_of_ne (ne e) .., update_of_ne (ne e) ..,
        fun y => ⟨update_of_ne (fun a => ne e (Prod.mk.inj a).1) .., rfl⟩⟩
    · exact Grows.put (V := fun _ => Dig) new
    · exact subset_rfl
    · refine ite_eq_right_iff.2 fun a => ?_
      obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hr.resolve_right (not_not.2 a.1))
      exact (congrArg (Option.or · _) hy).trans hy.symm
    · by_cases e : r = (id, i, own.key)
      · subst e
        obtain ⟨y, hy⟩ := Option.ne_none_iff_exists'.1 (hr.resolve_right (not_not.2 rfl))
        exact (update_self ..).trans ((congrArg (Option.or · _) hy).trans hy.symm)
      · exact update_of_ne e ..
    · exact ⟨subset_rfl, fun _ h _ => h⟩
    · exact ⟨.refl _, fun _ _ => rfl⟩
    · exact fun _ _ => ⟨fun h => h, fun _ h => h⟩
    · exact update_of_ne e ..
  have X : Late.Ext i c (took c i) := ⟨rfl, rfl, rfl, rfl, rfl, fun l e => ⟨by simp [took, e], .rfl, rfl⟩, fun _ => rfl, fun _ _ => rfl⟩
  have sat : Sat C s' i id ((firstSeat c.set B known).entered own d) := by
    refine ⟨⟨hi, mem, by simp [Seat.entered], hs ▸ List.mem_cons_self .., blocks⟩,
      ⟨_, here, rfl, order, mem_insert_self .., by simpa [Seat.entered, took] using sealed, by simpa [Seat.entered, took] using vouched, by simp [Seat.entered]⟩,
      ⟨rfl, rfl, rfl, rfl, rfl, rfl, k₁⟩, E.fixed.2.2.2.1 ▸ read, fun _ => ⟨len, fun b e he => ?_⟩,
      by simp [Seat.entered], by simp [Seat.entered], by simp [Seat.entered], by simp [Seat.entered]⟩
    subst hs
    exact ⟨_, (if_pos ⟨rfl, rfl, he⟩).trans (congrArg (Option.or · _) (not_not.1 fun u => unused b e he (.inl u)))⟩
  have cells := S.cells i id
  simp only [free, Option.not_mem_none, false_and, exists_false, iff_false, Option.bind_none] at cells
  have mine : Here s' i id ((firstSeat c.set B known).entered own d) := by
    refine ⟨?_, fun y ne => ?_, ?_, by simp [Seat.entered], ?_, by simp [led, Ledger.joined, Seat.entered], fun a ha => ?_⟩
    case refine_5 => cases here.symm.trans ha; subst hs; exact S.opened id c hc i hi
    all_goals subst hs
    · simp [Left.sec, Left.entered, SecSt.drawn, Seat.entered]
    · by_cases e : y = x
      · simp [Left.sec, Left.entered, SecSt.drawn, Seat.entered, e]
      · cases nn.symm.trans (S.secrets.seen _ (by simpa [Left.sec, Left.entered, SecSt.drawn, e] using ne)).1
    · exact unique_put S.secrets.unique new (fun n y a => good (.inr (.inl (.inr ⟨n, .inr ⟨y, a⟩⟩)))) _
    · exact ⟨by simp [Left.key, Left.entered, Seat.entered], by simpa [Left.coin, Left.entered, Seat.entered] using cells.2.1, cells.2.2⟩
  have nl' : s'.up.lists id = none := hs ▸ nl
  have nt : s'.toss.tags id = none := hs ▸ S.no_tag nl
  refine R.move E hc here X self (S.move E hc here X self sat mine same (fun _ L all => ?_) ⟨iff_of_true nl' nt, by simp [nl']⟩ (hs ▸ fun _ => S.tossed _ _)
    (fun e => (e nl).elim) fun h hh => ?_) (hs ▸ rfl) (hs ▸ { logs with }) ?_ ?_ (fun l e => update_of_ne e ..) ?_ ?_ (fun id' e => ?_) ?_ rfl
    ⟨P.set, ⟨P.order.1, fun l p hp => ?_⟩, fun l => ?_, fun l hl => ?_, fun l hl => ?_, ⟨hs ▸ P.tossed.1, fun τ hτ => ?_⟩, hs ▸ P.spins, fun n => ?_,
      ⟨fun _ => P.links.1 ns, by simp [took, ns]⟩, fun l p hp => ?_⟩ (hs ▸ good)
  · obtain ⟨p, hp, two, -⟩ := all i (mem_sdiff.2 ⟨mem, hi⟩)
    cases self.symm.trans hp; simp [Seat.entered] at two
  · rw [led] at hh; cases (update_self ..).symm.trans hh
    rw [vault]
    exact ⟨le_rfl, rfl, rfl, nofun, fun n => by simp [Seat.entered, Vault.filled, comp_def], by simpa [Vault.filled] using full, by simp⟩
  · subst hs
    refine { T with pool := ?_, ideal := ?_ }
    · refine (congrArg (update · _ _) T.pool).trans (.symm (joined_update (z := .tossCommit id i x) (update_self ((id, i), x) _ s.sec.table) fun y hy => ?_))
      cases y <;> first | rfl | exact update_of_ne (fun e => hy (by cases e; rfl)) ..
    · show (update t.stand.ideal.1 _ _, rooted t.stand.ideal.2 ..) = _
      rw [T.ideal]; rfl
  · rw [led, show s.ledger i = (t.st i).1.2.1 by rw [A.stand i hi]]
    subst hs hpads
    simp [Right.st, Right.entered, roundOf, Left.entered, Left.key, Left.sec, SecSt.drawn, Seat.entered, firstSeat]
    rfl
  · rw [vault]; simp only [Right.cfg, Right.entered, update_self]
    exact ⟨(A.key i hi).1, by rw [show (t.2.1.state i).2.2 = _ from (A.key i hi).2]; rfl⟩
  · rw [led]; simp only [Right.cfg, Right.entered, update_self]; exact A.approved i hi
  · simp only [Right.cfg, Right.entered, update_self]; exact update_of_ne e ..
  · rw [led]; simp only [Right.cfg, Right.entered, Ledger.joined, update_self]; exact .some ⟨rfl, rfl, rfl, fun _ => .inl rfl⟩
  · by_cases e : l = i
    · subst e; cases self.symm.trans hp; exact qB
    · exact P.order.2 l p ((away e).symm.trans hp)
  · by_cases e : l = i
    · simp [e, self]
    · simp [e, away e, P.joined]
  · by_cases e : l = i
    · subst e; simp [self, Seat.entered, comp_def]
    · simp only [update_of_ne e, away e]; exact P.honest l hl
  · have e : l ≠ i := fun e => hi (e ▸ hl)
    simpa [update_of_ne e, nl', nl] using (P.cheaters l hl).1
  · have := P.tossed.1
    rw [Option.mem_def.1 hτ, S.no_tag nl] at this; cases this
  · rw [P.shares, E.fixed.1, S.no_real hc ns]; rfl
  · rw [E.fixed.2.2.2.2]
    by_cases e : l = i
    · subst e; cases self.symm.trans hp
      exact fun _ b e he y a => (unused b e he (.inr ⟨y, a⟩)).elim
    · exact P.proved l p ((away e).symm.trans hp)

end Glaze.Game.Joined.Hybrid
