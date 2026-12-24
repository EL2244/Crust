import Ml87.Glaze.Groups.Proof.Session.AnswerHosts
import Ml87.Glaze.Groups.Proof.Session.AnswerShares
-- A copy of `Ml87.Glaze.Joined.Proof.Session.AnswerFacts` for keys on small groups.
/-! # Sessions: what a sane state shows of a proved block -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z} {i : Party Γ.ρ} {id : Sid} {b : ℕ} {h : Held Γ} {q : Pool Γ} {ct lab : Dig} {n : ℕ}
  {x : Dig × Chal} {os : Party Γ.ρ → Score} {ls : Party Γ.ρ → Four}

/-- One content names one block, one digest of the message and one digest `e`. -/
theorem Sane.one_block (H : Sane U Z j g N k t s c) {id' b' l l' v v' q'} (e : Bound g k s id q b l v ct) (e' : Bound g k s id' q' b' l' v' ct) :
    id = id' ∧ b = b' ∧ muOf g k.pk v.1 = muOf g k.pk v'.1 ∧ v.2 = v'.2 := by
  have := H.unique _ _ _ _ ct e.2 e'.2 rfl rfl
  injection this with e1 _ e2 _ e3 e4
  exact ⟨e1, e2, e3, e4⟩
theorem sum_pads {T : Table Γ} (u : OneWay T) {S cms seeds seeds' pads pads'} (o : Opens T id b S cms seeds) (o' : Opens T id b S cms seeds')
    (e : Pads T id b S seeds n pads) (e' : Pads T id b S seeds' n pads') : ∑ l ∈ S, pads l = ∑ l ∈ S, pads' l :=
  sum_congr rfl fun l hl => Option.some.inj ((e l hl).symm.trans (o.unique u o' hl ▸ e' l hl))
/-- One content gives one pick for each attempt. -/
theorem Sane.one_pick (H : Sane U Z j g N k t s c) {l l' v v' x'} (e : Bound g k s id q b l v ct) (e' : Bound g k s id q b l' v' ct)
    (p : Picked g k s id q b n l v x) (p' : Picked g k s id q b n l' v' x') : x = x' := by
  obtain ⟨-, -, mu, ee⟩ := H.one_block e e'
  obtain ⟨a0, cms, root, seeds, sum, pads, a1, a2, a3, a4, a5, -⟩ := p
  obtain ⟨b0, cms', root', seeds', sum', pads', b1, b2, b3, b4, b5, -⟩ := p'
  obtain ⟨rfl, rfl⟩ := a1.unique H.unique (ee ▸ b1)
  obtain rfl := a4.unique H.unique b4
  rw [mu, sum_pads H.unique a2 b2 a3 b3, b5] at a5
  exact Prod.ext (Option.some.inj a5).symm (by rw [a0, b0, Option.some.inj a5])
/-- What a proof of a hidden party shows. -/
theorem PoolOk.claim (O : PoolOk U Z j g k t s c id q) (hn : n < q.order.K) {l o ℓ} (hl : l ∉ U.1) (e : q.proved ⟨q.order.number b n, l, ct, x, o, ℓ⟩ ≠ none) :
    l ∈ q.set ∧ ∃ v, Bound g k s id q b l v ct ∧ Sent s c id q.order (q.order.number b n) l x.2 o ∧ Picked g k s id q b n l v x ∧
      ∃ u ∈ q.links, ℓ = u (q.order.number b n / 4) l := by
  obtain ⟨a1, b', m, v, a2, a3⟩ := O.provedHidden _ hl e
  obtain ⟨rfl, rfl⟩ := q.order.number_inj hn a2.2 a2.1
  exact ⟨a1, v, a3⟩
variable (t s) in
/-- Party `i` has passed the checks of Answer for attempt `n` of block `b`, and has hashed its label. -/
structure Answering (i : Party Γ.ρ) (id : Sid) (b : ℕ) (h : Held Γ) (q : Pool Γ) (ct lab : Dig) (n : ℕ) (x : Dig × Chal)
    (os : Party Γ.ρ → Score) (ls : Party Γ.ρ → Four) : Prop where
  held : (t.2 i).pools id = some h
  stage : h.stage b = .proved ct n x os (ls i)
  pool : s.pools id = some q
  mem : i ∈ q.set \ U.1
  small : n < q.order.K
  window : q.order.line.InWindow (∑ l ∈ q.set, os l)
  checked : ∀ l ∈ insert i (before q.set i), q.proved ⟨q.order.number b n, l, ct, x, os l, ls l⟩ ≠ none
  link : linkIn s.pools id (q.order.number b n / 4) = some (∑ l ∈ q.set, ls l)
  label : s.table (.label ct n (onSet q.set os) (onSet q.set ls)) = some lab
theorem Sane.answering (H : Sane U Z j g N k t s c) (hh : (t.2 i).pools id = some h) {ℓ} (st : h.stage b = .proved ct n x os ℓ)
    (ok : ls i = ℓ ∧ linkIn s.pools id (h.order.number b n / 4) = some (∑ l ∈ h.set, ls l) ∧
      ∀ l ∈ before h.set i, Shown s.pools id ⟨h.order.number b n, l, ct, x, os l, ls l⟩)
    (e : s.table (.label ct n (onSet h.set os) (onSet h.set ls)) = some lab) :
    ∃ q, h.set = q.set ∧ h.order = q.order ∧ Answering (U := U) t s i id b h q ct lab n x os ls := by
  obtain ⟨hi, q, hq, a1, a2, -, o⟩ := H.ledgers i id h hh
  obtain ⟨rfl, ok⟩ := ok
  have o := (o b).1
  rw [st] at o
  rw [a1, a2] at ok; rw [a1] at e
  refine ⟨q, a1, a2, hh, st, hq, mem_sdiff.2 ⟨((H.pools id q hq).claim o.2.2 hi o.2.1).1, hi⟩, o.2.2, o.1, fun l hl => ?_, ok.1, e⟩
  rcases mem_insert.1 hl with rfl | hl
  · exact o.2.1
  · obtain ⟨p, hp, e⟩ := ok.2 l hl; rwa [Option.mem_unique hp hq] at e
variable (H : Sane U Z j g N k t s c) (P : Answering (U := U) t s i id b h q ct lab n x os ls)
include P in
theorem Answering.not_used : stageOf t id b i ≠ some .used := by simp [stageOf, P.held, P.stage]
include H P
/-- A label names pool, attempt, content, pick, scores and shares of the link. -/
theorem Answering.same {id' q' m l ct' x' o ℓ os' ls'} (hq : s.pools id' = some q') (hl : l ∉ U.1) (e : s.table (.label ct' (m % q'.order.K) os' ls') = some lab)
    (pr : q'.proved ⟨m, l, ct', x', o, ℓ⟩ ≠ none) :
    id' = id ∧ q' = q ∧ m = q.order.number b n ∧ ct' = ct ∧ x' = x ∧ os' = onSet q.set os ∧ ls' = onSet q.set ls := by
  have := H.unique _ _ _ _ lab e P.label rfl rfl
  injection this with e1 e2 e3 e4
  obtain ⟨-, b', m', v', ⟨a1, a2⟩, a3, -, a4, -⟩ := (H.pools id' q' hq).provedHidden _ hl pr
  obtain ⟨-, v, a5, -, a6, -⟩ := (H.pools id q P.pool).claim P.small (mem_sdiff.1 P.mem).2 (P.checked i (mem_insert_self ..))
  dsimp only at a1 a3 a4
  subst e1 a1
  obtain ⟨rfl, rfl, -⟩ := H.one_block a3 a5
  obtain rfl := Option.mem_unique hq P.pool
  rw [q'.order.number_mod a2] at e2
  subst e2
  exact ⟨rfl, rfl, rfl, rfl, H.one_pick a3 a5 a4 a6, e3, e4⟩
/-- A party that answered under this label checked the same statements, and it has used this block up. -/
theorem Answering.other {l} (e : s.bare lab l ≠ none) :
    (∀ l' ∈ insert l (before q.set l), q.proved ⟨q.order.number b n, l', ct, x, os l', ls l'⟩ ≠ none) ∧ stageOf t id b l = some .used := by
  obtain ⟨hl, id', b', m, ct', x', os', ls', q', hq, a1, a2, a3, a4⟩ := H.bare _ _ e
  have own := a3 l (mem_insert_self ..)
  obtain ⟨rfl, rfl, a5, rfl, rfl, a6, a7⟩ := P.same H hq hl (by rwa [q'.order.number_mod a1]) own
  obtain ⟨rfl, rfl⟩ := q'.order.number_inj a1 P.small a5
  refine ⟨fun l' hl' => ?_, a4⟩
  have m : l' ∈ q'.set := (mem_insert.1 hl').elim (· ▸ ((H.pools _ _ hq).claim a1 hl own).1) fun h => (mem_filter.1 h).1
  have := a3 l' hl'
  rwa [show os' l' = os l' by simpa [onSet, m] using congrFun a6 l', show ls' l' = ls l' by simpa [onSet, m] using congrFun a7 l'] at this
theorem Answering.bare_none : s.bare lab i = none := by_contra fun e => P.not_used (P.other H e).2
/-- The count of releases has room for this block. -/
theorem Answering.count : ∃ F ⊆ answers t.1, c.1.releases = #F ∧ (id, b) ∉ F ∧
    ∀ x ∈ F, ∃ p ∈ s.pools x.1, ∀ i ∈ p.set \ U.1, stageOf t x.1 x.2 i = some .used := by
  obtain ⟨F, a1, a2, a3⟩ := H.count
  refine ⟨F, a1, a2, fun e => ?_, a3⟩
  obtain ⟨p, hp, a4⟩ := a3 _ e
  obtain rfl := Option.mem_unique hp P.pool
  exact P.not_used (a4 i P.mem)
theorem Answering.room (al : #(insert (id, b) (answers t.1)) ≤ N.s) : c.1.releases < N.s := by
  obtain ⟨F, a1, a2, a3, -⟩ := P.count H
  have := card_le_card (insert_subset_insert (id, b) a1)
  rw [card_insert_of_notMem a3] at this
  omega
variable (hρ : Γ.OnLines) (all : ∀ l ∈ (q.set \ U.1).erase i, s.bare lab l ≠ none)
include hρ all
/-- At the last hidden answer under a label all members have proved. -/
theorem Answering.proved {l} (hl : l ∈ q.set) : q.proved ⟨q.order.number b n, l, ct, x, os l, ls l⟩ ≠ none := by
  have chk (l) (hl : l ∈ q.set \ U.1) : ∀ l' ∈ insert l (before q.set l), q.proved ⟨q.order.number b n, l', ct, x, os l', ls l'⟩ ≠ none := by
    by_cases e : l = i
    · exact e ▸ P.checked
    · exact (P.other H (all l (mem_erase.2 ⟨e, hl⟩))).1
  by_cases u : l ∈ U.1
  · obtain ⟨i', hi', e⟩ := exists_verifier ((H.pools id q P.pool).size.1 ▸ rows_T hρ _) hl u
    exact chk i' hi' l (mem_insert_of_mem e)
  · exact chk l (mem_sdiff.2 ⟨hl, u⟩) l (mem_insert_self ..)
/-- The shares that were entered sum to the part that the network named. -/
theorem Answering.due (lt : b < q.order.blocks) : knownPart U q (q.order.number b n) = ∑ l ∈ q.set ∩ U.1, q.part (q.order.number b n) l := by
  have O := H.pools id q P.pool
  obtain ⟨y, hy, link⟩ := Option.map_eq_some_iff.1 P.link
  rw [P.pool, Option.bind_some] at hy
  obtain ⟨τ, hτ, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain ⟨u, hu, hy⟩ := Option.bind_eq_some_iff.1 hy
  obtain rfl : (q.link τ _ (u _), u _) = y := by split_ifs at hy; exact Option.some.inj hy
  have open' {l} (hl : l ∈ q.set \ q.joined) : l ∈ U.1 := by_contra fun e => (mem_sdiff.1 hl).2 (O.joinedOf (by simp [hτ]) (mem_sdiff.1 hl).1 e)
  let f (l) : Four × Four := ((q.entries l).bind (· (q.order.number b n))).elim 0 fun e => (e.E, e.μ)
  have share (l) (hl : l ∈ q.set) : ls l = if l ∈ q.joined then u (q.order.number b n / 4) l else linkOf τ.lam (f l).1 (f l).2 := by
    have pr := P.proved H hρ all hl
    by_cases e : l ∈ U.1
    · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 pr
      obtain ⟨τ', a1, -, -, -, u', a2, y, a3, -, a4⟩ := O.provedCorrupt _ r e hr
      obtain rfl := Option.mem_unique a1 hτ
      obtain rfl := Option.mem_unique a2 hu
      simpa only [f, show (q.entries l).bind (· (q.order.number b n)) = some y from a3, Option.elim_some] using a4
    · obtain ⟨-, -, -, -, -, u', a1, a2⟩ := O.claim P.small e pr
      rw [if_pos (O.joinedOf (by simp [hτ]) hl e), a2, Option.mem_unique a1 hu]
  have zero : (gap q τ (q.order.number b n)).1 (Fin.ofNat _ (q.order.number b n)) = 0 := by_contra fun ne =>
    O.even ⟨τ, hτ, _, q.order.number_lt lt P.small, ne, by
      rw [← sum_sdiff O.size.2.2, sum_congr rfl fun l hl => (share l (mem_sdiff.1 hl).1).trans (if_neg (mem_sdiff.1 hl).2),
        sum_congr rfl fun l hl => (share l (O.size.2.2 hl)).trans (if_pos hl)] at link
      rw [gap, linkOf_gap, sub_eq_zero]
      exact (add_right_cancel (((add_comm ..).trans link))).symm⟩
  have e : (q.set ∩ U.1) \ (q.joined ∩ U.1) = q.set \ q.joined := by
    ext l; have := @open' l; simp only [mem_sdiff, mem_inter] at this ⊢; tauto
  rw [← sum_sdiff (inter_subset_inter_right O.size.2.2), knownPart, hτ, Option.elim_some]
  simp only [gap, Prod.fst_sub, Prod.fst_sum, Pi.sub_apply, Finset.sum_apply, sub_eq_zero, Fin.ofNat, Nat.div_add_mod] at zero
  rw [← zero, e]
  refine congrArg (· + _) (sum_congr rfl fun l hl => ?_)
  rw [Pool.part, if_neg (mem_sdiff.1 hl).2]
  cases (q.entries l).bind (· (q.order.number b n)) <;> rfl
/-- After the checks of Answer the core allows the release. -/
theorem Answering.allows : ∃ y ∈ blockAt c id b, y.1.team.set = q.set ∧ y.1.team.order = q.order ∧ (y.2 n).closed = some (some x.2, True) ∧
    y.1.Allows n (y.2 n).toShot (.release (proofOf q (q.order.number b n) ct x os ls)) := by
  have O := H.pools id q P.pool
  have hid (l) (hl : l ∈ q.set \ U.1) := (O.claim P.small (mem_sdiff.1 hl).2 (P.proved H hρ all (mem_sdiff.1 hl).1)).2
  obtain ⟨v₀, b0, -⟩ := hid i P.mem
  obtain ⟨-, -, -, lt, tw⟩ := H.made_tag (H.view_made (by rw [b0.1]; nofun)) P.pool
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 tw
  obtain ⟨y, hy, o⟩ := O.blocks b ω hω
  have z := o.slots n P.small
  have slot : y.2 n ∈ slotAt c id q.order (q.order.number b n) := by rw [slotAt_number P.small, show blockAt c id b = some y from hy]; rfl
  have sc (l) (hl : l ∈ q.set \ U.1) : (y.2 n).scored l = some x.2 := by
    obtain ⟨_, -, ⟨-, z', hz', e⟩, -⟩ := hid l hl
    rwa [Option.mem_unique slot hz']
  have cl : (y.2 n).closed = some (some x.2, True) := by
    obtain ⟨v, bv, -, ⟨a0, cms, root, seeds, sum, pads, a1, a2, a3, a4, a5, a6⟩, -⟩ := hid _ (Prem.lead_in hρ O.size.1 j)
    obtain ⟨v', cms', root', seeds', b1, b2, b3, b4⟩ := O.closed b (O.closes b v cms root seeds bv.1 a1 a2 a6)
    obtain rfl : v = v' := Option.some.inj (bv.1.symm.trans b1)
    obtain ⟨rfl, rfl⟩ := a1.unique H.unique b2
    obtain ⟨pads', b5, z', hz', f, b6, b7⟩ := b4 n P.small sum a4
    obtain rfl := Option.mem_unique slot hz'
    rw [b6, ← sum_pads H.unique a2 b3 a3 b5, a5, Option.map_some, ← a0, eq_true (b7.resolve_right ?_)]
    rintro ⟨l, hl, ne⟩
    obtain ⟨v', bv', -, ⟨-, cms', root', -, -, -, c1, -, -, -, -, c2⟩, -⟩ := hid l hl
    exact ne ((a1.unique H.unique ((H.one_block bv bv').2.2.2 ▸ c1)).1 ▸ c2)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (z.shown.1.2 fun l hl => by simp [sc l hl])
  refine ⟨y, hy, o.team.1, o.team.2.2, cl, fun r => P.not_used (o.released r i P.mem), x.2, v, cl, fun l hl => sc l (o.team.1 ▸ hl), hv, ?_⟩
  show Passes y.1.team.order.line (y.1.team.set ∩ U.1) (y.1.entries n) (fun l => (y.1.tossed l).at n) x.2 v _
  rw [o.team.1, o.team.2.2, o.tossed.1, o.tossed.2]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (P.proved H hρ all (mem_inter.1 hl).1)
    obtain ⟨-, -, ω', a1, -, -, -, e, a2, a3, -⟩ := O.provedCorrupt _ r (mem_inter.1 hl).2 hr
    simp only [q.order.number_div P.small, q.order.number_mod P.small] at a1 a3
    obtain rfl := Option.mem_unique a1 hω
    refine ⟨e.entry, ?_, by simpa only [proofOf, hr, Option.getD_some] using a3⟩
    rw [Pool.cheating, if_pos (mem_inter.1 hl).2, show (q.entries l).bind (· (q.order.number b n)) = some e from a2]; rfl
  · have := P.window
    rw [← sum_sdiff (inter_subset_left (s₂ := U.1)), sdiff_inter_self_left] at this
    have sent (l) (hl : l ∈ q.set \ U.1) : (s.sent (id, q.order.number b n) l).getD 0 = os l := by
      obtain ⟨_, -, e, -⟩ := hid l hl; rw [e.1]; rfl
    rw [z.shown.2 v hv, sum_congr rfl sent, P.due H hρ all lt]
    convert this using 1
    simp only [proofOf, sum_sub_distrib]; abel

end Glaze.Game.Joined.Sess
