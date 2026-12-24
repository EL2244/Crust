import Ml87.Glaze.Centred.Game.Proof.Sessions.AnswerHosts
import Ml87.Glaze.Centred.Game.Proof.Sessions.ScoreFrame
import Ml87.Glaze.Centred.Game.Proof.Premises.Rows
-- A copy of `Glaze.Centred.Game.Proof.Sessions.AnswerFacts` at the constants of ML-DSA-87.
/-! # Sessions: what a sane state shows of a proved block -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal

variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z} {i : Party Γ.ρ} {id : B32} {b : ℕ} {h : Held Γ} {q : Pool Γ} {ct : Dig} {n : ℕ}
  {ch : Chal} {os : Party Γ.ρ → Score}

/-- One content names one block, and one list of commitments. -/
theorem Sane.one_block (H : Sane U Z j g N k t s c) {id' b' l l' v v' q'} (hq : s.pools id = some q) (hq' : s.pools id' = some q')
    (e : Bound g k s id q b l v ct) (e' : Bound g k s id' q' b' l' v' ct) :
    id = id' ∧ b = b' ∧ q = q' ∧ ∀ x ∈ q.set, v.cms x = v'.cms x := by
  have := H.contents _ _ _ _ _ _ _ _ _ _ _ _ _ e.2 e'.2
  injection this with e1 _ e2 _ e3
  subst e1
  obtain rfl := Option.some.inj (hq.symm.trans hq')
  exact ⟨rfl, e2, rfl, fun x hx => by simpa [hx] using congrFun e3 x⟩
variable (g k t s c) in
/-- Party `i` has proved its score for attempt `n` of block `b`. -/
structure Proved (i : Party Γ.ρ) (id : B32) (b : ℕ) (h : Held Γ) (q : Pool Γ) (ct : Dig) (n : ℕ) (ch : Chal)
    (os : Party Γ.ρ → Score) : Prop where
  held : (t.2 i).pools id = some h
  stage : h.stage b = .proved ct n ch os
  pool : s.pools id = some q
  set : h.set = q.set
  mem : i ∈ q.set \ U.1
  tag : q.tag ≠ none
  lt : b < q.order.blocks
  bound : ∃ v, Bound g k s id q b i v ct
  sent : Sent s c id (q.order.number b n) i ch (os i)
  window : (Γ.row q.order.row).InWindow (∑ l ∈ q.set, os l)
  proved : q.proved (q.order.number b n, i, ct, ch, os i) ≠ none
  twists : q.twists (q.order.number b n) ≠ none
  order : h.order = q.order
  small : n < q.order.K
theorem Sane.provedAt (H : Sane U Z j g N k t s c) (hh : (t.2 i).pools id = some h) (st : h.stage b = .proved ct n ch os) :
    ∃ q, Proved g k t s c i id b h q ct n ch os := by
  obtain ⟨hi, q, hq, a1, a0, a2, o⟩ := H.ledgers i id h hh
  obtain ⟨o, a3⟩ := o b
  rw [st] at o a3
  have P := H.pools id q hq
  obtain ⟨v, hv⟩ := o.1
  obtain ⟨-, x, -, a4, -⟩ := H.view id b i v hv.1
  obtain ⟨-, q', hq', a5⟩ := H.made id b i (by simp [a4])
  obtain rfl := Option.mem_unique hq hq'
  exact ⟨q, hh, st, hq, a1, mem_sdiff.2 ⟨P.size.2.2 ((P.hidden i hi).2.2 (by simp [hh])), hi⟩, a2 (a3 nofun).1 ▸ (a3 nofun).1,
    (a3 nofun).2, o.1, o.2.1, o.2.2.1, o.2.2.2.1, a5 n o.2.2.2.2, a0, o.2.2.2.2⟩
variable (H : Sane U Z j g N k t s c) (P : Proved g k t s c i id b h q ct n ch os)
include P in
theorem Proved.not_used : stageOf t id b i ≠ some .used := by simp [stageOf, P.held, P.stage]
include H P
/-- A statement of a hidden party on this content lies in this block. -/
theorem Proved.here {id' q' l ch' o} (hq : s.pools id' = some q') (hl : l ∉ U.1) (e : q'.proved (q.order.number b n, l, ct, ch', o) ≠ none) :
    id' = id ∧ q' = q ∧ l ∈ q.set ∧ (∃ v, Bound g k s id q b l v ct) ∧ Sent s c id (q.order.number b n) l ch' o := by
  obtain ⟨a1, b', m, v, -, a3, a4⟩ := (H.pools id' q' hq).provedHidden _ _ _ _ _ hl e
  obtain ⟨v', hv⟩ := P.bound
  obtain ⟨rfl, rfl, rfl, -⟩ := H.one_block hq P.pool a3 hv
  exact ⟨rfl, rfl, a1, ⟨v, a3⟩, a4⟩
theorem Proved.used {l} (e : s.bare (ct, q.order.number b n) l ≠ none) : stageOf t id b l = some .used := by
  obtain ⟨hl, id', b', m, ch', o, q', hq, a1, a2, a3⟩ := H.bare _ _ _ e
  obtain ⟨rfl, rfl, -⟩ := P.here H hq hl a2
  rwa [← (number_inj P.small a1.2 a1.1).1] at a3
theorem Proved.bare_none : s.bare (ct, q.order.number b n) i = none := by_contra fun e => P.not_used (P.used H e)
/-- The count of releases has room for this block. -/
theorem Proved.count : ∃ F ⊆ answers t.1, c.1.2 = #F ∧ (id, b) ∉ F ∧
    ∀ x ∈ F, ∃ p ∈ s.pools x.1, ∀ i ∈ p.set \ U.1, stageOf t x.1 x.2 i = some .used := by
  obtain ⟨F, a1, a2, a3⟩ := H.count
  refine ⟨F, a1, a2, fun e => ?_, a3⟩
  obtain ⟨p, hp, a4⟩ := a3 _ e
  obtain rfl := Option.mem_unique hp P.pool
  exact P.not_used (a4 i P.mem)
theorem Proved.room (al : #(insert (id, b) (answers t.1)) ≤ N.s) : c.1.2 < N.s := by
  obtain ⟨F, a1, a2, a3, -⟩ := P.count H
  have := card_le_card (insert_subset_insert (id, b) a1)
  rw [card_insert_of_notMem a3] at this
  omega
/-- After the checks of Answer the core allows the release. -/
theorem Proved.allows (hρ : Γ.Δ.OnRows) (ok : ∀ l ∈ q.set.erase i, q.proved (q.order.number b n, l, ct, ch, os l) ≠ none) :
    ∃ z ∈ slotAt s c id (q.order.number b n), z.team.set = q.set ∧ z.closed = some (some ch, True) ∧
      z.toSeen.Allows (.release (proofOf s id (q.order.number b n) ct ch os)) := by
  have O := H.pools id q P.pool
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 P.twists
  obtain ⟨z, hz, o⟩ := O.slots b n ω P.small hω
  have pr (l) (hl : l ∈ q.set) : q.proved (q.order.number b n, l, ct, ch, os l) ≠ none := by
    by_cases e : l = i
    · exact e ▸ P.proved
    · exact ok l (mem_erase.2 ⟨e, hl⟩)
  have hid (l) (hl : l ∈ q.set \ U.1) := (P.here H P.pool (mem_sdiff.1 hl).2 (pr l (mem_sdiff.1 hl).1)).2.2.2
  have sc (l) (hl : l ∈ q.set \ U.1) : z.scored l = some ch := by
    obtain ⟨-, -, z', hz', e⟩ := hid l hl
    rwa [Option.mem_unique hz hz']
  have ld : lead U q.set j ∈ q.set \ U.1 := Prem.lead_in hρ O.size.1 j
  have cl : z.closed = some (some ch, True) := by
    obtain ⟨f, hf⟩ := o.lead ch (sc _ ld)
    obtain ⟨v, sd, a1, -, a2⟩ := O.closed b (o.closed.1 (by simp [hf]))
    obtain ⟨pads, -, z', hz', f', a3, a4⟩ := a2 n P.small
    obtain rfl := Option.mem_unique hz hz'
    obtain rfl : f = f' := (Prod.mk.inj (Option.some.inj (hf.symm.trans a3))).2
    rw [hf, eq_true (a4.resolve_right ?_)]
    rintro ⟨l, hl, a5⟩
    obtain ⟨⟨v₁, b1⟩, -⟩ := hid l hl
    obtain ⟨⟨v₂, b2⟩, -⟩ := hid _ ld
    obtain rfl := Option.some.inj (a1.symm.trans b2.1)
    obtain ⟨-, x, -, a6, -⟩ := H.view id b l v₁ b1.1
    exact a5 _ a6 ((H.one_block P.pool P.pool b1 b2).2.2.2 l (mem_sdiff.1 hl).1)
  obtain ⟨v, hv⟩ := Option.ne_none_iff_exists'.1 (o.shown.1.2 fun l hl => by simp [sc l hl])
  obtain ⟨E, hE⟩ := Option.ne_none_iff_exists'.1 ((o.scored i).2.2 (by simp [sc i P.mem])).2
  refine ⟨z, hz, o.team.1, cl, fun r => P.not_used (o.released r i P.mem), _, ω, ch, v, o.tossed, cl, fun l hl => sc l (o.team.1 ▸ hl), hv, ?_⟩
  show Passes (ρ := Γ.row z.team.order.row) (z.team.set ∩ U.1) _ ω ch v _
  rw [o.team.1, o.team.2.2]
  simp only [Passes, proofOf, P.pool, hE, Option.map_some, Option.getD_some, Option.elim_some]
  refine ⟨fun l hl => ?_, ?_⟩
  · obtain ⟨r, hr⟩ := Option.ne_none_iff_exists'.1 (pr l (mem_inter.1 hl).1)
    obtain ⟨ω', a1, E', a2, e, a3, a4⟩ := O.provedCorrupt _ _ _ _ _ _ (mem_inter.1 hl).2 hr
    obtain rfl := Option.mem_unique a1 hω
    obtain rfl := Option.mem_unique a2 hE
    exact ⟨e, by rwa [if_pos (mem_inter.1 hl).2], by rwa [hr]⟩
  · have := P.window
    rw [← sum_sdiff (inter_subset_left (s₂ := U.1)), sdiff_inter_self_left] at this
    rw [o.shown.2 v hv E hE, sum_congr rfl fun l hl => congrArg (·.getD 0) (hid l hl).2.1, sum_sub_distrib]
    convert this using 1
    simp only [Option.getD_some]; abel

end Glaze.Game.Sess
