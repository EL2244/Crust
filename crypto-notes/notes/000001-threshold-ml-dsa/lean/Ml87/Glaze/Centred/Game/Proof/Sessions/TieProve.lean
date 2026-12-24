import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsLoop
import Ml87.Glaze.Centred.Game.Proof.Sessions.StepsOps
import Ml87.Glaze.Centred.Game.Proof.Sessions.SaneLight
-- A copy of `Glaze.Centred.Game.Proof.Sessions.TieProve` at the constants of ML-DSA-87.
/-! # Sessions: the step Prove keeps the two sides tied -/
noncomputable section
namespace Glaze.Game.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {d : Deal Γ.ρ} {a : Rho × Mat}
  {K K' : Party Γ.ρ → Party Γ.ρ → B32} {t : Top Γ} {i : Party Γ.ρ} {id : B32} {b : ℕ} {h : Held Γ} {ct : Dig} {picks : Block Γ (Option Chal)}
  {o : Block Γ Score} {m : ℕ} {ch : Chal} {L : LeftSt Γ} {R : NowSt U Z} {k : Public} {s : Sim Γ} {c : Core U Z}

/-- The pool with one more proved statement. -/
abbrev proving (p : Pool Γ) (x : Claimed Γ) (r : ℤ) : Pool Γ := { p with proved := update p.proved x (some r) }
/-- What is known of a block that was scored. -/
theorem Sane.scoredAt (H : Sane U Z j g N k t s c) (hh : (t.2 i).pools id = some h) (hs : h.stage b = .scored ct picks o) :
    i ∉ U.1 ∧ ∃ q v, s.pools id = some q ∧ h.order = q.order ∧ Bound g k s id q b i v ct ∧
      (∀ m ch, picks m = some ch → m < q.order.K ∧ Sent s c id (q.order.number b m) i ch (o m)) ∧
      ∀ n < q.order.K, ∀ ct' ch x, q.proved (q.order.number b n, i, ct', ch, x) = none := by
  obtain ⟨hi, q, hq, -, a1, -, a2⟩ := H.ledgers i id h hh
  have a2 := (a2 b).1
  rw [hs] at a2
  obtain ⟨⟨v, hv⟩, a3, a4, a5⟩ := a2
  refine ⟨hi, q, v, hq, a1, hv, fun m ch e => ?_, a4⟩
  have hm := a5 m (by simp [e])
  exact ⟨hm, by simpa only [e, Option.elim_some] using a3 m hm⟩
theorem kind_six {x : Move (scheme Γ)} (hx : kind x = 6) : ∃ i run id b n os, x = .step i run (.inr (.prove id b n os)) := by
  unfold kind at hx
  split at hx <;> first | exact ⟨_, _, _, _, _, _, rfl⟩ | cases hx

theorem left_prove {n x p ω u} (hp : L.1.1.1.pools id = some p) (h1 : p.tag ≠ none ∧ i ∈ p.set ∧ n < p.order.size)
    (h2 : p.twists n = some ω) (h3 : p.shares n = some u) : let r := ((L.1.1.1.vault i).drawn (id, n)).elim 0 (·.1.1)
    leftOp U j g d a i (.prove id n ct ch x) L = if ∃ e ∈ (p.entries i).bind (· n), e.Proves (Γ.row p.order.row) (ω i) ch r (x - u i) then
      .pure (true, ((⟨L.1.1.1.vault, update L.1.1.1.pools id (some (proving p (n, i, ct, ch, x) r))⟩, L.1.1.2), L.1.2), L.2)
    else .pure (false, ((L.1.1.1, L.1.1.2.halt (some (.fail i))), L.1.2), L.2) := by
  intro r
  rw [left_op U j g d a i (.prove id n ct ch x) nofun]
  simp only [operate, lawWith_map]
  rw [link_ask]
  simp only [check, poolFor, Ask.pool, hp, Option.elim_some, Pool.serve, if_pos h1, cell, h2, h3, pure_bind, map_pure, lawWith_pure,
    PMF.pure_map, update_eq_self, Watch.note]
  split_ifs with e e' e'
  · exact absurd e (of_decide_eq_false e')
  · rw [decide_eq_true e, Watch.halt, Option.or_none]
  · rw [e', show update L.1.1.1.pools id (some { p with }) = L.1.1.1.pools by rw [← hp, update_eq_self]]
  · exact absurd (decide_eq_false e) e'
theorem Tie.proving {p q n x r} (T : Tie U Z d a K K' L R) (hi : i ∉ U.1) (hp : L.1.1.1.pools id = some p) (hq : R.1.1.pools id = some q)
    (hb : R.1.1.bare (ct, n) i = none) : Tie U Z d a K K'
      (((⟨L.1.1.1.vault, update L.1.1.1.pools id (some (proving p (n, i, ct, ch, x) r))⟩, L.1.1.2), L.1.2), L.2)
      ((R.1.1.put id (proving q (n, i, ct, ch, x) 0), R.1.2), R.2) :=
  { T with
    pools := fun id' => by
      by_cases e : id' = id
      · subst e
        refine ⟨by simp, fun p' hp' q' hq' => ?_⟩
        obtain rfl := Option.mem_unique hp' update_on
        obtain rfl := Option.mem_unique hq' put_mem
        have P := (T.pools id').2 p hp q hq
        refine { P with proved := fun y => ?_ }
        by_cases e : y = (n, i, ct, ch, x)
        · subst e; exact ⟨fun e => absurd e hi, by simp⟩
        · simpa only [update_of_ne e] using P.proved y
      · simp only [update_of_ne e]
        exact ⟨(T.pools id').1, fun p' hp' q' hq' => { (T.pools id').2 p' hp' q' hq' with }⟩
    pending := fun id' b l y hy hv => by
      obtain ⟨h1, h2, h3, q', hq', h4⟩ := T.pending id' b l y hy hv
      refine ⟨h1, h2, h3, ?_⟩
      by_cases c : id' = id
      · subst c; obtain rfl := Option.mem_unique hq' hq; exact ⟨_, put_mem, h4⟩
      · exact ⟨q', (update_off c).trans hq', h4⟩
    bare := fun ct' n' l z e id' ch' o' q' hq' e' => by
      by_cases c : id' = id
      · subst c
        obtain rfl := Option.mem_unique hq' put_mem
        exact T.bare ct' n' l z e id' ch' o' q hq fun c => e' ((update_off fun c => by cases c; rw [hb] at e; cases e).trans c)
      · exact T.bare ct' n' l z e id' ch' o' q' ((update_off c).symm.trans hq') e' }
theorem tie_prove (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (T : Tie U Z d a K K' L R) (hh : (t.2 i).pools id = some h)
    (hs : h.stage b = .scored ct picks o) (hm : picks m = some ch) : Coupled (After U Z j d a K K') 1 0
      (leftOp U j g d a i (.prove id (h.order.number b m) ct ch (o m)) L)
      (nowOp U Z j g N d a K i (.prove id (h.order.number b m) ct ch (o m)) R) := by
  obtain ⟨hi, q, v, hq, a1, hv, a2, a3⟩ := H.scoredAt hh hs
  obtain ⟨hK, a4, z, hz, a5⟩ := a2 m ch hm
  rw [a1]
  have a6 : R.1.1.view (id, b, i) ≠ none := hv.1.trans_ne nofun
  obtain ⟨b1, -, b2, b3, b4⟩ := H.made_tag (H.view_made a6) hq
  have Q := H.pools id q hq
  obtain ⟨p, hp⟩ := Option.ne_none_iff_exists'.1 fun e => by simpa [hq] using (T.pools id).1.1 e
  have P := (T.pools id).2 p hp q hq
  obtain ⟨s1, s2, s3, s4, s5⟩ := P.same
  obtain ⟨ω, hω⟩ := Option.ne_none_iff_exists'.1 (b4 m hK)
  obtain ⟨z₀, hz₀, O⟩ := Q.slots b m ω hK hω
  obtain rfl := Option.mem_unique hz₀ hz
  obtain ⟨c1, c2⟩ := (O.scored i).2.2 (a5.trans_ne nofun)
  obtain ⟨u', hu'⟩ := Option.ne_none_iff_exists'.1 c2
  obtain ⟨u, hu⟩ := Option.ne_none_iff_exists'.1 fun e => c2 ((P.shares (q.order.number b m)).1.1 e)
  obtain ⟨z₁, hz₁, y, hy, c3⟩ := ((P.shares (q.order.number b m)).2 u hu u' hu').2.1 i _ a4
  obtain rfl := Option.mem_unique hz₁ hz
  have D := P.draws i (s3 ▸ b2) hi b (s2 ▸ b3) m (s2 ▸ hK)
  rw [DrawTie, s2] at D
  obtain ⟨e, -, -, he, -, c4⟩ := D
  obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 (H.view_made a6)
  obtain ⟨ω', hω', r, hr, -, c5⟩ := c4 x hx
  obtain rfl := Option.mem_unique hω' hω
  obtain ⟨z₂, hz₂, c5⟩ := c5 a6
  obtain rfl := Option.mem_unique hz₂ hz
  have lt : q.order.number b m < p.order.size := by rw [s2]; exact number_lt b3 hK
  rw [now_prove hq, left_prove hp ⟨s4 ▸ b1, s1 ▸ Q.size.2.2 b2, lt⟩ (s5 ▸ hω) hu]
  split_ifs with ok
  · refine Coupled.pure (.inr ⟨rfl, T.proving hi hp hq (by_contra fun c => ?_)⟩)
    obtain ⟨-, id', b', m', ch', o', p', hp', d1, d2, -⟩ := H.bare _ _ _ c
    obtain ⟨-, b'', m'', v', d3, d4, -⟩ := (H.pools id' p' hp').provedHidden _ _ _ _ _ hi d2
    have := H.contents _ _ _ _ _ _ _ _ _ _ _ _ _ d4.2 hv.2
    obtain rfl : id' = id := by injection this
    obtain rfl := Option.mem_unique hp' hq
    exact d2 (a3 m hK ..)
  · refine Coupled.pure (.inl ⟨.fail i, by simp [Watch.halt, T.stop.1], fun e' => ?_⟩)
    subst e'
    have ld : lead U q.set i = i := if_pos (mem_sdiff.2 ⟨Q.size.2.2 b2, hi⟩)
    have w : (Γ.test U Z).watched z₂.team = i := by simp only [O.team.1, O.team.2.1, ld]
    obtain ⟨f, hf⟩ := O.lead ch (ld.symm ▸ a5)
    have bit := O.bit i ch y _ a5 hy c5
    refine ⟨_, z₂, hz, ⟨_, ω', ch, f, ((e.1, ω' i, r.1), r.2), y.1, O.tossed, hf, ?_, w.symm ▸ a5, ?_⟩, w.symm ▸ c1⟩
    · simp only [O.team.1, O.team.2.1, ld]; exact c5
    · rw [w, Option.mem_def.1 hy]
      refine congrArg some (Prod.ext rfl (bit.trans (decide_eq_true fun pr => ok ⟨e.1, he, ?_⟩)))
      rw [Option.mem_def.1 hr, c3, add_sub_cancel_left, s2]; exact pr

theorem tieAt6 : TieAt 6 := by
  intro Γ hρ U Z j g N d a K K' x hx
  obtain ⟨i, run, id, b, m, os, rfl⟩ := kind_six hx
  refine keepsTie_step U Z j g N d a K K' i run _ fun t L R hi _ H T => ?_
  simp only [control]
  split
  · rename_i h hh
    split
    · rename_i ct picks o hs
      split
      · rename_i ch hm
        split_ifs with e
        · refine coupled_seq (fun x => halted_left U Z j g d a K' (.act i x)) (fun x => halted_right U Z j g N d a K K' (.act i x))
            (I := fun _ L R => Tie U Z d a K K' L R) (J := fun _ L R => Tie U Z d a K K' L R) ?_ fun x L R T => ?_
          · rw [op, lawWith_call, lawWith_call]; exact tie_prove H T hh hs hm
          · split_ifs <;> exact Coupled.pure (.inr ⟨rfl, T⟩)
        · exact Coupled.pure (.inr ⟨rfl, T⟩)
      · exact Coupled.pure (.inr ⟨rfl, T⟩)
    · exact Coupled.pure (.inr ⟨rfl, T⟩)
  · exact Coupled.pure (.inr ⟨rfl, T⟩)

end Glaze.Game.Sess
