import Ml87.Glaze.Joined.Proof.Session.AnswerFacts
-- A copy of `Glaze.Joined.Proof.Session.AnswerSane` at the constants of ML-DSA-87.
/-! # Sessions: Answer keeps the simulator's state sane -/
noncomputable section
namespace Glaze.Game.Joined.Sess
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
variable {Γ : Setting} {U : PieceSet Γ.ρ} {Z : ℝ} {j : Party Γ.ρ} {g : Bytes → Out} {N : Test.Counts} {k : Public}
  {t : Top Γ} {s : Sim Γ} {c : Core U Z} (H : Sane U Z j g N k t s c)

theorem release_cases (d : Deal Γ.ρ) (b m π) : (release N d c b m π).2 = c ∨ ∃ y, c.1.blocks b = some y ∧
    (release N d c b m π).2 = (acted c.1 b m y.1 y.2 (.release π) (y.2 m), c.2) := by
  unfold release
  rcases c.1.blocks b with _ | y
  · exact .inl rfl
  · simp only [Option.elim]; split_ifs; exacts [.inr ⟨y, rfl, rfl⟩, .inl rfl]
include H
/-- New masks in the table. -/
theorem Sane.masked (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {T : Table Γ} (f : Widens (fun z => ∃ key lab, z = .mask key lab) s.table T) :
    Sane U Z j g N k t { s with table := T } c :=
  have old {z w v} (e : T z = some w) (o : out z w = some v) : s.table z = some w :=
    (f.off fun ⟨_, _, c⟩ => by subst c; cases o).symm.trans e
  have F : Frame t s c t { s with table := T } c := ⟨rfl, fun _ h => h, fun _ _ _ h => h, fun _ _ _ h => h,
    fun _ _ e => (f.keep (e.trans_ne (Option.some_ne_none _))).trans e, fun _ _ _ _ => old, rfl, rfl, rfl, rfl, rfl,
    fun _ _ => rfl, ⟨rfl, rfl⟩, fun _ q hq => ⟨q, hq, .refl q⟩⟩
  H.frame F (fun _ _ hp => H.poolSame hT F hp fun _ _ => Iff.rfl)
    (fun _ _ _ hh => H.heldSame F hh fun _ hp _ hp' _ _ e => Option.mem_unique hp hp' ▸ e) H.approved H.cap H.places
    (fun _ _ _ _ v e e' o o' => H.unique _ _ _ _ v (old e o) (old e' o') o o')
    fun x y e => ⟨(H.fresh x y e).1, fun z w h o => (H.fresh x y e).2 z w (old h o) o⟩
/-- A new response short of masks. -/
theorem Sane.bared {lab i} (z : Response) (h : i ∉ U.1 ∧ ∃ id b m ct x os ls, ∃ p ∈ s.pools id, m < p.order.K ∧
    s.table (.label ct m (onSet p.set os) (onSet p.set ls)) = some lab ∧
    (∀ l ∈ insert i (before p.set i), p.proved ⟨p.order.number b m, l, ct, x, os l, ls l⟩ ≠ none) ∧ stageOf t id b i = some .used) :
    Sane U Z j g N k t { s with bare := update s.bare lab (update (s.bare lab) i (some z)) } c :=
  { H with
    pools := fun id p hp => let P := H.pools id p hp
      { P with blocks := fun b ω e => let ⟨y, hy, o⟩ := P.blocks b ω e; ⟨y, hy, { o with slots := fun n hn => { o.slots n hn with } }⟩ }
    bare := fun lab' l e => by
      by_cases c : lab' = lab
      · subst c
        by_cases c : l = i
        · exact c ▸ h
        · exact H.bare _ l (by simpa [update_of_ne c] using e)
      · exact H.bare _ l (by simpa [update_of_ne c] using e) }
/-- A release, once all hidden members have used the block up. -/
theorem Sane.released {id q b m π y} (hq : s.pools id = some q) (hy : c.1.blocks (place id b) = some y)
    (all : ∀ l ∈ q.set \ U.1, stageOf t id b l = some .used) (count : ∃ F ⊆ answers t.1, c.1.releases + 1 = #F ∧
      ∀ x ∈ F, ∃ p ∈ s.pools x.1, ∀ i ∈ p.set \ U.1, stageOf t x.1 x.2 i = some .used) :
    Sane U Z j g N k t s (acted c.1 (place id b) m y.1 y.2 (.release π) (y.2 m), c.2) := by
  generalize hc : ((acted c.1 (place id b) m y.1 y.2 (.release π) (y.2 m), c.2) : Core U Z) = c'
  have next {a y'} (e : c.1.blocks a = some y') : ∃ r, c'.1.blocks a = some ({ y'.1 with released := r }, y'.2) ∧ (r → y'.1.released ∨ a = place id b) := by
    subst hc
    by_cases x : a = place id b
    · subst x; obtain rfl := Option.some.inj (hy.symm.trans e)
      exact ⟨_, update_on.trans (by rw [update_eq_self]), fun _ => .inr rfl⟩
    · exact ⟨y'.1.released, (update_off x).trans e, .inl⟩
  have back {a} (e : c.1.blocks a = none) : c'.1.blocks a = none := by
    subst hc; exact (update_off fun x => by rw [x, hy] at e; cases e).trans e
  have slot : slotAt c' = slotAt c := by
    funext id' B n
    rcases e : c.1.blocks (place id' (n / B.K)) with _ | y'
    · simp only [slotAt, blockAt, e, back e]
    · obtain ⟨r, e', -⟩ := next e; simp only [slotAt, blockAt, e, e', Option.map_some]
  have sent : Sent s c' = Sent s c := by funext; simp only [Sent, slot]
  have stage : StageOk g k s c' = StageOk g k s c := by funext id p b i st; cases st <;> simp only [StageOk, sent]
  exact { H with
    pools := fun id' p hp => let P := H.pools id' p hp
      { P with
        blocks := fun b' ω e => by
          obtain ⟨y', hy', o⟩ := P.blocks b' ω e
          obtain ⟨r, a1, a2⟩ := next hy'
          refine ⟨_, a1, o.team, o.tossed, o.slots, fun hr => (a2 hr).elim o.released fun x => ?_⟩
          obtain ⟨rfl, rfl⟩ := place_inj x
          exact Option.mem_unique hp hq ▸ all
        provedHidden := sent ▸ P.provedHidden
        closed := slot ▸ P.closed }
    ledgers := stage ▸ H.ledgers
    places := let ⟨F, a1, a2, a3⟩ := H.places; ⟨F, hc ▸ a1, a2, fun a e => a3 a fun x => e (back x)⟩
    count := hc ▸ count
    msgs := by
      obtain ⟨a1, F, a2, a3⟩ := H.msgs
      refine ⟨hc ▸ a1, F, hc ▸ a2, fun x hx => ?_⟩
      obtain ⟨y', hy', a4⟩ := a3 x hx
      obtain ⟨r, a5, -⟩ := next hy'
      exact ⟨_, a5, a4⟩ }
/-- The block is used up. -/
theorem Sane.spent (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') {i run y out id b h ct n x os ℓ} (al : (model Γ N.a N.s).allows t.1 i run y)
    (hh : (t.2 i).pools id = some h) (st : h.stage b = .proved ct n x os ℓ) : Sane U Z j g N k (t.step i run y out ((t.2 i).staged id h b .used)) s c := by
  obtain ⟨hi, q, hq, a1, a2, a3, o⟩ := H.ledgers i id h hh
  refine H.restaged hT al hh ⟨hi, q, hq, a1, a2, a3, fun b' => ?_⟩ (fun b' e => by simp [update_apply, e]) fun b' e => ?_
  all_goals simp only [update_apply]; split_ifs with c
  · have := o b
    rw [st] at this
    obtain ⟨-, v, e, -⟩ := (H.pools id q hq).claim this.1.2.2 hi this.1.2.1
    exact c ▸ ⟨e.1.trans_ne (Option.some_ne_none v), fun _ => this.2 nofun⟩
  exacts [o b', nofun, e]
omit H
/-- The hash of a label. -/
theorem Sane.labelled {d a K i z} {R : NowSt U Z} (H : Sane U Z j g N (keyOf d a).pub t R.1.1 R.2.1.1) (hT : ∀ t, Γ.ρ.T - 1 < (Γ.line t).T') :
    ∀ r ∈ (nowOp U Z j g N d a K i (.ora z) R).support, r.2.1.2.Set ∨
      Sane U Z j g N (keyOf d a).pub t r.2.1.1 r.2.2.1.1 ∧ r.2.1.1.table z = some r.1 ∧ r.2.1.1.pools = R.1.1.pools := by
  intro r hr
  obtain ⟨w, hw, rfl⟩ := mem_nowHost.1 hr
  obtain ⟨e, ⟨e₁, e'⟩ | ⟨e₁, e'⟩⟩ := mem_ora hw
  · exact .inr (by dsimp only; rw [e, e']; exact ⟨H, e₁, rfl⟩)
  by_cases cl : Clash R.1.1.table (commits R.1.1) z w.1.1
  · exact .inl (.inl (.inr ⟨e₁, cl⟩))
  · exact .inr (by dsimp only; rw [e, e']; exact ⟨H.ora hT e₁ cl, update_self z _ R.1.1.table, rfl⟩)

theorem saneAt7 : SaneAt 7 := by
  intro Γ hρ U Z j g N d a K x hx
  have hT := rows_T hρ
  obtain ⟨i, run, id, b, ls, rfl⟩ : ∃ i run id b ls, x = .step i run (.inr (.answer id b ls)) := by
    rcases x with _ | ⟨i, run, _ | x⟩ | _ | _
    any_goals cases hx
    cases x <;> first | exact ⟨_, _, _, _, _, rfl⟩ | cases hx
  refine keepsSane_step fun t R H hi al r hr => ?_
  by_cases e : ∃ p ∈ (t.2 i).pools id, ∃ ct n x os ℓ, p.stage b = .proved ct n x os ℓ
  swap
  · rw [answer_refused _ _ _ _ _ _ fun p hp ct n x os ℓ st => e ⟨p, hp, ct, n, x, os, ℓ, st⟩] at hr
    rw [mem_lawWith_pure.1 hr]; exact .inr (H.refused hT al)
  obtain ⟨h, hh, ct, n, x, os, ℓ, st⟩ := e
  rw [answer_run (fun id n => now_linkIn U Z j g N d a K i id n R) (fun id x => now_check U Z j g N d a K i id x R) _ _ _ _ _ _ hh st] at hr
  split_ifs at hr with ok
  swap
  · rw [(PMF.mem_support_pure_iff ..).1 hr]; exact .inr (H.spent hT al hh st)
  obtain ⟨⟨lab, R₁⟩, hw, hr⟩ := (PMF.mem_support_bind_iff ..).1 hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  rcases H.labelled hT _ hw with m | ⟨H, lb, e⟩
  · exact .inl (marks_stay (y := .act i (.respond ..)) m y hy :)
  obtain ⟨q, e1, e2, P⟩ := H.answering hh st (e ▸ ok) lb
  refine .inr ?_
  have H₁ := H.spent (out := .response y.1) hT al hh st
  have used {id' b' l} (e : stageOf t id' b' l = some .used ∨ (id', b', l) = (id, b, i)) :
      stageOf (t.step i run (.inr (.answer id b ls)) (.response y.1) ((t.2 i).staged id h b .used)) id' b' l = some .used :=
    e.elim (used_restage hh (by simp [st])) fun e => (stageOf_restage hh ..).trans (if_pos e)
  rw [e1, e2, now_respond (hq := P.pool), q.order.number_div P.small, q.order.number_mod P.small] at hy
  obtain ⟨m, hm, hy⟩ := (PMF.mem_support_bind_iff ..).1 hy
  have f := (mem_maskRun _ _ _ hm).1
  have last {c'} (H' : Sane U Z j g N (keyOf d a).pub _ R₁.1.1 c') (z) := (H'.masked hT (f.mono fun _ ⟨_, _, e⟩ => ⟨_, _, e⟩)).bared z
    ⟨hi, id, b, n, ct, x, os, ls, q, P.pool, P.small, (f.keep (P.label.trans_ne (Option.some_ne_none _))).trans P.label, P.checked, used (.inr rfl)⟩
  split_ifs at hy with all
  swap
  · obtain ⟨z, -, e⟩ := (PMF.mem_support_map_iff ..).1 hy
    have := last H₁ z
    rw [← e] at this ⊢; exact this
  have e := (PMF.mem_support_pure_iff ..).1 hy
  suffices H' : Sane U Z j g N (keyOf d a).pub _ R₁.1.1 (release N d R₁.2.1.1 (place id b) n _).2 by
    have := last H' (lastBare d R₁ i q.set lab x.2 (release N d R₁.2.1.1 (place id b) n (proofOf q (q.order.number b n) ct x os ls)).1)
    rw [e] at this ⊢; exact this
  rcases release_cases (c := R₁.2.1.1) d (place id b) n (proofOf q (q.order.number b n) ct x os ls) with e | ⟨z, hz, e⟩ <;> rw [e]
  · exact H₁
  have all (l) (hl : l ∈ q.set \ U.1) := used (id' := id) (b' := b) (l := l) <| by
    by_cases c : l = i
    · exact .inr (c ▸ rfl)
    · exact .inl (P.other H (all l (mem_erase.2 ⟨c, hl⟩))).2
  obtain ⟨F, a1, a2, a3, a4⟩ := P.count H
  refine H₁.released P.pool hz all ⟨insert (id, b) F, insert_subset (by simp [answers, Log.add]) (a1.trans (answers_add ..)),
    by rw [card_insert_of_notMem a3, a2], fun x hx => ?_⟩
  rcases mem_insert.1 hx with rfl | hx
  · exact ⟨q, P.pool, all⟩
  · obtain ⟨p, hp, a5⟩ := a4 x hx
    exact ⟨p, hp, fun l hl => used (.inl (a5 l hl))⟩

end Glaze.Game.Joined.Sess
