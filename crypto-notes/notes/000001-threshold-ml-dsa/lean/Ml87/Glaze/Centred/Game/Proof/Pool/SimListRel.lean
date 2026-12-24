import Ml87.Glaze.Centred.Game.Proof.Pool.SimListRight
import Ml87.Glaze.Centred.Game.Proof.Pool.SimFrameOwn
-- A copy of `Glaze.Centred.Game.Proof.Pool.SimListRel` at the constants of ML-DSA-87.
/-! # Step 2 of a pool and a complete list keep the relation -/
noncomputable section
namespace Glaze.Game.Hybrid
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open scoped ENNReal
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {k : Public} {s : Left Γ} {t : Right Γ} {i : Party Γ.ρ} {id : B32} {p : Seat Γ}

theorem Rel.keyHash (R : Rel C k s t) {o} (ho : s.hash k.pk.encode = some o) :
    Rel C k (s.1, s.hash, { s.up with tr := some (take 64 o) }, s.2.2.2) t :=
  ⟨R.log, { R.logs with }, { R.tables with tr := fun _ e => ⟨o, ho, (Option.some.inj e).symm⟩ }, { R.seats with }, { R.parties with },
    { R.pools with }, R.good⟩
theorem accepted_some {b id S} {L : Party Γ.ρ → Line} {r v} (h : b r = some v) : accepted b id S L r = some v := by
  unfold accepted; split_ifs <;> simp [h]
theorem accepted_ne {b id S} {L : Party Γ.ρ → Line} {r} (h : b r ≠ none) : accepted b id S L r ≠ none := by
  obtain ⟨v, h⟩ := Option.ne_none_iff_exists'.1 h; simp [accepted_some h]
theorem accepted_other {b id id' S} {L : Party Γ.ρ → Line} (h : id' ≠ id) (l r) : accepted b id S L (id', l, r) = b (id', l, r) :=
  if_neg fun e => h e.1
/-- Step 2 at an honest member keeps the relation. -/
theorem Rel.secondStep (R : Rel C k s t) (hp : s.up.seats i id = some p) {L : Party Γ.ρ → Line} (one : p.step = 1) (own : L i = p.own) {x}
    (hx : s.sec.names (0, id, i) = some x) :
    Rel C k (s.1, s.hash, s.up.listed i id p L, s.coin, s.key,
        { s.sec with seen := update s.sec.seen ((0, id, i), 0, x) (some p.own.2.1) }, s.toss)
      ((t.log, update t.st i ((t.st i).1, update (t.st i).2 id (some { roundOf C s i id p with step := 2, lines := L })),
        t.stand.rebound (accepted t.stand.ideal.bound id p.set L)), t.2) := by
  have S := R.seats
  obtain ⟨hi, mem, -, c, hc, hcs⟩ := S.honest i id p hp
  have nl : s.up.lists id = none := S.no_list hc (hcs.1 ▸ mem) hi fun p' e => by rw [Option.mem_unique e hp]; omega
  have agree (id') (h : id' ≠ id) : Up.Agree id' s.up (s.up.listed i id p L) :=
    ⟨fun l => sit_pool _ _ _ _ h, rfl, accepted_other h⟩
  have seat {l id' p'} (h : (s.up.listed i id p L).seats l id' = some p') :
    (l = i ∧ id' = id ∧ p' = { p with step := 2, lines := L }) ∨ ((l = i → id' ≠ id) ∧ s.up.seats l id' = some p') := sit_cases h
  have self : (s.up.listed i id p L).seats i id = some { p with step := 2, lines := L } := sit_self ..
  have other {l id'} (h : l = i → id' ≠ id) : (s.up.listed i id p L).seats l id' = s.up.seats l id' := sit_other h
  have two (l id') : (l = i ∧ id' = id) ∨ (l = i → id' ≠ id) := by tauto
  have shift (id' n z) (h : t.Shift C id' n z) : Right.Shift C ((t.log, update t.st i ((t.st i).1, update (t.st i).2 id
      (some { roundOf C s i id p with step := 2, lines := L })), t.stand.rebound (accepted t.stand.ideal.bound id p.set L)), t.2)
      id' n z := by
    by_cases e : id' = id
    · exact absurd h (e ▸ R.no_shift nl n z)
    · refine Eq.mpr (congrFun₂ (shift_congr (t := t) ?_ ?_ ?_ ?_ ?_) n z) h
      exacts [rfl, rfl, fun _ => rfl, rfl, accepted_other e]
  refine ⟨R.log, { R.logs with }, { R.tables with bound := congrArg (accepted · id p.set L) R.tables.bound },
    { S with
      honest := ?_, taken := ?_, blank := ?_, names := ?_, seen := ?_, rooted := fun r y e => accepted_ne (S.rooted r y e), lam := ?_,
      roots := ?_, sound := ?_, lists := ?_, ready := ?_, ledger := ?_, entered := ?_ },
    { R.parties with stand := ?_, held := ?_, pools := fun l hl id' => R.parties.pools_mono hl (shift id') }, ⟨?_, ?_⟩, R.good⟩
  · intro l id' p' h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · exact ⟨hi, mem, by simp, c, hc, hcs⟩
    · exact S.honest _ _ _ h
  · intro id' c hc
    obtain ⟨a₁, a₂, a₃, a₄, a₅⟩ := S.taken id' c hc
    refine ⟨a₁, a₂, a₃, fun l m b => ?_, a₅⟩
    obtain ⟨rfl, rfl⟩ | e := two l id'
    · exact self ▸ Option.some_ne_none _
    · exact other e ▸ a₄ l m b
  · intro l id' p' h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    exacts [S.blank _ _ p hp, S.blank _ _ _ h]
  · intro a id' l
    have := S.names a id' l
    obtain ⟨rfl, rfl⟩ | e := two l id'
    · simp only [hp, Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq', one] at this
      simp only [Left.up, self, Option.mem_def, Option.some.injEq, exists_eq_left', forall_eq']
      have b : (if a = 2 then 5 else 1) ≤ 2 ↔ (if a = 2 then 5 else 1) ≤ 1 := by split_ifs <;> simp
      rw [b]; exact this
    · simp only [Left.up, other e]; exact this
  · intro id' l y h
    have n := (S.names 0 id i).2 p hp (by simp [one])
    have ne : (((0 : Fin 3), id', l), (0 : Ext), y) ≠ ((0, id, i), 0, x) := fun e =>
      h (by rw [e]; exact (update_self ..).trans (n.2 x hx _ n.1).symm)
    obtain ⟨a, p', hp', b⟩ := S.seen id' l y fun e => h ((update_of_ne ne ..).trans e)
    refine ⟨a, p', (other fun e e' => ?_).trans hp', b⟩
    subst e e'; rw [Option.mem_unique a hx] at ne; exact ne rfl
  · intro id' l
    have := S.lam id' l
    obtain ⟨rfl, rfl⟩ | e := two l id'
    · refine ⟨fun y hy => ?_, fun p' e b => ?_⟩
      · obtain ⟨p', e, b⟩ := this.1 y hy
        rw [Option.mem_unique e hp] at b; omega
      · rw [Option.mem_unique e self] at b; simp at b
    · simp only [Left.up, other e]; exact this
  · intro l id' p' h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · refine ⟨fun _ => accepted_some ((S.roots _ _ p hp).1 one.ge), fun _ => ⟨own, fun m hm => ?_⟩⟩
      show accepted _ _ _ _ _ ≠ _
      rw [accepted, if_pos ⟨rfl, hm, rfl⟩]; simp
    · exact ⟨fun a => accepted_some ((S.roots _ _ _ h).1 a), fun a => ⟨((S.roots _ _ _ h).2 a).1, fun m hm =>
        accepted_ne (((S.roots _ _ _ h).2 a).2 m hm)⟩⟩
  · intro r y z h b
    obtain ⟨c, e, a, a'⟩ := S.sound r y z h b
    exact ⟨c, e, accepted_some a, a'⟩
  · intro id'
    refine ⟨(S.lists id').1, fun L' hL => ?_⟩
    have a := agree id' fun e => by rw [e] at hL; cases nl.symm.trans hL
    simp only [Left.up, a.seats, a.leaf, a.due]
    exact (S.lists id').2 L' hL
  · intro l id' p' h seven
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · cases seven
    · have a := agree id' fun e => S.not_ready nl (e ▸ h) seven
      simp only [Left.up, a.sound]
      exact S.ready _ _ _ h seven
  · intro l hl id' h hh
    obtain ⟨p', a, b⟩ := S.ledger l hl id' h hh
    obtain ⟨rfl, rfl⟩ | e := two l id'
    · obtain rfl := Option.mem_unique a hp
      exact ⟨_, self, one_le_two, b.2.1, b.2.2.1, fun y hy => absurd (b.2.2.2.1 y hy).1 (by omega), b.2.2.2.2⟩
    · exact ⟨p', (other e).trans a, b⟩
  · intro l id' p' h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    · exact ⟨fun _ => (S.entered _ _ p hp).1 one.ge, fun _ => one_le_two⟩
    · exact S.entered _ _ _ h
  · intro l hl
    have := R.parties.stand l hl
    by_cases e : l = i
    · subst e
      refine (update_self ..).trans (Prod.ext (by rw [this]) (funext fun id' => ?_))
      by_cases e : id' = id
      · subst e; simp only [update_self, Left.up, self]; rfl
      · simp only [update_of_ne e, Left.up, other fun _ => e, this]; rfl
    · refine (update_of_ne e ..).trans (this.trans (congrArg _ (funext fun id' => ?_)))
      simp only [Left.up, other fun a => absurd a e]; rfl
  · intro l id' p' h
    obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
    exacts [R.parties.held _ _ p hp, R.parties.held _ _ _ h]
  · intro id'
    refine (R.pools.absent id').trans (forall_congr' fun l => ?_)
    obtain ⟨rfl, rfl⟩ | e := two l id'
    · simp only [Left.up, self, hp, reduceCtorEq]
    · simp only [Left.up, other e]
  · intro id' q hq
    obtain ⟨c, hc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := R.pools.present id' q hq
    refine ⟨c, hc, a₁, a₂, a₃, fun l => (a₄ l).trans ?_, fun l => (a₅ l).trans ?_, a₆, fun n => (a₇ n).trans ?_, fun l hl p' h b z e => ?_⟩
    · obtain ⟨rfl, rfl⟩ | e := two l id'
      · simp only [Left.up, self, hp, ne_eq, reduceCtorEq, not_false_eq_true, true_or]
      · simp only [Left.up, other e]; rfl
    · by_cases e : id' = id
      · subst e
        have nl' : (s.up.listed i id' p L).lists id' = none := nl
        obtain ⟨rfl, -⟩ | e := two l id'
        · simp [Left.up, self, hp, hi, one]
        · simp only [Left.up, other e, nl, nl', ne_eq, not_true, and_false, if_false]
      · simp only [Left.up, (agree _ e).seats, (agree _ e).leaf, (agree _ e).lists]
    · by_cases e : id' = id
      · subst e; simp only [Left.coin, S.no_real nl n, Option.map_none]
      · simp only [Left.up, (agree _ e).moved]
    · obtain ⟨rfl, rfl, rfl⟩ | ⟨-, h⟩ := seat h
      · exact absurd (a₈ l hl p hp one.ge z e).1 (by omega)
      · obtain ⟨b₁, b₂, y, b₃, b₄⟩ := a₈ l hl p' h b z e
        exact ⟨b₁, b₂, y, shift _ _ _ b₃, b₄⟩
theorem joined_fixed (b : BaseSt Γ) (tr sn id l size off tag) :
    joined (b.1, b.2.1, b.2.2.fixed id tr sn l size off tag) = update (joined b) (.toss tr sn id l) (some tag) := by
  funext z
  by_cases e : z = .toss tr sn id l
  · subst e; simp [joined, TossSt.fixed]
  · rw [update_of_ne e]
    cases z <;> first | rfl | exact update_of_ne e ..
/-- A complete list keeps the relation: the toss is set on the left, and the cheaters enter and the check tosses on the right. -/
theorem Rel.completed (R : Rel C k s t) (hp : s.up.seats i id = some p) (nl : s.up.lists id = none)
    (all : ∀ l ∈ p.set \ C, ∃ p' ∈ s.up.seats l id, 2 ≤ p'.step ∧ onSet p.set p'.lines = onSet p.set p.lines) {q}
    (hq : t.cfg.shared id = some q) (tr ls tag) :
    let u := { s.up with lists := update s.up.lists id (some p.lines) }
    let named := (s.coin.coins id).elim 0 fun p n => if n < p.order.size then p.named n p.last + ∑ l ∈ p.set ∩ C, p.named n l else 0
    let g := { t.stand with lists := update t.stand.lists id (some p.lines) }
    let s' : Left Γ := (s.1, s.hash, u, s.coin, s.key, s.sec, s.toss.fixed id tr p.order.sn ls p.size (fun n =>
      ∑ l ∈ p.set ∩ C, (u.leaf id l n).elim 0 (·.2) - ((u.due C id p.set named n).1, (u.due C id p.set named n).2.1)) tag)
    ¬ s'.Bad → Rel C k s' ((t.log, t.st, { g with
      table := update t.stand.table (.toss tr p.order.sn id ls) (some tag), tossed := update t.stand.tossed tag (some id) }),
      t.2.at id { q.filled (p.set ∩ C) (fun l n => (g.leaf id l n).map (·.1)) with tag := some tag }) := by
  intro u named g s' good
  have S := R.seats
  obtain ⟨hi, mem, -, c, hc, hs, ho, -⟩ := S.honest i id p hp
  have hb : c.order.size = p.size := congrArg Order.size ho
  have fresh : s.toss.tossed tag = none ∧ s.toss.table (.link tag) = none := by
    have : ¬ s'.toss.reused := fun e => good (.inr (.inr (.inl e)))
    simp only [s', Left.toss, TossSt.fixed, not_or, not_not] at this
    exact ⟨this.2.1, this.2.2.1⟩
  have nt := S.no_tag nl
  have agree (id') (h : id' ≠ id) : Up.Agree id' s.up u := ⟨fun _ => rfl, update_of_ne h .., fun _ _ => rfl⟩
  have link (x) : s'.toss.table (.link x) = s.toss.table (.link x) := by simp [s', TossSt.fixed]
  have tagged : s'.toss.tags id = some tag := update_self ..
  have back : s'.toss.tossed tag = some id := update_self ..
  have tags {id'} (h : id' ≠ id) : s'.toss.tags id' = s.toss.tags id' := update_of_ne h ..
  have size {id'} (h : id' ≠ id) : s'.toss.size id' = s.toss.size id' := update_of_ne h ..
  have off {id'} (h : id' ≠ id) : s'.toss.off id' = s.toss.off id' := update_of_ne h ..
  have ul : u.lists id = some p.lines := update_self ..
  have shift (id' n z) (h : t.Shift C id' n z) : Right.Shift C ((t.log, t.st, { g with
      table := update t.stand.table (.toss tr p.order.sn id ls) (some tag), tossed := update t.stand.tossed tag (some id) }),
      t.2.at id { q.filled (p.set ∩ C) (fun l n => (g.leaf id l n).map (·.1)) with tag := some tag }) id' n z := by
    by_cases e : id' = id
    · exact absurd h (e ▸ R.no_shift nl n z)
    · refine Eq.mpr (congrFun₂ (shift_congr (t := t) ?_ ?_ ?_ ?_ ?_) n z) h
      exacts [update_of_ne e .., rfl, fun _ => rfl, update_of_ne e .., fun _ _ => rfl]
  refine ⟨R.log, { R.logs with }, { R.tables with
      pool := ?_, tossed := congrArg (update · tag (some id)) R.tables.tossed
      lists := congrArg (update · id (some p.lines)) R.tables.lists },
    { S with lam := ?_, lists := ?_, tossed := ?_, ready := ?_, drawn := ?_ },
    { R.parties with pools := fun l hl id' => R.parties.pools_mono hl (shift id') }, ⟨?_, ?_⟩, good⟩
  · exact (congrArg (update · _ _) R.tables.pool).trans (joined_fixed s.2.2.2.2 ..).symm
  · intro id' l
    simp only [link]
    exact S.lam id' l
  · intro id'
    by_cases e : id' = id
    · subst e
      have a₁ := tagged
      have a₂ : s'.toss.size id' = p.size := update_self ..
      refine ⟨by simp only [a₁, s', Left.up, ul, reduceCtorEq], fun L hL => ⟨c, hc, ?_, a₂.trans hb.symm, fun x hx => ?_, fun n hn => ?_⟩⟩
      · rw [Option.mem_unique hL ul, hs]; exact all
      · rw [Option.mem_unique hx a₁, link, fresh.2]
        exact ⟨back, fun _ e => by cases e⟩
      · refine (congrFun (update_self ..) n).trans ?_
        rw [a₂, ← hb] at hn
        simp only [named, Option.mem_def.1 hc, Option.elim_some, Up.due, if_pos hn, hs]
        rfl
    · have a := agree id' e
      simp only [tags e, size e, off e, link]
      simp only [s', Left.up, a.seats, a.leaf, a.due, a.lists]
      refine ⟨(S.lists id').1, fun L hL => ?_⟩
      obtain ⟨c, hc, a₁, a₂, a₃, a₄⟩ := (S.lists id').2 L hL
      refine ⟨c, hc, a₁, a₂, fun x hx => ⟨(update_of_ne (fun e => ?_) ..).trans (a₃ x hx).1, (a₃ x hx).2⟩, a₄⟩
      cases (e ▸ (a₃ x hx).1).symm.trans fresh.1
  · intro x id' h
    by_cases e : x = tag
    · subst e
      obtain rfl : id = id' := Option.some.inj (back.symm.trans h)
      exact tagged
    · have := S.tossed x id' ((update_of_ne e ..).symm.trans h)
      exact (tags fun e => by rw [e, nt] at this; cases this).trans this
  · intro l id' p' h seven
    have e : id' ≠ id := fun e => S.not_ready nl (e ▸ h) seven
    simp only [tags e]
    simp only [s', Left.up, (agree _ e).sound]
    exact S.ready l id' p' h seven
  · intro id' n h
    have := S.drawn id' n h
    have e : id' ≠ id := fun e => this.1 (e ▸ nl)
    exact ⟨(agree _ e).lists ▸ this.1, size e ▸ this.2⟩
  · intro id'
    by_cases e : id' = id
    · subst e
      exact ⟨fun h => absurd ((update_self ..).symm.trans h) (Option.some_ne_none _),
        fun h => absurd (hp.symm.trans (h i)) (Option.some_ne_none _)⟩
    · exact (Iff.of_eq (congrArg (· = none) (update_of_ne e ..))).trans (R.pools.absent id')
  · intro id' q' hq'
    by_cases e : id' = id
    · subst e
      obtain rfl := Option.mem_unique hq' (update_self ..)
      obtain ⟨c', hc', a₁, a₂, -, a₄, a₅, a₆, a₇, a₈⟩ := R.pools.present id' q hq
      obtain rfl := Option.mem_unique hc hc'
      refine ⟨c, hc, a₁, a₂, tagged.symm, fun l => ?_, fun l => ?_, a₆, a₇, fun l hl p' h b z e => ?_⟩
      · simp only [Pool.filled, mem_union, a₄ l, nl, hs, s', Left.up, ul]
        simp [u]
      · have leaf : g.leaf id' l = u.leaf id' l := by
          funext n; simp only [Stand.leaf, Up.leaf, g, u, R.tables.bound, update_self]
        simp only [Pool.filled, a₅ l, nl, hs, s', Left.up, ul, leaf, mem_inter]
        by_cases b : l ∈ C <;> simp [b, u]
      · exact absurd (a₈ l hl p' h b z e).1 (S.not_ready nl h)
    · obtain ⟨c, hc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈⟩ := R.pools.present id' q' ((update_of_ne e ..).symm.trans hq')
      have a := agree id' e
      simp only [tags e]
      simp only [s', Left.up, a.lists, a.leaf]
      refine ⟨c, hc, a₁, a₂, a₃, a₄, a₅, a₆, a₇, fun l hl p' h b z e => ?_⟩
      obtain ⟨b₁, b₂, y, b₃, b₄⟩ := a₈ l hl p' h b z e
      exact ⟨b₁, b₂, y, shift _ _ _ b₃, b₄⟩

end Glaze.Game.Hybrid
