import Refine.SeedEngine.Proof.Program.Closed.Link.Dealer
/-! # The link keeps the rules -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c c' : Program} {n : ℕ}

/-- The rules on a plan with a link. -/
structure Tied (c : Program) : Prop where
  ok : LinkOk c.plan
  flow : ∀ l ∈ c.plan.link, let r := l.after.val; let P := c.plan
    (step P (coinPlace P 0)).round.val = r + 1 ∧ (step P (coinPlace P 1)).round.val = r + 3 ∧
    (∀ i < P.ties.val.length, ∀ w ∈ sides P i, Stays c w r) ∧ ∀ d ∈ dealers P,
      (∀ w ∈ nuWires d, Stays c w 0 ∧ From P w .Source) ∧ (∀ w ∈ numberWires P d, Stays c w r) ∧
      (∀ w ∈ leafWires P d, Stays c w (r + 2)) ∧ (∀ w ∈ nuWires d ++ listMask P d :: listWire P d :: leafWires P d, Knows P w d.owner.val) ∧
      (listMask P d < P.nodes.val.length ∧ listWire P d < P.nodes.val.length) ∧
      (∀ u ∈ d.sums.val, (step P u.gaps.val).round.val = r + 2) ∧ (step P d.list.val).round.val = r + 4
  dealt : ((dealers c.plan).map (·.owner)).Nodup ∧ (∀ x ∈ c.plan.numbers.val, ∃ d ∈ dealers c.plan, d.owner = x.owner) ∧
    ∀ d ∈ dealers c.plan, ∀ l, l ∈ nats d.numbers.val ↔ l < c.plan.numbers.val.length ∧ (numbersAt c.plan l).owner = d.owner

theorem Grown.tied (e : Grown c c') {t : ℕ} (h : ∀ w ∈ sides c.plan t, w < c.plan.nodes.val.length) :
    sides c'.plan t = sides c.plan t ∧ tied c'.plan t = tied c.plan t := by
  have e1 : sides c'.plan t = sides c.plan t := by rw [sides, e.same.1]; rfl
  refine ⟨e1, ?_⟩
  rw [Batch.tied, e1]
  exact congrArg _ (List.map_congr_left fun w hw => by rw [e.node (h w hw)])
theorem Grown.modOf (e : Grown c c') {t : ℕ} (h : ∀ w ∈ sides c.plan t, w < c.plan.nodes.val.length) :
    modOf c'.plan t = modOf c.plan t := by
  rw [Batch.modOf, (e.tied h).1]
  exact if_congr (exists_congr fun w => and_congr_right fun hw => by rw [e.node (h w (List.mem_of_mem_head? hw))]) rfl rfl
theorem Grown.tiesOk (e : Grown c c') (h : TiesOk c.plan) : TiesOk c'.plan := by
  intro t ht
  rw [e.same.1] at ht
  obtain ⟨a, b⟩ := h t ht
  obtain ⟨e1, e2⟩ := e.tied fun w hw => (b w hw).1
  rw [e1, e2, e.modOf fun w hw => (b w hw).1]
  exact ⟨a, fun w hw => ⟨(b w hw).1.trans_le e.nodes.length_le, by rw [e.node (b w hw).1]; exact (b w hw).2⟩⟩
theorem Grown.numbersOk (e : Grown c c') (ht : TiesOk c.plan) {x} (h : NumbersOk c.plan x) : NumbersOk c'.plan x := by
  obtain ⟨a1, a2, a3, a4, a5, a6⟩ := h
  refine ⟨a1, a2, a3, fun b hb => e.isWire (a4 b hb), a5, ?_⟩
  split at a6
  · rw [e.same.1, (e.tied fun w hw => ((ht _ a6.1).2 w hw).1).2, e.modOf fun w hw => ((ht _ a6.1).2 w hw).1]; exact a6
  · rw [e.same.2.2.1]; exact a6

theorem Tied.mono (g : Core c) (e : Grown c c') (hl : c'.plan.link = c.plan.link) (h : Tied c) : Tied c' := by
  have e1 : dealers c'.plan = dealers c.plan := by rw [dealers, hl]; rfl
  have e2 : coinPlace c'.plan = coinPlace c.plan := by funext i; rw [coinPlace, hl]; rfl
  obtain ⟨l, hl0⟩ := Option.isSome_iff_exists.1 h.ok.link.1
  obtain ⟨f1, f2, f3, f4⟩ := h.flow l hl0
  have D : ∀ d ∈ dealers c.plan, Dealt c' l.after.val d := fun d hd => Dealt.mono g e ⟨h.ok.dealers d hd, f4 d hd⟩
  refine ⟨⟨⟨hl ▸ h.ok.link.1, fun i hi => e2 ▸ e.isPlace (h.ok.link.2 i hi)⟩, by rw [e1, e.same.1, e.same.2.1]; exact h.ok.lengths,
    e.tiesOk h.ok.ties, by rw [e.same.2.1]; exact fun x hx => e.numbersOk h.ok.ties (h.ok.numbers x hx), by rw [e1]; exact fun d hd => (D d hd).ok⟩,
    fun l' hl' => ?_, by simpa only [e1, numbersAt, e.same.2.1] using h.dealt⟩
  obtain rfl : l = l' := Option.some.inj (hl0.symm.trans (hl.symm.trans hl'))
  refine ⟨?_, ?_, fun i hi w hw => ?_, by rw [e1]; exact fun d hd => (D d hd).flow⟩
  · rw [e2, (e.step (h.ok.link.2 0 (by norm_num)).1).2]; exact f1
  · rw [e2, (e.step (h.ok.link.2 1 (by norm_num)).1).2]; exact f2
  · rw [e.same.1] at hi
    rw [(e.tied fun w hw => ((h.ok.ties i hi).2 w hw).1).1] at hw
    exact (f3 i hi w hw).mono g e

theorem link_eq (c : Program) : (link c).2 =
    let after := afterOf c.plan
    let a := (ownersOf c.plan).mapM nuOf c
    let b := coin after a.2
    let s := a.1.mapM (sumsOf after) b.2
    let e := coin (after + 2) s.2
    let d := s.1.mapM (fun x => dealer after x.1 x.2) e.2
    { d.2 with plan.link := some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩ } := rfl

theorem dealer_owner (after j : ℕ) (s : Sums) (c : Program) : (dealer after j s c).1.owner = word j := by rw [dealer_eq]
theorem forall₂_left {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {x} (hx : x ∈ a) : ∃ y ∈ b, R x y := by
  induction h with
  | nil => simp at hx
  | cons r _ ih => rcases List.mem_cons.1 hx with rfl | hx
                   · exact ⟨_, by simp, r⟩
                   · obtain ⟨y, hy, r⟩ := ih hx; exact ⟨y, by simp [hy], r⟩
theorem forall₂_right {α β : Type} {R : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) {y} (hy : y ∈ b) : ∃ x ∈ a, R x y :=
  forall₂_left h.flip hy
theorem forall₂_both {α β : Type} {R Q : α → β → Prop} {a : List α} {b : List β} (h : List.Forall₂ R a b) (k : List.Forall₂ Q a b) :
    List.Forall₂ (fun x y => R x y ∧ Q x y) a b := List.Forall₂.mp (fun _ _ r q => ⟨r, q⟩) h k
theorem forall₂_map {α β γ : Type} {f : α → γ} {g : β → γ} {a : List α} {b : List β} (h : List.Forall₂ (fun x y => g y = f x) a b) :
    b.map g = a.map f := by
  induction h with
  | nil => rfl
  | cons r _ ih => simp [r, ih]

/-- Setting the link changes no other rule. -/
theorem linked_atom (h : Inv c n) (x : Option Link) : Inv { c with plan.link := x } n ∧ Grown c { c with plan.link := x } := by
  obtain ⟨s, k⟩ := h
  have e := Grown.refl c
  refine ⟨⟨⟨s.small, s.terms, s.modes, s.slot, s.lengths, s.sums, s.nodes, s.publics, s.steps, s.lines, s.ties, s.numbers, s.factors, s.regions,
    s.stars, s.wide, s.picks, s.kind⟩,
    fun ok => ?_⟩, ⟨e.ext.fixed, e.ext.nodes, e.ext.has, e.ext.lists, e.ext.regions, e.ext.refused⟩, e.nodes, e.same, e.later⟩
  obtain ⟨g, r⟩ := k ok
  exact ⟨⟨g.parties, g.nodes, g.steps, g.regions, g.order, g.owned, g.shown, g.masks, g.second⟩, r.lines, r.forms, r.ties, r.numbers⟩

theorem link_spec (h : Inv c n) (hn : n ≤ 2 ^ 31) (nb : NoBlind c) (hs : c.slot.val = 0) : let c' := (link c).2
    Inv c' (n + 2 ^ 20) ∧ Grown c c' ∧ c'.plan.folds = c.plan.folds ∧ NoBlind c' ∧
      c'.plan.link.map (·.after.val) = some (afterOf c.plan) ∧
      (c'.refused = false → c.plan.numbers.val ≠ [] → Tied c' ∧ afterOf c.plan + 4 ≤ weighedOf c') ∧ Calm c c' ∧
      (∀ s ∈ c'.plan.steps.val, s ∈ c.plan.steps.val ∨ PlainRing s.ring) := by
  have r1 : ∀ t ∈ c.plan.ties.val, ∀ w ∈ t.val, (node c.plan w.val).ready.val ≤ afterOf c.plan := fun t ht w hw => by
    unfold afterOf
    refine le_trans (le_most ?_) (Nat.le_max_right _ _)
    exact List.mem_map.2 ⟨w, List.mem_append_left _ (List.mem_flatMap.2 ⟨t, ht, hw⟩), rfl⟩
  have r2 : ∀ x ∈ c.plan.numbers.val, ∀ b ∈ x.bits.val, (node c.plan b.1.val).ready.val ≤ afterOf c.plan := fun x hx b hb => by
    unfold afterOf
    refine le_trans (le_most ?_) (Nat.le_max_right _ _)
    exact List.mem_map.2 ⟨b.1, List.mem_append_right _ (List.mem_flatMap.2 ⟨x, hx, List.mem_map.2 ⟨b, hb, rfl⟩⟩), rfl⟩
  have a1 : 1 ≤ afterOf c.plan := (Nat.le_max_left _ _).trans (Nat.le_max_left _ _)
  have a2 : afterOf c.plan ≤ n + 1 := by
    refine max_le (max_le (by omega) (h.1.factors.1.trans (Nat.le_succ _))) (most_le fun x hx => ?_)
    obtain ⟨w, hw, rfl⟩ := List.mem_map.1 hx
    refine (h.1.wire ?_).2.2.1.trans (Nat.le_succ _)
    rcases List.mem_append.1 hw with hw | hw
    · obtain ⟨t, ht, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨v, e, hv⟩ := h.1.ties t ht
      rw [e, List.mem_singleton] at hw
      exact hw ▸ hv
    · obtain ⟨y, hy, hw⟩ := List.mem_flatMap.1 hw
      obtain ⟨b, hb, rfl⟩ := List.mem_map.1 hw
      exact (h.1.numbers y hy).2.2 b hb
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  have o2 : ∀ j ∈ ownersOf c.plan, j < 32 ∧ ∃ x ∈ c.plan.numbers.val, x.owner.val % 32 = j := fun j hj => by simpa [ownersOf] using hj
  have o3 : (ownersOf c.plan).Nodup := List.nodup_range.filter _
  have slot : ∀ {d}, Grown c d → d.slot.val = 0 := fun e => by rw [e.same.2.2.2.2.2.2]; exact hs
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after at *
  obtain ⟨A, nbA, RA, QA⟩ := loop_atoms nuOf 240 (n + 64 + 7680) (fun j y => y.1 = j) Nu c (n + 64) (fun _ _ _ _ g e => Nu.mono g e)
    (ownersOf c.plan) (fun j hj d m _ _ hd e nb => nu_atom hd (by omega) (o2 j hj).1 nb (slot e)) c (n + 64) le_rfl (by omega)
    (h.mono (by omega) (by omega)) (.refl c) nb
  generalize (ownersOf c.plan).mapM nuOf c = a at *
  replace A := A.mono (m := n + 7744) (by omega) (by omega)
  obtain ⟨B, nbB, pB, qB⟩ := coin_atom A.inv (m := n + 7760) (by omega) (after := after) (slot A.grown) (by omega) (by omega)
  generalize coin after a.2 = b at *
  have eB := A.grown.trans B.grown
  have l1 : a.1.length ≤ 32 := RA.length_eq ▸ o1
  have j1 : ∀ x ∈ a.1, x.1 ∈ ownersOf c.plan := fun x hx => let ⟨_, hj, e⟩ := forall₂_right RA hx; e ▸ hj
  obtain ⟨S, nbS, RS, QS⟩ := loop_atoms (sumsOf after) 410 (n + 7760 + 13120) (fun x y => y.1 = x.1 ∧ y.2.modulus.val = 0)
    (fun x y d => Summed d after x.1 y.2) b.2 (n + 7760) (fun _ _ _ _ g e => Summed.mono g e) a.1
    (fun x hx d m _ _ hd e nb => sums_atom hd (by omega) (by omega) (o2 _ (j1 x hx)).1 nb (slot (eB.trans e)) fun ok => by
      have e' := B.grown.trans e
      have ok' := e'.ext.refused ok
      obtain ⟨j, -, hj⟩ := forall₂_right (forall₂_both RA (QA ok')) hx
      exact Nu.mono (A.inv.2 ok').1 e' (hj.1 ▸ hj.2))
    b.2 (n + 7760) le_rfl (by omega) B.inv (.refl _) (nbB nbA)
  generalize a.1.mapM (sumsOf after) b.2 = s at *
  replace S := S.mono (m := n + 20880) (by omega) (by omega)
  have eS := eB.trans S.grown
  obtain ⟨E, nbE, pE, qE⟩ := coin_atom S.inv (m := n + 20896) (by omega) (after := after + 2) (slot eS) (by omega) (by omega)
  generalize coin (after + 2) s.2 = e at *
  have eE := eS.trans E.grown
  have l2 : s.1.length ≤ 32 := RS.length_eq ▸ l1
  have m1 : s.1.map (·.1) = ownersOf c.plan := by
    rw [forall₂_map (f := (·.1)) (RS.imp fun _ _ r => r.1), forall₂_map (f := id) RA, List.map_id]
  have j2 : ∀ y ∈ s.1, y.1 ∈ ownersOf c.plan := fun y hy => m1 ▸ List.mem_map.2 ⟨y, hy, rfl⟩
  have ow : ∀ {d}, Grown c d → ownOf d.plan = ownOf c.plan := fun e => by funext j; rw [ownOf, e.same.2.1]; rfl
  have ow2 : c.refused = false → ∀ l < c.plan.numbers.val.length, l ∈ ownOf c.plan (c.plan.numbers.val[l]!).owner.val := fun _ l hl => by
    simp [ownOf, hl]
  obtain ⟨D, nbD, RD, QD⟩ := loop_atoms (fun x : ℕ × Sums => dealer after x.1 x.2) 20000 (n + 20896 + 640000)
    (fun x y => nats y.numbers.val = ownOf c.plan x.1 ∧ y.owner = word x.1) (fun _ y d => Dealt d after y) e.2 (n + 20896) (fun _ _ _ _ g e => Dealt.mono g e) s.1
    (fun y hy d m _ _ hd e' nb => by
      have ec := eE.trans e'
      obtain ⟨x, hx, rx⟩ := forall₂_right RS hy
      have := dealer_atom hd (by omega) (after := after) (j := y.1) (s := y.2) (by omega) (by omega) (o2 _ (j2 y hy)).1 nb (slot ec)
        (by rw [ec.same.2.1]; exact h.1.sums.2.2.2.trans hn) (fun ok => ?_) (fun x hx b hb => ?_) a1 rx.2 fun ok => ?_
      · rw [ow ec] at this
        exact ⟨this.1, this.2.1, ⟨this.2.2.1, dealer_owner ..⟩, this.2.2.2⟩
      · obtain ⟨hj, x, hx, ex⟩ := o2 _ (j2 y hy)
        have ok0 := ec.ext.refused ok
        obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
        have := ow2 ok0 l hl
        rw [getElem!_pos c.plan.numbers.val l hl, ← Nat.mod_eq_of_lt ((h.2 ok0).2.numbers _ hx).1, ex] at this
        rw [ow ec]
        exact List.ne_nil_of_mem this
      · rw [ec.same.2.1] at hx
        rw [ec.node ((h.1.numbers x hx).2.2 b hb)]
        exact r2 x hx b hb
      · have e2 := E.grown.trans e'
        have ok' := e2.ext.refused ok
        obtain ⟨x, -, hx⟩ := forall₂_right (forall₂_both RS (QS ok')) hy
        exact Summed.mono (S.inv.2 ok').1 e2 (hx.1.1 ▸ hx.2))
    e.2 (n + 20896) le_rfl (by omega) E.inv (.refl _) (nbE nbS)
  generalize s.1.mapM (fun x : ℕ × Sums => dealer after x.1 x.2) e.2 = d at *
  replace D := D.mono (m := n + 2 ^ 20) (by omega) (by omega)
  have eD := eE.trans D.grown
  have l3 : d.1.length ≤ 32 := RD.length_eq ▸ l2
  obtain ⟨I, G⟩ := linked_atom D.inv (some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩)
  have ea : (word after).val = after := word_val (by omega)
  have all := A.trans (B.trans (S.trans (E.trans D)))
  refine ⟨I, eD.trans G, all.still.2, nbD, congrArg some ea, fun ok' hne => ?_, all.calm.trans (.of_eq rfl rfl), all.plain⟩
  generalize hz : ({ d.2 with plan.link := some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩ } : Program) = z at *
  have ez := eD.trans G
  have ok0 := eD.ext.refused ok'
  obtain ⟨g0, r0⟩ := h.2 ok0
  have hl : z.plan.link = some ⟨word after, .make 2#usize [b.1, e.1], vec d.1⟩ := by rw [← hz]
  have ed : dealers z.plan = d.1 := by rw [dealers, hl]; exact vec_val (by omega)
  have DD : ∀ y ∈ dealers z.plan, Dealt z after y := fun y hy => by
    obtain ⟨_, -, q⟩ := forall₂_right (QD ok') (ed ▸ hy)
    exact q.mono (D.inv.2 ok').1 G
  have c0 : coinPlace z.plan 0 = b.1.val := by rw [coinPlace, hl]; rfl
  have c1 : coinPlace z.plan 1 = e.1.val := by rw [coinPlace, hl]; rfl
  have eBz := S.grown.trans (E.grown.trans (D.grown.trans G))
  have eEz := D.grown.trans G
  have M0 : ∀ t < c.plan.ties.val.length, modOf c.plan t = 0 := fun t ht => if_neg fun ⟨w, hw, e⟩ => by
    have hw := List.mem_of_mem_head? hw
    rw [← Proof.sides_eq ht] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    rw [(r0.ties _ (List.getElem_mem ht) v hv).2] at e; cases e
  have T0 : TiesOk c.plan := fun t ht => by
    rw [M0 t ht]
    have mt : c.plan.ties.val[t] ∈ c.plan.ties.val := List.getElem_mem ht
    obtain ⟨w, e1, hw⟩ := h.1.ties _ mt
    have es : sides c.plan t = [w.val] := by rw [← Proof.sides_eq ht, e1]; rfl
    have := (h.1.wire hw).2.1
    refine ⟨by simp [tied, es, cap]; omega, ?_⟩
    simpa [es, tieRing] using ⟨hw, (r0.ties _ mt w (by simp [e1])).2⟩
  have find : ∀ l < c.plan.numbers.val.length, ∃ y ∈ dealers z.plan, l ∈ nats y.numbers.val ∧ y.owner = (c.plan.numbers.val[l]!).owner := fun l hl => by
    have hx : c.plan.numbers.val[l]! ∈ c.plan.numbers.val := by rw [getElem!_pos c.plan.numbers.val l hl]; exact List.getElem_mem _
    have h32 := (r0.numbers _ hx).1
    have : (c.plan.numbers.val[l]!).owner.val ∈ s.1.map (·.1) := by
      rw [m1]; simp only [ownersOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
      exact ⟨h32, _, hx, Nat.mod_eq_of_lt h32⟩
    obtain ⟨x, hx, ex⟩ := List.mem_map.1 this
    obtain ⟨y, hy, ry⟩ := forall₂_left RD hx
    exact ⟨y, ed ▸ hy, by rw [ry.1, ex]; exact ow2 ok0 l hl, by rw [ry.2, ex, word_of_val]⟩
  have hN := h.1.numbers_le
  have sumN : ((dealers z.plan).map (·.numbers.val.length)).sum ≤ c.plan.numbers.val.length := by
    rw [ed, forall₂_map (f := fun x => (ownOf c.plan x.1).length) (RD.imp fun _ _ r => by rw [← r.1, nats, List.length_map]),
      show (s.1.map fun x => (ownOf c.plan x.1).length) = (s.1.map (·.1)).map fun j => (ownOf c.plan j).length by rw [List.map_map]; rfl, m1]
    simpa [ownOf] using sum_fibers (List.range c.plan.numbers.val.length) (fun l => (c.plan.numbers.val[l]!).owner.val) _ o3
  refine ⟨⟨⟨⟨by rw [hl]; rfl, fun i hi => ?_⟩, ⟨by rw [ed, cap]; omega, by rw [ez.same.2.1, cap]; omega,
    by rw [ez.same.1, cap]; have := h.1.lengths.2.2.1; omega, by rw [cap]; omega⟩, ez.tiesOk T0, fun x hx => ?_, fun y hy => (DD y hy).ok⟩,
    fun l hl' => ?_, ?_, fun x hx => ?_, fun y hy l => ?_⟩, ?_⟩
  · interval_cases i
    · exact c0 ▸ eBz.isPlace pB
    · exact c1 ▸ eEz.isPlace pE
  · rw [ez.same.2.1] at hx
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, ly, -⟩ := find l hl
    obtain ⟨-, -, f3, f4, f5⟩ := r0.numbers _ hx
    have b1 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨l, ly, rfl⟩ :
      (numbersAt z.plan l).count.val ∈ (nats y.numbers.val).map fun l => (numbersAt z.plan l).count.val)
    have b2 := List.single_le_sum (fun _ _ => Nat.zero_le _) _ (List.mem_map.2 ⟨_, hx, rfl⟩ :
      16 * c.plan.numbers.val[l].bits.val.length + 1 ∈ c.plan.numbers.val.map fun x => 16 * x.bits.val.length + 1)
    have b3 := h.1.sums.2.2.2
    rw [numbersAt, ez.same.2.1, getElem!_pos c.plan.numbers.val l hl] at b1
    have m0 := (h.1.numbers _ hx).1
    refine ez.numbersOk T0 ⟨by omega, b1.trans (DD y hy).ok.numbers.2.2.2, by rw [cap]; omega, fun b hb => (f3 b hb).2.1, by rwa [m0], ?_⟩
    revert f5
    rw [m0]
    cases c.plan.numbers.val[l].factors
    · exact fun f => ⟨f.1, f.2.1, f.2.2, (M0 _ f.1).symm⟩
    · exact fun f => ⟨f.1, f.2, rfl⟩
  · obtain rfl := Option.some.inj (hl.symm.trans hl')
    dsimp only
    rw [ea, c0, c1, (eBz.step pB.1).2, (eEz.step pE.1).2]
    refine ⟨qB, qE, fun i hi w hw => ?_, fun y hy => (DD y hy).flow⟩
    rw [ez.same.1] at hi
    rw [(ez.tied fun w hw => ((T0 i hi).2 w hw).1).1, ← Proof.sides_eq hi] at hw
    obtain ⟨v, hv, rfl⟩ := List.mem_map.1 hw
    have mt : c.plan.ties.val[i] ∈ c.plan.ties.val := List.getElem_mem hi
    exact (Stays.of g0 nb (r0.ties _ mt v hv).1 (r1 _ mt v hv)).mono g0 ez
  · rw [ed, forall₂_map (f := fun x => word x.1) (RD.imp fun _ _ r => r.2),
      show (s.1.map fun x => word x.1) = (s.1.map (·.1)).map word by rw [List.map_map]; rfl, m1]
    refine o3.map_on fun i hi j hj e => ?_
    have h1 := (o2 i hi).1
    have h2 := (o2 j hj).1
    rw [← word_val (n := i) (by omega), e, word_val (by omega)]
  · rw [ez.same.2.1] at hx
    obtain ⟨l, hl, rfl⟩ := List.getElem_of_mem hx
    obtain ⟨y, hy, -, e⟩ := find l hl
    exact ⟨y, hy, by rw [e, getElem!_pos c.plan.numbers.val l hl]⟩
  · obtain ⟨x, hx, r⟩ := forall₂_right RD (ed ▸ hy)
    have h1 := (o2 _ (j2 x hx)).1
    rw [r.1, r.2, numbersAt, ez.same.2.1]
    simp only [ownOf, List.mem_filter, List.mem_range, decide_eq_true_eq]
    exact and_congr_right fun _ => ⟨word_eq, fun e => by rw [e, word_val (by omega)]⟩
  · obtain ⟨y, hy, -⟩ := find 0 (List.length_pos_of_ne_nil hne)
    have q := DD y hy
    rw [← q.flow.2.2.2.2.2.2]
    exact round_le q.ok.list.1 fun v => by rw [q.ok.list.2.1]; simp

end Refine.SeedEngine.Batch.Build
