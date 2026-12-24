import Refine.SeedEngine.Statement.DealingBuilt
import Refine.SeedEngine.Proof.Honest.Placed
import Refine.SeedEngine.Proof.Link.Honest
/-! # The builder keeps the rules on dealers -/
noncomputable section
namespace Refine.SeedEngine.Batch.Build
open Aeneas Aeneas.Std Rust seed_engine Classical
open seed_engine.program hiding Ring Unit
variable {c : Program} {n k : ℕ}

/-- The quotients stand from wire b on, and the list stands in slot 0. -/
def Fresh (b : ℕ) (P : Plan) (d : Dealer) : Prop := (∀ u ∈ d.sums.val, b ≤ u.quotients.val) ∧ d.list.val < P.steps.val.length ∧
  ∃ o ∈ (step P d.list.val).out, o.val < P.nodes.val.length ∧ (node P o.val).slot.val = 0
theorem Fresh.mono {b P P' d} (h : Fresh b P d) (e1 : P.steps.val <+: P'.steps.val) (e2 : P.nodes.val.length ≤ P'.nodes.val.length)
    (e3 : ∀ w < P.nodes.val.length, node P' w = node P w) : Fresh b P' d := by
  obtain ⟨a, l, o, ho, p, q⟩ := h
  have : step P' d.list.val = step P d.list.val := prefix_get e1 l
  exact ⟨a, l.trans_le e1.length_le, o, this ▸ ho, p.trans_le e2, by rw [e3 _ p]; exact q⟩

theorem listed_facts (h : Room c (k + 4)) (j ring count round) : let a := listed' j ring count round c
    After c a.2 k ∧ wires a.2 = wires c + 2 ∧ a.1.val = wires c + 1 ∧ (node a.2.plan (wires c + 1)).slot = slotOf c ring ∧
      ∃ t : Step, a.2.plan.steps = snoc c.plan.steps t ∧ t.out = some a.1 :=
  let a := after_masked h (bare round (.Input j) ring count (one j)) (.Known j 0#u32) (one j) rfl nofun
  ⟨a.1, a.2.1, a.2.2.1, a.2.2.2, _, masked_steps .., rfl⟩
theorem input_val (j r k t) (h : wires c + 1 < 2 ^ 32) : (input j r k t c).1.val = wires c + 1 := outOf_val (need c _) _ _ h
theorem sums_val (r x) (h : wires c + 1 < 2 ^ 32) : (sumsOf r x c).1.2.quotients.val = wires c + 1 := by
  simp only [sumsOf, run_bind, run_pure]
  rw [input_val _ _ _ _ (by rwa [told_wires]), told_wires]
theorem given_steps' (r k t U) : (given r k t U c).2.plan.steps = c.plan.steps := rfl

theorem dealer_fresh (r j s) (h : Room c (k + 10)) (h0 : c.slot.val = 0) {b} (hb : b ≤ s.quotients.val) : let x := dealer r j s c
    c.plan.steps.val <+: x.2.plan.steps.val ∧ Fresh b x.2.plan x.1 := by
  rw [dealer_eq]
  dsimp only
  have a0 := After.need h (((ownOf c.plan j).map fun l => (c.plan.numbers.val[l]!).count.val).sum ≤ 2 ^ 20)
  obtain ⟨a1, w1, v1, s1, t, t1, t2⟩ := listed_facts (k := k + 6) a0.room (word j) .K (word (depthOf c.plan j * (depthOf c.plan j + 1)))
    (word (r + 4))
  generalize listed' _ _ _ _ _ = m at *
  replace w1 : wires m.2 = wires c + 2 := w1
  replace v1 : m.1.val = wires c + 1 := v1
  replace s1 : (node m.2.plan (wires c + 1)).slot = slotOf c .K := s1
  replace t1 : m.2.plan.steps = snoc c.plan.steps t := t1
  obtain ⟨a2, -⟩ := after_given (k := k + 5) a1.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  have l2 := given_steps' (c := m.2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  generalize given _ _ _ _ m.2 = x at *
  obtain ⟨a3, -⟩ := after_given (k := k + 4) a2.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  have l3 := given_steps' (c := x.2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  generalize given _ _ _ _ x.2 = y at *
  obtain ⟨a4, -⟩ := after_given (k := k + 3) a3.room .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  have l4 := given_steps' (c := y.2) .K (word (depthOf c.plan j)) (word (r + 4)) 0#u32
  generalize given _ _ _ _ y.2 = e at *
  obtain ⟨a5, -⟩ := after_given (k := k + 2) a4.room .K c.plan.terms.slots (word (r + 4)) 0#u32
  have l5 := given_steps' (c := e.2) .K c.plan.terms.slots (word (r + 4)) 0#u32
  generalize given _ _ _ _ e.2 = z at *
  have all := ((a2.trans a3).trans a4).trans a5
  have st : z.2.plan.steps.val = c.plan.steps.val ++ [t] := by
    rw [l5, l4, l3, l2, t1, snoc_val _ (by have := h.2.1; omega)]
  have el : (word c.plan.steps.val.length).val = c.plan.steps.val.length := word_val (by have := h.2.1; omega)
  have le := all.le
  unfold Fresh step node
  simp only [addLine_steps, addLine_nodes, st, el, get_snoc, t2, vec_val (l := [s]) (by simp)]
  refine ⟨List.prefix_append .., by simpa using hb, by simp, m.1, rfl, by change _ < wires z.2; omega, ?_⟩
  change (node z.2.plan _).slot.val = 0
  rw [all.old _ (by omega), v1, s1, slotOf_k, h0]

theorem link_fresh (h : Room c (k + 2 ^ 10)) (h0 : c.slot.val = 0) : ∀ d ∈ dealers (link c).2.plan, Fresh (wires c) (link c).2.plan d := by
  have o1 : (ownersOf c.plan).length ≤ 32 := (List.length_filter_le ..).trans (by simp)
  rw [link_eq]
  dsimp only
  generalize afterOf c.plan = after
  have a := (after_loop (k := k + 800) nuOf 5 (fun _ => True) (fun j c k _ r => ⟨after_nu j r, trivial⟩) (ownersOf c.plan) trivial
    (h.mono (by omega))).1
  have a2 := (loop_lines (c := c) nuOf (fun j _ => nu_lines j) (ownersOf c.plan)).2
  generalize (ownersOf c.plan).mapM nuOf c = x at *
  have b := after_coin (k := k + 700) after (a.room.mono (by omega))
  generalize coin after x.2 = y at *
  obtain ⟨⟨s, q⟩, s2⟩ := mapM_inv (sumsOf after) x.1 (fun i l d => After y.2 d (k + 700 - 6 * i) ∧ ∀ u ∈ l, wires c ≤ u.2.quotients.val) y.2
    ⟨.refl b.room, by simp⟩ fun i hi l d _ ⟨k1, k2⟩ => by
      refine ⟨k1.trans (after_sums after _ (k1.room.mono (by omega))), fun u hu => ?_⟩
      rcases List.mem_append.1 hu with hu | hu
      · exact k2 u hu
      · obtain rfl := List.mem_singleton.1 hu
        have r := k1.room.1
        have l := ((a.trans b).trans k1).le
        rw [sums_val _ _ (by omega)]
        omega
  generalize x.1.mapM (sumsOf after) y.2 = z at *
  have e := after_coin (k := k + 400) (after + 2) (s.room.mono (by omega))
  generalize coin (after + 2) z.2 = u at *
  have u0 : u.2.slot.val = 0 := by rw [(((a.trans b).trans s).trans e).slot]; exact h0
  obtain ⟨⟨-, d2⟩, d3⟩ := mapM_inv (fun x : ℕ × Sums => dealer after x.1 x.2) z.1 (fun i l d => After u.2 d (k + 400 - 10 * i) ∧
    ∀ y ∈ l, Fresh (wires c) d.plan y) u.2 ⟨.refl e.room, by simp⟩ fun i hi l d _ ⟨k1, k2⟩ => by
      have d0 : d.slot.val = 0 := by rw [k1.slot]; exact u0
      have t := after_dealer (k := k + 400 - 10 * (i + 1)) after z.1[i].1 z.1[i].2 (k1.room.mono (by omega)) d0
      obtain ⟨m1, m2⟩ := dealer_fresh (k := 0) after z.1[i].1 z.1[i].2 (k1.room.mono (by omega)) d0 (q _ (List.getElem_mem hi))
      refine ⟨k1.trans t, fun y hy => ?_⟩
      rcases List.mem_append.1 hy with hy | hy
      · exact (k2 y hy).mono m1 t.le t.old
      · exact List.mem_singleton.1 hy ▸ m2
  generalize z.1.mapM (fun x : ℕ × Sums => dealer after x.1 x.2) u.2 = d at *
  rw [dealers]
  dsimp only [Option.elim]
  rw [vec_val (by omega)]
  exact d2

theorem closed_fresh (h : Built c n) : ∀ d ∈ dealers (closed c).plan, Fresh (wires c) (closed c).plan d := by
  have a : ∀ d ∈ dealers (linked (opening c)).plan, Fresh (wires c) (linked (opening c)).plan d := by
    unfold linked
    split
    · exact link_fresh (c := opening c) (k := 0) (h.sound.room.mono (by omega)) rfl
    · rw [dealers, show (opening c).plan.link = none from h.unclosed.1]; simp
  intro d hd
  rw [dealers, (closed_link h).1] at hd
  replace a := a d hd
  have hn := h.lt
  obtain ⟨i1, -⟩ := linked_spec h
  unfold closed
  generalize linked (opening c) = e at *
  have w1 := weighedOf_le i1.1
  have wv : (weigh e).plan.weighed.val = weighedOf e := word_val (by omega)
  have g := (checked_spec (c := weigh e) (n := n + 2 ^ 20 + 1) ((weigh_inv i1).mono (by omega) (by omega)) (by omega) (by omega)).grown
  exact a.mono g.ext.lists.1 g.nodes.length_le fun w hw => g.node hw

theorem _root_.Refine.SeedEngine.Batch.Proof.builtDealing_holds : BuiltDealing := by
  intro c n h P e
  obtain ⟨run, flow, binds, keeps, -⟩ := finish_ok h e
  have apart := Proof.builtApart_holds c n h P e
  have lines := Proof.builtLines_holds c n h P e
  obtain ⟨ok0, -, ok, rfl⟩ := finish_some e
  have fresh := closed_fresh h
  have st := (staged h).inv.2 (settle_ok ok).1
  have big : ∀ w, Spread (closed c).plan w → (node (closed c).plan w).ring = .K := fun w ⟨L, hL, s, l⟩ => by
    have := (st.2.lines L hL).2
    rw [s] at this
    obtain ⟨a, ha, t⟩ := this.2.2.2.2.2.2
    rw [Option.mem_def.1 ha] at l
    cases l
    exact t.2.1
  generalize (closed c).plan = P at *
  refine ⟨?_, apart, fun d hd => ?_⟩
  · have := binds.dealers.1.map (f := (·.val)) fun a b => UScalar.eq_of_val_eq
    rwa [List.map_map] at this
  have k := run.link
  rw [if_pos (by cases l : P.link <;> simp [dealers, l] at hd ⊢)] at k
  obtain ⟨f1, -, o, ho, -, f2⟩ := fresh d hd
  refine ⟨lines d hd, by rw [listWire, Option.mem_def.1 ho]; exact f2, fun u hu m => ?_, fun w hw s => ?_⟩
  · simp only [numberWires, List.mem_flatMap, List.mem_map] at m
    obtain ⟨l, hl, b, hb, eb⟩ := m
    have lt := ((binds.dealers.2.2 d hd l).1 hl).1
    have : numbersAt P l ∈ c.plan.numbers.val := by rw [← keeps.lists.2.2.2.2.2.1]; exact get_mem lt
    have := (h.sound.numbers _ this).2.2 b hb
    replace f1 := f1 u hu
    unfold wires at f1
    omega
  · obtain ⟨_, t⟩ := Proof.Link.leaf_is k.1 (k.1.dealers d hd) hw
    have := t.2.1
    rw [big w s] at this; cases this

end Refine.SeedEngine.Batch.Build
