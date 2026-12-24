import Refine.Yedoma.Proof.Layout.FollowDraw
import Refine.Yedoma.Proof.Sorting.FollowWithin
/-! # The code follows step 1 -/
set_option linter.unusedSectionVars false
namespace Refine.Yedoma.Proof.Laying
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow Rust yedoma Classical
open _root_.seed_engine.program (Wire Public Place Picks Family Ring Tie)
open Builder (on Makes)
open Deal (IsDealing Dealing pairs)
open Refine.Yedoma.Pure
variable [X : Engine] {c : gates.Builder} {b : Builder} {p : profile.Profile} {o : items.Order} {d : deal.Dealing} {D : Dealing}

/-- The stretches are few, start among the attempts and are short. -/
theorem stretches_small (low : Lot) (turns : List ℕ) : (stretches low turns).length ≤ low.count ∧
    ∀ x ∈ stretches low turns, x.1 < low.first + low.count ∧ x.2 ≤ low.count := by
  unfold stretches
  generalize low.count = n
  induction n with
  | zero => simp
  | succ n ih =>
    rw [List.range'_concat, List.foldl_append, List.foldl_cons, List.foldl_nil]
    generalize List.foldl _ [] (List.range' low.first n) = out at ih
    split
    · refine ⟨by simp; omega, List.forall_mem_append.2 ⟨fun x hx => by have := ih.2 x hx; omega, by simp⟩⟩
    · refine ⟨by simp; omega, fun x hx => ?_⟩
      obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hx
      rw [List.getElem_modify]
      have := ih.2 _ (List.getElem_mem (show i < _ by simpa using hi))
      split <;> (try dsimp only) <;> omega
theorem byTop_small {P : Profile} (h : P.Valid) {n : ℕ} (hn : n ≤ 64) : (byTop P n).length < lanes ∧ ∀ x ∈ byTop P n, x.1 < lanes ∧ x.2 < lanes := by
  have s := h.slots
  have : P.slots * n ≤ 11 * 64 := Nat.mul_le_mul s.2.2 hn
  refine ⟨by simp [byTop, lanes]; omega, fun x hx => ?_⟩
  obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hx
  have hi := List.mem_range.1 hi
  have n0 : 0 < n := Nat.pos_of_ne_zero fun e => by simp [e] at hi
  have a1 := Nat.mod_lt i n0
  have a2 : i / n ≤ 11 * 64 := (Nat.div_le_self _ _).trans (by omega)
  have a3 : upTo 1536 P.slots ≤ 1536 + 11 := (Nat.div_le_self _ _).trans (by omega)
  have a4 := Nat.mul_le_mul a3 a2
  simp only [Profile.top, lanes]
  split <;> omega

variable (H : Deps) (hd : IsDealing d D) (hp : (Profile.of p).Valid)
include H hd hp
theorem rounding_lines_f {S T a} {low : layout.Sort} (run : Program.roundingLines (.of p) D S (.of low) T (.of c) = some (a, b))
    {s : Usize} {turns : Slice Usize} (es : s.val = S) (et : nats turns.val = T) (hx : Fine (.of low))
    (ht : low.first.val + low.count.val ≤ T.length) : layout.rounding_lines c d p s low turns ⦃ r c' d' =>
      Rounding.of r = a.1 ∧ Builder.of c' = b ∧ IsDealing d' a.2 ⦄ := by
  subst es et
  have := big
  have hc : low.first.val + low.count.val ≤ 64 := hx.2
  have low' : profile.LOW.val = 1536 := by simp [profile.LOW]
  have ht : low.first.val + low.count.val ≤ turns.val.length := by simpa [nats] using ht
  unfold Program.roundingLines at run
  rw [run_ite] at run
  unfold layout.rounding_lines
  step as ⟨k, hk⟩
  split
  · next t =>
    rw [if_pos (hk.1 t)] at run
    replace run := run_bind.1 run
    obtain ⟨⟨L, D1⟩, u1, r1, run⟩ := run
    replace run := run_bind.1 run
    obtain ⟨_, _, q1, run⟩ := run
    obtain ⟨n1, e⟩ := run_need.1 q1
    cases e; cases run
    obtain ⟨s1, s2⟩ := stretches_small (.of low) (nats turns.val)
    unfold layout.led_lines
    step as ⟨all, hall⟩
    rw [← hall] at r1 n1 s1 s2 ⊢
    have s1 : all.val.length ≤ low.count.val := by simpa [pairs, Lot.of] using s1
    have s2 (i : ℕ) (h : i < all.val.length) : all.val[i].1.val < low.first.val + low.count.val ∧ all.val[i].2.val ≤ low.count.val :=
      s2 _ (List.mem_map_of_mem (List.getElem_mem h))
    have loop0 : layout.led_lines_loop0 ⟨0#usize, alloc.vec.Vec.len all⟩ turns all (alloc.vec.Vec.new _) ⦃ v =>
        v.val.map Deal.Pool.of = (pairs all.val).map fun x => ⟨x.2 * 1536, 0, some (nats turns.val)[x.1]!⟩ ⦄ := by
      unfold layout.led_lines_loop0
      refine range_loop _ all.val.length (fun i (v : alloc.vec.Vec deal.Pool) => v.val.map Deal.Pool.of =
        (pairs (all.val.take i)).map fun x => ⟨x.2 * 1536, 0, some (nats turns.val)[x.1]!⟩) _ _ _ (by simp) (by simp) (by simp [pairs]) ?_ ?_
      · intro i it it' v hi e h
        simp only [layout.led_lines_loop0.body, e, bind_tc_ok, uncurry_apply_pair]
        have := s2 _ hi
        have : v.val.length ≤ 64 := by have := congrArg List.length h; simp [pairs] at this; omega
        step as ⟨x1, x2, hx⟩
        have e2 : x2 = all.val[i.val].2 := congrArg Prod.snd hx
        have : x2.val * profile.LOW.val ≤ Usize.max := by rw [low', e2]; omega
        step as ⟨j, hj⟩
        step as ⟨y1, y2, hy⟩
        have e1 : y1 = all.val[i.val].1 := congrArg Prod.fst hy
        have : y1.val < turns.val.length := by rw [e1]; omega
        step as ⟨z, hz⟩
        step as ⟨v', hv'⟩
        refine ⟨_, rfl, ?_⟩
        rw [List.take_succ_eq_append_getElem hi]
        simp only [pairs, List.map_append] at h ⊢
        simp [-List.map_take, hv', h, Deal.Pool.of, hj, low', hz, nats, ← e1, ← e2, this]
      · intro it v e h
        simpa [layout.led_lines_loop0.body, e] using h
    step with loop0 as ⟨pools, hpools⟩
    step with lines_f H hd r1 (s := s) rfl ((congrArg _ (dv pools)).trans hpools) (by simp [pairs, lanes]; omega) as ⟨l, d1, c1, g1, g2, g3⟩
    subst g1
    have loop1 : layout.led_lines_loop1 ⟨0#usize, alloc.vec.Vec.len all⟩ all (alloc.vec.Vec.new _) l ⦃ v =>
        v.val.map (fun r => (r.1.val, r.2.1.val, nats r.2.2.val)) =
          (pairs all.val).zipIdx.map fun x => (x.1.1, x.1.2, (Deal.Lines.of l).words.map (·[x.2]!.1)) ⦄ := by
      unfold layout.led_lines_loop1
      refine range_loop _ all.val.length (fun i (v : alloc.vec.Vec _) => v.val.map (fun r => (r.1.val, r.2.1.val, nats r.2.2.val)) =
        (pairs (all.val.take i)).zipIdx.map fun x => (x.1.1, x.1.2, (Deal.Lines.of l).words.map (·[x.2]!.1)))
        _ _ _ (by simp) (by simp) (by simp [pairs]) ?_ ?_
      · intro i it it' v hi e h
        simp only [layout.led_lines_loop1.body, e, bind_tc_ok, uncurry_apply_pair]
        have : v.val.length ≤ 64 := by have := congrArg List.length h; simp [pairs] at this; omega
        step as ⟨x1, x2, hx⟩
        step as ⟨y1, y2, hy⟩
        step with entries_of_spec l i (fun w hw => by have := (n1 w hw).1; simp [pairs] at this; omega) as ⟨z, hz⟩
        step as ⟨v', hv'⟩
        refine ⟨_, rfl, ?_⟩
        rw [List.take_succ_eq_append_getElem hi]
        have e1 : x1 = all.val[i.val].1 := congrArg Prod.fst hx
        have e2 : y2 = all.val[i.val].2 := congrArg Prod.snd hy
        simp only [pairs, List.map_append, List.zipIdx_append] at h ⊢
        simp [-List.map_take, hv', h, hz, e1, e2, hi.le]
      · intro it v e h
        simpa [layout.led_lines_loop1.body, e] using h
    step with loop1 as ⟨runs, hruns⟩
    have mid : (if p.slots > 1#usize then do
        let v ← layout.by_top p low.count
        deal.Lines.reorder l v.deref else ok l) ⦃ r => Deal.Lines.of r =
          if 1 < (Profile.of p).slots then (Deal.Lines.of l).reorder (byTop (.of p) (Lot.of low).count) else .of l ⦄ := by
      split
      · next t =>
        rw [if_pos (show 1 < (Profile.of p).slots from (by scalar_tac : 1 < p.slots.val))]
        step as ⟨v, hv⟩
        have := byTop_small hp (show low.count.val ≤ 64 by omega)
        rw [← hv] at this
        refine spec_mono (((H.lanes H.h64).1 l).2.2 v.deref (by simpa [dv, pairs] using this.1) (by rw [dv]; exact this.2)
          fun w hw => (n1 w hw).2) fun r h => ?_
        rw [h, dv, hv]; rfl
      · next t => rw [if_neg (show ¬ 1 < (Profile.of p).slots from (by scalar_tac : ¬ 1 < p.slots.val))]; simp
    step with mid as ⟨l2, hl2⟩
    exact ⟨by simp [Rounding.of, hl2, hruns, columnsOf], g3, g2⟩
  · next t =>
    rw [if_neg (mt hk.2 t)] at run
    replace run := run_bind.1 run
    obtain ⟨⟨L, D1⟩, u1, r1, run⟩ := run
    cases run
    have : low.count.val * profile.LOW.val ≤ Usize.max := by rw [low']; omega
    step as ⟨i, hi⟩
    step as ⟨s1, hs1⟩
    step with lines_f H hd r1 (s := s) (pools := s1) rfl (by simp [hs1, Deal.Pool.of, hi, low', Lot.of]) (by simp [lanes]) as ⟨l, d1, c1, g1, g2, g3⟩
    exact ⟨by simp [Rounding.of, g1, columnsOf], g3, g2⟩

theorem sources_f (ho : (Order.of o).Formed) {S T a} (run : Program.sources (.of p) (.of o) D S T (.of c) = some (a, b))
    {s : Usize} {turns : Slice Usize} (es : s.val = S) (et : nats turns.val = T) (hs : S ≤ 32) (ht : T.length = (Order.of o).attempts.length) :
    layout.sources c d p o s turns 0#u64 ⦃ l c' d' => Slot.of l = a.1 ∧ Builder.of c' = b ∧ IsDealing d' a.2 ∧ SmallLots a.1.lots ⦄ := by
  subst es
  have := big
  have h64 := H.h64
  have small : (Order.of o).Small := by have := ho.counts; simp only [Order.Small, lanes]; omega
  have hsl := hp.slots
  obtain ⟨m1, m2, m3⟩ := lotsIn_small (P := .of p) ho s.val
  unfold layout.sources
  step as ⟨sorts, size, hsorts⟩
  unfold Program.sources at run
  rw [← hsorts] at run m1 m2 m3
  dsimp only at run m1 m2 m3
  step with nonce_pools_spec (o := o) h64 hp sorts.deref (by rw [dv]; exact m1) (by
    rw [dv]; intro x hx hk; have := (m3 x hx).2.2.2; revert this hk; cases x.kind <;> simp [side, Order.news]) as ⟨long, pools, hpools, hlen⟩
  rw [dv] at hpools
  rw [← hpools] at run
  dsimp only at run
  replace run := run_bind.1 run
  obtain ⟨⟨L1, D1⟩, u1, r1, run⟩ := run
  replace run := run_bind.1 (ite_bind run)
  obtain ⟨⟨R, D2⟩, u2, r2, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨L3, D3⟩, u3, r3, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨⟨L4, D4⟩, u4, r4, run⟩ := run
  replace run := run_bind.1 run
  obtain ⟨_, _, q1, run⟩ := run
  obtain ⟨⟨n1, n2, n3⟩, e⟩ := run_need.1 q1
  cases e; cases run
  have pl : rule.POOLS ⦃ _ => True ⦄ := by unfold rule.POOLS; step*
  step with pl as ⟨a0⟩
  step as ⟨i0⟩
  step as ⟨i1, hi1⟩
  have z1 : (i1 != 0#u64) = false := by simp at hi1; simp; scalar_tac
  simp only [z1, Bool.false_eq_true, if_false, bind_tc_ok]
  step with lines_f H hd r1 (s := s) rfl (congrArg _ (dv long)) (by simp [lanes]; omega) as ⟨l1, d1, c1, g1, g2, g3⟩
  subst g1 g3
  step as ⟨e0, he0⟩
  have mid : (if e0 = true then ok (c1, d1, none) else do
        let i3 ← alloc.vec.Vec.len sorts - 1#usize
        let s3 ← sorts.index_usize i3
        let b1 ← profile.Kind.Insts.CoreCmpPartialEqKind.eq s3.kind profile.Kind.Low
        if b1 = true then do
          let i5 ← alloc.vec.Vec.len sorts - 1#usize
          let s4 ← sorts.index_usize i5
          let (r, c3, d3) ← layout.rounding_lines c1 d1 p s s4 turns
          ok (c3, d3, some r)
        else ok (c1, d1, none)) ⦃ c2 d2 r => Builder.of c2 = u2 ∧ IsDealing d2 D2 ∧ r.map Rounding.of = R ⦄ := by
    rw [run_ite] at r2
    split
    · next t =>
      have : sorts.val = [] := by simpa [t] using he0
      rw [if_neg (by simp [this])] at r2
      cases r2; simpa using g2
    · next t =>
      have ne : 0 < sorts.val.length := List.length_pos_iff.2 fun h => t (by simpa [h] using he0)
      have last : (sorts.val.map Lot.of).getLast? = some (.of sorts.val[sorts.val.length - 1]) := by
        simp [List.getLast?_eq_getElem?, show sorts.val.length - 1 < sorts.val.length by omega]
      step as ⟨j, hj⟩
      have hj : j.val = sorts.val.length - 1 := by simpa using hj
      step as ⟨x, hx⟩
      simp only [hj] at hx
      have mem : Lot.of x ∈ sorts.val.map Lot.of := hx ▸ List.mem_map_of_mem (List.getElem_mem _)
      simp only [Sorting.kind_eq, bind_tc_ok, decide_eq_true_eq]
      rw [last, ← hx] at r2
      split
      · next k =>
        rw [if_pos (by simp [Lot.of, k])] at r2
        obtain ⟨y, _, r2, e⟩ := run_map.1 r2
        cases e
        step as ⟨j', hj'⟩
        have hj' : j'.val = sorts.val.length - 1 := by simpa using hj'
        step as ⟨x', hx'⟩
        simp only [hj', ← hx] at hx'
        subst hx'
        have : (sorts.val.map Lot.of)[(sorts.val.map Lot.of).length - 1]! = .of x' := by
          simp [hx, show sorts.val.length - 1 < sorts.val.length by omega]
        rw [this] at r2
        step with rounding_lines_f H g2 hp r2 (s := s) rfl et (m1.2 _ mem)
          (by have := (m3 _ mem).2.2.2; simpa [Lot.of, k, side, ht] using this) as ⟨r, c3, d3, g4, g5, g6⟩
        simp [g4, g5, g6]
      · next k =>
        rw [if_neg (by simp [Lot.of, k])] at r2
        cases r2; simpa using g2
  step with mid as ⟨c2, d2, r, g4, g5, g6⟩
  subst g4 g6
  step with pl as ⟨a1⟩
  step as ⟨i2⟩
  step as ⟨i3, hi3⟩
  have z3 : (i3 != 0#u64) = false := by simp at hi3; simp; scalar_tac
  rw [z3]
  step with short_pools_spec (o := o) h64 hp small sorts.deref (by rw [dv]; exact m1) as ⟨p1, p2, hp1, hp2⟩
  rw [dv] at hp1 hp2
  step with lines_f H g5 r3 (s := s) rfl ((congrArg _ (dv p1)).trans hp1) (by simp [lanes]; omega) as ⟨l3, d3, c3, g7, g8, g9⟩
  subst g7 g9
  step with lines_f H g8 r4 (s := s) rfl ((congrArg _ (dv p2)).trans hp2) (by simp [lanes]; omega) as ⟨l4, d4, c4, g10, g11, g12⟩
  subst g10
  step with alloc.vec.from_elem_spec core.clone.CloneU32 0#u32 size rfl as ⟨z, hz, _⟩
  step with mask_of_spec h64 hp small sorts l4 z size.val (by simp [nats, hz]) m1 (fun x hx => (m3 x hx).1) n1 n2 n3 as ⟨m, hm⟩
  exact ⟨by simp [Slot.of, hm], g12, g11, m1⟩

theorem all_sources_f (ho : (Order.of o).Formed) {T a} (run : Program.allSources (.of p) (.of o) D T (.of c) = some (a, b))
    {turns : Slice Usize} (et : nats turns.val = T) (ht : T.length = (Order.of o).attempts.length) :
    layout.all_sources c d p o turns 0#u64 ⦃ l c' d' => slotsOf l.val = a.1 ∧ Builder.of c' = b ∧ IsDealing d' a.2 ∧
      a.1.length ≤ 11 ∧ ∀ x ∈ a.1, x.1 ≤ 32 ∧ SmallLots x.2.lots ⦄ := by
  have := big
  have hsl : p.slots.val ≤ 11 := hp.slots.2.2
  unfold layout.all_sources layout.all_sources_loop
  refine range_follows _ _ (fun k x y u => slotsOf x.2.2.val = y.1 ∧ Builder.of x.1 = u ∧ IsDealing x.2.1 y.2 ∧ y.1.length ≤ k ∧
    ∀ x ∈ y.1, x.1 ≤ 32 ∧ SmallLots x.2.lots) _ _ _ rfl run ⟨rfl, rfl, hd, le_rfl, by simp⟩ ?_ ?_
  · rintro i it it' ⟨c1, d1, all⟩ ⟨y1, y2⟩ u z u' hi e ⟨h1, rfl, h2, h3, h4⟩ r
    simp only [layout.all_sources_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    dsimp only at h1 h2 h3 h4 r
    replace r := run_bind.1 r
    obtain ⟨⟨l, D1⟩, u1, r1, r⟩ := r
    cases r
    step with sources_f H h2 hp ho r1 (s := i) rfl et (by omega) ht as ⟨l', c2, d2, g1, g2, g3, g4⟩
    subst g1
    have : all.val.length ≤ 11 := by have := congrArg List.length h1; simp [slotsOf] at this; omega
    step as ⟨e0, he0⟩
    split
    · next t =>
      have : (Slot.of l').lots = [] := by simpa [t, Slot.of] using he0
      exact spec_of_eq rfl ⟨_, rfl, by simp [this, h1], g2, g3, by simp [this]; omega, by simpa only [this, if_true] using h4⟩
    · next t =>
      have : (Slot.of l').lots ≠ [] := fun h => t (by simpa [Slot.of, he0] using h)
      step as ⟨v, hv⟩
      refine ⟨_, rfl, ?_, g2, g3, ?_, ?_⟩ <;> simp only [this, if_false]
      · simp [hv, slotsOf, ← h1]
      · simp; omega
      · exact List.forall_mem_append.2 ⟨h4, List.forall_mem_singleton.2 ⟨by dsimp only; omega, g4⟩⟩
  · rintro it it' ⟨c1, d1, all⟩ e h
    simp only [layout.all_sources_loop.body, e, bind_tc_ok, uncurry_apply_pair]
    exact spec_of_eq rfl ⟨_, rfl, h.1, h.2.1, h.2.2.1, h.2.2.2.1.trans hsl, h.2.2.2.2⟩
end Refine.Yedoma.Proof.Laying
