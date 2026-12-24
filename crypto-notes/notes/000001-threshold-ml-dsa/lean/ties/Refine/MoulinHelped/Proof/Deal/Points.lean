import Refine.MoulinHelped.Proof.Deal.Rows
import Refine.MoulinHelped.Proof.Engine.Fit
import Refine.MoulinHelped.Proof.Open.Spec
open Refine.Moulin MoulinMajority MoulinHelped
/-! # A receiver's points -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Helped
open Rust hiding le span_loop slice_eq array_eq
open Classical Finset Shared.Games Moulin.Proof Aeneas Aeneas.Std Result Aeneas.Std.WP moulin_core moulin_majority
open Moulin.Engine (nth)
variable {G : Setup} {t : MoulinHelped.Task G} {d : deal.Deal} {b : Bool} {i : Party G}
  {F : Type} {I : field.Scalar F} {h : Bool} [Fact (modulus h).Prime] {L : Laws I (modulus h)}
  {X : Tables} {role : Role} {skew : ℕ} {ch : channel.Channel} {H : Here G}

theorem vec_clone_any {T : Type} (inst : core.clone.Clone T) (hc : ∀ x, inst.clone x = ok x) (v : alloc.vec.Vec T) :
    alloc.vec.CloneVec.clone inst v = ok v := by
  obtain ⟨s, e, h⟩ := spec_imp_exists (Slice.clone_spec (clone := inst.clone) (s := v.slice) fun x _ => hc x)
  simp only [alloc.vec.CloneVec.clone, e, ← h, bind_tc_ok]
theorem vandermonde_spec {m : ℕ} [Fact m.Prime] (L : Laws I m) (points : Slice U8) (width : Usize) :
    deal.vandermonde I points width ⦃ r => (∀ w ∈ r.val, Goods L w.val) ∧
      r.val.map (fun w => w.val.map L.val) = (List.range width.val).map fun k => (nats points.val).map fun p : ℕ => (p : ZMod m) ^ k ⦄ := by
  unfold deal.vandermonde deal.vandermonde_loop0
  step as ⟨r0, e0⟩
  case h => exact vec_clone_any _ L.clone _
  refine index_loop _ (fun n (r : alloc.vec.Vec (alloc.vec.Vec F)) => (∀ w ∈ r.val, Goods L w.val) ∧ r.val.map (fun w => w.val.map L.val) =
    (List.range width.val).map fun k => (nats (points.val.take n)).map fun p : ℕ => (p : ZMod m) ^ k) _ _ _ _ (by simp)
    ⟨fun w hw => by rw [e0] at hw; rw [List.eq_of_mem_replicate hw]; simp [Goods], by simp [e0, nats]⟩ ?_ ?_
  · intro n it it' r hn en ⟨I0, I1⟩
    have hn : n.val < points.val.length := by simpa using hn
    simp only [deal.vandermonde_loop0.body, en, bind_tc_ok]
    step as ⟨y, ey⟩
    simp only [Std.lift, bind_tc_ok]
    refine spec_bind (small_u8 L y) fun x ⟨gx, ex⟩ => spec_bind (points_powers_spec L x gx width) fun col ⟨c1, c2⟩ => ?_
    have cl : col.val.length = width.val := by rw [← List.length_map L.val, c2, powL_length]
    refine spec_bind (Pₘ := fun r' : alloc.vec.Vec (alloc.vec.Vec F) => (∀ w ∈ r'.val, Goods L w.val) ∧ r'.val.map (fun w => w.val.map L.val) =
      (List.range width.val).map fun k => (nats (points.val.take n.val)).map (fun p : ℕ => (p : ZMod m) ^ k) ++ if k < width.val then [L.val x ^ k] else []) ?_
      fun r' ⟨a1, a2⟩ => (spec_ok _).2 ⟨_, rfl, a1, a2.trans (List.map_congr_left fun k hk => ?_)⟩
    · unfold deal.vandermonde_loop0_loop0
      refine index_loop _ (fun j (r' : alloc.vec.Vec (alloc.vec.Vec F)) => (∀ w ∈ r'.val, Goods L w.val) ∧ r'.val.map (fun w => w.val.map L.val) =
        (List.range width.val).map fun k => (nats (points.val.take n.val)).map (fun p : ℕ => (p : ZMod m) ^ k) ++ if k < j then [L.val x ^ k] else [])
        _ _ _ _ (by simp) ⟨I0, by simpa using I1⟩ ?_ ?_
      · intro j jt jt' s hj ej ⟨J0, J1⟩
        have sl : s.val.length = width.val := by simpa using congrArg List.length J1
        have at' : s.val[j.val].val.map L.val = (nats (points.val.take n.val)).map fun p : ℕ => (p : ZMod m) ^ j.val := by
          have := congrArg (·[j.val]?) J1
          simpa [List.getElem?_eq_getElem (sl ▸ hj), hj] using this
        have vl : s.val[j.val].val.length < Usize.max := by
          have := congrArg List.length at'
          have := points.property
          simp only [List.length_map, nats_length, List.length_take] at *; omega
        simp only [deal.vandermonde_loop0_loop0.body, ej, bind_tc_ok]
        step as ⟨v, back, ev, eb⟩
        step as ⟨c, ec⟩
        step as ⟨v1, e1⟩
        refine ⟨_, rfl, fun w hw => ?_, ?_⟩
        · rw [eb] at hw
          rcases List.mem_or_eq_of_mem_set (by simpa using hw) with a | a
          · exact J0 w a
          · rw [a, e1]; intro z hz
            exact (List.mem_append.1 hz).elim (J0 v (ev ▸ List.getElem_mem _) z) fun u => by rw [List.mem_singleton.1 u, ec]; exact c1 _ (List.getElem_mem _)
        · have : L.val c = L.val x ^ j.val := by rw [ec, ← List.getElem_map L.val (h := by simpa [cl] using hj)]; simp only [c2, powL_get]
          rw [eb]
          refine List.ext_getElem (by simp [sl]) fun k h1 h2 => ?_
          have hk : k < width.val := by simpa using h2
          have J := congrArg (·[k]?) J1
          simp only [List.getElem?_map, List.getElem?_eq_getElem (sl ▸ hk), List.getElem?_range hk, Option.map_some, Option.some.injEq] at J
          by_cases u : j.val = k
          · subst u; simp [e1, ev, at', this]
          · simp only [alloc.vec.Vec.set_val_eq, List.getElem_map, List.getElem_set_ne u, J, List.getElem_range]
            congr 2; exact propext (by omega)
      · intro jt jt' s ej J
        simp only [deal.vandermonde_loop0_loop0.body, ej, bind_tc_ok]
        exact (spec_ok _).2 ⟨_, rfl, J⟩
    · rw [if_pos (List.mem_range.1 hk), List.take_succ_eq_append_getElem hn, nats_append, List.map_append, ex, ey]; rfl
  · intro it it' r en I0
    simp only [deal.vandermonde_loop0.body, en, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, I0.1, by rw [I0.2, List.take_of_length_le (by simp)]⟩

/-- The pairs from the dealers A to the own party, each with the start of its row. -/
def Incoming (H : Here G) (count : ℕ) (A : List (Party G)) (pairs : List (Array Usize 2#usize)) (starts : List Usize) : Prop :=
  List.Forall₂ (fun (a : Array Usize 2#usize) (p : Party G × Party G) => nats a.val = [placeOf H.l.task p.1, placeOf H.l.task p.2]) pairs (A.map (·, H.l.party)) ∧
  List.Forall₂ (fun (s : Usize) j => s.val = count * H.l.task.dealers.idxOf j) starts A
/-- A draw on the streams from the dealers A adds each stream to its dealer's row. -/
theorem draw_in (S : Side L h) (hc : ChannelIs role true skew ch H) (hr : role ≠ .follower) (hN : H.Named X) {label : Str} {u : Use}
    (hu : u = .point b ∧ Labels label "point" ∨ u = .deal b ∧ Labels label "deal") {called : Slice U8}
    (hn : bytes called.val = text (if b then "kept" else "plain")) {A : List (Party G)} (hA : A.Sublist H.l.task.dealers) (hi : H.l.party ∉ A)
    {count : Usize} (hs : count.val ≤ 2 ^ 21) {pairs : Slice (Array Usize 2#usize)} {starts : Slice Usize} (hp : Incoming H count.val A pairs.val starts.val)
    (adds : Bool) {into : Slice F} (hg : Goods L into.val) (hl : into.val.length = count.val * H.l.task.dealers.length) :
    channel.Channel.draw (X := X.ext) I ch label called pairs adds count into starts ⦃ r => r.val.length = into.val.length ∧ Goods L r.val ∧
      ∀ k (hk : k < H.l.task.dealers.length), ∀ e < count.val, (r.val.map L.val).getD (count.val * k + e) 0 = (into.val.map L.val).getD (count.val * k + e) 0 +
        if H.l.task.dealers[k] ∈ A then (if adds then 1 else -1) * half h (nth ((H.own.streams H.l.task.dealers[k]).2 u) e) else 0 ⦄ := by
  have w := width_facts hc.group.sound
  have nd := (dealers_nodup H.l.task).sublist hA
  have ne (j) (hj : j ∈ A) : j ≠ H.l.party := fun e => hi (e ▸ hj)
  have other (j) (hj : j ∈ A) : otherOf H (j, H.l.party) = j := if_neg (ne j hj)
  have sl := hp.2.length_eq
  have st : ∀ k (hk : k < A.length), starts.val[k]!.val = count.val * H.l.task.dealers.idxOf A[k] := fun k hk => by
    rw [getElem!_pos starts.val k (sl ▸ hk)]; exact hp.2.get (sl ▸ hk) hk
  have lt (j) (hj : j ∈ A) : H.l.task.dealers.idxOf j < H.l.task.dealers.length := List.idxOf_lt_length_of_mem (hA.subset hj)
  refine spec_mono (hc.draw_spec (X := X) hr S hu hn hp.1 (fun p hp => by
      obtain ⟨j, hj, rfl⟩ := List.mem_map.1 hp
      exact ⟨.inr rfl, by rw [other j hj]; exact dealer_partner (hA.subset hj) (ne j hj)⟩) (by have := hA.length_le; simp; omega) adds hs hg (by simp [sl])
    fun k hk => by
      have hk : k < A.length := by simpa using hk
      have := Nat.mul_le_mul_left count.val (show H.l.task.dealers.idxOf A[k] + 1 ≤ H.l.task.dealers.length from lt _ (List.getElem_mem hk))
      rw [st k hk, hl]; exact this) fun r ⟨r1, r2, r3⟩ => ⟨r1, r2, fun k hk e he => ?_⟩
  have := Nat.mul_le_mul_left count.val (show k + 1 ≤ H.l.task.dealers.length from hk)
  rw [r3 _ (by rw [hl]; rw [Nat.mul_succ] at this; omega), List.length_map,
    blocks_sum he (fun k => starts.val[k]!.val) (fun k => H.l.task.dealers.idxOf (A.getD k H.l.party)) (fun k hk => by rw [st k hk, List.getD_eq_getElem _ _ hk])
      fun k e => (if adds then 1 else -1) * (A.map (·, H.l.party))[k]?.elim 0 fun p => half h (nth (H.arcAt X (otherOf H p) p.1 p.2 u) e)]
  congr 1
  have key : ∀ n (hn : n < A.length), H.l.task.dealers.idxOf (A.getD n H.l.party) = k ↔ A[n] = H.l.task.dealers[k] := fun n hn => by
    rw [List.getD_eq_getElem _ _ hn]
    exact ⟨fun a => by simp only [← a, List.getElem_idxOf], fun a => by rw [a, (dealers_nodup _).idxOf_getElem]⟩
  by_cases a : H.l.task.dealers[k] ∈ A
  · obtain ⟨n, hn, en⟩ := List.getElem_of_mem a
    rw [if_pos a, sum_eq_single n (fun m hm ne => if_neg fun u => ne ((List.Nodup.getElem_inj_iff nd).1 (((key m (mem_range.1 hm)).1 u).trans en.symm)))
      (fun u => absurd (mem_range.2 hn) u), if_pos ((key n hn).2 en)]
    simp only [List.getElem?_map, List.getElem?_eq_getElem hn, Option.map_some, Option.elim_some, en, other _ a,
      (hN.out (dealers_sub (hA.subset a)) (ne _ a) _).2]
  · rw [if_neg a]
    exact sum_eq_zero fun n hn => if_neg fun u => a ((key n (mem_range.1 hn)).1 u ▸ List.getElem_mem _)
theorem Incoming.push {a pairs} {count : ℕ} {A : List (Party G)} {starts : List Usize}
    (h : Incoming H count A pairs starts) {j : Party G} {s : Usize}
    (ha : nats a.val = [placeOf H.l.task j, placeOf H.l.task H.l.party]) (hs : s.val = count * H.l.task.dealers.idxOf j) :
    Incoming H count (A ++ [j]) (pairs ++ [a]) (starts ++ [s]) :=
  ⟨by rw [List.map_append]; exact List.rel_append h.1 (.cons ha .nil), List.rel_append h.2 (.cons hs .nil)⟩
theorem filter_at {α : Type} (l : List α) (p : α → Bool) {k : ℕ} (hk : k < l.length) (hp : p l[k]) :
    (l.filter p)[((l.take k).filter p).length]? = some l[k] := by
  conv_lhs => rw [← List.take_append_drop k l, List.filter_append, List.getElem?_append_right (by simp), List.drop_eq_getElem_cons hk,
    List.filter_cons_of_pos hp]
  simp
theorem sources_deal (hi : i ∈ t.dealtTo b) : (Field.deal b).sources t i = t.dealers.filter (t.Unseeded b · i) := by
  refine List.filter_congr fun j _ => ?_
  simp [Field.targets, hi]
/-- What a receiver holds from dealer j before the streams: its own row, a padded point, or nothing. -/
def before (H : Here G) (b : Bool) (j : Party G) : Vals :=
  if j = H.l.party then ownRow H b else if H.l.task.Unseeded b j H.l.party then H.handed b j else 0
theorem rowsL_push {ls : List (Party G)} {n k w} (hk : k < ls.length) {held y : List F} {z : Vals} (g1 : Goods L held)
    (g2 : held.map L.val = rowsL h (ls.take k) n w) (hy : HoldsIn L h y n z) (hz : ∀ e < n, half h (z e) = half h (w ls[k] e)) :
    Goods L (held ++ y) ∧ (held ++ y).map L.val = rowsL h (ls.take (k + 1)) n w := by
  obtain ⟨y1, y2⟩ := holdsIn_iff.1 (hy.congr hz)
  refine ⟨fun a ha => (List.mem_append.1 ha).elim (g1 a) (y1 a), ?_⟩
  rw [List.map_append, g2, y2, List.take_succ_eq_append_getElem hk]
  simp only [rowsL, List.flatMap_append, List.flatMap_cons, List.flatMap_nil, List.append_nil]
theorem deal_points_spec (S : Side L h) (C : Copies I) (hc : ChannelIs role true skew ch H) (hr : role ≠ .follower) (hN : H.Named X)
    (hd : DealIs d H.l.task b) (hi : H.l.party ∈ H.l.task.dealtTo b) (own : Slice F)
    (ho : H.l.party ∈ H.l.task.dealers → HoldsIn L h own.val (side h (dealings H.l.task b)) (ownRow H b)) {l : Link G} {e x common}
    (hl : LandedIs role l e x common) (ht : l.task = H.l.task) (hs : l.party = H.l.party) (n : Usize) (hf : l.fields[n.val]? = some (.deal b))
    (hh : ∀ j ≠ l.party, H.handed b j = l.received x b j) (start piece : Usize)
    (h0 : start.val = if h then Form.size [(false, (dealings H.l.task b).1)] else 0) (h1 : piece.val = (dealForm H.l.task b).size) :
    deal.Deal.points (X := X.ext) I d ch own e n start piece ⦃ r => HoldsIn L h (show alloc.vec.Vec F from r).val
      (side h (H.l.task.plan.count H.l.task b)) (H.l.task.plan.points H.l.task H.l.party H.own b) ⦄ := by
  have hg := hc.group; have so := hg.sound; have me := hc.me_eq hr; have mx := so.max
  have w := width_facts so
  have small := hd.small h
  have mf := List.mem_of_getElem? hf
  obtain ⟨pv, hx, -⟩ := hl.cut
  obtain ⟨nl, ef⟩ := List.getElem?_eq_some_iff.1 hf
  have nl' : n.val < e.fields.val.length := hl.count ▸ nl
  unfold deal.Deal.points
  refine spec_bind (dealings_spec S hd hg) fun count hcount => spec_bind hg.dealers_spec fun dl hdl => ?_
  have dll : dl.val.length = H.l.task.dealers.length := by simpa [placesOf] using congrArg List.length hdl
  step as ⟨c, ec⟩
  have hc' : FieldIs l c (.deal b) := by rw [ec, ← ef]; exact hl.fields.get nl' nl
  refine spec_bind (hc'.sources_spec hl.ok mf (j := l.party) (by rw [ht, hs]; exact hc.member) (by rw [ht, hs]; exact me) (by simp)) fun src hsrc => ?_
  have srcs := sources_deal hi
  rw [ht, hs, srcs] at hsrc
  refine spec_bind (S.of_spec count) fun v hv => ?_
  have sz : Form.size [(h, count.val)] ≤ 44 * 2 ^ 21 := by
    rw [Bits.size_one]; have := width_le h; have : count.val * width h ≤ 2 ^ 21 * 44 := Nat.mul_le_mul (by omega) (by omega); omega
  refine spec_bind (Bits.form_len_spec hv (by omega)) fun length hlen => ?_
  have b1 : count.val * H.l.task.dealers.length ≤ 2 ^ 21 * 128 := Nat.mul_le_mul (by omega) w.2.2
  step as ⟨i1, e1⟩
  step as ⟨i2, e2⟩
  simp only [secret_new, bind_tc_ok]
  refine spec_bind (Pₘ := fun (r : alloc.vec.Vec F × _ × _ × _ × _) => Goods L r.1.val ∧ r.1.val.map L.val = rowsL h H.l.task.dealers count.val (before H b) ∧
    Incoming H count.val (H.l.task.dealers.filter fun j => j ≠ H.l.party ∧ ¬ H.l.task.Unseeded b j H.l.party) r.2.1.val r.2.2.1.val ∧
    Incoming H count.val (H.l.task.dealers.filter (H.l.task.Unseeded b · H.l.party)) r.2.2.2.1.val r.2.2.2.2.val) ?_
    fun ⟨held, sd, sdAt, st, stAt⟩ ⟨g1, g2, g3, g4⟩ => ?_
  · unfold deal.Deal.points_loop
    refine index_loop _ (fun k (r : alloc.vec.Vec F × _ × _ × _ × _) => Goods L r.1.val ∧
      r.1.val.map L.val = rowsL h (H.l.task.dealers.take k) count.val (before H b) ∧
      Incoming H count.val ((H.l.task.dealers.take k).filter fun j => j ≠ H.l.party ∧ ¬ H.l.task.Unseeded b j H.l.party) r.2.1.val r.2.2.1.val ∧
      Incoming H count.val ((H.l.task.dealers.take k).filter (H.l.task.Unseeded b · H.l.party)) r.2.2.2.1.val r.2.2.2.2.val) _ _ _ _ (by simp)
      ⟨by simp [Goods], by simp [rowsL], ⟨.nil, .nil⟩, ⟨.nil, .nil⟩⟩ ?_ ?_
    · rintro k it it' ⟨held, sd, sdAt, st, stAt⟩ hk en ⟨g1, g2, g3, g4⟩
      dsimp only at g1 g2 g3 g4
      have hk : k.val < dl.val.length := by simpa using hk
      have hk' : k.val < H.l.task.dealers.length := dll ▸ hk
      have at' : dl.val[k.val].val = placeOf H.l.task H.l.task.dealers[k.val] := by
        have := congrArg (·[k.val]?) hdl
        simpa only [nats, placesOf, List.getElem?_map, List.getElem?_eq_getElem hk, List.getElem?_eq_getElem hk', Option.map_some,
          Option.some.injEq] using this
      have mj := dealers_sub (List.getElem_mem hk')
      have len : held.val.length = count.val * k.val := by
        rw [← List.length_map L.val, g2, rowsL_length, List.length_take, min_eq_left hk'.le]
      have b2 := Nat.mul_le_mul_left count.val (show k.val + 1 ≤ H.l.task.dealers.length from hk')
      rw [Nat.mul_succ] at b2
      have idx : H.l.task.dealers.idxOf H.l.task.dealers[k.val] = k.val := (dealers_nodup _).idxOf_getElem _ _
      have l3 := g3.1.length_eq; have l4 := g4.1.length_eq; have l5 := g3.2.length_eq; have l6 := g4.2.length_eq
      have u1 := List.length_filter_le (fun j => decide (j ≠ H.l.party ∧ ¬ H.l.task.Unseeded b j H.l.party)) (H.l.task.dealers.take k.val)
      have u2 := List.length_filter_le (fun j => decide (H.l.task.Unseeded b j H.l.party)) (H.l.task.dealers.take k.val)
      rw [List.length_map] at l3 l4; rw [List.length_take] at u1 u2
      simp only [List.take_succ_eq_append_getElem hk', List.filter_append]
      rw [← List.take_succ_eq_append_getElem hk']
      simp only [deal.Deal.points_loop.body, en, bind_tc_ok]
      step as ⟨y, ey⟩
      by_cases a : H.l.task.dealers[k.val] = H.l.party
      · rw [if_pos (UScalar.eq_of_val_eq (by rw [ey, at', a, me]))]
        have ho := ho (a ▸ List.getElem_mem hk')
        rw [← hcount] at ho
        refine spec_bind (C.extend held own (by rw [ho.length]; omega)) fun r er => (spec_ok _).2 ⟨_, rfl, ?_⟩
        have := rowsL_push hk' g1 g2 ho fun e _ => by rw [before, if_pos a]
        rw [← er] at this
        exact ⟨this.1, this.2, by simpa [a] using g3, by simpa [a, Task.Unseeded] using g4⟩
      rw [if_neg fun u => a (placeOf_inj mj (by rw [← at', ← ey, u, me]))]
      step as ⟨y1, ey1⟩
      refine spec_bind (has_spec _ _) fun q hq => ?_
      rw [deref_val, hsrc, ey1, at', placeOf_mem mj, List.mem_filter, decide_eq_true_eq, and_iff_right (List.getElem_mem hk')] at hq
      by_cases u : H.l.task.Unseeded b H.l.task.dealers[k.val] H.l.party
      · rw [if_pos (hq.2 u)]
        have sj : ((Field.deal b).sources l.task l.party)[st.len.val]? = some H.l.task.dealers[k.val] := by
          rw [ht, hs, srcs, show st.len.val = _ from (by simpa using l4)]; exact filter_at _ _ hk' (by simpa using u)
        refine spec_bind (hl.piece_spec hr hf (by simp) sj (by rw [h1, ht]; rfl)) fun p ep => ?_
        have pl : p.val.length = Form.size [(false, (dealings H.l.task b).1)] + Form.size [(true, (dealings H.l.task b).2)] := by
          rw [← bytes_length, ep, (piece_fits hl.ok hx mf (List.mem_of_getElem? sj)).length, ht]; simp [Field.pieceAt, Field.piece, dealForm, dealings, Form.size]
        have fit : start.val + length.val ≤ p.val.length := by
          rw [pl, h0, hlen, hcount]; cases h <;> simp [side]
        have pb : p.val.length ≤ Usize.max := p.property
        step as ⟨i3, e3⟩
        step as ⟨p', ep', lp'⟩
        simp only [secret_deref_mut, bind_tc_ok, uncurry_apply_pair]
        refine spec_bind (S.into_spec p' (n := count.val) (by rw [← hlen]; scalar_tac) held (by scalar_tac) (by omega)) fun r ⟨z, er, hz⟩ => ?_
        step as ⟨y2, ey2⟩
        step as ⟨st', es⟩
        step as ⟨i5, e5⟩
        step as ⟨stAt', es'⟩
        have := rowsL_push hk' g1 g2 hz fun e he => by
          rw [before, if_neg a, if_pos u, hh _ (hs ▸ a), handed_deal hl.ok hx rfl rfl (ht ▸ hd.plain) mf (List.mem_of_getElem? sj), ← ep, ep', ht,
            List.slice, bytes_take, bytes_drop, e3, Nat.add_sub_cancel_left, hlen, h0, hcount]
          rw [hcount] at he
          cases h
          · exact (congrArg (fun v : Vals => half false (v e)) (Check.unpack_vector (false, _) [(true, (dealings H.l.task b).2)] [] _)).trans (by
              rw [half_cut, if_pos (by simpa [span, side] using he), half_skip]; simp [Form.span]; rfl)
          · exact (congrArg (fun v : Vals => half true (v e)) (Check.unpack_vector (true, _) [] [(false, (dealings H.l.task b).1)] _)).trans (by
              rw [half_cut, if_pos (by simpa [span, side] using he), half_skip]; simp [Form.span, span]; rfl)
        rw [← er] at this
        refine ⟨_, rfl, this.1, this.2, by simpa [u] using g3, ?_⟩
        simp only [u, decide_true, List.filter_cons_of_pos, List.filter_nil, es, es']
        exact g4.push (by simp [nats, ey2, at', me]) (by rw [e5, idx])
      · rw [if_neg (mt hq.1 u)]
        refine spec_bind L.zero fun z hz => spec_bind (zeros_spec L hz count) fun v1 ⟨v2, v3, v4⟩ => ?_
        refine spec_bind (C.extend held v1.deref (by rw [deref_val]; omega)) fun r er => ?_
        step as ⟨y2, ey2⟩
        step as ⟨sd', es⟩
        step as ⟨i5, e5⟩
        step as ⟨sdAt', es'⟩
        have := rowsL_push hk' g1 g2 (y := v1.val) (z := 0) (holdsIn_iff.2 ⟨v3, by rw [v4]; simp⟩) fun e _ => by rw [before, if_neg a, if_neg u]
        rw [deref_val] at er
        rw [← er] at this
        refine ⟨_, rfl, this.1, this.2, ?_, by simpa [u] using g4⟩
        simp only [ne_eq, a, u, not_false_eq_true, and_self, decide_true, List.filter_cons_of_pos, List.filter_nil, es, es']
        exact g3.push (by simp [nats, ey2, at', me]) (by rw [e5, idx])
    · rintro it it' ⟨held, sd, sdAt, st, stAt⟩ en I0
      simp only [deal.Deal.points_loop.body, en, bind_tc_ok]
      rw [List.take_of_length_le (by simp [dll])] at I0
      exact (spec_ok _).2 ⟨_, rfl, I0⟩
  dsimp only at g1 g2 g3 g4
  have len : held.val.length = count.val * H.l.task.dealers.length := by rw [← List.length_map L.val, g2, rowsL_length]
  simp only [uncurry_apply_pair]
  refine spec_bind (deal_name_spec _) fun nm hnm => ?_
  rw [hd.kept] at hnm
  simp only [secret_deref_mut, secret_deref, bind_tc_ok, Std.lift, alloc.vec.Vec.deref_mut, uncurry_apply_pair]
  refine spec_bind (draw_in (b := b) S hc hr hN (.inl ⟨rfl, label_point⟩) (by rwa [deref_val])
    (A := H.l.task.dealers.filter fun j => j ≠ H.l.party ∧ ¬ H.l.task.Unseeded b j H.l.party) List.filter_sublist (by simp) (count := count) (by omega)
    (by rwa [deref_val, deref_val]) true (into := held.slice) g1 len) fun s4 ⟨a1, a2, a3⟩ => ?_
  refine spec_bind (deal_name_spec _) fun nm hnm => ?_
  rw [hd.kept] at hnm
  refine spec_bind (draw_in (b := b) S hc hr hN (.inr ⟨rfl, label_deal⟩) (by rwa [deref_val])
    (A := H.l.task.dealers.filter (H.l.task.Unseeded b · H.l.party)) List.filter_sublist (by simp [Task.Unseeded]) (count := count) (by omega)
    (by rwa [deref_val, deref_val]) false a2 (a1.trans len)) fun s9 ⟨c1, c2, c3⟩ => ?_
  replace c1 : s9.val.length = count.val * H.l.task.dealers.length := c1.trans (a1.trans len)
  have f := hg.f
  step as ⟨width, ew⟩
  replace ew : width.val = H.l.task.width := by scalar_tac
  refine spec_bind (deal_count_spec S hd) fun total ht' => spec_bind L.zero fun z hz => spec_bind (zeros_spec L hz total) fun u ⟨u1, u2, u3⟩ => ?_
  refine spec_bind (hg.points_spec dealers_sub (ps := dl.deref) (by rwa [deref_val])) fun pts ep => ?_
  refine spec_bind (vandermonde_spec L pts.deref width) fun ws ⟨w1, w2⟩ => ?_
  rw [deref_val, ep, ew] at w2
  have wl : ws.val.length = H.l.task.width := by simpa using congrArg List.length w2
  have dv : s9.val.length / count.val ≤ 128 := by rw [c1]; exact Nat.div_le_of_le_mul (Nat.mul_le_mul_left _ w.2.2)
  refine spec_bind (points_mix_spec (X := X.core) L _ count ws.deref u.slice _ (by rw [deref_val]; exact c2) (by rwa [deref_val]) u2
    (by rw [deref_val]; show s9.val.length / _ < _; omega) (by rw [deref_val]; show 64 * (s9.val.length / _) ≤ _; omega) fun e he r hr' => by
      have : width.val * e ≤ 128 * 2 ^ 21 := Nat.mul_le_mul (by omega) (by omega)
      rw [deref_val, wl] at hr'; simp; omega) fun out ⟨m1, m2, m3⟩ => (spec_ok _).2 (holdsIn_iff.2 ⟨m2, ?_⟩)
  replace m1 : out.val.length = total.val := m1.trans u1
  rw [deref_val, deref_val, w2] at m3
  show out.val.map L.val = _
  refine List.ext_getElem (by simp [m1, ht']) fun p h1 h2 => ?_
  have hp : p < total.val := by simpa [m1] using h1
  have hq : p / H.l.task.width < count.val := by
    rw [hcount, side_dealings, ← ht', Check.ceilDiv, Nat.lt_iff_add_one_le, Nat.le_div_iff_mul_le w.2.1, Nat.succ_mul]
    have := Nat.div_mul_le_self p H.l.task.width; omega
  have := mixL_getD_at (s9.val.map L.val) count.val ((List.range H.l.task.width).map fun k => (H.l.task.dealers.map G.point).map fun p : ℕ => (p : ZMod (modulus h)) ^ k)
    (u.val.map L.val) H.l.task.width 1 (by simpa using mixApart_rows count.val H.l.task.width) hq (r := p % H.l.task.width)
    (by simpa using Nat.mod_lt _ w.2.1) (by rw [one_mul, Nat.div_add_mod]; simpa [u1] using hp)
  rw [one_mul, Nat.div_add_mod] at this
  rw [← List.getD_eq_getElem _ 0 h1, m3]
  rw [show (Array.make 2#usize [width, 1#usize]).val[0]!.val = H.l.task.width by simp [ew], show (Array.make 2#usize [width, 1#usize]).val[1]!.val = 1 by simp]
  refine this.trans ?_
  rw [List.getElem_map, List.getElem_range, Plan.points, if_pos hi, outputs_half _ _ _ _ (by rw [ht'] at hp; exact hp),
    List.getD_eq_getElem _ _ (by simpa using Nat.mod_lt _ w.2.1), List.getElem_map, List.getElem_range, List.map_map,
    ← weighL_sum _ (dealers_nodup _)]
  congr 1
  refine List.ext_getElem (by simp [colL, c1, Nat.mul_div_cancel_left _ (Nat.zero_lt_of_lt hq)]) fun k k1 k2 => ?_
  have hk : k < H.l.task.dealers.length := by simpa using k2
  simp only [colL, List.getElem_map, List.getElem_range]
  rw [c3 k hk _ hq, a3 k hk _ hq, show held.slice.val = held.val from rfl, g2, rowsL_getD _ hk hq, before]
  by_cases a : H.l.task.dealers[k] = H.l.party
  · simp [a, Task.Unseeded, ownRow, hi]
  · by_cases u : H.l.task.Unseeded b H.l.task.dealers[k] H.l.party <;> simp [a, u, Here.own, sub_eq_add_neg]
end Refine.Helped
