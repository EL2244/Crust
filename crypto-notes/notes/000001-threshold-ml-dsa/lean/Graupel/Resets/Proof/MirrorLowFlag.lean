import Graupel.Resets.Proof.MirrorLowBase
/-! # Graupel under copies: no request sets the flag while the left side is alive -/
noncomputable section
namespace Graupel.Resets.Mirror
open Classical Finset Function Common Common.Hop Graupel.Proof Graupel.Falls
open Graupel.Falls.Mirror (HasTask HasBatch HasView HasInput task_inj batch_inj view_inj name_inj)
open Graupel.Falls.Wide (handle_eq)
open Graupel.Resets.Wide (Memory Step Grows Stands Live Content Fixed Handle Held handle plain upd_cases upd_isSome at'_kind at'_data live_data)
variable {E : Evaluator}

/-! ## The caps -/
theorem starts_le (w : World E) {U : Finset Start} (hU : ∀ x ∈ U, ∃ p ∈ w.procs, p.start = x) : #U ≤ w.blocks := by
  refine (card_le_card fun x u => List.mem_toFinset.2 (List.mem_map.2 (hU x u))).trans ?_
  rw [card_eq_sum_ones]
  exact sum_le_sum fun x _ => Nat.mul_pos (Nat.succ_pos _) (lt_max_of_lt_left one_pos)
theorem lists_le (w : World E) {U : Finset (Start × ByParty Digest)} (hU : ∀ z ∈ U, w.Keeps z.1 z.2) :
    ∑ z ∈ U, (z.1.task.extra.val + 1) ≤ w.blocks := by
  rw [← sum_fiberwise_of_maps_to (g := Prod.fst) (t := (w.procs.map (·.start)).toFinset) fun z u =>
    let ⟨p, a, b, _⟩ := hU z u; List.mem_toFinset.2 (List.mem_map.2 ⟨p, a, b⟩)]
  refine sum_le_sum fun x _ => ?_
  rw [sum_congr rfl (g := fun _ => x.task.extra.val + 1) fun z u => by rw [(mem_filter.1 u).2], sum_const, smul_eq_mul, mul_comm]
  refine Nat.mul_le_mul_left _ (le_max_of_le_right ?_)
  rw [← Set.ncard_coe_finset]
  refine Set.ncard_le_ncard_of_injOn Prod.snd (fun z u => ?_) fun z u z' u' e => ?_
  · have := mem_filter.1 (mem_coe.1 u); exact this.2 ▸ hU z this.1
  · exact Prod.ext ((mem_filter.1 (mem_coe.1 u)).2.trans (mem_filter.1 (mem_coe.1 u')).2.symm) e
theorem length_le {α β : Type} [Finite β] {l : List α} (n : l.Nodup) (f : α → β) (inj : ∀ x ∈ l, ∀ y ∈ l, f x = f y → x = y)
    {A : Set β} (h : ∀ x ∈ l, f x ∈ A) : l.length ≤ A.ncard := by
  rw [← List.toFinset_card_of_nodup n, ← Set.ncard_coe_finset]
  exact Set.ncard_le_ncard_of_injOn f (fun x u => h x (by simpa using u)) fun x u y v => inj x (by simpa using u) y (by simpa using v)

namespace Scene
variable {G : Scene E} {s : Real E} {m : Memory E} {p p' : Process E}
/-! ## Two processes with one order of steps -/
theorem took_same (o : Orderly (p.past ++ p'.past)) {r r' W W' msg msg' a} (t : G.Took s p r W msg) (t' : G.Took s p' r' W' msg')
    (u : a ∈ W.I) (u' : a ∈ W'.I) : r = r' ∧ W.view G.P = W'.view G.P := by
  obtain ⟨-, -, e, a1, a2, a3, _, _, a4⟩ := t
  obtain ⟨-, -, e', b1, b2, b3, _, _, b4⟩ := t'
  obtain rfl := o.takes e (List.mem_append_left _ a1) e' (List.mem_append_right _ b1) _ _ _ _ _ _ _ _ a3 b3 (.inr ⟨a, u, u'⟩)
  exact ⟨a2.symm.trans b2, (Output.openers.inj (a4.symm.trans b4)).1⟩
theorem told_same (o : Orderly (p.past ++ p'.past)) {r v v'} (t : Told p r v) (t' : Told p' r v') : v = v' := by
  obtain ⟨e, a1, a2, a3, a4⟩ := t
  obtain ⟨e', b1, b2, b3, b4⟩ := t'
  obtain rfl := o.tells e (List.mem_append_left _ a1) e' (List.mem_append_right _ b1) (a2.trans b2.symm) a4 b4
  exact Input.openers.inj (a3.symm.trans b3)
theorem shut_same (o : Orderly (p.past ++ p'.past)) {r y y' v v'} (t : G.Shut p r y v) (t' : G.Shut p' r y' v') : v = v' := by
  obtain ⟨e, a1, a2, a3, a4, -⟩ := t
  obtain ⟨e', b1, b2, b3, b4, -⟩ := t'
  obtain rfl := o.shuts e (List.mem_append_left _ a1) e' (List.mem_append_right _ b1) (a2.trans b2.symm) a4 b4
  exact Input.values.inj (a3.symm.trans b3)
theorem keeps_same (o : Orderly (p.past ++ p'.past)) {L L'} (t : p.Keeps L) (t' : p'.Keeps L') : L = L' := by
  obtain ⟨e, a1, a2, a3⟩ := t
  obtain ⟨e', b1, b2, b3⟩ := t'
  obtain rfl := o.keeps e (List.mem_append_left _ a1) e' (List.mem_append_right _ b1) a3 b3
  exact Input.coinCommitments.inj (a2.symm.trans b2)

/-! ## One batch on a list -/
theorem tossed_data {t L o B} (e : G.tossed t L o = some B) : ∃ coin blocks, B = ⟨t, L, coin, blocks⟩ := by
  unfold tossed at e; dsimp only at e; split_ifs at e; exact ⟨_, _, (Option.some.inj e).symm⟩
theorem tossed_same (bind : s.notes.Binding) {t L o o' B B'} (e : G.tossed t L o = some B) (e' : G.tossed t L o' = some B')
    (T : G.Tested s t o) (T' : G.Tested s t o') : B = B' := by
  unfold tossed at e e'; dsimp only at e e'
  split_ifs at e e' with c c'
  have v {st d r} (u : (G.D.passes st d r).isSome) : (G.D.seal st r).1 = d := by
    unfold Data.passes at u; split_ifs at u with q; exacts [q, nomatch u]
  have same (k) (u : k ∈ t.signers) : (o k).getD 0 = (o' k).getD 0 := bind _ (T k u) _ (T' k u) rfl rfl ((v (c k u)).trans (v (c' k u)).symm)
  rw [List.map_congr_left fun k u => by rw [same k ((Finset.mem_sort _).1 u)]] at e
  exact Option.some.inj (e.symm.trans e')
variable (h : G.Low s m)
include h
theorem Low.listed {x L k} (e : m.kept (x, L) = some k) : L x.party = some (G.commit x) ∧ ∃ p ∈ s.world.procs, p.start = x :=
  let ⟨_, _, y, _, a, _, _, b⟩ := h.good.slots.kept e; ⟨(h.slot x y a).1 ▸ b, (h.slot x y a).2.1⟩
theorem Low.once (so : G.Sound s) (al : G.Alive s) {x : Start} {L o y B} (e : m.kept (x, L) = some y) (q : G.tossed x.task L o = some B)
    (pre : HasBatch G.P s.notes.hashed B ∧ G.Tested s x.task o) : ¬ m.Twice G.P x y B := by
  rintro (⟨B', a, n⟩ | ⟨b, a, n⟩ | ⟨k, B', a, n, d⟩)
  · obtain ⟨o', c, d⟩ := ((h.kept x L y e).2 B' a).1
    exact n (tossed_same al.1.2.1 c q d pre.2)
  · obtain ⟨coin, blocks, rfl⟩ := tossed_data q
    obtain ⟨c, p, u, rfl⟩ := h.listed e
    obtain ⟨c', p', u', d⟩ := h.listed (h.good.slots.bound a).1
    obtain ⟨-, a1, a2⟩ := (so.honest p u).2.2
    obtain ⟨-, b1, b2⟩ := d ▸ (so.honest p' u').2.2
    exact n (congrArg (·.2.1) (al.1.2.2 _ b1 _ a1 (al.1.2.1 _ b2 _ a2 rfl rfl (Option.some.inj (c'.symm.trans c)))))
  · exact n (batch_inj al.1.1 (h.bound k B' a) pre.1 d)

/-! ## The good signer of a batch -/
theorem Low.order (one : OneOrder) (so : G.Sound s) (al : G.Alive s) {B : Fixed E} (n : (G.P.honest B.t.signers).Nonempty)
    (all : ∀ k ∈ G.P.honest B.t.signers, (m.bound (k, B)).isSome) :
    ∃ g ∈ G.P.honest B.t.signers, ∀ p p', Of s m p g B → Of s m p' g B → Orderly (p.past ++ p'.past) := by
  obtain ⟨g, u, o⟩ := one E G s B.t B.L so al ⟨n, fun k u => by
    obtain ⟨b, e⟩ := Option.isSome_iff_exists.1 (all k u)
    exact ⟨b.1, (h.kept _ _ _ (h.good.slots.bound e).1).1⟩⟩
  refine ⟨g, u, fun p p' ⟨a, b, c, d⟩ ⟨a', b', c', d'⟩ => o p a p' a' _ _ d d' ?_ ?_⟩
  exacts [d ▸ (h.listed (h.good.slots.bound c).1).1, d' ▸ (h.listed (h.good.slots.bound c').1).1]
/-- If all honest signers took the attempt on W, then w is fixed on W or may be fixed on it. -/
theorem Low.settles (one : OneOrder) (so : G.Sound s) (al : G.Alive s) {W : Content E} {a} (l : a ∈ W.I)
    (n : (G.P.honest W.t.signers).Nonempty) (all : ∀ k ∈ G.P.honest W.t.signers, (m.asked (k, W)).isSome)
    (new : m.settled (W.toFixed, a) ≠ some W) :
    m.settled (W.toFixed, a) = none ∧ W.toFixed ∈ m.born ∧ m.count < caps.tries ∧ ¬ m.Clashes G.P (.w W.toFixed a) := by
  obtain ⟨g, u, o⟩ := h.order one so al (B := W.toFixed) n fun k u => Option.isSome_iff_exists.2 (h.tied (all k u))
  obtain ⟨view, p, r, msg, a1, a2⟩ := h.took (all g u)
  have free : m.settled (W.toFixed, a) = none := Option.eq_none_iff_forall_ne_some.2 fun W' e => by
    obtain ⟨d, l', -, -, all', -⟩ := h.good.pads.settled e
    obtain ⟨-, p', r', msg', b1, b2⟩ := h.took (all' g u)
    exact new (h.good.chain.views W (h.good.chain.asked (all g u)).1 W' (h.good.chain.asked (all' g u)).1
      (took_same (o p p' a1 (d ▸ b1)) a2 b2 l l').2 ▸ e)
  refine ⟨free, ?_, ?_, fun ⟨y, c, d, e⟩ => d (name_inj al.1.1 (h.seen y c) (y := .w W.toFixed a) view.1 e)⟩
  · obtain ⟨b, e⟩ := h.tied (all g u)
    obtain ⟨⟨q, c1, c2, c3⟩, c⟩ := h.kept _ _ _ (h.good.slots.bound e).1
    refine (c _ rfl).2.resolve_right fun ⟨L', d, f⟩ => ?_
    obtain ⟨k, f⟩ := Option.isSome_iff_exists.1 f
    obtain ⟨q', d1, d2, d3⟩ := (h.kept _ _ _ f).1
    exact d (keeps_same (o q' q ⟨d1, b, e, d2⟩ ⟨c1, b, e, c2⟩) d3 c3)
  · obtain ⟨-, L, nd, len, mem⟩ := h.good.pads.count
    have taken {k} {V : Content E} {a} (u : (m.asked (k, V)).isSome) (l : a ∈ V.I) :
        (∃ k, (m.bound (k, V.toFixed)).isSome) ∧ (V.rid G.P, a) ∈ s.world.attempts :=
      let ⟨_, p, _, msg, ⟨b, _, c, _⟩, _, _, e, d, _, f, _⟩ := h.took u
      ⟨⟨k, Option.isSome_of_mem c⟩, p, b, e, d, _, _, msg, f, l⟩
    have each (z) (v : z ∈ (W.toFixed, a) :: L) : (∃ k, (m.bound (k, z.1)).isSome) ∧ (z.1.rid G.P, z.2) ∈ s.world.attempts := by
      rcases List.mem_cons.1 v with rfl | v
      · exact taken (all g u) l
      · obtain ⟨V, e⟩ := Option.isSome_iff_exists.1 ((mem z).1 v)
        obtain ⟨d, l', -, ⟨k, c⟩, all', -⟩ := h.good.pads.settled (B := z.1) (a := z.2) e
        exact d ▸ taken (all' k c) l'
    have := length_le (List.nodup_cons.2 ⟨fun v => by simpa [free] using (mem _).1 v, nd⟩) (fun z => (z.1.rid G.P, z.2))
      (fun z v z' v' e => let ⟨_, c⟩ := (each z v).1; let ⟨_, c'⟩ := (each z' v').1
        Prod.ext (h.good.slots.rid c c' (Prod.mk.inj e).1) (Prod.mk.inj e).2) fun z v => (each z v).2
    exact len ▸ this.trans al.2.2.2

/-! ## One closed input of each kind for an attempt -/
omit h in
/-- A process of party j sent on the input x. -/
def Came (G : Scene E) (s : Real E) (m : Memory E) (j : Party) (x : Wide.Input E) : Prop := ∃ z : Wide.Spot E, ∃ y ∈ m.live z, z.j = j ∧
  ∃ p r msg, Of s m p z.j z.W.toFixed ∧ G.Took s p r z.W msg ∧ Told p r z.o ∧ (x = y.onValue G.P ∨
    ∃ v', G.Shut p r y v' ∧ (x = y.onResponse G.P v' ∨ ∃ l' ∈ v' z.a, x = y.onLock G.P v' l'))
theorem Low.came {j x} (u : j ∈ m.book.sent x) (k : x.masked ≠ .w) : G.Came s m j x := by
  have := (h.good.pads.sent x j u).2
  cases x with
  | w => exact absurd rfl k
  | value =>
    obtain ⟨y, a, b, c⟩ := this; obtain ⟨v, c⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨-, p, r, msg, d, e, f⟩ := h.told _ v c
    exact ⟨_, y, a, rfl, p, r, msg, d, e, f, .inl b.symm⟩
  | lock =>
    obtain ⟨y, a, l', l, b, c⟩ := this; obtain ⟨v, c⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨-, p, r, msg, d, e, f, i⟩ := h.closed _ _ v c y a
    exact ⟨_, y, a, rfl, p, r, msg, d, e, f, .inr ⟨_, i, .inr ⟨l', l, b.symm⟩⟩⟩
  | response =>
    obtain ⟨y, a, b, c⟩ := this; obtain ⟨v, c⟩ := Option.isSome_iff_exists.1 c
    obtain ⟨-, p, r, msg, d, e, f, i⟩ := h.closed _ _ v c y a
    exact ⟨_, y, a, rfl, p, r, msg, d, e, f, .inr ⟨_, i, .inl b.symm⟩⟩
omit h in
theorem input_data {z : Wide.Spot E} {y} (e : m.live z = some y) {x : Wide.Input E} {Q : ByAttempt (Fin P4) → Prop}
    (k : x = y.onValue G.P ∨ ∃ v', Q v' ∧ (x = y.onResponse G.P v' ∨ ∃ l' ∈ v' z.a, x = y.onLock G.P v' l')) :
    x.batch = z.W.toFixed ∧ x.attempt = z.a := by
  obtain ⟨-, -, a, b, -⟩ := live_data e
  rcases k with rfl | ⟨_, -, rfl | ⟨_, -, rfl⟩⟩ <;> exact ⟨congrArg (·.toFixed) b, a⟩
theorem Low.same {g x x'} (c : G.Came s m g x) (c' : G.Came s m g x') (b : x'.batch = x.batch) (a : x'.attempt = x.attempt)
    (k : x'.masked = x.masked) (o : ∀ p p', Of s m p g x.batch → Of s m p' g x.batch → Orderly (p.past ++ p'.past)) : x' = x := by
  obtain ⟨⟨j, W, v, t⟩, y, e, rfl, p, r, msg, a1, a2, a3, a4⟩ := c
  obtain ⟨⟨j', W', v', t'⟩, y', e', rfl, p', r', msg', b1, b2, b3, b4⟩ := c'
  obtain ⟨d1, d2⟩ := input_data e a4; obtain ⟨d3, d4⟩ := input_data e' b4
  obtain rfl : t' = t := d4.symm.trans (a.trans d2)
  replace o := o p p' (d1 ▸ a1) (b ▸ d3 ▸ b1)
  have f := h.good.chain.steered (Option.isSome_of_mem (live_data e).2.2.2.2.2.2)
  have f' := h.good.chain.steered (Option.isSome_of_mem (live_data e').2.2.2.2.2.2)
  obtain ⟨rfl, q⟩ := took_same o a2 b2 f.2 f'.2
  obtain rfl := h.good.chain.views W (h.good.chain.asked (h.good.chain.sent f.1)).1 W' (h.good.chain.asked (h.good.chain.sent f'.1)).1 q
  obtain rfl : v = v' := told_same o a3 b3
  obtain rfl : y = y' := Option.some.inj (e.symm.trans e')
  rcases a4 with rfl | ⟨u, i, rfl | ⟨l, n, rfl⟩⟩ <;> rcases b4 with rfl | ⟨u', i', rfl | ⟨l', n', rfl⟩⟩ <;> try cases k
  · rfl
  · rw [shut_same o i i']
  · obtain rfl := shut_same o i i'
    rw [Option.some.inj (n.symm.trans n')]
theorem Low.unbarred (one : OneOrder) (so : G.Sound s) (al : G.Alive s) {j x} (c : G.Came s m j x) (k : x.masked ≠ .w)
    (hx : HasInput G.P s.notes.hashed x) : ¬ m.Bars G.P x j := by
  rintro (⟨y, u, n, e⟩ | ⟨last, y, u, n, b, a, d, all⟩)
  · exact n (name_inj al.1.1 (h.seen y u) hx e)
  have tied {i x} (c : G.Came s m i x) : (m.bound (i, x.batch)).isSome :=
    let ⟨_, _, e, q, _, _, _, _, _, _, v⟩ := c; q ▸ (input_data e v).1 ▸ (live_data e).2.2.2.2.2.1
  have all' {i} (v : i ∈ G.P.honest x.batch.t.signers) : G.Came s m i y := h.came (all (b ▸ v : i ∈ G.P.honest y.batch.t.signers)) (d ▸ k)
  obtain ⟨_, q⟩ := Option.isSome_iff_exists.1 (tied c)
  obtain ⟨g, v, o⟩ := h.order one so al ⟨j, (h.good.signer q).1⟩ fun i v => b ▸ tied (all' v)
  refine n (h.same ?_ (all' v) b a d o)
  by_cases e : g = j; exacts [e ▸ c, h.came (last (mem_erase.2 ⟨e, v⟩)) k]
end Scene
end Graupel.Resets.Mirror
