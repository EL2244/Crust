import Refine.Seed.Proof.SessionTop.Machine.Steps
import Refine.Seed.Proof.SessionTop.Machine.Calls
import Refine.Seed.Proof.SessionTop.Machine.Reading

/-! # One round of the two machines -/

noncomputable section
namespace Refine.Seed.SessionTop.Proof.Machine

open Aeneas Aeneas.Std varve Classical Finset Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed (through)
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Point Joins Dealing File dom members dealers missing
  nodes runOf pairs capsule streamTo sharing parts dealing checked receive said reopens share Whole column countedCtx
  echoCtx fileOf entries slices shownOf tableOf plain settle)
open Refine.Seed.Session.Proof
attribute [local irreducible] rising ofBlock toBlock List.ofFn lastingRing vec

variable {Pr : Type} [Fintype Pr] {st : setup.Setup} {G : Given Pr} {y : CDraws st G} {π : Pr}
  {m : Member (model st) (τ st G)}

/-- What holds of each process's state in the game while no inputs have met. -/
structure Good (y : CDraws st G) (π : Pr) (m : Member (model st) (τ st G)) : Prop where
  inv : Inv (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m)
  named : Named (vkOf y) m.joins
  canon : ∀ i, ∀ d ∈ m.held i, Canon y.1.2 (dom (p := model st) () m.joins) i d.1
  outside : ∀ h, ∀ x ∈ m.files h, ∀ j ∉ (model st).committee (), x j = none
  fresh : m.last = none → m = {}
  keyed : m.last ≠ none → (joinKey st G (vkOf y) π).isSome

theorem good_start : Good y π {} := ⟨inv_start, nofun, nofun, nofun, fun _ => rfl, fun h => absurd rfl h⟩

theorem none_of_map {α β : Type} {x : F → Option α} {g : F → α → β} (h : (fun j => (x j).map (g j)) = fun _ => none) :
    x = fun _ => none := funext fun j => Option.map_eq_none_iff.1 (congrFun h j)

theorem Good.facts (g : Good y π m) : Facts y.1.2 m := by
  have I := g.inv
  refine ⟨fun j x hx => (I.joined j _ (Option.mem_map_of_mem _ hx)).2.2.1, fun i d hd => ⟨?_, g.canon i d hd⟩,
    fun i d hd => ?_, fun i j hj => ?_, fun h x hx => ?_⟩
  · exact dom_sub _ (I.held i (by show ((m.held i).map _).isSome; rw [hd]; rfl))
  · obtain ⟨u, hu⟩ := I.counted i _ (Option.mem_map_of_mem _ hd)
    obtain ⟨⟨d', v⟩, h1, h2⟩ := Option.map_eq_some_iff.1 hu
    obtain ⟨h2, -⟩ := Prod.mk.inj h2
    obtain ⟨h2, h3⟩ := Prod.mk.inj h2
    refine ⟨v, h1.trans (congrArg (fun d => some (d, v)) (Prod.ext ?_ h3))⟩
    rw [← turn_turn (z := y.1.2) _ i d'.1, h2, turn_turn]
  · obtain ⟨a, b⟩ := (I.told i).1 j hj
    rw [members_down (eB := eB y π m.joins)] at a
    exact in_erase.2 ⟨b, a⟩
  · obtain ⟨a, b, c⟩ := I.filed h _ (Option.mem_map_of_mem _ hx)
    have b' : dom (p := model st) () x = (model st).committee () \ dom (p := model st) () m.counted :=
      ((dom_map x fun _ y => (ctBytes y.1, y.2)).symm.trans b).trans ((missing_down (eB := eB y π m.joins)).trans missing_eq)
    refine ⟨dom_sub _ a, fun j => ?_, fun j p hp => ?_⟩
    · rw [← b']
      refine ⟨fun k => mem_dom.2 ⟨?_, k⟩, fun k => (mem_dom.1 k).2⟩
      by_contra c
      rw [g.outside h x hx j c] at k
      cases k
    · have := c j _ (Option.mem_map_of_mem _ hp)
      rcases p with ⟨_ | u, v⟩
      · cases this
      · rfl

theorem joinList_eq (i : Inbox (model st) (τ st G)) :
    _root_.Seed.Session.Real.joinList (w := frame st G) () i = joinsIn () i := funext fun j => by
  unfold _root_.Seed.Session.Real.joinList joinsIn
  rcases i j with _ | ⟨b, a⟩
  · simp
  · cases b <;> simp [joinOf]

theorem context_congr {q q' : Plan (model st) (types st)} {e m} (h1 : q.run = q'.run) (h2 : q.id = q'.id)
    (h3 : q.counted = q'.counted) (h4 : q.fileId = q'.fileId) (h5 : q.echoed = q'.echoed) :
    _root_.Seed.Session.context q e m = _root_.Seed.Session.context q' e m := by
  unfold _root_.Seed.Session.context echoCtx countedCtx runOf
  rw [h1, h2, h3, h4, h5]

/-- The game's round on the inbox i. -/
abbrev roundB (y : CDraws st G) (π : Pr) (m : Member (model st) (τ st G)) (i : Inbox (model st) (τ st G)) :=
  _root_.Seed.Session.round (qB y) (eB y π (if m.last = some .join then
    _root_.Seed.Session.Real.joinList (w := frame st G) () i else m.joins)) m i

variable (ok : Ok st G)
include ok

theorem point_ne : G.point π ≠ 0 := fun h => by
  have := (mem_committee ok.2.1.2.1).1 (ok.2.2.2.1 π)
  rw [h, ZMod.val_zero] at this
  omega

theorem context_is (g : Good y π m) :
    contextOf st (_root_.Seed.Session.context (planOf (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m)) (eA y m π)
      (down (vkOf y) y.1.2 m)) = ctxB y π m := by
  have S := sim ok y m π g.named #(dealers (eA y m π) (down (vkOf y) y.1.2 m))
  have a := S.run_down (m := m)
  have b := S.counted_down (m := m) g.facts.canon
  have c := S.echo_facts (m := m) g.facts (files_are ok y m π _)
  rw [context_congr (q := planOf (HA y m π) st (πA y π) (down (vkOf y) y.1.2 m)) (q' := qA y m π #(dealers (eA y m π) (down (vkOf y) y.1.2 m))) rfl rfl rfl rfl rfl]
  unfold ctxB _root_.Seed.Session.context
  rw [a, b, c, show (down (vkOf y) y.1.2 m).last = m.last from rfl]
  rcases m.last with _ | s
  · rfl
  · cases s <;> rfl

variable (apart : Apart st G (vkOf y)) (g : Good y π m) (hk : (joinKey st G (vkOf y) π).isSome)
  {c : Dig} {b : List ℕ} {ms} (hb : Bytes b) (hm : messages (vkOf y) y.1.2 y.2.2 m π c b = some ms) {X}
  (hX : X = inboxOf (reading (vkOf y) y.1.2 y.2.2 m) st (proc G π 0) (down (vkOf y) y.1.2 m) ms)
include hb hm hX

theorem shape_joins (j ek u a) (h : X j = some (.join ek u, a)) : Bytes ek ∧ ek.length = 1568 ∧ G.base.kemValid ek ∧
    unname st G (vkOf y) (nameOf st G (vkOf y) u) = u := by
  obtain ⟨h1, h2, h3, h4, h5⟩ := shape_join hb hm hX h
  exact ⟨h1, h2, h3, unname_name ok y h4 h5⟩

theorem named_joins (M) : Named (vkOf y) (joinsIn () (up (vkOf y) y.1.2 M X)) := fun j x hx => by
  rcases joins_up (z := y.1.2) (shape_joins ok hb hm hX) M j with ⟨a, -⟩ | ⟨ek, u, a, -, b, -, -, d⟩
  · cases a.symm.trans hx
  · cases b.symm.trans hx
    exact ⟨a, by rw [d]⟩

include g in
theorem good_round {i m' o} (hi : i = up (vkOf y) y.1.2 (dom (p := model st) () m.joins) X) (e : roundB y π m i = some (m', o))
    (hk : (joinKey st G (vkOf y) π).isSome) (I : Inv (HA y m' π) st (πA y π) (down (vkOf y) y.1.2 m')) : Good y π m' := by
  obtain ⟨k1, k2, k3, k4, -⟩ := round_keeps _ _ _ e
  refine ⟨I, ?_, fun j d hd => ?_, fun h x hx => ?_, fun h => absurd h k1, fun _ => hk⟩
  · rw [k2]
    split_ifs
    · exact hi ▸ named_joins ok hb hm hX _
    · exact g.named
  · rw [k3] at hd
    rw [k2]
    by_cases h1 : m.last = some .deal
    · rw [if_pos h1] at hd
      rw [if_neg (by rw [h1]; nofun)]
      obtain ⟨r, hr, rfl⟩ := Option.map_eq_some_iff.1 hd
      obtain ⟨-, a, s, k⟩ := receive_some _ _ _ hr
      rw [hi] at k
      obtain ⟨d', a', k, e⟩ := up_deal k
      exact e ▸ (shape_deal hb hm hX k).1
    rw [if_neg h1] at hd
    split_ifs with h2
    · rw [none_of_map (g.inv.unheld (by show number m.last ≤ 2; rw [h2]; decide))] at hd
      cases hd
    · exact g.canon j d hd
  · rcases k4 with k4 | ⟨L, k4⟩ <;> rw [k4] at hx
    · exact g.outside h x hx
    · intro j hj
      rw [hi] at hx
      have := ((whole_ok (fun h y a => shape_file hb hm hX) _ (pick_some hx)).2.1 j).1
      rcases e : x j with _ | u
      · rfl
      · exact absurd (in_sdiff.1 (this (by rw [e]; rfl))).1 hj

include apart g hk in
theorem round_sim {i μ} (hi : i = up (vkOf y) y.1.2 (dom (p := model st) () m.joins) X)
    (hμ : μ = ((roundB y π m i).map (·.1)).getD m)
    (c1 : ∀ j a p s, i j = some (a, some p, s) → p.1.isSome → Clean y.1.2 p)
    (c2 : ∀ o ∈ roundB y π m i, ∀ j, ∀ p ∈ o.2.2.2.1 j, p.1.isSome → Clean y.1.2 p)
    (c3 : ∀ j a s l r k, i j = some (.answer a, s) → a l = some r → m.joins l = some k →
      ((kem G).encaps k.1 r.1).1.isSome → Clean y.1.2 (((kem G).encaps k.1 r.1).1, r.2)) :
    _root_.Seed.Session.round (qA y μ π #(dom (p := model st) () m.counted)) (eA y μ π) (down (vkOf y) y.1.2 m) X =
      outDown (vkOf y) y.1.2 (G.point π) (roundB y π m i) := by
  have n : Near μ m := by
    rcases e : roundB y π m i with _ | o <;> rw [hμ, e]
    · exact near_self m
    · exact near_round e
  have K := g.facts
  have I := g.inv
  have S : 2 ≤ number m.last → Sim (vkOf y) y.1.2 m.joins (qA y μ π #(dom (p := model st) () m.counted)) (eA y μ π) (qB y)
      (eB y π m.joins) := fun h => n.joins h ▸ sim ok y μ π (n.joins h ▸ g.named) _
  have P : number m.last ≤ 4 → _ := fun h => parts_are ok y μ π (n.early h) #(dom (p := model st) () m.counted)
  have hF : 5 ≤ number m.last → FilesAre (dom (p := model st) () m.counted) (qA y μ π #(dom (p := model st) () m.counted))
      (qB y) := fun h => n.counted (by omega) (by omega) ▸ files_are ok y μ π _
  have hS : 7 ≤ number m.last → SlicesAre (dom (p := model st) () m.counted) (qA y μ π #(dom (p := model st) () m.counted))
      (qB y) := fun h => by
    have := I.dealt (by show 5 ≤ number m.last; omega)
    rw [dealers_down (eB := eB y π m.joins)] at this
    rw [← n.counted (by omega) (by omega)]
    exact slices_are ok y μ π (n.late h) (n.counted (by omega) (by omega) ▸ this)
  have hf : number m.last ≤ 5 → m.files = fun _ => none := fun h => none_of_map (I.unfiled (.inl h))
  unfold roundB _root_.Seed.Session.round at hμ c2 ⊢
  rw [show (down (vkOf y) y.1.2 m).last = m.last from rfl]
  rcases hl : m.last with _ | s
  · exact join_sim (eB := eB y π _) (key_is ok y μ π _ _) (vk_is ok y μ π)
  cases s <;> simp only [hl, number, reduceCtorEq, Option.some.injEq, if_true, if_false] at S P hF hS hf hμ c2 ⊢
  · subst hi
    refine deal_sim (eB := eB y π _) (cast_val _) (key_is ok y μ π _ _) (name_is ok y μ π apart hk) (shape_joins ok hb hm hX)
      (none_of_map (I.unheld (by show number m.last ≤ 2; rw [hl]; decide)))
      (none_of_map (I.uncounted (by show number m.last ≤ 4; rw [hl]; decide))) ?_ _ fun o ho => ⟨?_, P (by omega), c2 o ho⟩
    · have := I.table
      rw [show (down (vkOf y) y.1.2 m).last = m.last from rfl, hl] at this
      simpa [down, number] using this
    · have e1 : μ = o.1 := hμ.trans (congrArg (fun o => (Option.map Prod.fst o).getD m) ho)
      have e2 : o.1.joins = joinsIn () (up (vkOf y) y.1.2 (dom (p := model st) () m.joins) X) := by
        rw [deal_eq, dealWith] at ho
        split_ifs at ho <;> cases ho
        rfl
      rw [joinList_eq, ← e2, ← e1]
      exact sim ok y μ π (by rw [e1, e2]; exact named_joins ok hb hm hX _) _
  · subst hi
    have e := (I.enough (by show 2 ≤ number m.last; rw [hl]; decide)).2
    refine state_sim (S (by omega)) K (P (by omega)) ?_ (point_ne ok) (fun i d a s h => ⟨(shape_deal hb hm hX h).2 a rfl,
      c1 i (.deal _) _ s (by rw [up, h]; rfl)⟩) fun i d a s h => (shape_deal hb hm hX h).1
    refine mem_dom.2 ⟨ok.2.2.2.1 π, ?_⟩
    rw [show ((πA y π).me : F) = G.point π from cast_val _] at e
    exact Option.isSome_map.symm.trans (congrArg Option.isSome e)
  · subst hi
    exact answer_sim (S (by omega)) K (hf (by omega))
  · subst hi
    refine file_sim (S (by omega)) K (P (by omega)) (hf (by omega)) fun i j a u s r k h1 h2 h3 =>
      c3 i a _ j r k (by rw [up, h1]; rfl) h2 h3 ((S (by omega)).encaps _ _ (K.valid j k h3)).1
  · subst hi
    exact echo_sim (S (by omega)) K (hF (by omega)) fun h y a => shape_file hb hm hX
  · subst hi
    exact coin_sim (S (by omega)) K (hF (by omega))
  · subst hi
    exact spread_sim (S (by omega)) K (hF (by omega)) (hS (by omega))
  · subst hi
    exact gather_sim (S (by omega)) K (hF (by omega)) (hS (by omega)) fun h x a s => shape_spread hb hm hX
  · subst hi
    refine show_sim (S (by omega)) K fun o ho t ht u => root_is ok y μ π ?_ _ u
    exact (congrArg Member.table (hμ.trans (congrArg (fun o => (Option.map Prod.fst o).getD m) ho))).trans ht
  · rfl

end Refine.Seed.SessionTop.Proof.Machine
