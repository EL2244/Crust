import Ml87.Glaze.Moulin.Proof.Engine.RedrawGateView
import Ml87.Glaze.Moulin.Proof.Engine.RedrawPastView
-- A copy of `Moulin.Proof.Engine.RedrawPast`, cut to what is used here, with no constant changed.
open Common Moulin.Base
noncomputable section
namespace Moulin.Engine.Redraw
open Classical Finset
open scoped ENNReal
variable {G : Setup} {F : Face G} {ρ : Rules G} {s : Crs G} {π : Trapdoor G} {i : ℕ} {u u' : Secrets}

theorem values_of_fresh {t : Task G} {σ : Var → Fq} {R : Slot G → O} {z : Spot → Fq}
    (h : ∀ v, σ (.inl v) = z v - cell (R (.ph v.1)) v.2) : (scene ρ s t).values σ R = (ρ.lay t).exact z := by
  have e : (fun x : Spot => σ (.inl x) + cell (R (.ph x.1)) x.2) = z := funext fun x => by rw [h, sub_add_cancel]
  rw [← e]; rfl
variable {w w' : World G} {c : ℕ} {a a' : Run G} (hG : G.Ok) (h : Reach ρ s (mode (F := F) ρ s π i u false) w)
  (h' : Reach ρ s (mode (F := F) ρ s π i u' false) w') (hl : Linked ρ i u u' w w')

section
variable (ha : AtGate w c a) (hu : Under i a.dg)
include h hl ha hu
omit h in
theorem shares_near (h2 : 2 ≤ a.dg.2.length) {j : Party G} (hj : j ≠ a.party) :
    ((w'.run a.dg j).bind (·.kept)).elim 0 (·.σ) = ((w.run a.dg j).bind (·.kept)).elim 0 (·.σ) ∧
      ((w'.run a.dg j).bind (·.kept)).elim 0 (·.lo) = ((w.run a.dg j).bind (·.kept)).elim 0 (·.lo) := by
  rcases linked_find_rel hl (p := fun b => decide (b.party = j ∧ b.dg = a.dg)) (fun c a a' t => by rw [t.same])
    with ⟨e, e'⟩ | ⟨n, b, b', e, e', -, -, t⟩
  · rw [World.run, World.run, e, e']; exact ⟨rfl, rfl⟩
  · have e0 := List.find?_some e
    obtain ⟨e1, e2⟩ := of_decide_eq_true e0
    have hn : (honest b.dg.1.old).head? ≠ some b.party := fun k =>
      hj (e1 ▸ Option.some.inj (k.symm.trans (e2 ▸ ha.2.1)))
    rw [World.run, World.run, e, e', Option.bind_some, Option.bind_some,
      (t.2 (.inl (.inr ⟨e2 ▸ hu, e2 ▸ h2⟩))).kept.1]
    rcases b.kept with _ | κ
    · rw [Option.map_none]; exact ⟨rfl, rfl⟩
    · simp only [Option.map_some, Option.elim_some, move, if_neg hn, add_zero, and_self]
theorem holds_near (hs : Static ρ u u' a.dg.1) (ht : (w.nearTag .one a.dg.rid a.party).isSome) (j : Party G) :
    w'.holds a.dg j = w.holds a.dg j + shift ρ u u' a.dg.1 (some j) := by
  unfold World.holds
  by_cases hn : j ∈ a.dg.1.new
  · rw [if_pos hn, if_pos hn]
    have found (hC : j ∉ G.C) := seat_ended h ha (mem_sdiff.2 ⟨mem_union_right _ hn, hC⟩)
    rcases linked_find_rel hl (p := fun b => decide (b.party = j ∧ b.dg.rid.near = a.dg.rid.near))
      (fun c a a' t => by rw [t.same]) with ⟨e, e'⟩ | ⟨n, b, b', e, e', hb, -, t⟩
    · rw [e, e']
      by_cases hC : j ∈ G.C
      · rw [hs.2 j (mem_inter.2 ⟨hn, hC⟩), add_zero]
      · obtain ⟨c', b, κ, hb, e1, e2, -⟩ := found hC
        exact absurd (decide_eq_true ⟨e1, Digest.rid_of_near (Digest.near_of_held e2)⟩)
          (List.find?_eq_none.1 e b (List.mem_of_getElem? hb))
    · have e0 := List.find?_some e
      obtain ⟨e1, e2⟩ := of_decide_eq_true e0
      have hm := List.mem_of_getElem? hb
      obtain ⟨c', b₀, κ, hb₀, f1, f2, -, hE⟩ := found (e1 ▸ (mem_sdiff.1 (h.sane.seat b hm).2).2)
      replace f2 := Digest.near_of_held f2
      obtain rfl : b₀ = b := h.sane.eq_of_near (List.mem_of_getElem? hb₀) hm (f1.trans e1.symm) hE.ne
        (by rw [e2, Digest.rid_of_near f2])
      rw [e, e', Option.elim_some, Option.elim_some, (t.2 (.inl (.inr ⟨(under_of_near f2).2 hu, hE.long⟩))).given,
        if_pos hE.long, f1, Digest.fst_of_near f2]
  · rw [if_neg hn, if_neg hn]
    have one (k : Party G) : (w'.nearTag .one a.dg.rid k).elim 0 (·.dealing (some j)) =
        (w.nearTag .one a.dg.rid k).elim 0 (·.dealing (some j)) + if k = a.party then shift ρ u u' a.dg.1 (some j) else 0 := by
      rw [linked_tag_one hl]
      by_cases e : k = a.party
      · obtain ⟨τ, hτ⟩ := Option.isSome_iff_exists.1 ht
        rw [if_pos e, e, hτ, Option.map_some, if_pos ⟨ha.2.1, hu⟩, Option.elim_some, Option.elim_some]
        exact Pi.add_apply _ _ _
      · have hk : ¬ ((honest a.dg.1.old).head? = some k ∧ Under i a.dg) :=
          fun c => e (Option.some.inj (c.1.symm.trans ha.2.1))
        rw [if_neg e, add_zero]
        rcases w.nearTag .one a.dg.rid k with _ | τ
        · rw [Option.map_none]
        · rw [Option.map_some, if_neg hk]
    rw [sum_congr rfl fun k _ => one k, sum_add_distrib, sum_ite_eq', if_pos (head_honest ha.2.1).1]
end
include h h' hl
theorem past_near (ha : AtGate w i a) (ha' : w'.runs[i]? = some a') (hu : Under i a.dg) :
    past ρ s w' a' = past ρ s w a := by
  have hR := hl.rel ha.1 ha'
  have hS : Shifted ρ u u' a a' := hR.2 (.inl (.inl ⟨rfl, ha.2.1⟩))
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  have hκ' : a'.kept = some (move ρ u u' a.dg.1 a.party κ) := by rw [hS.kept.1, hκ, Option.map_some]
  have hE := ended h ha.1 hκ
  have hE' := ended h' ha' hκ'
  have hm := (head_honest ha.2.1).1
  have hparts : a'.parts ρ s = a.parts ρ s := by rw [hR.same]; rfl
  have hself : w.run a.dg a.party = some a := run_self h.sane (List.mem_of_getElem? ha.1) hE.ne
  have hself' : w'.run a.dg a.party = some a' := by
    rw [← hR.dg, ← hR.seat]; exact run_self h'.sane (List.mem_of_getElem? ha') hE'.ne
  have ht : (w.nearTag .one a.dg.rid a.party).isSome :=
    let ⟨τ, hτ, _⟩ := hE.seals (mem_sdiff.1 hm).1; World.nearTag_of_tag (Option.isSome_iff_exists.2 ⟨τ, hτ⟩)
  have hval := values_of_fresh (ρ := ρ) (s := s) (t := a.dg.1) (hE.fresh rfl ha.2.1)
  have hval' := values_of_fresh (ρ := ρ) (s := s) (t := a.dg.1) (hE'.fresh rfl (hR.leads.2 ha.2.1))
  rw [hparts] at hval'
  generalize hκ₁ : move ρ u u' a.dg.1 a.party κ = κ' at hκ' hval'
  have e1 : κ'.cells = κ.cells := by rw [← hκ₁, move]
  have e2 : κ'.seen = κ.seen := by rw [← hκ₁, move]
  have e3 : κ'.h = κ.h := by rw [← hκ₁, move]
  have e4 : κ'.out = κ.out := by rw [← hκ₁, move]
  have e5 : κ'.σ = κ.σ + ((ρ.lay a.dg.1).exact u'.1 - (ρ.lay a.dg.1).exact u.1) := by
    rw [← hκ₁, move, if_pos (show (honest a.dg.1.old).head? = some a.party from ha.2.1)]
  have hσ (j : Party G) : (if j ∈ a.dg.1.old \ G.C then ((w'.run a.dg j).bind (·.kept)).elim 0 (·.σ) else 0) =
      (if j ∈ a.dg.1.old \ G.C then ((w.run a.dg j).bind (·.kept)).elim 0 (·.σ) else 0) +
        if j = a.party then (ρ.lay a.dg.1).exact u'.1 - (ρ.lay a.dg.1).exact u.1 else 0 := by
    by_cases hj : j = a.party
    · rw [hj, if_pos hm, if_pos hm, if_pos rfl, hself, hself', Option.bind_some, Option.bind_some, hκ, hκ',
        Option.elim_some, Option.elim_some, e5]
    · rw [if_neg hj, add_zero, (shares_near hl ha hu hE.long hj).1]
  have hlo (j : Party G) : (if j ∈ (a.dg.1.old \ G.C).erase a.party then ((w'.run a.dg j).bind (·.kept)).elim 0 (·.lo) else 0) =
      if j ∈ (a.dg.1.old \ G.C).erase a.party then ((w.run a.dg j).bind (·.kept)).elim 0 (·.lo) else 0 :=
    ite_congr rfl (fun hj => (shares_near hl ha hu hE.long (ne_of_mem_erase hj)).2) fun _ => rfl
  have hoff (j : Party G) : w'.points ρ s a.dg (some j) - w'.dealt ρ s a.dg (some j) =
      w.points ρ s a.dg (some j) - w.dealt ρ s a.dg (some j) := by
    rw [World.points, World.points, holds_near h hl ha hu (hS.static ha.2.1) ht, linked_point_near hl hu ha.2.1 ht,
      add_sub_add_right_eq_sub]
  simp only [past, World.past, hκ, hκ', Option.getD_some, hR.dg, hR.seat, hparts, e1, e2, e3, hlo, hoff, hval, hval']
  congr 1
  funext o
  cases o with
  | none =>
    dsimp only
    rw [sum_congr rfl fun j _ => hσ j, sum_add_distrib, sum_ite_eq', if_pos (mem_univ _)]
    abel
  | some j =>
    dsimp only
    by_cases hj : j = a.party
    · rw [if_pos hj, if_pos hj]
    · rw [if_neg hj, if_neg hj, hσ, if_neg hj, add_zero]
include hG
theorem past_eq (ha : AtGate w c a) (ha' : w'.runs[c]? = some a') : AtGate w' c a' ∧ a'.dg = a.dg ∧
    a'.kept.bind (·.out) = a.kept.bind (·.out) ∧ past ρ s w' a' = past ρ s w a ∧
    (c ≠ i → hid ρ s i u' c a' = hid ρ s i u c a) := by
  have _ := hG
  have hR := hl.rel ha.1 ha'
  obtain ⟨κ, hκ⟩ := Option.isSome_iff_exists.1 ha.2.2.1
  have hd : a.dg.2 ≠ [] := (ended h ha.1 hκ).ne
  obtain ⟨r, hr⟩ : ∃ r, a.dg.2.getLast? = some r := ⟨_, List.getLast?_eq_some_getLast hd⟩
  have hn := (h.sane.nonce c a ha.1 r hr).1
  have hA : AtGate w' c a' :=
    ⟨ha', hR.leads.2 ha.2.1, by rw [hR.kept]; exact ha.2.2.1, by rw [hR.dg, hl.tagged]; exact ha.2.2.2⟩
  by_cases hc : c = i
  · subst hc
    refine ⟨hA, hR.dg, ?_, past_near h h' hl ha ha' ⟨r, hr, a.party, ha.2.1, hn⟩, fun k => absurd rfl k⟩
    rw [(hR.2 (.inl (.inl ⟨rfl, ha.2.1⟩))).kept.1, hκ, Option.map_some, Option.bind_some, Option.bind_some, move]
  · have hu : ¬ Under i a.dg := fun ⟨r', hr', k, hk, e⟩ => by
      obtain rfl := Option.some.inj (hr.symm.trans hr')
      obtain rfl := Option.some.inj (ha.2.1.symm.trans hk)
      exact hc (Sum.inl.inj (hn.symm.trans e))
    obtain rfl : a' = a := hR.1 fun m => m.elim (fun m => hc m.1) fun m => hu m.1
    obtain ⟨hrun, -, hpt, hpts⟩ := linked_far (s := s) hl h.sane hd hu
    refine ⟨hA, rfl, rfl, ?_, fun _ => ?_⟩
    · simp only [past, World.past, World.dealt, hrun, hpt, hpts]
    · simp only [hid, looseOf, hc, false_and, if_false]
omit h h' hl hG in
theorem given_symm (p : Account G) (hu : p.Agrees u u) (hu' : p.Agrees u' u') :
    prior u * given prior (p.Agrees u) u' = prior u' * given prior (p.Agrees u') u := by
  have m := mem_support_prior u; have m' := mem_support_prior u'
  generalize prior = ν at m m'
  rw [given_apply ⟨u, m, hu⟩, given_apply ⟨u', m', hu'⟩]
  by_cases k : p.Agrees u u'
  · have e : p.Agrees u = p.Agrees u' := funext fun z => propext
      ⟨fun ⟨x, y, v⟩ => ⟨x, y, fun r hr => ⟨(v r hr).1, fun c hc =>
        ((v r hr).2 c hc).trans ((k.2.2 r hr).2 c hc).symm⟩⟩,
      fun ⟨x, y, v⟩ => ⟨x, y, fun r hr => ⟨(v r hr).1, fun c hc => ((v r hr).2 c hc).trans ((k.2.2 r hr).2 c hc)⟩⟩⟩
    rw [if_pos k, if_pos (e ▸ hu), e, mul_left_comm]
  · have k' : ¬ p.Agrees u' u := fun v =>
      k ⟨hu'.1, hu'.2.1, fun r hr => ⟨(hu'.2.2 r hr).1, fun c hc => ((v.2.2 r hr).2 c hc).symm⟩⟩
    rw [if_neg k, if_neg k', zero_mul, zero_mul, mul_zero, mul_zero]
end Moulin.Engine.Redraw
