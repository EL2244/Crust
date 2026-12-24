import RimeCapped.Proof.Any.Rejection.ToSimRespondLaw
/-! # The step of the late box at a response -/
noncomputable section
namespace RimeCapped.Any.Teams.Follow
open Classical Finset Function Common Row
open Any.Core (Record Attempt Team Stage)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {g : Seed → Out} {key : Key G} {t : Shared G} {a : Name G → Held G.ρ} {b : Name G → Cell G}
  {τ : Name G → Sim.Toss G} {rs : Name G → Option Pair} {n m : Name G} {u : Try G} {T : Crew G} {I : Places G.ρ.m} {y : Bytes}

theorem armedOf_eq {s : Log G} (h : s.teams m = some T) :
    armedOf A key s τ rs m = if Armed (τ m) then some ⟨armOf A key m T (τ m).c, 0, none, rs m⟩ else none := by
  simp only [armedOf, h, Option.filter]; split_ifs <;> simp_all
theorem armedOf_update {s : Log G} (h : s.teams m = some T) (arm : Armed (τ m)) (z : Option Pair) : armedOf A key s τ (update rs m z) =
    update (armedOf A key s τ rs) m (some ⟨armOf A key m T (τ m).c, 0, none, z⟩) := funext fun k => by
  by_cases e : k = m
  · subst e; rw [armedOf_eq h, if_pos arm, update_self, update_self]
  · simp only [armedOf, update_of_ne e]
theorem deskOf_update {v : Known G} (arm : ¬ Armed (τ m)) (z : Option Pair) : deskOf A key v τ (update rs m z) = deskOf A key v τ rs := by
  simp only [deskOf, Desk.mk.injEq, true_and]
  funext k
  by_cases e : k = m
  · subst e; simp only [armedOf]; rcases v.1.log.teams k with _ | T <;> simp [Option.filter, arm]
  · simp only [armedOf, update_of_ne e]
/-- What a response shows. -/
theorem shown_eq {v : Known G} (h : Held G.ρ) (hm : u.team = some m) (hT : v.1.log.teams m = some T) (p : m.1 ∈ T.S.honest) (q : T.num m.1 = m.2) :
    (deskOf A key v τ rs).shown (entry τ h u) = (rs m).filter fun _ =>
      Armed (τ m) ∧ ∀ l ∈ T.S.honest, ∃ w, v.1.log.attempts (l, T.num l) = some w ∧ w.stage = .answered := by
  simp only [Desk.shown, entry, hm, deskOf]
  by_cases arm : Armed (τ m)
  · simp only [Option.filter_some, arm, decide_true, if_true, Option.bind_some, armedOf_eq hT, true_and]
    refine congrArg (Option.filter · _) (funext fun _ => decide_eq_decide.2 ?_)
    refine (arm_forall (x := ⟨T.S, T.num, 0⟩) p q fun k => ∃ e ∈ (v.1.log.attempts k).map (entry τ (v.2 k)), e.responded).trans
      (forall₂_congr fun l _ => ?_)
    rcases v.1.log.attempts (l, T.num l) with _ | w <;> simp [entry]
  · cases rs m <;> simp [Option.filter, arm]
theorem others_iff {s : Log G} (me : n ∈ members T) (u' : Try G) (st : u'.stage = .answered) :
    (∀ l ∈ T.S.honest, ∃ w, (s.put n u').attempts (l, T.num l) = some w ∧ w.stage = .answered) ↔ s.Others T.S T.num n.1 (·.stage = .answered) := by
  have ne {l} (h : l ≠ n.1) : (l, T.num l) ≠ n := fun e => h (congrArg Prod.fst e)
  refine ⟨fun h l hl => ?_, fun h l hl => ?_⟩
  · have := h l (mem_of_mem_erase hl)
    rwa [put_ne (ne (ne_of_mem_erase hl))] at this
  · by_cases e : l = n.1
    · subst e; rw [(mem_members.1 me).2]; exact ⟨u', put_self, st⟩
    · rw [put_ne (ne e)]; exact h l (mem_erase.2 ⟨e, hl⟩)
theorem desk_kept (W : Wf A key t) (hT : t.log.teams n = some T) (aim : T.aim = some (I, y)) (c : Challenge) :
    (deskOf A key (t, a) τ rs).kept n (armOf A key n T c) I = some (∑ l ∈ T.S.honest, (a (l, T.num l)).2) := by
  obtain ⟨p, q, -⟩ := W.member n T hT
  have e := (arm_forall (shown := key.shown) (t := img A key) (c := c) (x := ⟨T.S, T.num, 0⟩) p q fun k =>
    (((deskOf A key (t, a) τ rs).entries k).bind (·.refined.join)).bind (fun v => if v.1 = I then some v.2 else none) = some (a k).2).2 fun l hl => by
      obtain ⟨w, v, hw, hv, rfl, -⟩ := W.aimed n T I y hT aim l hl
      simp [deskOf, hw, entry, hv]
  refine (congrArg (fun f => Option.map (fun x => ∑ i, x i) (every f)) (funext e)).trans ?_
  rw [every_some, Option.map_some]
  exact congrArg some (arm_sum (x := ⟨T.S, T.num, 0⟩) p q fun k => (a k).2)
theorem desk_points (W : Wf A key t) (hT : t.log.teams n = some T) (c : Challenge) :
    ∑ l, point ((deskOf A key (t, a) τ rs).index ((armOf A key n T c).members n l)) = ∑ l ∈ T.S.honest, point (a (l, T.num l)).1 := by
  obtain ⟨p, q, all⟩ := W.member n T hT
  refine (arm_sum (x := ⟨T.S, T.num, 0⟩) p q fun k => point ((deskOf A key (t, a) τ rs).index k)).trans (sum_congr rfl fun l hl => ?_)
  obtain ⟨w, hw, -⟩ := all l hl
  simp [Desk.index, deskOf, hw, entry]
theorem desk_responded (z : Option (Box.Armed G × Pair)) {rs'} (h : armedOf A key t.log τ rs' =
    z.elim (armedOf A key t.log τ rs) fun x => update (armedOf A key t.log τ rs) n (some { x.1 with response := some x.2 })) :
    (deskOf A key (t, a) τ rs).responded n (entry τ (a n) u) I T.val z = deskOf A key (t.answered n u T I, a) τ rs' := by
  simp only [deskOf, Desk.responded, Shared.answered, Desk.mk.injEq]
  refine ⟨rfl, ?_, h.symm⟩
  rw [entries_put (a := a) fun _ _ => rfl]; simp [entry]
theorem late_answer (d : Desk G) (n : Name G) (c : Challenge) : lateBox A key (.respond n c) (d.on _ ()) =
    (d.ready n c).elim (.pure (none, d.on _ ())) fun u => u.refined.join.elim (.pure (none, d.on _ ())) fun y =>
      (((d.armed n).bind fun x => (d.kept n x.arm y.1).map (x, ·)).elim (.pure none) fun x =>
        (onSum G.ρ (x.1.arm.h + 1) A (turn G.ρ.υ1 G.ρ.υ2 x.1.arm.c (real (key.piece G.C)) - turn 1 1 x.1.arm.c (near (key.piece G.C)) +
          x.1.arm.shift) y.1 (x.1.arm.t + ∑ l, point (d.index (x.1.arm.members n l)) + modq x.2)).map fun z => some (x.1, z)).map fun z =>
        (some ((d.responded n u y.1 c z).shown u), (d.responded n u y.1 c z).on _ ()) := by
  refine (answer_respond false (source G key) A d () n c).trans ?_
  simp only [source, knows, own, zero_div, Bool.false_eq_true, if_false]
  rfl
theorem late_respond (F : Fit G κ ℓ) (R : Rests) (W : Wf A key t) (L : Link g key t.log a b τ rs) (am : t.Aimed n u .flagged T I y)
    (hm : u.team = some m) : lateBox A key (.respond n T.val) ((deskOf A key (t, a) τ rs).on _ ()) = if (t.books n.1).MayAnswer u.slot then
      (if m = n ∧ Armed (τ n) then (summedLaw A key t T I).map fun z => update rs n (some (z + lifted key T.val)) else .pure rs).map fun rs' =>
        (some ((rs' m).filter fun _ => Armed (τ m) ∧ t.log.Others T.S T.num n.1 (·.stage = .answered)),
          (deskOf A key (t.answered n u T I, a) τ rs').on _ ())
    else .pure (none, (deskOf A key (t, a) τ rs).on _ ()) := by
  obtain ⟨me, hI⟩ := W.aimed_self am
  obtain ⟨hu, st, ⟨m', hm', hT⟩, aim, k⟩ := am
  obtain rfl : m = m' := Option.some.inj (hm.symm.trans hm')
  obtain ⟨v, hv⟩ := Option.isSome_iff_exists.1 k
  obtain rfl := hI v hv
  obtain ⟨p, q, -⟩ := W.member m T hT
  have c : (τ m).c = T.val := L.after m T hT (by simp [aim])
  have peak : Peak G.ρ.P T.val := by
    obtain ⟨T', I', y', ⟨-, -, ⟨m', e, e'⟩, -⟩, ad, -⟩ := W.flagged n u hu (by simp [st])
    obtain rfl : m = m' := Option.some.inj (hm.symm.trans e)
    obtain rfl : T = T' := Option.some.inj (hT.symm.trans e')
    exact (F.row.1.passes _ (F.row.1.admits _ _ ad).1).2
  have ready : (deskOf A key (t, a) τ rs).ready n T.val = if (t.books n.1).MayAnswer u.slot then some (entry τ (a n) u) else none := by
    have : ∀ x ∈ (entry τ (a n) u).lead.bind (armedOf A key t.log τ rs), x.arm.c = T.val := fun x hx => by
      obtain ⟨k, h1, h2⟩ := Option.bind_eq_some_iff.1 hx
      obtain rfl : m = k := Option.some.inj (hm.symm.trans (Option.filter_eq_some_iff.1 h1).1)
      rw [armedOf_eq hT] at h2
      split_ifs at h2
      rw [← Option.some.inj h2]; exact c
    simp only [Desk.ready, deskOf, hu, Option.map_some, Option.filter_some]
    exact if_congr (decide_eq_true_iff.trans ⟨fun h => h.2.1, fun h => ⟨by simp [entry, st], h, peak, this⟩⟩) rfl rfl
  have shown (rs') : (deskOf A key (t.answered n u T v.I, a) τ rs').shown (entry τ (a n) u) =
      (rs' m).filter fun _ => Armed (τ m) ∧ t.log.Others T.S T.num n.1 (·.stage = .answered) := by
    rw [shown_eq (v := (t.answered n u T v.I, a)) _ hm hT p q]
    simp only [Shared.answered, others_iff me { u with stage := .answered } rfl]
  rw [late_answer, ready]
  split_ifs with may lead
  · obtain ⟨rfl, arm⟩ := lead
    have law := box_law (A := A) (key := key) F R (t := t) (T := T) (a := a) v.I fun l hl => by
      obtain ⟨w, v', hw, hv', -, s⟩ := W.aimed m T _ y hT aim l hl
      rw [hw]; exact L.point _ w hw (by simp [hv']) s
    have card : (armOf A key m T T.val).h + 1 = #T.S.honest := arm_card (x := ⟨T.S, T.num, 0⟩) p
    have e : (deskOf A key (t, a) τ rs).armed m = some ⟨armOf A key m T T.val, 0, none, rs m⟩ := by
      simp only [deskOf]; rw [armedOf_eq hT, if_pos arm, c]
    simp only [Option.elim_some, show (entry τ (a m) u).refined.join = some (v.I, (a m).2) by simp [entry, hv], e, Option.bind_some,
      desk_kept W hT aim, Option.map_some, desk_points W hT, card]
    refine ext_mean fun φ => ?_
    refine (mean_map ..).trans ((mean_map ..).trans ((congrArg (mean · _) law).trans ?_))
    simp only [mean_map]
    refine congrArg _ (funext fun z => ?_)
    rw [desk_responded (rs' := update rs m (some (z + lifted key T.val))) _ (by rw [armedOf_update hT arm, c]; rfl), shown]
  · have e : (deskOf A key (t, a) τ rs).armed n = none := by
      simp only [deskOf]
      rcases h : t.log.teams n with _ | T'
      · simp [armedOf, h]
      · obtain ⟨u', h1, h2⟩ := W.leader h
        obtain rfl : u = u' := Option.some.inj (hu.symm.trans h1)
        rw [armedOf_eq h, if_neg fun arm => lead ⟨Option.some.inj (hm.symm.trans h2), arm⟩]
    simp only [Option.elim_some, show (entry τ (a n) u).refined.join = some (v.I, (a n).2) by simp [entry, hv], e, Option.bind_none,
      Option.elim_none, PMF.pure_map]
    rw [desk_responded (rs' := rs) none rfl, shown]
  · rfl
end RimeCapped.Any.Teams.Follow
