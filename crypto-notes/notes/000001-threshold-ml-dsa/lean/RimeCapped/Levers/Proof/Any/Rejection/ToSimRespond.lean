import RimeCapped.Levers.Proof.Any.Rejection.ToSimRespondBox
import RimeCapped.Levers.Proof.Any.Rejection.ToSimAct
/-! # The simulator follows the early game at a response -/
noncomputable section
namespace RimeCapped.Levers.Any.Teams.Follow
open Classical Finset Function Common Levers.Row
open Any.Core (Record Attempt Team Stage)
open scoped ENNReal
variable {G : Sharing} {κ : Choice} {ℓ : ℕ} {A : Mat} {g : Seed → Out} {key : Key G} {p : PMF (Option Out)} {t : Shared G} {a : Name G → Held G.ρ} {b : Name G → Cell G}
  {τ : Name G → Sim.Toss G} {rs : Name G → Option Pair} {n m : Name G} {u : Try G}

/-- A response changes the stored sum of the team m at most. -/
theorem Link.answered {rs' : Name G → Option Pair} (L : Link g key t.log a b τ rs) (hu : t.log.attempts n = some u) (st : u.stage = .flagged)
    (z : Option Pair) (hr : ∀ k, k ≠ m → rs' k = rs k) (waits : m ≠ n → z = none ∨ z = (b m).2.2)
    (own : ∀ T, t.log.teams n = some T → m = n)
    (drew : ∀ T, t.log.teams m = some T → (∀ l ∈ T.S.honest, ∃ v, (t.log.put n { u with stage := .answered }).attempts (l, T.num l) = some v ∧
      v.stage = .answered) ∨ (m ≠ n ∧ z = (b m).2.2 ∧ rs' m = rs m) ∨ ∃ x, z = some x ∧ (Armed (τ m) ∧ armC (τ m) = T.val → rs' m = some (x + lifted key T.val))) :
    Link g key (t.log.put n { u with stage := .answered }) a (update b m ((b m).1, (b m).2.1, z)) τ rs' := by
  refine L.put hu rfl (fun _ _ => rfl) (fun k _ => L.point n u hu k (by simp [st])) (fun k hk _ => L.set n u k hu hk (by simp [st]))
    (fun h => absurd (by simp) h) (fun k => ?_) (fun k v hv s => ?_) fun k v T hv s hT => ?_
  · by_cases e : k = m
    · subst e; rw [update_self]; exact ⟨rfl, rfl⟩
    · rw [update_of_ne e]; exact ⟨rfl, rfl⟩
  · rcases put_cases hv with ⟨rfl, rfl⟩ | ⟨e, hv⟩
    · exact absurd rfl s
    by_cases e' : k = m
    · subst e'; rw [update_self]; exact (waits e).elim id (·.trans (L.waits k v hv s))
    · rw [update_of_ne e']; exact L.waits k v hv s
  · have old (e : k ≠ n) := (L.drew k v T ((put_ne e).symm.trans hv) s hT).imp_left fun h l hl =>
      put_answered (u' := { u with stage := .answered }) hu (by simp [st]) (h l hl)
    by_cases e' : k = m
    · subst e'
      rw [update_self]
      rcases drew T hT with h | ⟨e, rfl, h⟩ | h
      exacts [.inl h, h ▸ old e, .inr h]
    · rw [update_of_ne e', hr k e']
      exact old fun e => e' ((own T (e ▸ hT)).trans e.symm).symm
theorem follows_respond (F : Fit G κ ℓ) (R : Rests) (n : Name G) : Follows A g key κ p (.respond n) := by
  intro ⟨⟨t, a⟩, b⟩ τ rs W T Φ K w L L' _ H
  have stay := H none ((t, a), b) τ rs W T L L'
  dsimp only at w L L' stay
  rw [mean_host]
  simp only [plan, Sim.answer]
  rw [show (simOf A key (t, a) τ W).log = recast t.log a τ from rfl, recast_member]
  rcases hx : t.log.member n .flagged with _ | ⟨u, C, ⟨I, y⟩, v⟩
  · simpa only [Option.filter_none, Option.elim_none, Option.map_none, earlyAct, mean_pure, pure_bind] using stay
  obtain ⟨hu, st, ⟨m, hm, hC⟩, aim, hv⟩ := member_eq.1 hx
  dsimp only at hu st hm hC aim hv
  have am : t.Aimed n u .flagged C I y := ⟨hu, st, ⟨m, hm, hC⟩, aim, by simp [hv]⟩
  have me := (w.aimed_self am).1
  have c : (τ m).c = C.val := L'.after m C hC (by simp [aim])
  have own (C') (h : t.log.teams n = some C') : m = n := by
    obtain ⟨u', h1, h2⟩ := w.leader h
    obtain rfl : u = u' := Option.some.inj (hu.symm.trans h1)
    exact Option.some.inj (hm.symm.trans h2)
  have next (r : Option Pair) (t' : Shared G) (b' rs') (e : t' = t.answered n u C I ∨ t' = t.released κ key n u C I)
      (l : Link g key (t.log.put n { u with stage := .answered }) a b' τ rs') :
      Φ (some (r.map fun z => z.1 + ∑ l ∈ C.S.honest, scale C.val (key.shown.answering l C.S)), (t', a), b') ≤
        worth (lateBox A key) (K (some (r.map fun z => z.1 + ∑ l ∈ C.S.honest, scale C.val (key.shown.answering l C.S)),
          { simOf A key (t, a) τ W with log := (recast t.log a τ).put n { simTry (a n) u with stage := .answered } })) T
          ((deskOf A key (t.answered n u C I, a) τ rs').on _ ()) := by
    have s : { simOf A key (t, a) τ W with log := (recast t.log a τ).put n { simTry (a n) u with stage := .answered } } =
        simOf A key (t.answered n u C I, a) τ W := by
      simp only [simOf, Shared.answered, ← recast_put']; rfl
    rw [s]
    rcases e with rfl | rfl <;> exact H _ _ τ rs' W T ⟨L.1, L.2, L.3⟩ l
  simp only [Option.map_some, Option.elim_some, hm, Option.getD_some, simTeam, c, bind_assoc, pure_bind, worthAt, Option.filter_some]
  have swap (c') (h : c' = C.val) (s) : @Eq (PMF (Option (Option Pair) × Box.State (source G key))) (lateBox A key (.respond n c') s)
    (lateBox A key (.respond n C.val) s) := by subst h; rfl
  have step := (swap _ c _).trans (late_respond F R w L' am hm)
  rw [worth_box]
  refine le_of_le_of_eq ?_ (congrArg (mean · _) step).symm
  by_cases may : (t.books n.1).MayAnswer u.slot
  swap
  · simp only [may, decide_false, Bool.false_eq_true, if_false, Option.elim_none, earlyAct, mean_pure, Option.map_none, Option.isSome_none]
    exact stay
  simp only [may, decide_true, if_true, Option.elim_some, mean_map, Option.map_some, Option.isSome_some]
  by_cases last : t.log.Others C.S C.num n.1 (·.stage = .answered)
  · have all := (others_iff me { u with stage := .answered } rfl).2 last
    have view := w.release_view (n := n) (u := u) (T := C) (I := I) (And.intro ⟨y, am⟩ ⟨may, last⟩)
    obtain ⟨arm, arm'⟩ : Armed (τ m) ∧ armC (τ m) = C.val := L'.all m C hC (by simp [aim]) fun l hl => by
        obtain ⟨u', p, q, -⟩ := view l hl
        obtain ⟨u'', p', q'⟩ := (w.member m C hC).2.2 l hl
        obtain rfl : u' = u'' := Option.some.inj (p.symm.trans p')
        exact L'.set _ u' m p q' q
    have link (rs') (hr : ∀ k, k ≠ m → rs' k = rs k) := L'.answered (m := m) (rs' := rs') hu st none hr (fun _ => .inl rfl) own fun C' h =>
      .inl (by obtain rfl : C = C' := Option.some.inj (hC.symm.trans h); exact all)
    simp only [last, if_true, earlyAct, hm, Option.getD_some, mean_map, arm, and_self, decide_true, response_eq F R]
    by_cases e : m = n
    · subst e
      simp only [L'.waits m u hu (by simp [st]), Option.elim_none, arm, arm', and_self, if_true, mean_map, update_self, Option.filter_some, if_true]
      exact mean_mono _ fun z _ => next (some _) _ _ _ (.inr rfl) (link _ fun k hk => update_of_ne hk ..)
    · obtain ⟨p, q, -⟩ := w.member m C hC
      obtain ⟨u', hu', s'⟩ := last m.1 (mem_erase.2 ⟨fun h => e (Prod.ext h (by rw [← q, h, (mem_members.1 me).2])), p⟩)
      rw [q] at hu'
      obtain h | ⟨z, hz, hr⟩ := L'.drew m u' C hu' s' hC
      · obtain ⟨u'', p', q'⟩ := h _ (mem_members.1 me).1
        rw [(mem_members.1 me).2, hu] at p'
        rw [← Option.some.inj p', st] at q'; cases q'
      simp only [hz, Option.elim_some, mean_pure, e, false_and, if_false, hr ⟨arm, arm'⟩, Option.filter_some, if_true]
      exact next (some _) _ _ _ (.inr rfl) (link _ fun _ _ => rfl)
  · have no (x : Option Pair) : x.filter (fun _ => false) = none := by cases x <;> rfl
    simp only [last, if_false, earlyAct, hm, and_false, decide_false, no, Option.some.injEq]
    by_cases e : m = n
    · subst e
      have link (z : Pair) (rs') (hr : ∀ k, k ≠ m → rs' k = rs k) (h : Armed (τ m) ∧ armC (τ m) = C.val → rs' m = some (z + lifted key C.val)) :=
        L'.answered (m := m) (rs' := rs') hu st (some z) hr (fun h => absurd rfl h) own fun C' h' =>
          .inr (.inr ⟨z, rfl, by obtain rfl : C = C' := Option.some.inj (hC.symm.trans h'); exact h⟩)
      simp only [if_true, true_and, mean_map]
      split_ifs with arm
      · rw [mean_map]; exact mean_mono _ fun z _ => next none _ _ _ (.inl rfl) (link z _ (fun k hk => update_of_ne hk ..) fun _ => update_self ..)
      · rw [mean_pure]
        exact mean_le _ fun z _ => next none _ _ _ (.inl rfl) (link z rs (fun _ _ => rfl) fun h => absurd h arm)
    · simp only [e, if_false, false_and, mean_pure]
      have link := L'.answered (m := m) (rs' := rs) hu st (b m).2.2 (fun _ _ => rfl) (fun _ => .inr rfl) own fun _ _ => .inr (.inl ⟨e, rfl, rfl⟩)
      rw [update_eq_self] at link
      exact next none _ _ _ (.inl rfl) link
end RimeCapped.Levers.Any.Teams.Follow
