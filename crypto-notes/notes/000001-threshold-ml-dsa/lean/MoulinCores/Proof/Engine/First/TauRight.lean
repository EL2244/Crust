import MoulinCores.Proof.Engine.First.TauMoves

/-! # The copy with uniform values at loose places is the translator's own copy -/
noncomputable section
namespace MoulinCores.Run.TauRight
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Frame Over Unread LateRight Core Wired
open scoped ENNReal
variable [D : Draws] {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} {N : Counts} {X : F.Rules C C'}

theorem bare_tagged {f : (F.setting C C').Func} (z : Zero f) (d) : Bare ((tagged 0 0 d f).store.at none) := by
  have low {t : (F.setting C C').Store} (h : Bare (t.at none)) (l y) : Bare ((t.put .low l 0 y).at none) := by
    unfold Store.put
    split_ifs
    · refine ⟨fun i => ?_, fun i => by simpa [Store.at] using h.2 i⟩
      by_cases a : i = l
      · subst a; simp [Store.at]
      · simp only [Store.at, update_self]; simp only [Function.update, dif_neg a]; exact h.1 i
    · exact h
  have high {t : (F.setting C C').Store} (h : Bare (t.at none)) (l y) : Bare ((t.put .high l 0 y).at none) := by
    unfold Store.put
    split_ifs
    · refine ⟨fun i => by simpa [Store.at] using h.1 i, fun i => ?_⟩
      by_cases a : i = l
      · subst a; simp [Store.at]
      · simp only [Store.at, update_self]; simp only [Function.update, dif_neg a]; exact h.2 i
    · exact h
  exact List.foldlRecOn (motive := fun t => Bare (Store.at t none)) _ _
    (List.foldlRecOn (motive := fun t => Bare (Store.at t none)) _ _ z.1 fun _ a _ _ => low a ..) fun _ a _ _ => high a ..
/-- What a signer holds reads the shown values at tags of its own batch alone. -/
theorem held_own {c : F.Copy C C'} (h : LateRight.Good X c) (z : Zero c.func) (m key w k j a ν κ) :
    @heldR (D.withTau F (tauS X c.func m)) p F C C' key c w k j a ν κ = @heldR (D.withTau F (ownTau c)) p F C C' key c w k j a ν κ := by
  unfold heldR
  dsimp only
  congr 1
  funext v
  by_cases e : a.2 < F.most ∧ ∃ o, c.orders[a.1]? = some o ∧ ∀ h, o.Tags ⟨a.2, h⟩ v
  · have : First.replies ((c.name a.1).elim 0 (tauS X c.func m)) a.2 v = First.replies ((c.name a.1).elim 0 (ownTau c)) a.2 v := by
      cases hn : c.name a.1 with
      | none => rfl
      | some rid =>
        obtain ⟨lt, o, ho, tg⟩ := e
        obtain ⟨o', ho', x⟩ := h.named _ rid hn
        obtain rfl := Option.some.inj (ho.symm.trans ho')
        obtain ⟨B, hB, hx⟩ := Option.map_eq_some_iff.1 x
        obtain ⟨-, o', hx', -, hr⟩ := h.inv.records rid B hB
        obtain rfl := Sum.inl.inj (hx.symm.trans hx')
        have one (y) (l : (o.program' (X.layout o)).Loose y) : tauS X c.func m rid y = ownTau c rid y := by
          rw [tauS, if_pos ⟨o, x, l⟩, allAt_record h.inv hB, ownTau, hB, Option.elim_some, show B.req.prog = o.program' (X.layout o) from congrArg (·.prog) hr]
          exact (truth_bare (h := B.hand _) (z.records rid B hB) l ..).symm
        simp only [First.replies, dif_pos lt, Option.elim_some]
        rw [one _ ⟨_, _, _, role_tagLow (tg lt)⟩, one _ ⟨_, _, _, role_tagTop (tg lt)⟩]
    rw [dif_pos e, dif_pos e, Draws.withTau_tau, Draws.withTau_tau, this]
  · rw [dif_neg e, dif_neg e]
theorem extra_own {c : F.Copy C C'} (h : LateRight.Good X c) (z : Zero c.func) (m key x w k) :
    @extraR (D.withTau F (tauS X c.func m)) p F C C' N key x ((c, w), k) = extraT N key x ((c, w), k) := by
  cases x with
  | signer j a ν κ => exact congrArg (fun y => pure (Core.guard c.toFront j a ν κ y, (c, w), k)) (held_own h z ..)
  | _ => rfl

theorem _root_.MoulinCores.Run.tauRight : TauRight := by
  intro p F C C' X N key A g
  let E (x : Core.Q F C C') (u : (Core.Right F C C' × Tab (ZV F C C')) × (F.Dg → F.Values)) :=
    (@coreR (D.withTau F u.2) p F C C' N X key x u.1).map fun r => (r.1, r.2, u.2)
  let fillT (u : Core.Right F C C' × Tab (ZV F C C')) : PMF ((Core.Right F C C' × Tab (ZV F C C')) × (F.Dg → F.Values)) :=
    (unif (Cells F)).map fun m => ((((setH (hidS X u.1.1.1.func m) u.1.1.1, u.1.1.2), u.1.2), u.2), tauS X u.1.1.1.func m)
  have lift {γ : Type} {c : F.Copy C C'} {T} {S : Cells F → O F C C' (γ × Core.Right F C C')} {L : O F C C' (γ × Core.Right F C C')}
      (e : (sample (unif (Cells F)) >>= fun m => (fun r => (r.1, r.2, tauS X c.func m)) <$> S m).Same (L >>= fun r =>
        (fun m => (r.1, ((setH (hidS X r.2.1.1.func m) r.2.1.1, r.2.1.2), r.2.2), tauS X r.2.1.1.func m)) <$> sample (unif (Cells F)))) :
      ((unif (Cells F)).bind fun m => (lawWith (ro ν) (S m) T).map fun r => (r.1.1, (r.1.2, r.2), tauS X c.func m)) =
        (lawWith (ro ν) L T).bind fun r => (fillT (r.1.2, r.2)).map (r.1.1, ·) := by
    have := congrArg (PMF.map fun r => (r.1.1, (r.1.2.1, r.2), r.1.2.2)) (e _ (ro ν) T)
    simp only [lawWith_sample_seq, lawWith_seq, lawWith_map, lawWith_sample, PMF.map_bind, PMF.map_comp, PMF.bind_map, comp_def] at this
    simpa only [fillT, PMF.map_comp, comp_def] using this
  have main := under_fill (E := E) (L := coreT N X key) fillT (fun u => LateRight.Good X u.1.1.1 ∧ Zero u.1.1.1.func) ?_ ?_ A startR
    ⟨inv_start.1, ⟨fun _ => rfl, fun _ => rfl⟩, nofun⟩
  · have a (τ) (u) : (lawWith E A (u, τ)).map Prod.fst = (lawWith (@coreR (D.withTau F τ) p F C C' N X key) A u).map Prod.fst := by
      rw [← lawWith_abs (·, τ) (h' := E) (fun _ _ => rfl) A u, PMF.map_comp]; rfl
    have b (m : Cells F) : hidS X (firstRight : Over.Right F C C').1.func m = (firstRight : Over.Right F C C').1.func.hid :=
      funext fun rid => Prod.ext rfl (funext fun y => if_neg (lo_none rfl y))
    have c (m : Cells F) : tauS X (firstRight : Over.Right F C C').1.func m = fun rid => (m rid).2 := funext₂ fun rid y => if_neg (lo_none rfl y)
    have := congrArg (fun l => mean l ind) main
    simp only [fillT, PMF.bind_map, comp_def, a, mean_bind, mean_map] at this
    refine .trans ?_ this
    rw [← mean_unif_congr (Equiv.arrowProdEquivProdArrow ..).symm, mean_unif_prod]
    refine .trans (mean_const (unif (F.Dg → F.Values)) _).symm (congrArg _ (funext fun _ => congrArg _ (funext fun τ => ?_)))
    show _ = mean (lawWith (@coreR (D.withTau F (tauS X (firstRight : Over.Right F C C').1.func _)) p F C C' N X key) A
      (((setH (hidS X (firstRight : Over.Right F C C').1.func _) _, _), _), _)) _
    rw [b, c]; rfl
  · rintro (((y | x) | _) | x) ⟨⟨⟨c, w⟩, k⟩, T⟩ ⟨h, z⟩ r hr <;> obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨y', -, rfl⟩ := mem_lawWith_map.1 hv
      exact ⟨h, z⟩
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain ⟨y', hy', rfl⟩ := mem_lawWith_map.1 hv
      exact served_ends (.of (keeps_own g h z x)) key w T y' hy'
    · obtain ⟨v, hv, rfl⟩ := (PMF.mem_support_map_iff ..).1 hy
      obtain rfl := mem_lawWith_pure.1 hv
      exact ⟨h, z⟩
    · obtain ⟨st, W, e, s⟩ := lawWith_leaves (@extra_leaves (D.withTau F (ownTau c)) p F C C' N key x c w k) T y hy
      dsimp only
      rw [e]
      refine ⟨h.store st W, ?_, z.2⟩
      rcases s with rfl | ⟨d, rfl⟩
      exacts [z.1, bare_tagged z d]
  · rintro (((y | x) | _) | x) ⟨⟨⟨c, w⟩, k⟩, T⟩ ⟨h, z⟩
    · have := lift (c := c) (T := T) (S := fun m => (·, (setH (hidS X c.func m) c, w), k) <$> hashed y) (L := (·, (c, w), k) <$> hashed y) (by
        simp only [map_eq_pure_bind, bind_assoc, pure_bind]
        exact Prog.Same.sample_comm _ _ _)
      simpa only [fillT, E, wider, beside, Over.host, under, lawWith_map, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have s := ((step_own (N := N) g h z x).serve (k := fun
        | .inl (.inl z), w => (·, w) <$> hashed z
        | .inl (.inr x), w => (Draws.move C C'.1 N key x w).via fun | .inl z => hashed z | .inr z => look z
        | .inr z, w => (·, w) <$> port (call z)) w).map fun r => (r.1.1, ((r.1.2.1, r.2), k), r.1.2.2)
      simp only [serve_seq, serve_sample, serve_map, later, bind_map_left, _root_.map_bind, Functor.map_map] at s
      have := lift (c := c) (T := T) (S := fun m => (fun r => (r.1, r.2, k)) <$>
        @served (D.withTau F (tauS X c.func m)) p F C C' N key (@starMove (D.withTau F (tauS X c.func m)) p F C C' N X) x (setH (hidS X c.func m) c, w))
        (L := (fun r => (r.1, r.2, k)) <$> served N key (Copy.move N X) x (c, w)) (by
          simp only [served, serveWire, bind_map_left, Functor.map_map]
          exact s)
      simpa only [fillT, E, wider, beside, Over.host, under, lawWith_map, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have := lift (c := c) (T := T) (S := fun m => pure ((w.1.book.key, w.1.book.signed), (setH (hidS X c.func m) c, w), k))
        (L := pure ((w.1.book.key, w.1.book.signed), (c, w), k)) (.of_eq (by simp only [pure_bind, map_pure, map_eq_pure_bind]))
      simpa only [fillT, E, wider, beside, Over.host, under, lawWith_pure, PMF.pure_map, PMF.pure_bind, PMF.bind_map, PMF.map_comp, comp_def] using this
    · have := lift (c := c) (T := T) (S := fun m => @extraR (D.withTau F (tauS X c.func m)) p F C C' N key x ((setH (hidS X c.func m) c, w), k))
        (L := extraT N key x ((c, w), k)) (by
          simp only [@extra_hid (D.withTau F _), extra_own h z, map_eq_pure_bind, bind_assoc, pure_bind]
          refine (Prog.Same.sample_comm _ _ _).trans (same_right (@extra_leaves (D.withTau F (ownTau c)) p F C C' N key x c w k) ?_)
          rintro r ⟨st, W, e, -⟩
          rw [e]; exact .refl _)
      simpa only [fillT, E, wider, under, PMF.bind_map, PMF.map_comp, comp_def] using this

theorem _root_.MoulinCores.Run.tauPlain : TauPlain := by
  intro p F C C' X N key P g
  have e (h : (x : Over.Q F C C') → Over.Right F C C' × Tab (ZV F C C') → PMF (Over.QV F C C' x × Over.Right F C C' × Tab (ZV F C C'))) (x) :
      odds ((judged P key.pub.pk).via fun z => call (R := Core.QV F C C') (.inl z)) (wider (beside h) x) startR =
        chance P key h (firstRight, fun _ => none) := by
    unfold Core.odds chance
    rw [lawWith_via]
    have := lawWith_abs (h := fun z t => lawWith (wider (beside h) x) (call (R := Core.QV F C C') (.inl z)) t) (h' := h)
      (fun u : Core.Right F C C' × Tab (ZV F C C') => (u.1.1, u.2)) (fun z u => by
        rw [lawWith_call, wider, beside, PMF.map_comp]; exact PMF.map_id _) (judged P key.pub.pk) startR
    rw [← show _ = lawWith h (judged P key.pub.pk) (firstRight, fun _ => none) from this, mean_map]
  rw [← e _ (extraT N key), ← tauRight p F C C' X N key _ g]
  exact congrArg _ (funext fun τ => (e _ _).symm)

end MoulinCores.Run.TauRight
