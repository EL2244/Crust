import RangeKeys.Proof.ListsForward
/-! # The forger's play of one step -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {L : Listing Y} {κ : Fin G.U}
  {l : Party G} {a : Rho × Mat} {α : Type} {low : Lowest G X} {t : Book L.on} {b : Book (bare G)} {o : Values L.on (dealing X L)}
  {s : RangeKeys.State L.on} {c : Under G} {n : Notes G}

section Still
variable {G : Setting} (t : Book G) (s : RangeKeys.State G) (κ : Fin G.U) (l : Party G)
theorem still_spares : (stepAt t a s κ l .spares).2 = s := by
  simp only [stepAt, act]; split; · split; exacts [by rw [eval_bind]; rfl, rfl]
  · rfl
theorem still_openKey : (stepAt t a s κ l .openKey).2 = s := by simp only [stepAt, act]; split; · split <;> rfl
                                                                · rfl
theorem still_open (v) : (stepAt t a s κ l (.open v)).2 = s := by simp only [stepAt, act]; split; · split <;> rfl
                                                                  · rfl
variable {t s κ l}
theorem unheld_open {v} (h : ¬ ∃ y : Plan G × Request G, s.HoldsRequest κ l y.1 v y.2) (x : Ask G)
    (hx : ∃ ops, x = .answer v ops) (g) : eval g (act s κ l a x) = (none, s) := by
  obtain ⟨ops, rfl⟩ := hx
  simp only [act]; split
  · rw [if_neg fun z => h ⟨(_, _), z⟩]; rfl
  · rfl
end Still
theorem onHold_pos {v π r} (x : s.HoldsRequest κ l π v r) (p : Lower G X (Got G)) :
    onHold L s κ l v p = flush L s κ v π r >>= fun _ => p := by simp only [onHold, x.1, x.2.1, x, if_true]
theorem onHold_neg {v} (x : ¬ ∃ y : Plan L.on × Request L.on, s.HoldsRequest κ l y.1 v y.2) (p : Lower G X (Got G)) :
    onHold L s κ l v p = pure ⟨0, 0, 0⟩ := by
  unfold onHold; split
  · exact if_neg fun z => x ⟨(_, _), z⟩
  · rfl
variable (hY : Y.Fit E w) (hL : L.Sound) (h : Hosts E L a low t b o) (i : Inv a s) (y : Sync b.H a L κ s c.1)
  (k : Noted b a.2 L κ s n)
include hY hL h i y k
omit hY hL k in
theorem mu_next (x) : Mu (G := L.on) b.H a κ (stepAt t a s κ l x).2 := h.fit.H ▸ mu_step i (h.fit.H ▸ y.mu) x
theorem good_spares : Good E a t b s κ l c .spares (walk low (forward L a s κ l n .spares) c) := by
  unfold Good
  rw [still_spares, forward]
  cases e : firstWith fun j => ¬ L.Filled j ∧ (s.proc κ j).deal = (s.proc κ l).deal with
  | some j' =>
    have ex := firstWith_some e
    rw [Option.elim_some, walk_map, h.tell ex.1, still_spares]
    refine ⟨met_spares hY h i k _ fun d z j u f sp => ?_, y, k, rfl⟩
    have hd := y.holdsDeal hY hL ex.1 (d := d) ⟨ex.2.trans z.1, z.2⟩
    simp only [stepAt, act, hd.1, hd, if_true, eval_bind, eval_each, eval_pure, Option.getD_some, eval_ite, eval_call]
    rw [if_pos ⟨f, (moved_spare d j u).2 sp⟩, h.fit.x (κ, j, u) f, h.fit.op (κ, j, u) f]; rfl
  | none =>
    refine ⟨met_spares hY h i k _ fun d z j u f sp => ?_, y, k, rfl⟩
    obtain ⟨j', h1, h2⟩ := quorum_free hY hL z.2
    exact absurd ⟨h1, h2.trans z.1.symm⟩ (firstWith_none e j')
theorem good_filled (f : L.Filled l) (x : Ask L.on) : Good E a t b s κ l c x (walk low (forward L a s κ l n x) c) := by
  have nx := next_filled f y k (step_next t s κ l x) (mu_next h i y x)
  have fin (e : forward (X := X) L a s κ l n x = pure (⟨0, 0, 0⟩, n))
      (m : eval (met E a t n ⟨0, 0, 0⟩) (act s κ l a x) = stepAt t a s κ l x) : Good E a t b s κ l c x (walk low (forward L a s κ l n x) c) := by
    rw [e]; exact ⟨m, nx.1, nx.2, rfl⟩
  cases x with
  | spares => exact good_spares hY hL h i y k
  | deal =>
    refine fin (if_neg fun z => z.1 f) ?_
    simp only [stepAt, act]; split
    · rfl
    · refine eval_only (only_seq (only_each fun _ => only_call (if_pos f)) fun _ =>
        only_seq (only_each fun _ => only_call (if_pos f)) fun _ => trivial)
  | take j => exact fin (by simp only [forward, if_pos f]; rfl) (met_take h k j _)
  | give | echoDeal | echoPlan => exact fin (by simp only [forward, if_pos f]; rfl) rfl
  | openKey => exact fin (by simp only [forward, if_pos f]; rfl) (met_openKey hY hL h i k _ fun z => absurd f z)
  | «open» v => exact fin (by simp only [forward, if_pos f]; rfl) (met_open hY hL h i k v _ fun z => absurd f z)
  | vouch => exact fin (by simp only [forward, if_pos f]; rfl) (met_vouch ..)
  | request => exact fin (by simp only [forward, if_pos f]; rfl) (met_request ..)
  | answer v ops => exact fin (by simp only [forward, if_pos f]; rfl) (answer_eval hY hL h i y k fun z => absurd f z)
variable (f : ¬ L.Filled l)
include f
omit hY hL h i in
/-- Both runs put alike processes. -/
theorem put_both {s' : RangeKeys.State L.on} {c' : RangeKeys.State (bare G)} {p p'} (x : Next a s κ l s') (m : Mu (G := L.on) b.H a κ s')
    (e1 : s'.proc = (s.put κ l p).proc) (e2 : s'.dealt = s.dealt) (e3 : c'.proc = (c.1.put κ (L.perm l) p').proc)
    (e4 : c'.dealt = c.1.dealt) (al : Alike L p p') (rq : p'.req = (c.1.proc κ (L.perm l)).req) :
    Sync b.H a L κ s' c' ∧ Noted b a.2 L κ s' n :=
  ⟨y.both f x.le e1 e2 e3 e4 al rq fun v r u h1 h2 => m l v r u (by rw [e1, put_same]; exact h1) (by rw [e1, put_same]; exact h2),
    fun j hj => e2 ▸ k j hj⟩
theorem good_deal : Good E a t b s κ l c .deal (walk low (forward L a s κ l n .deal) c) := by
  rw [forward]
  by_cases d : s.dealt κ l
  · rw [if_neg fun z => z.2 d]
    have e : stepAt t a s κ l .deal = (none, s) := by simp only [stepAt, act, d, if_true]; rfl
    refine ⟨?_, e ▸ y, e ▸ k, rfl⟩
    rw [e]; simp only [act, d, if_true]; rfl
  · have d' : ¬ c.1.dealt κ (L.perm l) := fun z => d ((y.dealt l f).1 z)
    have e' : stepAt b a c.1 κ (L.perm l) .deal = (some (dealOf b a.2 κ (L.perm l)),
        { c.1 with dealt := update c.1.dealt κ (update (c.1.dealt κ) (L.perm l) True) }) := by
      simp only [stepAt, act, d', if_false, eval_bind, eval_each, eval_call, eval_pure]; rfl
    have e : (stepAt t a s κ l .deal).2 = { s with dealt := update s.dealt κ (update (s.dealt κ) l True) } := by
      simp only [stepAt, act, d, if_false, eval_bind, eval_pure]
    have k' : Noted b a.2 L κ { s with dealt := update s.dealt κ (update (s.dealt κ) l True) }
        (update n κ (update (n κ) l (some (dealOf b a.2 κ (L.perm l))))) := fun j hj => by
      by_cases z : j = l
      · subst z; simp
      · simpa [z] using k j hj
    rw [if_pos ⟨f, d⟩, walk_map, h.tell f, e']
    refine ⟨?_, e ▸ ⟨fun j hj => ?_, y.proc, y.req, y.mu⟩, e ▸ k', rfl⟩
    · have dl : ({ s with dealt := update s.dealt κ (update (s.dealt κ) l True) } : RangeKeys.State L.on).dealt κ l := by simp
      simp only [stepAt, act, d, if_false, eval_bind, eval_each, eval_call, eval_pure, met_sealed h k' dl]
      congr 3; funext u j; split
      · rename_i z
        obtain ⟨m, rfl⟩ := filled_end hY (turn_bad hY hL j z)
        simp only [met, if_neg f, Book.val]
        rw [k'.at hY f dl, h.fit.share (κ, l, u) f, through_at hY.base.size.2, through_at hY.base.size.2]; rfl
      · rfl
    · by_cases z : j = l
      · subst z; simp
      · simpa [z] using y.dealt j hj
theorem good_got {x : Ask L.on} {x' : Ask (bare G)} {j cm} (g : Got G) (m : eval (met E a t n g) (act s κ l a x) = stepAt t a s κ l x)
    (e : (stepAt t a s κ l x).2 = if (s.proc κ l).got j = none then
      s.put κ l { s.proc κ l with got := update (s.proc κ l).got j (some cm) } else s)
    (e' : (stepAt b a c.1 κ (L.perm l) x').2 = if (c.1.proc κ (L.perm l)).got (L.perm j) = none then c.1.put κ (L.perm l)
      { c.1.proc κ (L.perm l) with got := update (c.1.proc κ (L.perm l)).got (L.perm j) (some cm) } else c.1) :
    Good E a t b s κ l c x ((g, n), (stepAt b a c.1 κ (L.perm l) x').2, c.2) := by
  have al := y.proc l f
  have nx := step_next (a := a) t s κ l x
  have mu := mu_next (l := l) h i y x
  refine ⟨m, ?_⟩
  rw [e', al.got]; rw [e] at nx mu ⊢
  split
  · rename_i z; rw [if_pos z] at nx mu
    refine And.imp_right (fun z => ⟨z, rfl⟩) (put_both y k f nx mu rfl rfl rfl rfl ?_ rfl)
    exact ⟨fun u => by by_cases q : u = j; exacts [by subst q; simp, by simpa [q] using al.got u], al.deal, al.plan, al.t, al.known⟩
  · exact ⟨y, k, rfl⟩
theorem good_plain {x : Ask L.on} (g : Got G) (m : eval (met E a t n g) (act s κ l a x) = stepAt t a s κ l x)
    (e : (stepAt t a s κ l x).2 = s) : Good E a t b s κ l c x ((g, n), c) := ⟨m, e.symm ▸ y, e.symm ▸ k, rfl⟩
theorem good_take (j) : Good E a t b s κ l c (.take j) (walk low (forward L a s κ l n (.take j)) c) := by
  simp only [forward, if_neg f, walk_map, walk_ite]
  split
  · rename_i z
    have e : (stepAt t a s κ l (.take j)).2 = if (s.proc κ l).got j = none then s.put κ l
        { s.proc κ l with got := update (s.proc κ l).got j (some fun u => (t.seal a.2 (κ, j, u)).1) } else s := by
      simp only [stepAt, act, z.1, z.2, not_false_eq_true, true_and]; split
      · simp only [eval_bind, eval_each, eval_call, eval_pure, Book.val]
      · rfl
    split
    · rename_i q
      rw [walk_bind, walk_each low fun u => h.seal (e := (κ, j, u)) q c, h.tell f]
      refine good_got hY hL h i y k f _ (met_take h k j _) e ?_
      simp only [stepAt, act, show L.perm j ∈ G.C from q, true_and]; split <;> rfl
    · rename_i q
      rw [h.tell f]
      refine good_got hY hL h i y k f _ (met_take h k j _) e ?_
      simp only [stepAt, act, show L.perm j ∉ G.C from q, (y.dealt j q).2 z.2, not_false_eq_true, true_and]; split
      · simp only [eval_bind, eval_each, eval_call, eval_pure, Book.val, h.fit.seal a.2 (e := (κ, j, _)) q]; rfl
      · rfl
  · rename_i z
    refine good_plain hY hL h i y k f _ (met_take h k j _) ?_
    simp only [stepAt, act]; rw [if_neg fun q => z ⟨q.1, q.2.1⟩]; rfl
theorem good_give (j cm) : Good E a t b s κ l c (.give j cm) (walk low (forward L a s κ l n (.give j cm)) c) := by
  simp only [forward, if_neg f, walk_map, walk_ite]
  split
  · rename_i z
    rw [h.tell f]
    refine good_got hY hL h i y k f _ rfl (j := j) (cm := cm) ?_ ?_
    · simp only [stepAt, act, z, true_and]; split <;> rfl
    · simp only [stepAt, act, show L.perm j ∈ G.C from turn_bad hY hL j z, true_and]; split <;> rfl
  · rename_i z
    exact good_plain hY hL h i y k f _ rfl (by simp only [stepAt, act, z, false_and, if_false]; rfl)
theorem good_echoDeal (d) : Good E a t b s κ l c (.echoDeal d) (walk low (forward L a s κ l n (.echoDeal d)) c) := by
  have al := y.proc l f
  have nx := step_next (a := a) t s κ l (.echoDeal d)
  have mu := mu_next (l := l) h i y (.echoDeal d)
  simp only [forward, if_neg f, walk_map, h.tell f]
  have g : ((c.1.proc κ (L.perm l)).deal = none ∧ (movedDeal L d).Ok ∧ ∀ j ∈ (movedDeal L d).counted,
      (c.1.proc κ (L.perm l)).got j = some ((movedDeal L d).cm j)) ↔
      ((s.proc κ l).deal = none ∧ d.Ok ∧ ∀ j ∈ d.counted, (s.proc κ l).got j = some (d.cm j)) := by
    refine and_congr (by rw [al.deal, Option.map_eq_none_iff]) (and_congr (moved_ok d) ⟨fun z j hj => ?_, fun z j hj => ?_⟩)
    · rw [← al.got, ← moved_cm]; exact z _ (mem_map_of_mem _ hj)
    · obtain ⟨u, hu, rfl⟩ := mem_map.1 hj; exact (al.got u).trans ((z u hu).trans (congrArg _ (moved_cm d u).symm))
  refine ⟨rfl, ?_⟩
  simp only [stepAt, act, eval_pure, g] at nx mu ⊢
  split
  · rename_i z; rw [if_pos z] at nx mu
    refine And.imp_right (fun z => ⟨z, trivial⟩) (put_both y k f nx mu rfl rfl rfl rfl ?_ rfl)
    exact ⟨al.got, rfl, al.plan, al.t, al.known⟩
  · exact ⟨y, k, trivial⟩
theorem good_echoPlan (π) : Good E a t b s κ l c (.echoPlan π) (walk low (forward L a s κ l n (.echoPlan π)) c) := by
  have al := y.proc l f
  have nx := step_next (a := a) t s κ l (.echoPlan π)
  have mu := mu_next (l := l) h i y (.echoPlan π)
  simp only [forward, if_neg f, walk_map, walk_ite]
  split
  · rename_i hd
    have hd' : c.1.HoldsDeal κ (L.perm l) (movedPlan L π).deal := y.holdsDeal hY hL f hd
    rw [h.tell f]
    refine ⟨rfl, ?_⟩
    simp only [stepAt, act, eval_pure, hd, hd', al.plan, Option.map_eq_none_iff, moved_plan_ok] at nx mu ⊢
    split
    · rename_i z; rw [if_pos z] at nx mu
      refine And.imp_right (fun z => ⟨z, trivial⟩) (put_both y k f nx mu rfl rfl rfl rfl ?_ rfl)
      exact ⟨al.got, al.deal, rfl, al.t, al.known⟩
    · exact ⟨y, k, trivial⟩
  · rename_i z
    exact good_plain hY hL h i y k f _ rfl (by simp only [stepAt, act, z, false_and, and_false, if_false]; rfl)
theorem good_openKey : Good E a t b s κ l c .openKey (walk low (forward L a s κ l n .openKey) c) := by
  simp only [forward, if_neg f, walk_map, h.tell f, still_openKey]
  refine good_plain hY hL h i y k f _ (met_openKey hY hL h i k _ fun _ π z => ?_) (still_openKey ..)
  have z' := y.holdsPlan hY hL f z
  simp only [stepAt, act, z'.1, z', if_true]; rfl
theorem good_vouch (ops terms) : Good E a t b s κ l c (.vouch ops terms) (walk low (forward L a s κ l n (.vouch ops terms)) c) := by
  have al := y.proc l f
  have nx := step_next (a := a) t s κ l (.vouch ops terms)
  have mu := mu_next (l := l) h i y (.vouch ops terms)
  simp only [forward, if_neg f, walk_map, walk_ite]
  split
  · rename_i hd
    obtain ⟨π, -, z⟩ := hd
    have z' := y.holdsPlan hY hL f z
    rw [h.tell f]
    refine ⟨met_vouch .., ?_⟩
    simp only [stepAt, act, z.1, z'.1, z, z', al.t, true_and] at nx mu ⊢
    split
    · rename_i q; rw [if_pos q] at nx mu
      simp only [eval_bind, eval_pure] at nx mu ⊢
      erw [h.fit.pads (κ := κ) a.2 π none ops]
      revert nx mu
      cases eval (t.val a.2) (pads κ π none ops) with
      | none => exact fun _ _ => ⟨y, k, trivial⟩
      | some pad =>
        intro nx mu
        refine And.imp_right (fun z => ⟨z, trivial⟩) (put_both y k f nx mu rfl rfl rfl rfl ?_ rfl)
        exact ⟨al.got, al.deal, rfl, rfl, al.known⟩
    · exact ⟨y, k, trivial⟩
  · rename_i z
    refine good_plain hY hL h i y k f _ (met_vouch ..) ?_
    simp only [stepAt, act]; split
    · rw [if_neg fun q => z ⟨_, q.1.1, q.1⟩]; rfl
    · rfl
theorem good_request (v msg sum) :
    Good E a t b s κ l c (.request v msg sum) (walk low (forward L a s κ l n (.request v msg sum)) c) := by
  have al := y.proc l f
  have nx := step_next (a := a) t s κ l (.request v msg sum)
  have mu := mu_next (l := l) h i y (.request v msg sum)
  simp only [forward, if_neg f, walk_map, walk_pure]
  refine ⟨met_request .., ?_⟩
  revert nx mu
  simp only [stepAt, act]
  split
  · split
    · simp only [eval_bind, eval_pure]
      exact fun nx mu => ⟨y.left nx.le rfl (fun _ _ => .rfl) (fun _ => ⟨al.got, al.deal, al.plan, al.t, al.known⟩)
        fun v r u h3 h4 => mu l v r u (by rw [put_same]; exact h3) (by rw [put_same]; exact h4), k, trivial⟩
    · exact fun _ _ => ⟨y, k, trivial⟩
  · exact fun _ _ => ⟨y, k, trivial⟩
theorem good_open (v) : Good E a t b s κ l c (.open v) (walk low (forward L a s κ l n (.open v)) c) := by
  simp only [forward, if_neg f, walk_map]
  by_cases ex : ∃ y : Plan L.on × Request L.on, s.HoldsRequest κ l y.1 v y.2
  · obtain ⟨⟨π, r⟩, x⟩ := ex
    obtain ⟨y', sc, z'⟩ := flush_ok (X := X) hY hL h i y f x
    rw [onHold_pos x, walk_bind, walk_map, h.tell f, still_open]
    refine ⟨met_open hY hL h i k v _ fun _ π' r' z => ?_, (still_open t ..).symm ▸ y', (still_open t ..).symm ▸ k, sc⟩
    obtain rfl : π = π' := Option.some.inj (x.1.symm.trans z.1)
    obtain rfl : r = r' := Option.some.inj (x.2.1.symm.trans z.2.1)
    simp only [stepAt, act, z'.1, z'.2.1, z', if_true]; rfl
  · rw [onHold_neg ex]
    exact good_plain hY hL h i y k f _ (met_open hY hL h i k v _ fun _ π r z => absurd ⟨(π, r), z⟩ ex) (still_open ..)
omit hY hL h i y k f in
theorem load_alike {p : Process L.on} {p' : Process (bare G)} (e : p'.known = p.known) (v j) : p'.load v j = p.load v j := by
  unfold Process.load; rw [e]
omit hY hL h i y k f in
theorem respond_below {s' : RangeKeys.State L.on} {c' : RangeKeys.State (bare G)} {π v x}
    (e : (c'.proc κ (L.perm l)).known = (s'.proc κ l).known) (q : (eval (t.val a.2) (respond s' κ l π v x)).1 ≠ none) :
    (eval (b.val a.2) (respond c' κ (L.perm l) (movedPlan L π) v x)).1 =
      some (b.val a.2 (.response κ (movedPlan L π) v (L.perm l) x)) := by
  unfold respond at q ⊢
  simp only [load_alike e]
  split
  · rfl
  · rename_i z; rw [if_neg z] at q; exact absurd rfl q
omit hY hL in
theorem answer_below {v ops π r} (z : s.HoldsRequest κ l π v r) (z' : c.1.HoldsRequest κ (L.perm l) (movedPlan L π) v (movedReq r)) :
    (Sync b.H a L κ (stepAt t a s κ l (.answer v ops)).2 (stepAt b a c.1 κ (L.perm l) (.answer v ops)).2 ∧
      Noted b a.2 L κ (stepAt t a s κ l (.answer v ops)).2 n) ∧
    ∀ x, (stepAt t a s κ l (.answer v ops)).1 ≠ none → ((stepAt t a s κ l (.answer v ops)).2.proc κ l).known v = some x →
      (stepAt b a c.1 κ (L.perm l) (.answer v ops)).1 = some (b.val a.2 (.response κ (movedPlan L π) v (L.perm l) x)) := by
  have al := y.proc l f
  have nx := step_next (a := a) t s κ l (.answer v ops)
  have mu := mu_next (l := l) h i y (.answer v ops)
  have rs {G : Setting} (t : Book G) (s' κ l π x) : (eval (t.val a.2) (respond s' κ l π v x)).2 = s' := eval_leaves (respond_state ..)
  revert nx mu
  simp only [stepAt, act, z.1, z.2.1, z'.1, z'.2.1, z, z', if_true, al.known]
  cases kn : (s.proc κ l).known v with
  | some u =>
    simp only [Option.elim_some, rs, kn, Option.some.injEq]
    exact fun _ _ => ⟨⟨y, k⟩, fun x q e => e ▸ respond_below al.known q⟩
  | none =>
    simp only [Option.elim_none, eval_bind]
    erw [h.fit.pads (κ := κ) a.2 π (some v) ops]
    cases eval (t.val a.2) (pads κ π (some v) ops) with
    | none => exact fun _ _ => ⟨⟨y, k⟩, fun x q => absurd rfl q⟩
    | some pad =>
      have ch : eval (b.val a.2) (challengeOf needHash r.mu (steered G.R a.2 (dec (r.sum - pad.2)))) =
          eval (t.val a.2) (challengeOf needHash r.mu (steered G.R a.2 (dec (r.sum - pad.2)))) := by
        simp only [challengeOf, eval_bind, eval_pure, needHash, eval_call, Book.val, h.fit.H]
      simp only [Option.elim_some, eval_bind, movedReq, ch]
      generalize (eval (t.val a.2) (challengeOf needHash r.mu _)).2 = u
      simp only [Process.load]
      split
      · simp only [rs, put_same, update_self, Option.some.injEq]
        refine fun nx mu => ⟨put_both y k f nx mu rfl rfl rfl rfl ?_ rfl, fun x q e => e ▸ respond_below (by simp only [put_same]) q⟩
        exact ⟨al.got, al.deal, rfl, al.t, rfl⟩
      · exact fun _ _ => ⟨⟨y, k⟩, fun x q => absurd rfl q⟩
theorem good_answer (v ops) : Good E a t b s κ l c (.answer v ops) (walk low (forward L a s κ l n (.answer v ops)) c) := by
  simp only [forward, if_neg f, walk_map]
  by_cases ex : ∃ y : Plan L.on × Request L.on, s.HoldsRequest κ l y.1 v y.2
  · obtain ⟨⟨π, r⟩, z⟩ := ex
    obtain ⟨y', sc, z'⟩ := flush_ok (X := X) hY hL h i y f z
    obtain ⟨a1, a2⟩ := answer_below (ops := ops) h i y' k f z z'
    rw [onHold_pos z, walk_bind, walk_map, h.tell f]
    refine ⟨answer_eval hY hL h i y k fun _ π' x e q kn => ?_, a1.1, a1.2, sc⟩
    obtain rfl : π = π' := Option.some.inj (z.1.symm.trans e)
    exact congrArg (·.getD 0) (a2 x q kn)
  · have e := unheld_open (a := a) ex (.answer v ops) ⟨ops, rfl⟩
    rw [onHold_neg ex]
    exact good_plain hY hL h i y k f _ ((e _).trans (e _).symm) (congrArg Prod.snd (e _))
omit f in
theorem good_all (x : Ask L.on) : Good E a t b s κ l c x (walk low (forward L a s κ l n x) c) := by
  by_cases f : L.Filled l
  · exact good_filled hY hL h i y k f x
  · cases x
    exacts [good_deal hY hL h i y k f, good_take hY hL h i y k f _, good_give hY hL h i y k f _ _, good_echoDeal hY hL h i y k f _,
      good_spares hY hL h i y k, good_echoPlan hY hL h i y k f _, good_openKey hY hL h i y k f, good_vouch hY hL h i y k f _ _,
      good_request hY hL h i y k f _ _ _, good_open hY hL h i y k f _, good_answer hY hL h i y k f _ _]
end RangeKeys.Lists
