import RangeKeys.Proof.GuessReply
/-! # Each step keeps the relation -/
noncomputable section
namespace RangeKeys
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {α β : Type} {g : Cells G} {a : Rho × Mat} {τ κ : Fin G.U} {E : Fin G.f ↪ Party G} {n : ℕ}
  {s s' : State G} {u : Shown G} {T T' : Vecs G} {st : Signs G} {π : Plan G} {e : Label G} {l : Party G}

variable (hG : G.Fit E n)
include hG
/-- Equal replies and states of the parties, with related states below. -/
abbrev After (g : Cells G) (a : Rho × Mat) (τ : Fin G.U) (p p' : Sim G (α × State G)) (u : Shown G)
    (T : Vecs G) (st : Signs G) (T' : Vecs G) : Prop :=
  Coupled (fun r r' => r.1 = r'.1 ∧ Rel g a τ r.1.1.2 r.1.2 r.2 r'.2.1 r'.2.2) 1 0
    (lawWith (evL g) (p u) T) (lawWith (evR g a) (p' u) (st, T'))
abbrev Steps (g : Cells G) (a : Rho × Mat) (E : Fin G.f ↪ Party G) (τ : Fin G.U) (p : Step G (α × State G)) :=
  After g a τ (run a E none p) (run a E (some τ) p)
omit hG in
theorem steps_quiet {p : Step G β} {f : β → Step G (α × State G)} (hp : Only Quiet p) (nd : NoDraw p)
    (h : Steps g a E τ (f (eval (val g E u) p)) u T st T') : Steps g a E τ (p >>= f) u T st T' := by
  unfold Steps After run
  rw [serve_seq, serve_seq]
  exact (law_run g a E (fun _ _ x => evL_still g x _) none hp nd _ u T).symm ▸
    (law_run g a E (fun _ _ x => evR_still g a x _) (some τ) hp nd _ u (st, T')).symm ▸ h
omit hG in
theorem steps_pure (x : α) (h : Rel g a τ s u T st T') : Steps g a E τ (pure (x, s)) u T st T' := Coupled.pure ⟨rfl, h⟩
omit hG in
theorem steps_call {y : Need G} (f : y.Ans → α)
    (h : Both g a τ s (simulated E a.2 none y) (simulated E a.2 (some τ) y) u T st T') :
    Steps g a E τ ((fun r => (f r, s)) <$> call y) u T st T' := by
  unfold Steps After run
  rw [serve_map, serve_map, serve_call, serve_call, lawWith_map, lawWith_map]
  exact Coupled.map (coupled_weaken h fun r r' x => ⟨by rw [x.1], x.2⟩)
theorem Rel.put (h : Rel g a τ s u T st T') (hl : l ∉ G.C) (x : Next a s κ l s') {p : Process G}
    (e : s'.proc = (s.put κ l p).proc) (ht : κ = τ → ∀ t, p.t = some t → st.t = some t)
    (hm : κ = τ → ∀ v r t, p.req v = some r → p.t = some t → r.mu = dig g (PK.of a t) r.msg)
    (hk : κ = τ → ∀ v c, p.known v = some c → ∃ e, st.sessions v = some e ∧ e.c = c) : Rel g a τ s' u T st T' := by
  refine h.state hG x.le (h.inv.next hl x) (fun j => ?_) (fun j => ?_) fun j => ?_ <;> rw [e, put_proc] <;> split
    <;> rename_i c
  exacts [ht c.1.symm, h.t j, hm c.1.symm, h.mu j, hk c.1.symm, h.known j]
/-- A step that leaves the key, the requests and the challenges as they are. -/
theorem Rel.put_same (h : Rel g a τ s u T st T') (hl : l ∉ G.C) {p : Process G} (x : Next a s κ l (s.put κ l p))
    (e1 : p.t = (s.proc κ l).t) (e2 : p.req = (s.proc κ l).req) (e3 : p.known = (s.proc κ l).known) :
    Rel g a τ (s.put κ l p) u T st T' :=
  h.put hG hl x rfl (by rintro rfl; exact e1 ▸ h.t l) (by rintro rfl; exact e1 ▸ e2 ▸ h.mu l) (by rintro rfl; exact e3 ▸ h.known l)
omit hG in
theorem pads_quiet (w ops) : Only Quiet (pads κ π w ops) ∧ NoDraw (pads κ π w ops) :=
  ⟨only_seq (only_each fun _ => only_call trivial) fun _ => trivial,
    noDraw_bind (noDraw_each fun _ => noDraw_call _) fun _ => trivial⟩
omit hG in
/-- Openings that pass name shown lots, and give the sum of the pads. -/
theorem pads_val (hu : ∀ e, u e ≠ none → e.2.1 ∉ G.C) {w ops pad} (x : eval (val g E u) (pads τ π w ops) = some pad) :
    Full τ u π w ∧ pad = total g τ u π w := by
  simp only [pads, eval_bind, eval_each, eval_call, eval_pure, val] at x
  split at x
  swap; · cases x
  rename_i ok
  have one (i) : ((π.place w i).1 ∉ G.C → u (τ, π.place w i) ≠ none) ∧
      (if (π.place w i).1 ∈ G.C ∨ (u (τ, π.place w i)).map (·.1) = some (ops i) then
        some (valG g u (τ, π.place w i) (ops i)) else none).elim 0 (·.2) = padAt g τ u π w i := by
    have := ok i
    unfold padAt
    by_cases c : (π.place w i).1 ∈ G.C
    · have no : u (τ, π.place w i) = none := by by_contra z; exact hu _ z c
      simp only [c, true_or, if_true, valG, no, Option.filter_none, Option.map_some, Option.some.injEq] at this ⊢
      exact ⟨fun z => z.elim trivial, by rw [this]; rfl⟩
    · cases z : u (τ, π.place w i) with
      | none => simp [c, z] at this
      | some y =>
        by_cases c' : y.1 = ops i
        · simp [c, c', valG, z, Option.filter]
        · simp [c, c', z] at this
  exact ⟨fun i => (one i).1, (Option.some.inj x).symm.trans (sum_congr rfl fun i _ => (one i).2)⟩
theorem respond_steps (h : Rel g a τ s u T st T') {v r c} (x : s.HoldsRequest κ l π v r) (k : (s.proc κ l).known v = some c) :
    Steps g a E τ (respond s κ l π v c) u T st T' := by
  unfold respond; split
  · exact steps_call some (response_both hG h x k ‹_›)
  · exact steps_pure _ h
omit hG in
theorem gentle_run {ok : Need G → Prop} {p : Step G α} (hp : Only ok p)
    (h : ∀ y, ok y → Gentle τ s (simulated E a.2 none y) ∧ simulated E a.2 (some τ) y = simulated E a.2 none y) :
    Gentle τ s (run a E none p) ∧ run a E (some τ) p = run a E none p := by
  induction p with
  | ret x => exact ⟨gentle_pure x, rfl⟩
  | draw l k ih =>
    exact ⟨fun u => ⟨fun b => ((ih b (hp b)).1 u).1, fun b => ((ih b (hp b)).1 u).2⟩,
      funext fun u => congrArg (Prog.draw l) (funext fun b => congrFun (ih b (hp b)).2 u)⟩
  | ask y k ih =>
    refine ⟨gentle_bind (f := fun r => run a E none (k r)) (h y hp.1).1 fun r => (ih r (hp.2 r)).1, funext fun u => ?_⟩
    show (simulated E a.2 (some τ) y u).bind (fun r => run a E (some τ) (k r.1) r.2) = _
    rw [(h y hp.1).2]; exact congrArg _ (funext fun r => congrFun (ih r.1 (hp.2 _)).2 r.2)
theorem act_steps (h : Rel g a τ s u T st T') (hl : l ∉ G.C) (x : Ask G) : Steps g a E τ (act s κ l a x) u T st T' := by
  have many {β : Type} (f : Lot G → Step G β) (hf : ∀ b, Only Quiet (f b) ∧ NoDraw (f b)) :
      Only Quiet (each G.Λ f) ∧ NoDraw (each G.Λ f) := ⟨only_each fun b => (hf b).1, noDraw_each fun b => (hf b).2⟩
  cases x with
  | deal =>
    simp only [act]; split
    · exact steps_pure _ h
    · exact steps_quiet (only_each fun _ => only_call trivial) (noDraw_each fun _ => noDraw_call _)
        (steps_quiet (only_each fun _ => only_call trivial) (noDraw_each fun _ => noDraw_call _)
          (steps_pure _ (h.state hG (Next.dealt (a := a)).le (h.inv.next hl .dealt) h.t h.mu h.known)))
  | take i =>
    simp only [act]; split
    · rename_i c
      exact steps_quiet (only_each fun _ => only_call trivial) (noDraw_each fun _ => noDraw_call _)
        (steps_pure _ (h.put_same hG hl (.got i _ c.2.2 fun _ => c.2.1) rfl rfl rfl))
    · exact steps_pure _ h
  | give i cm =>
    simp only [act]; split
    · rename_i c; exact steps_pure _ (h.put_same hG hl (.got i _ c.2 fun hi => absurd c.1 hi) rfl rfl rfl)
    · exact steps_pure _ h
  | echoDeal d =>
    simp only [act]; split
    · rename_i c; exact steps_pure _ (h.put_same hG hl (.deal d c.1 c.2.1 c.2.2) rfl rfl rfl)
    · exact steps_pure _ h
  | echoPlan π =>
    simp only [act]; split
    · rename_i c; exact steps_pure _ (h.put_same hG hl (.plan π c.1 c.2.1 c.2.2) rfl rfl rfl)
    · exact steps_pure _ h
  | spares =>
    simp only [act]; split
    · split
      · rename_i d _ c
        have := gentle_run (E := E) (a := a) (τ := τ) (s := s)
          (ok := fun y => ∃ i b, y = .spare (κ, i, b) l ∧ i ∉ G.C ∧ d.Spare i b)
          (p := each G.N fun i => each G.Λ fun b =>
            if i ∉ G.C ∧ d.Spare i b then (call (Need.spare (κ, i, b) l) : Step G (Dealt × Pair × Op)) else pure 0)
          (only_each fun i => only_each fun b => by split; exacts [only_call ⟨i, b, rfl, ‹_›⟩, trivial])
          (by
            rintro _ ⟨i, b, rfl, hi, hb⟩
            refine ⟨gentle_spare none ?_ hi, rfl⟩
            by_cases z : κ = τ
            · subst z; exact .inr (.inl ⟨l, d, c, hb⟩)
            · exact .inl z)
        unfold Steps After
        simp only [run, bind_pure_comp, serve_map, lawWith_map]
        refine Coupled.map (coupled_weaken ?_ fun r r' (x : r.1 = r'.1 ∧ Rel g a τ s r.1.2 r.2 r'.2.1 r'.2.2) => ⟨by rw [x.1], x.2⟩)
        have b := this.1.both hG h
        unfold Both at b
        nth_rewrite 2 [← this.2] at b
        exact b
      · exact steps_pure _ h
    · exact steps_pure _ h
  | openKey =>
    simp only [act]; split
    · split
      · exact steps_call some (openings_both hG h ‹_› (by simp))
      · exact steps_pure _ h
    · exact steps_pure _ h
  | «open» v =>
    simp only [act]; split
    · split
      · rename_i π r h1 h2 c
        exact steps_call some (openings_both hG h (h.inv.req_plan h1 (v := v) (by simp [h2])).1 (by rintro _ ⟨⟩; exact c))
      · exact steps_pure _ h
    · exact steps_pure _ h
  | vouch ops terms =>
    simp only [act]; split
    · split
      · rename_i π _ c
        refine steps_quiet (pads_quiet ..).1 (pads_quiet ..).2 ?_
        cases z : eval (val g E u) (pads κ π none ops) with
        | none => exact steps_pure _ h
        | some pad =>
          refine steps_pure _ (h.put hG hl (.key π _ terms c.1 c.2) rfl ?_ ?_ (by rintro rfl; exact h.known l))
          · rintro rfl t ⟨⟩
            obtain ⟨f, rfl⟩ := pads_val h.honest z
            exact (h.key π ⟨l, c.1⟩ (f _ (Held.first_honest hG h.inv ⟨l, c.1⟩ (uses_none π)))).2.1
          · rintro rfl v r t y -
            exact absurd c.2 ((h.inv.proc κ l).req v (by simpa using Option.ne_none_iff_exists'.2 ⟨r, y⟩)).1
      · exact steps_pure _ h
    · exact steps_pure _ h
  | request v msg sum =>
    simp only [act]; split
    · split
      · rename_i π t h1 h2 c
        refine steps_quiet (only_seq (only_call trivial) fun _ => only_seq (only_call trivial) fun _ => trivial)
          (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial)
          (steps_pure _ (h.put hG hl (.req π v _ h1 (by simp [h2]) c.1 c.2) rfl (by rintro rfl; exact h.t l) ?_
            (by rintro rfl; exact h.known l)))
        rintro rfl i r t' y z
        by_cases b : i = v
        · subst b
          obtain rfl : t = t' := Option.some.inj (h2.symm.trans z)
          simp only [update_self, Option.some.injEq] at y
          subst y
          simp only [digest, eval_bind, eval_pure, needHash, eval_call, val, dig]
        · exact h.mu l i r t' ((update_of_ne b ..).symm.trans y) z
      · exact steps_pure _ h
    · exact steps_pure _ h
  | answer v ops =>
    simp only [act]; split
    · split
      · rename_i π r _ _ c
        cases k : (s.proc κ l).known v with
        | some x => exact respond_steps hG h c k
        | none =>
          refine steps_quiet (pads_quiet ..).1 (pads_quiet ..).2 ?_
          cases z : eval (val g E u) (pads κ π (some v) ops) with
          | none => exact steps_pure _ h
          | some pad =>
            refine steps_quiet (only_seq (only_call trivial) fun _ => only_seq (only_call trivial) fun _ => trivial)
              (noDraw_bind (noDraw_call _) fun _ => noDraw_bind (noDraw_call _) fun _ => trivial) ?_
            have ec : (eval (val g E u) (challengeOf needHash r.mu (steered G.R a.2 (dec (r.sum - pad.2))))).2 =
                chal g a r.mu (r.sum - pad.2) := by
              simp only [challengeOf, eval_bind, eval_pure, needHash, eval_call, val, chal]
            rw [ec]
            split
            · have nx := Next.known (a := a) π v r (chal g a r.mu (r.sum - pad.2)) c k
              refine respond_steps hG (h.put hG hl nx rfl (by rintro rfl; exact h.t l) (by rintro rfl; exact h.mu l) ?_)
                (nx.le.holdsRequest c) (by rw [put_same]; exact update_self ..)
              rintro rfl i x y
              by_cases b : i = v
              · subst b
                simp only [update_self, Option.some.injEq] at y
                subst y
                obtain ⟨f, rfl⟩ := pads_val h.honest z
                obtain ⟨hp, hv⟩ := h.inv.req_plan c.1 (v := i) (by simp [c.2.1])
                obtain ⟨-, l', r', x', c', -, e⟩ := h.slot π i ⟨l, hp⟩ hv
                  (f _ (Held.first_honest hG h.inv ⟨l, hp⟩ (uses_some.2 hv)))
                obtain ⟨-, e1, e2⟩ := ((agree G E n hG s κ l l').2.2 π π i r r' c).2 c'
                exact ⟨_, e, by rw [e1, e2]⟩
              · exact h.known l i x ((update_of_ne b ..).symm.trans y)
            · exact steps_pure _ h
      · exact steps_pure _ h
    · exact steps_pure _ h
end RangeKeys
