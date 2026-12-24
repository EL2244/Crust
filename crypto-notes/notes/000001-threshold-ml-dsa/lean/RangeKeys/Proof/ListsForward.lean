import RangeKeys.Proof.ListsAsk
/-! # Each step of a party keeps the two runs together -/
noncomputable section
namespace RangeKeys.Lists
open Common Common.Hop ShortLived Classical Finset Function
variable {G : Setting} {Y : Pool G} {X : Full.Dealing G} {E : Fin G.f ↪ Party G} {w : ℕ} {L : Listing Y} {κ : Fin G.U}
  {l : Party G} {a : Rho × Mat} {α : Type} {low : Lowest G X} {t : Book L.on} {b : Book (bare G)} {o : Values L.on (dealing X L)}
  {s : RangeKeys.State L.on} {c : Under G} {n : Notes G}

theorem plain_pads {G : Setting} (κ : Fin G.U) (π : Plan G) (u ops) :
    Only (fun x => (∃ z, x = .hash z) ∨ ∃ e op, x = .test e op) (pads κ π u ops) :=
  only_seq (only_each fun _ => only_call (.inr ⟨_, _, rfl⟩)) fun _ => trivial
def Mu {G : Setting} (H : Bytes → Out) (a : Rho × Mat) (κ : Fin G.U) (s : RangeKeys.State G) : Prop :=
  ∀ l v r t, (s.proc κ l).req v = some r → (s.proc κ l).t = some t → r.mu = muOf H (PK.of a t) r.msg
theorem step_next {G : Setting} (t : Book G) (s κ l x) : Next a s κ l (stepAt t a s κ l x).2 := eval_leaves (act_next a s κ l x)
theorem act_req {G : Setting} (a : Rho × Mat) (s : RangeKeys.State G) (κ l) (x : Ask G) (q : ∀ v m u, x ≠ .request v m u) :
    Leaves (fun r => ∀ j, (r.2.proc κ j).req = (s.proc κ j).req) (act s κ l a x) := by
  have keep {p : Process G} (e : p.req = (s.proc κ l).req) (j) : ((s.put κ l p).proc κ j).req = (s.proc κ j).req := by
    rw [put_proc]; split
    · rename_i z; rw [z.2, e]
    · rfl
  have same : ∀ j, (s.proc κ j).req = (s.proc κ j).req := fun _ => rfl
  cases x with
  | request v m u => exact absurd rfl (q v m u)
  | deal => simp only [act]; split; exacts [same, leaves_any _ fun _ => leaves_any _ fun _ => same]
  | take i => simp only [act]; split; exacts [leaves_any _ fun _ => keep rfl, same]
  | give | echoDeal | echoPlan => simp only [act]; split; exacts [keep rfl, same]
  | spares => simp only [act]; split; · split; exacts [leaves_any _ fun _ => same, same]
              · exact same
  | openKey | «open» => simp only [act]; split; · split; exacts [RangeKeys.leaves_map _ fun _ => same, same]
                        · exact same
  | vouch ops terms =>
    simp only [act]; split
    · split
      · exact leaves_any _ fun o => by cases o; exacts [same, keep rfl]
      · exact same
    · exact same
  | answer v ops =>
    simp only [act]; split
    · split
      · cases (s.proc κ l).known v with
        | some c => exact leaves_mono (respond_state ..) fun r hr => hr ▸ same
        | none =>
          refine leaves_any _ fun o => ?_
          cases o with
          | none => exact same
          | some pad =>
            refine leaves_any _ fun c => ?_
            split; exacts [leaves_mono (respond_state ..) fun r hr => hr ▸ keep rfl, same]
      · exact same
    · exact same
theorem mu_step {G : Setting} {t : Book G} {s : RangeKeys.State G} {κ l} (i : Inv a s) (m : Mu t.H a κ s) (x : Ask G) :
    Mu t.H a κ (stepAt t a s κ l x).2 := by
  by_cases q : ∃ v msg sum, x = .request v msg sum
  · obtain ⟨v, msg, sum, rfl⟩ := q
    simp only [stepAt, act]; split
    · split
      · rename_i h1 h2 _
        intro j u r k; simp only [eval_bind, eval_pure, put_proc]; split
        · intro y z
          by_cases d : u = v
          · subst d; simp only [update_self, Option.some.injEq] at y; subst y
            rw [Option.some.inj (z.symm.trans h2)]
            simp only [digest, eval_bind, eval_call, needHash, eval_pure, Book.val, muOf]
          · exact m l u r k (by simpa only [update_of_ne d] using y) z
        · exact m j u r k
      · exact m
    · exact m
  · have rq := eval_leaves (v := t.val a.2) (act_req a s κ l x fun v m u e => q ⟨v, m, u, e⟩)
    intro j v r k h1 h2
    rw [stepAt, rq] at h1
    obtain ⟨k', hk⟩ := Option.ne_none_iff_exists'.1 ((i.proc κ j).req v (by simp [h1])).1
    rw [Option.some.inj (h2.symm.trans (((step_next t s κ l x).le.proc κ j).t _ hk))]; exact m j v r k' h1 hk
/-- A step of a filled party leaves the game below as it is. -/
theorem next_filled {H s'} (f : L.Filled l) (y : Sync H a L κ s c.1) (k : Noted b a.2 L κ s n) (x : Next a s κ l s')
    (m : Mu (G := L.on) H a κ s') :
    Sync H a L κ s' c.1 ∧ Noted b a.2 L κ s' n := by
  have d : ∀ i, ¬ L.Filled i → (s'.dealt κ i ↔ s.dealt κ i) := fun i hi => by
    have : i ≠ l := fun e => hi (e ▸ f)
    cases x <;> simp [this]
  obtain ⟨p, e⟩ : ∃ p, s'.proc = (s.put κ l p).proc := by cases x <;> first | exact ⟨_, (put_self ..).symm⟩ | exact ⟨_, rfl⟩
  refine ⟨y.left x.le e d (fun z => absurd f z) fun v r u h1 h2 => m l v r u ?_ ?_, fun i hi => by rw [k i hi, d i hi]⟩
  exacts [by rw [e, put_same]; exact h1, by rw [e, put_same]; exact h2]
variable (hY : Y.Fit E w) (hL : L.Sound) (h : Hosts E L a low t b o) (i : Inv a s) (y : Sync b.H a L κ s c.1)
include hY hL h i y
theorem flush_ok {π v r} (f : ¬ L.Filled l) (x : s.HoldsRequest κ l π v r) : let c' := (walk low (flush (X := X) L s κ v π r) c).2
    Sync b.H a L κ s c'.1 ∧ c'.2 = c.2 ∧ c'.1.HoldsRequest κ (L.perm l) (movedPlan L π) v (movedReq r) := by
  have all (m : ℕ) (g : Fin m → Party G) (c : Under G) (y : Sync b.H a L κ s c.1) : let c' := (walk low (each m fun j =>
      if ¬ L.Filled (g j) ∧ s.Echoed κ π v r (g j) then ((s.proc κ (g j)).req v).elim (pure none) fun r' =>
        tell (X := X) L κ (g j) (.request v r'.msg r'.sum) else pure none) c).2
      Sync b.H a L κ s c'.1 ∧ c'.2 = c.2 ∧ c.1.Le c'.1 ∧ ∀ j, ¬ L.Filled (g j) → s.Echoed κ π v r (g j) →
        ∀ r', (s.proc κ (g j)).req v = some r' → (c'.1.proc κ (L.perm (g j))).req v = some (movedReq r') := by
    induction m generalizing c with
    | zero => exact ⟨y, rfl, .refl _, fun j => j.elim0⟩
    | succ m ih =>
      simp only [each_succ, walk_bind, walk_pure]
      split
      · rename_i z
        obtain ⟨-, r', hr, -⟩ := id z.2
        rw [Option.mem_def.1 hr, Option.elim_some, h.tell z.1]
        have a1 := request_below hY y i z.1 x.2.2 z.2 hr
        obtain ⟨b1, b2, b3, b4⟩ := ih (fun j => g j.succ) (_, c.2) a1.1
        refine ⟨b1, b2, ?_, Fin.cases (fun _ _ r'' e => ?_) b4⟩
        · have l0 := (step_next b c.1 κ (L.perm (g 0)) (.request v r'.msg r'.sum) (a := a)).le
          exact ⟨fun κ l => let u := l0.proc κ l; let u' := b3.proc κ l
            ⟨fun i x e => u'.got i x (u.got i x e), fun x e => u'.deal x (u.deal x e), fun x e => u'.plan x (u.plan x e),
              fun x e => u'.t x (u.t x e), fun i x e => u'.req i x (u.req i x e), fun i x e => u'.known i x (u.known i x e)⟩,
            fun κ l e => b3.dealt κ l (l0.dealt κ l e), fun x e => b3.vouched x (l0.vouched x e)⟩
        · rw [← Option.some.inj ((Option.mem_def.1 hr).symm.trans e)]; exact (b3.proc ..).req _ _ a1.2
      · rename_i z
        obtain ⟨b1, b2, b3, b4⟩ := ih (fun j => g j.succ) c y
        exact ⟨b1, b2, b3, Fin.cases (fun p q => absurd ⟨p, q⟩ z) b4⟩
  obtain ⟨b1, b2, -, b4⟩ := all G.N id c y
  have e : (walk low (flush (X := X) L s κ v π r) c).2 = _ := congrArg Prod.snd (walk_map low (fun _ => ()) _ c)
  intro c'
  rw [show c' = _ from e]
  simp only [id] at b1 b2 b4
  refine ⟨b1, b2, by rw [(b1.proc l f).plan, x.1]; rfl, b4 l f ⟨x.1, r, x.2.1, rfl, rfl⟩ r x.2.1,
    quorum_moves hY hL (fun j hj z => ?_) x.2.2⟩
  obtain ⟨z1, r', z2, z3, z4⟩ := id z
  exact ⟨by rw [(b1.proc j hj).plan, z1]; rfl, _, b4 j hj z r' z2, z3, z4⟩
variable (k : Noted b a.2 L κ s n)
include k
/-- The needs of the step get their true answers, and the two states stay together. -/
def Good (E : Fin G.f ↪ Party G) (a : Rho × Mat) (t : Book L.on) (b : Book (bare G)) (s : RangeKeys.State L.on) (κ : Fin G.U) (l : Party G)
    (c : Under G) (x : Ask L.on) (f : (Got G × Notes G) × Under G) : Prop :=
  eval (met E a t f.1.2 f.1.1) (act s κ l a x) = stepAt t a s κ l x ∧ Sync b.H a L κ (stepAt t a s κ l x).2 f.2.1 ∧
    Noted b a.2 L κ (stepAt t a s κ l x).2 f.1.2 ∧ f.2.2 = c.2
omit hY hL y i in
theorem met_sealed {j} (d : s.dealt κ j) (g x) : met E a t n g (.sealed (κ, j, x)) = t.seal a.2 (κ, j, x) := by
  simp only [met]; split
  · rfl
  · rename_i f; rw [k j f, if_pos d, h.fit.seal a.2 f]; rfl
theorem answer_eval {v ops g} (hg : ¬ L.Filled l → ∀ π x, (s.proc κ l).plan = some π →
      (stepAt t a s κ l (.answer v ops)).1 ≠ none → ((stepAt t a s κ l (.answer v ops)).2.proc κ l).known v = some x →
      g.z = b.val a.2 (.response κ (movedPlan L π) v (L.perm l) x)) :
    eval (met E a t n g) (act s κ l a (.answer v ops)) = stepAt t a s κ l (.answer v ops) := by
  have rs (s' : RangeKeys.State L.on) (π x) (e : (s.proc κ l).plan = some π) (kn : (s'.proc κ l).known v = some x)
      (q : stepAt t a s κ l (.answer v ops) = eval (t.val a.2) (respond s' κ l π v x)) :
      eval (met E a t n g) (respond s' κ l π v x) = eval (t.val a.2) (respond s' κ l π v x) := by
    unfold respond at q ⊢; split
    · rename_i z
      rw [if_pos z, eval_map] at q
      rw [eval_map, eval_map, eval_call, eval_call, met_response hY hL h k i e fun f => hg f π x e (by simp [q]) (by simp [q, kn])]
    · rfl
  have pd (π u) : eval (met E a t n g) (pads κ π u ops) = eval (t.val a.2) (pads κ π u ops) :=
    met_quiet (plain_pads (G := L.on) κ π u ops) g
  revert rs
  simp only [stepAt, act]; split
  · split
    · rename_i e _ _
      cases kn : (s.proc κ l).known v with
      | some x => exact fun rs => rs s _ x e kn rfl
      | none =>
        simp only [Option.elim_none, eval_bind, pd]
        cases eval (t.val a.2) (pads ..) with
        | none => exact fun _ => rfl
        | some pad =>
          simp only [Option.elim_some, eval_bind]
          rw [met_quiet (p := challengeOf needHash _ _) (only_seq (only_call (.inl ⟨_, rfl⟩)) fun _ =>
            only_seq (only_call (.inl ⟨_, rfl⟩)) fun _ => trivial) g]
          split
          · exact fun rs => rs _ _ _ e (by rw [put_same]; exact update_self ..) rfl
          · exact fun _ => rfl
    · exact fun _ => rfl
  · exact fun _ => rfl
omit hY hL y i in
theorem met_take (j g) : eval (met E a t n g) (act s κ l a (.take j)) = stepAt t a s κ l (.take j) := by
  simp only [stepAt, act]; split
  · rename_i z; simp only [eval_bind, eval_each, eval_call, eval_pure, met_sealed h k z.2.1, Book.val]
  · rfl
omit hL y in
theorem met_spares (g : Got G) (sp : ∀ dl, s.HoldsDeal κ l dl → ∀ j z, ¬ L.Filled j → dl.Spare j z →
      (g.spares (L.perm j) z).2 = ((t.co (κ, j, z)).x, (t.co (κ, j, z)).op)) :
    eval (met E a t n g) (act s κ l a .spares) = stepAt t a s κ l .spares := by
  have one (dl) (z : s.HoldsDeal κ l dl) (j u) (q : j ∉ L.bad ∧ dl.Spare j u) :
      met E a t n g (.spare (κ, j, u) l) = t.val a.2 (.spare (κ, j, u) l) := by
    simp only [met]; split
    · rfl
    · rename_i f
      have dj : s.dealt κ j := (i.proc κ l).got j q.1 (by rw [((i.proc κ l).deal _ z.1).2.2 j q.2.1]; simp)
      rw [sp dl z j u f q.2, k.at hY f dj]
      exact Prod.ext (h.fit.share (κ, j, u) f l).symm rfl
  simp only [stepAt, act]; split
  · split
    · rename_i dl _ z
      refine eval_only (only_seq (only_each fun j => only_each fun u => ?_) fun _ => trivial)
      split; exacts [only_call (one dl z j u ‹_›), trivial]
    · rfl
  · rfl
omit y in
theorem met_openKey (g : Got G)
    (ok : ¬ L.Filled l → ∀ π, s.HoldsPlan κ l π → g.ops = b.val a.2 (.openings κ (movedPlan L π) none (L.perm l))) :
    eval (met E a t n g) (act s κ l a .openKey) = stepAt t a s κ l .openKey := by
  simp only [stepAt, act]; split
  · split
    · rename_i e z; exact eval_only (only_map _ (only_call (met_openings hY hL h k i e fun f => ok f _ z)))
    · rfl
  · rfl
omit y in
theorem met_open (v) (g : Got G) (op : ¬ L.Filled l → ∀ π r, s.HoldsRequest κ l π v r →
      g.ops = b.val a.2 (.openings κ (movedPlan L π) (some (v, movedReq r)) (L.perm l))) :
    eval (met E a t n g) (act s κ l a (.open v)) = stepAt t a s κ l (.open v) := by
  simp only [stepAt, act]; split
  · split
    · rename_i e _ z; exact eval_only (only_map _ (only_call (met_openings hY hL h k i e fun f => op f _ _ z)))
    · rfl
  · rfl
omit hY hL h i y k in
theorem met_vouch (ops terms g) : eval (met E a t n g) (act s κ l a (.vouch ops terms)) = stepAt t a s κ l (.vouch ops terms) := by
  refine met_quiet ?_ g
  simp only [act]; split
  · split; exacts [only_seq (plain_pads ..) fun _ => trivial, trivial]
  · trivial
omit hY hL h i y k in
theorem met_request (v msg sum g) :
    eval (met E a t n g) (act s κ l a (.request v msg sum)) = stepAt t a s κ l (.request v msg sum) := by
  refine met_quiet ?_ g
  simp only [act]; split
  · split
    · exact only_seq (only_seq (only_call (.inl ⟨_, rfl⟩)) fun _ => only_seq (only_call (.inl ⟨_, rfl⟩)) fun _ => trivial)
        fun _ => trivial
    · trivial
  · trivial
end RangeKeys.Lists
