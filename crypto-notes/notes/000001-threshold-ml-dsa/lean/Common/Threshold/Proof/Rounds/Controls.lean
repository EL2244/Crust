import Common.Threshold.Proof.Rounds.Stubborn
/-! # Proofs of the general controls on sessions -/
noncomputable section
namespace Common.Threshold.Rounds
open Classical Finset Function Common Common.Threshold.Witness
variable {τ : Types} {O α β : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {M : Model S} {C : Finset τ.Id} {t : τ.Pub → Task τ} {name : ℕ}
  {lie : τ.Card → Option (Option S.Out)}

theorem always {B : Cheaters S} {n win} (h : ∀ g, K.adv B M (.fixed g) C n win = 1) : FixedAndRandom fun E => K.adv B M E C n win = 1 :=
  (fixedAndRandom_ge (M.game C (win B.name) (K.beside B n)) (ε := 0) fun g => by rw [sub_zero]; exact (h g).ge).imp fun E q =>
    le_antisymm (Env.pr_le_one _ _) (by rwa [sub_zero] at q)
theorem sure_pure {P : Prop} (h : P) : Sure g (pure P : Prog O RO Prop) := fun b hb => by
  rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb; exact hb ▸ h
/-- The rule for wins of one of two goals, where the verdict meets `V` beside the replies `lie'`. -/
theorem ends_wins₂ {lie' : τ.Card → Option (Option S.Out)} {V : τ.Pub → Verdict τ → Prop}
    (hl : ∀ g : (x : O) → RO x, ∀ pub c, ∀ v ∈ lie' c, lie c = some v ∨ lie c = none ∧ ¬ Bad S C pub c ∧
      ∀ i run x o c c', M.allows c.log i run x → Steps g c i run x o c' → some o.1 = v)
    (hV : Ends K t name lie' V) (J : Log S → Prop) (J₀ : ∀ pub, J ⟨pub, C.toList.map .corrupt⟩)
    (J₁ : ∀ g a b, J a.2.log → Moves g K name M a b → J b.2.log) (win win' : ℕ → Goal S (List (Record S)))
    (h : ∀ g r c, Ending K M C t name lie r c.log → V c.log.pub r.verdict → J c.log →
      Sure g (win name [r] c) ∨ Sure g (win' name [r] c)) :
    FixedAndRandom fun E => drivable K M C t lie E ≤ once K M C t name lie E win + once K M C t name lie E win' :=
  setup_chance_le M C _ (Drives K M C t lie) _ _ fun g y hy d => by
    obtain ⟨r, u, el, a₁, a₂, a₃⟩ := stubborn_ends (g := g) (stubborn name t lie).answer (fun pub v _ => V pub v) J J₀ (J₁ g)
      (fun pub inj car _ _ _ _ _ B => B.runs inj car (hl g pub) (hV pub)) y hy d
    rw [el]; exact h g r y.2 a₁ a₂ a₃
theorem once_false (E : Env O RO) : once K M C t name lie E (fun _ _ _ => pure False) = 0 :=
  pr_zero E _ (leaves_bind _ _ (leaves_all _ fun _ => id))
theorem ends_wins {lie' : τ.Card → Option (Option S.Out)} {V : τ.Pub → Verdict τ → Prop}
    (hl : ∀ g : (x : O) → RO x, ∀ pub c, ∀ v ∈ lie' c, lie c = some v ∨ lie c = none ∧ ¬ Bad S C pub c ∧
      ∀ i run x o c c', M.allows c.log i run x → Steps g c i run x o c' → some o.1 = v)
    (hV : Ends K t name lie' V) (J : Log S → Prop) (J₀ : ∀ pub, J ⟨pub, C.toList.map .corrupt⟩)
    (J₁ : ∀ g a b, J a.2.log → Moves g K name M a b → J b.2.log) (win : ℕ → Goal S (List (Record S)))
    (h : ∀ g r c, Ending K M C t name lie r c.log → V c.log.pub r.verdict → J c.log → Sure g (win name [r] c)) :
    FixedAndRandom fun E => drivable K M C t lie E ≤ once K M C t name lie E win :=
  (ends_wins₂ hl hV J J₀ J₁ win (fun _ _ _ => pure False) fun g r c a b d => .inl (h g r c a b d)).imp fun E q => by
    rwa [once_false, add_zero] at q
/-- The same with no property of the log, for a goal that ends in a proposition. -/
theorem plain_wins {V : τ.Pub → Verdict τ → Prop} (hV : Ends K t name lie V)
    {P : ℕ → Log S → Record S → List (Record S) → Prop → Prop}
    (h : ∀ g r (w : Log S), Ending K M C t name lie r w → V w.pub r.verdict → ∀ d ∈ (fixed g (K.done name M w r [])).support, P name w r [] d) :
    FixedAndRandom fun E => drivable K M C t lie E ≤ once K M C t name lie E (fun s => K.goal s M fun w r l d => pure (P s w r l d)) :=
  ends_wins (fun _ _ _ _ e => .inl e) hV (fun _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) _ fun g r c e v _ =>
    goal_sure e.safe (fun _ => e.links) fun d hd => sure_pure (h g r c.log e v d hd)
/-- Under a verifier that draws nothing, the task is done, or a goal that holds of each task that is not done is won. -/
theorem done_or_wins (det : ∀ pub y m x, NoDraw (S.verify pub y m x)) {V : τ.Pub → Verdict τ → Prop} (hV : Ends K t name lie V)
    {P : ℕ → Log S → Record S → List (Record S) → Prop → Prop}
    (h : ∀ r (w : Log S), Ending K M C t name lie r w → V w.pub r.verdict → ∀ d, ¬ d → P name w r [] d) :
    FixedAndRandom fun E => drivable K M C t lie E - once K M C t name lie E (K.finished M) ≤
      once K M C t name lie E (fun s => K.goal s M fun w r l d => pure (P s w r l d)) := by
  refine (ends_wins₂ (fun _ _ _ _ e => .inl e) hV (fun _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial) _ (K.finished M)
    fun g r c e v _ => ?_).imp fun E q => sub_le_iff_le_add.2 q
  have nd : NoDraw (K.done name M c.log r []) := by
    unfold Coordinator.done
    split
    · cases r.verdict.sig; exacts [trivial, det _ _ _ _]
    all_goals trivial
  have one : ∀ d ∈ (fixed g (K.done name M c.log r [])).support, d = Hop.eval g (K.done name M c.log r []) := fun d hd => by
    rwa [Hop.fixed_eval g nd, PMF.support_pure, Set.mem_singleton_iff] at hd
  by_cases q : Hop.eval g (K.done name M c.log r [])
  · exact .inr (goal_sure e.safe (fun _ => e.links) fun d hd => sure_pure (one d hd ▸ q))
  · exact .inl (goal_sure e.safe (fun _ => e.links) fun d hd => sure_pure (h r c.log e v d (one d hd ▸ q)))
theorem Driven.one (D : Driven K M C t lie) (E : Env O RO) : drivable K M C t lie E = 1 := pr_one E _ (leaves_map _ _ D)
theorem Driven.wins (D : Driven K M C t lie) {E : Env O RO} {win} (h : drivable K M C t lie E ≤ once K M C t name lie E win) :
    once K M C t name lie E win = 1 := le_antisymm (Env.pr_le_one _ _) (D.one E ▸ h)
variable {r : Record S} {w : Log S}
theorem Ending.undone (e : Ending K M C t name lie r w) (v : Void (S := S) t w.pub r.verdict) :
    ∀ d ∈ (fixed g (K.done name M w r [])).support, ¬ d := by
  intro d hd
  obtain ⟨k, P, -, -, q | ⟨x, m, q, -⟩⟩ := e.kind <;> simp only [Coordinator.done, q] at hd
  · rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd
    rintro hd'; rw [hd] at hd'
    obtain ⟨h, D, ⟨⟨-, a, -⟩, -⟩, -⟩ := hd'
    rw [v.1] at a; cases a
  · cases s : r.verdict.sig with
    | none => rw [s] at hd; simp at hd; simp [hd]
    | some y => rw [s] at hd; exact leaves_support g _ (v.2 ⟨x, k⟩ P m (e.task ▸ q) y s) d hd
theorem Ending.good (e : Ending K M C t name lie r w) {c} (hc : c ∈ r.task.parties) (hl : lie c = none) (nb : ¬ Bad S C w.pub c) :
    K.Ready name w r [] c :=
  ⟨e.able c ((e.clean c hc).2 nb), fun q => q.elim (fun ⟨f, a, b, n⟩ => n (e.timely c hl nb f a b)) fun ⟨_, _, q, _⟩ => by cases q⟩
theorem not_bad (pub : τ.Pub) (c : τ.Card) : ¬ Bad S ∅ pub c := fun ⟨_, h, _⟩ => by simp at h
theorem Ending.has (e : Ending K M C t name lie r w) {need : Need τ} {P : τ.Pub → τ.Card → Prop} (h : ∀ pub, (t pub).Has need (P pub)) :
    r.task.Has need (P w.pub) := e.task ▸ h _
theorem Ending.enough (e : Ending K M C t name lie r w) {need : Need τ} (h : Enough K M C t lie need) :
    r.task.Has need fun c => lie c = none ∧ ¬ Bad S C w.pub c := e.task ▸ h _ e.drives
theorem Ending.sized (e : Ending K M C t name lie r w) {need : Need τ} (h : Enough K M C t lie need) : r.task.Has need :=
  (e.enough h).mono le_rfl le_rfl fun _ _ _ => trivial
theorem Ending.unfounded (e : Ending K M C t name lie r w) {k f} (h : Unfounded C t lie k w.pub f) : ¬ K.Stands name w r [] k f := by
  rintro ⟨a, b, c, hc, x⟩
  rcases h with h | h | h
  · exact h (e.task ▸ a)
  · omega
  · rcases x with x | ⟨s, x⟩
    · exact x ((e.clean c (a hc)).2 (h c hc).1)
    · exact x (e.good (a hc) ((h c hc).2 s) (h c hc).1)
theorem Ending.hung (e : Ending K M C t name lie r w) {need : Need τ} (h : r.task.Has need fun c => lie c = none ∧ ¬ Bad S C w.pub c) :
    r.task.Has need fun c => K.Able name w r [] c ∧ ∀ fs ∈ r.rounds, (∀ f ∈ fs, f.heard = none) → ∀ f ∈ fs, f.card = c → f.Kept :=
  h.mono le_rfl le_rfl fun c hc q => ⟨(e.good hc q.1 q.2).1, fun _ hfs _ f hf => e.timely c q.1 q.2 f (mem_frames hfs hf)⟩

theorem stalls (V : Ends K t name lie (Void (S := S) t)) {need} (H : Enough K M C t lie need) : FixedAndRandom fun E =>
    drivable K M C t lie E ≤ once K M C t name lie E (K.stalled M need) ∧ drivable K M C t lie E ≤ once K M C t name lie E (K.hung M need) :=
  (plain_wins V fun _ _ _ e v d hd => ⟨e.due, (e.enough H).mono le_rfl le_rfl fun _ hc q => e.good hc q.1 q.2, e.undone v d hd⟩).and
    (plain_wins V fun _ _ _ e v d hd => ⟨e.links, e.due, .inl (e.undone v d hd), e.hung (e.enough H)⟩)
theorem needingAllStalls : NeedingAllStalls := fun _ _ _ _ _ _ _ _ _ _ _ V H =>
  (stalls V H).imp fun _ q => ⟨q.1, q.2, fun _ _ _ cl m => m.elim
    (fun m => q.1.trans (cl.2 _ _ _ _ (.tail _ (.tail _ (List.mem_map.2 ⟨_, m, rfl⟩)))))
    fun m => q.2.trans (cl.2 _ _ _ _ (.tail _ (.tail _ (List.mem_map.2 ⟨_, m, rfl⟩))))⟩
theorem sessionCounts : SessionCounts := by
  intro τ O RO S K M C t name lie need det H
  have V : Ends K t name lie fun _ _ => True := fun _ => beside_true _
  have a₁ := done_or_wins (M := M) (C := C) det V (P := fun s w r l d => K.Due w.pub r.task ∧ r.task.Has need (K.Ready s w r l) ∧ ¬ d)
    fun _ _ e _ d nd => ⟨e.due, (e.enough H).mono le_rfl le_rfl fun _ hc q => e.good hc q.1 q.2, nd⟩
  have a₂ := done_or_wins (M := M) (C := C) det V (P := fun s w r l d => Authentic w (r :: l) ∧ K.Due w.pub r.task ∧
      (¬ d ∨ ∃ fs ∈ r.rounds, ∀ f ∈ fs, f.heard = none) ∧ r.task.Has need fun c => K.Able s w r l c ∧
        ∀ fs ∈ r.rounds, (∀ f ∈ fs, f.heard = none) → ∀ f ∈ fs, f.card = c → f.Kept)
    fun _ _ e _ d nd => ⟨e.links, e.due, .inl nd, e.hung (e.enough H)⟩
  by_cases q : C = ∅ ∧ ∀ c, lie c = none
  · have a₃ := done_or_wins (M := M) (C := C) det V (P := fun s w r l d => K.Due w.pub r.task ∧ r.task.Has need ∧
        (∀ c ∈ r.task.parties, K.Ready s w r l c) ∧ ¬ d)
      fun _ _ e _ d nd => ⟨e.due, e.sized H, fun c hc => e.good hc (q.2 c) (q.1 ▸ not_bad _ _), nd⟩
    exact (a₁.and (a₂.and a₃)).imp fun _ x => ⟨x.1, x.2.1, fun _ _ => x.2.2⟩
  · exact (a₁.and a₂).imp fun _ x => ⟨x.1, x.2, fun a b => absurd ⟨a, b⟩ q⟩
theorem scapegoatsLose : ScapegoatsLose := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun H => ⟨fun V => plain_wins V fun _ _ _ e v d hd =>
      ⟨e.due, e.task ▸ H _ e.drives, e.undone v.1 d hd, fun f hf => e.unfounded (v.2 f hf)⟩,
    fun det V => done_or_wins det V fun _ _ e v _ nd => ⟨e.due, e.task ▸ H _ e.drives, nd, fun f hf => e.unfounded (v f hf)⟩⟩,
    fun V => plain_wins V fun _ _ _ e ⟨f, a, b⟩ _ _ => ⟨f, a, e.unfounded b⟩⟩
theorem idleLoses : IdleLoses := by
  intro τ O RO S K M t name need k lie V H
  have a₁ := plain_wins (M := M) (C := ∅) (P := fun s w r l d => K.Due w.pub r.task ∧ r.task.Has need ∧
    (∀ c ∈ r.task.parties, K.Ready s w r l c) ∧ ¬ d) V fun _ _ _ e v d hd =>
      ⟨e.due, e.sized H, fun c hc => e.good hc rfl (not_bad _ _), e.undone v d hd⟩
  have a₂ := stalls V H
  have a₃ := plain_wins (M := M) (C := ∅) (P := fun s w r l d => K.Due w.pub r.task ∧ r.task.Has need ∧ ¬ d ∧
    ∀ f ∈ r.verdict.found, ¬ K.Stands s w r l k f) V fun _ _ _ e v d hd =>
      ⟨e.due, e.sized H, e.undone v d hd, fun f _ => not_stands fun c _ hc => e.good hc rfl (not_bad _ _)⟩
  have a₄ := ends_wins (M := M) (C := ∅) (fun _ _ _ _ e => .inl e) V (fun _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) (K.unproved M need k deaf) fun g r c e v _ => goal_sure e.safe (fun _ => e.links) fun d hd =>
      sure_pure ⟨e.links, e.due, e.sized H, e.undone v d hd, fun f hf _ => ?_,
        fun x hx => ⟨fun y hy => ?_, fun _ _ _ _ => e.nore _ _ _ _ _⟩, fun x hx q => e.alone q.1, nofun⟩
  · have a₅ := ends_wins (M := M) (C := ∅) (fun _ _ _ _ e => .inl e) V (fun _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
      (fun s l c => Not <$> K.served M need s l c) fun g r c e v _ b hb => ?_
    · refine (a₁.and (a₂.and (a₃.and (a₄.and a₅)))).imp fun E ⟨p₁, ⟨p₂, p₂'⟩, p₃, p₄, p₅⟩ => ⟨p₁, p₂, p₂', p₃, p₄, ?_⟩
      have : M.game ∅ (fun l c => Not <$> K.served M need name l c) (K.beside (stubborn name t lie) 1) =
          Not <$> M.game ∅ (K.served M need name) (K.beside (stubborn name t lie) 1) := by simp only [Model.game, Pg.map_bind]
      have e : once K M ∅ t name lie E (fun s l c => Not <$> K.served M need s l c) = 1 - once K M ∅ t name lie E (K.served M need) :=
        (congrArg E.Pr this).trans (Env.pr_not _ _)
      rw [e] at p₅; linarith
    · rw [fixed_map, PMF.mem_support_map_iff] at hb
      obtain ⟨b, hb, rfl⟩ := hb
      intro q
      have := goal_zero (g := g) (K := K) (s := name) (M := M) (r := r) (l := []) (c := c) (P := fun w r l done => pure (Impartial S ∧
        K.Due w.pub r.task ∧ r.task.Has need ∧ done ∧
        (∃ h m, r.task = .sign h h.com.parties m) ∧ (∀ q ∈ r :: l, q.verdict.found = []) ∧
        ∀ c ∈ r.task.parties, w.Party c (fun _ => True) ∧ (w.Clean c → K.Able name w r l c))) fun _ _ d hd b hb => by
          rw [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
          rw [hb]; exact fun q => e.undone v d hd q.2.2.2.1
      rw [eq_true q] at hb
      exact (PMF.mem_support_iff _ _).1 hb this
  · have hf : f ∈ r.frames := by simpa using hf
    exact ⟨(e.clean _ (e.within f hf)).2 (not_bad _ _), e.timely _ rfl (not_bad _ _) f hf rfl⟩
  · have := (e.good (old_sub hx hy) rfl (not_bad _ _)).1.2.1 x hx hy
    obtain ⟨k, P, -, -, q | ⟨x, m, q, -⟩⟩ := e.kind <;> simpa only [Record.Had, q] using this
theorem ruleBinds : RuleBinds := by
  intro τ O RO S K M t name need q hq V H
  refine ends_wins (fun g pub c v hv => .inr ⟨rfl, not_bad _ _, fun i run x o c c' al st => ?_⟩) V (fun _ => True) (fun _ => trivial)
    (fun _ _ _ _ _ => trivial) _ fun g r c e v _ => goal_sure e.safe (fun _ => e.links) fun d hd =>
      sure_pure ⟨e.due, e.sized H, fun c hc => e.good hc rfl (not_bad _ _), e.undone v d hd⟩
  obtain ⟨-, -, k, -, st, z, h, -⟩ := st
  cases hv
  exact congrArg some (leaves_support g _ (leaves_serve_result (hq _ _ _ _ al k _) _ _) _ h)

theorem noKey_start (pub : τ.Pub) : NoKey (⟨pub, C.toList.map .corrupt⟩ : Log S) := by
  rintro i run k ⟨x, o, n, e, -⟩; simp at e
theorem noKey_moves {J : Log S → Prop} (h : ∀ c i run x y c', J c.log → Steps g c i run x y c' → ∀ k, Note.key k ∉ y.2)
    {a b : Mail S × Config S} (j : J a.2.log) (n : NoKey a.2.log) (m : Moves g K name M a b) : NoKey b.2.log := by
  cases m with
  | foreign _ _ st | carry _ _ _ st | replay _ _ _ st =>
    have := h _ _ _ _ _ _ j st
    obtain ⟨-, -, k, -, s, z, -, rfl⟩ := st
    exact n.add this
  | corrupt => exact n.corrupt _
  | ideal | refused => exact n
theorem keyless_steps (h : Keyless S) (c : Config S) (i run x y c') (st : Steps g c i run x y c') : ∀ k, Note.key k ∉ y.2 := by
  obtain ⟨-, -, k, -, s, z, q, -⟩ := st
  exact leaves_support g _ (leaves_serve_result (h i run x k _) _ _) _ q
theorem not_took (n : NoKey w) (h c) : ¬ r.Took w h c := by
  unfold Record.Took
  split <;> exact fun ⟨_, _, _, _, _, _, q, _⟩ => n _ _ _ q
/-- With no key noted, only unclean parties count toward the threshold of a key that was made. -/
theorem made_le (n : NoKey w) {h D} (m : r.Made w h D) : h.com.T ≤ #{c ∈ D | ¬ w.Clean c} := by
  obtain ⟨-, -, -, -, a⟩ := m
  exact a.trans (card_le_card fun c hc => by
    rw [mem_filter] at hc ⊢; exact ⟨hc.1, fun q => not_took n _ _ (hc.2 q)⟩)
theorem made_new {k P h D} (q : r.task = .keygen k P) (m : r.Made w h D) : h.com = k ∧ D ⊆ P := by
  obtain ⟨⟨P', a | ⟨x, a⟩, b⟩, -⟩ := m <;> rw [q] at a
  · cases a; exact ⟨rfl, b⟩
  · cases a
theorem keyless_fails {k : τ.Pub → Committee τ} (hT : ∀ pub, 0 < (k pub).T)
    (nb : ∀ pub, ∀ c ∈ (k pub).parties, ¬ Bad S C pub c) (J : Log S → Prop) (J₀ : ∀ pub, J ⟨pub, C.toList.map .corrupt⟩)
    (J₁ : ∀ g a b, J a.2.log → Moves g K name M a b → J b.2.log)
    (h : ∀ g : (x : O) → RO x, ∀ c i run x y c', J c.log → Steps g c i run x y c' → ∀ k, Note.key k ∉ y.2) :
    FixedAndRandom fun E => drivable K M C (fun pub => .keygen (k pub) (k pub).parties) (fun _ => none) E ≤
      once K M C (fun pub => .keygen (k pub) (k pub).parties) name (fun _ => none) E (K.failed M {}) := by
  refine ends_wins (fun _ _ _ _ e => .inl e) (V := fun _ _ => True) (fun _ => beside_true _) (fun w => J w ∧ NoKey w)
    (fun pub => ⟨J₀ pub, noKey_start pub⟩) (fun g a b j m => ⟨J₁ g a b j.1 m, noKey_moves (h g) j.1 j.2 m⟩) _
    fun g r c e _ j => goal_sure e.safe (fun _ => e.links) fun d hd => ?_
  have par : r.task.parties = (k c.log.pub).parties := by simp [e.task, Task.parties, Task.old, Task.new]
  have hT := hT c.log.pub
  refine sure_pure ⟨e.due, ?_, fun x hx => e.good hx rfl (nb _ x (par ▸ hx)), fun q => ?_⟩
  · rw [e.task]; exact ⟨nofun, fun x hx => by cases hx; simp⟩
  · simp only [Coordinator.done, e.task, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hd
    obtain ⟨h, D, ⟨m, -⟩, -⟩ := hd ▸ q
    obtain ⟨a, b⟩ := made_new e.task m
    have := made_le j.2 m
    rw [filter_false_of_mem fun x hx => not_not.2 ((e.clean x (par ▸ b hx)).2 (nb _ x (b hx))), a] at this
    simp at this; omega
theorem keylessFails : KeylessFails := by
  intro τ O RO S k name hT t
  refine ⟨fun K M h => keyless_fails hT (fun _ _ _ => not_bad _ _) (fun _ => True) (fun _ => trivial) (fun _ _ _ _ _ => trivial)
    fun g c i run x y c' _ => keyless_steps h c i run x y c', fun K M C ⟨j, hj⟩ nb => keyless_fails hT nb (·.Corrupt j)
      (fun _ => by simp [Log.Corrupt, hj]) (fun _ _ _ a m => m.suffix.subset a) fun g c i run x y c' a st => ?_⟩
  obtain ⟨-, -, k, -, s, z, q, -⟩ := st
  have : ((wary S).step i run x k (c.state i)).serve ((wary S).link c.log.Corrupt i) c.shared =
      .ret (((none, []), c.state i), c.shared) := by
    show (if ∃ i, c.log.Corrupt i then _ else _ : Prog _ _ _).serve _ _ = _
    exact (congrArg (fun p => Prog.serve _ p _) (if_pos ⟨j, a⟩)).trans rfl
  rw [this, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at q
  cases q; nofun
theorem falseKeyMisleads : FalseKeyMisleads := by
  intro τ O RO S K M C k P name lie keep t H
  rcases H with V | ⟨low, h, V⟩
  · refine plain_wins V fun g r w e ⟨x, hx, lt⟩ d _ => ⟨x, hx, fun ⟨h, ⟨m, _⟩, le⟩ => ?_⟩
    obtain ⟨a, b⟩ := made_new e.task m
    have := le.trans (card_le_card (t := {c ∈ x.2 | ¬ Bad S C w.pub c}) fun c hc => by
      rw [mem_filter] at hc ⊢
      exact ⟨hc.1, (e.clean c (by simpa [e.task, t, Task.parties, Task.old, Task.new] using b hc.1)).1 hc.2.1⟩)
    rw [a] at this; omega
  · refine ends_wins (fun _ _ _ _ e => .inl e) V NoKey noKey_start
      (fun g a b j m => noKey_moves (J := fun _ => True) (fun c i run x y c' _ => keyless_steps h c i run x y c') trivial j m) _
      fun g r c e v j => goal_sure e.safe (fun _ => e.links) fun d _ => ?_
    obtain ⟨x, hx⟩ := Option.ne_none_iff_exists'.1 v
    refine sure_pure ⟨x, hx, fun ⟨h, ⟨m, _⟩, _⟩ => ?_⟩
    obtain ⟨a, b⟩ := made_new e.task m
    have sub := e.due.2.1 (k c.log.pub, P c.log.pub) (by rw [e.task]; rfl)
    have : _ < (k c.log.pub).T := low _ _ (e.safe.2.1 (k c.log.pub, P c.log.pub) (by rw [e.task]; rfl))
    have := (a ▸ made_le j m).trans (card_le_card (filter_subset_filter _ (b.trans sub)))
    dsimp only at *; omega
theorem nets_runs {B : Cheaters S} {t l} {p : Prog (Act S) Act.Reply α} (h : Nets p) (b z) :
    Runs g K M t l B p b z fun _ _ z => [] ∈ z.2.1 := by
  induction p generalizing b z with
  | ret a => exact h.elim
  | draw p k ih => exact fun a _ => ih a (h a) b z
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ (h _) b z
    | round ask => exact fun y _ => ih _ (h _) _ _
    | net x =>
      simp only [Runs]; split_ifs with q
      · exact fun r _ => runs_inv (I := fun _ z => [] ∈ z.2.1) (fun _ _ _ h _ _ => List.mem_cons_of_mem _ h)
          (fun _ _ _ h _ _ _ => List.mem_cons_of_mem _ h) _ _ _ List.mem_cons_self
      · exact ih _ (h.resolve_left q) b z
theorem Runs.and {B : Cheaters S} {t l} {p : Prog (Act S) Act.Reply α} {b z} {Q Q' : α → B.σ → Place S → Prop}
    (h : Runs g K M t l B p b z Q) (h' : Runs g K M t l B p b z Q') : Runs g K M t l B p b z fun a b z => Q a b z ∧ Q' a b z := by
  induction p generalizing z b with
  | ret a => exact ⟨h, h'⟩
  | draw p k ih => exact fun a ha => ih a (h a ha) (h' a ha)
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ h h'
    | net x =>
      simp only [Runs] at h h' ⊢
      split_ifs at h h' ⊢
      exacts [fun r hr => ih _ (h r hr) (h' r hr), ih _ h h']
    | round ask => exact fun y hy => ih _ (h y hy) (h' y hy)
theorem flushIsAClock : FlushIsAClock := fun _ _ _ _ K M t name _ N H =>
  setup_chance_le' M ∅ _ (Drives K M ∅ t fun _ => none) _ fun g y hy d => by
    obtain ⟨r, u, el, e, v, -⟩ := stubborn_ends (g := g) (stubborn name t fun _ => none).answer (fun _ _ z => [] ∈ z.2.1)
      (fun _ => True) (fun _ => trivial) (fun _ _ _ _ => trivial) (fun pub inj car _ _ _ _ _ B => (nets_runs (N pub) _ _).and
        ((B.runs inj car (lie' := fun _ => none) nofun (beside_true _)).mono fun _ _ _ h => h.2)) y hy d
    rw [el]
    exact goal_sure e.safe (fun _ => e.links) fun _ _ => sure_pure ⟨e.links, e.due, .inr ⟨[], v, nofun⟩, e.hung (e.enough H)⟩

theorem holds_given {l : List (Record S)} {h c} (low : ∀ q ∈ l, ∀ D, ¬ q.Made w h D) (H : Holds w l h c) :
    S.given w.pub h := by
  induction l with
  | nil => exact H
  | cons q l ih =>
    exact H.elim (fun ⟨D, m, _⟩ => absurd m (low q List.mem_cons_self D)) fun x => ih (fun q' hq => low q' (List.mem_cons_of_mem _ hq)) x.2
theorem nothingServed : NothingServed := by
  intro τ O RO S K B M E C n need H
  refine pr_zero E _ (leaves_bind _ _ (leaves_all _ fun ⟨l, c⟩ => ?_))
  obtain _ | ⟨r, l⟩ := l
  · exact id
  by_cases q : ∃ h m, r.task = .sign h h.com.parties m
  swap
  · exact leaves_bind _ _ (leaves_all _ fun d ⟨_, _, _, _, _, _, a, _⟩ => q a)
  obtain ⟨h, m, q⟩ := q
  rcases H with H | H | H
  · refine leaves_bind _ _ (leaves_mono (P := Not) _ ?_ fun d nd ⟨_, _, _, _, _, a, _⟩ => nd a)
    simp only [Coordinator.done, q]
    cases r.verdict.sig; exacts [id, H _ _ _ _]
  · exact leaves_bind _ _ (leaves_all _ fun d ⟨a, _⟩ => H _ a.1)
  · exact leaves_bind _ _ (leaves_all _ fun d ⟨_, _, a, _⟩ => H a)
theorem paddingServesNothing : PaddingServesNothing := by
  intro τ O RO S K B M E C n need low le kl pad
  refine pr_zero E _ (leaves_bind _ _ (leaves_mono _ (noKey_play kl M C _) fun ⟨l, c⟩ nk => ?_))
  obtain _ | ⟨r, l⟩ := l
  · exact id
  refine leaves_bind _ _ (leaves_all _ fun d ⟨safe, _, _, _, has, _, ⟨h, m, q⟩, _, all⟩ => ?_)
  have par : r.task.parties = h.com.parties := by simp [q, Task.parties, Task.old, Task.new]
  have few : #{x ∈ h.com.parties | ¬ c.log.Clean x} < h.com.T := low _ _ (safe.2.2 (h, h.com.parties) (by rw [q]; rfl)).1
  have big : h.com.T ≤ #h.com.parties := (le _).trans (by simpa using has.1 (h, h.com.parties) (by rw [q]; rfl))
  obtain ⟨x, hx, cl⟩ : ∃ x ∈ h.com.parties, c.log.Clean x := by_contra fun no => by
    rw [filter_true_of_mem (p := fun x => ¬ c.log.Clean x) fun x hx z => no ⟨x, hx, z⟩] at few; omega
  have had := ((all x (par ▸ hx)).2 cl).2.1 (h, h.com.parties) (by rw [q]; rfl) hx
  simp only [Record.Had, q] at had
  obtain ⟨y, hy, no⟩ := pad _ _ (holds_given (fun p hp D m => absurd ((made_le nk m).trans (card_le_card
    (filter_subset_filter _ m.2.2.2.1))) (not_le.2 few)) had)
  obtain ⟨i, e, -⟩ := (all y (par ▸ hy)).1
  exact no i e
/-- A property of the verdicts holds of each record of a life. -/
theorem life_each (B : Cheaters S) (pub) {V : Record S → Prop}
    (hV : ∀ t m b u l, Leaves (fun y => V ⟨t, y.2.2.2, y.1.1⟩) ((K.lead pub B.name t m).serve (K.host B pub t l) (b, u, []))) :
    ∀ n m b u l, (∀ q ∈ l, V q) → Leaves (fun l => ∀ q ∈ l, V q) (K.life B pub n m b u l)
  | 0, _, _, _, _, h => h
  | n + 1, m, _, _, l, h => leaves_bind _ _ (leaves_all _ fun ⟨⟨t, b⟩, u⟩ =>
      leaves_bind _ _ (leaves_mono _ (hV t m b u l) fun ⟨⟨_, m⟩, b, u, _⟩ hv =>
        life_each B pub hV n m b u _ fun q hq => (List.mem_cons.1 hq).elim (· ▸ hv) (h q)))
theorem neverAdopts : NeverAdopts := by
  intro τ O RO S K B M E C n need no
  refine pr_zero E _ (leaves_bind _ _ (leaves_bind _ _ (leaves_all _ fun z => leaves_mono _ (leaves_serve_result
    (life_each (K := K) (V := fun q => ∀ h P x, q.task = .adopt h P x → q.verdict.key = none) B z.1 (fun t m b u l => ?_) n _ _ _ [] nofun) _ _)
    fun ⟨l, c⟩ h => leaves_map _ _ (leaves_all _ fun _ ⟨_, r, _, x, _, q, hq, a, D, m⟩ => ?_))))
  · cases t with
    | adopt h P x => exact leaves_mono _ (leaves_serve_result (no _ _ h P x m) _ _) fun _ e _ _ _ _ => e
    | _ => exact leaves_all _ fun _ _ _ _ => nofun
  · obtain ⟨u, rs, v⟩ := q
    cases u with
    | adopt => cases (h _ (List.mem_of_mem_tail hq) _ _ _ rfl).symm.trans m.2.1
    | _ => cases a
/-- A program that begins with the set-up, and ends well after each outcome that meets a condition. -/
theorem setup_le {F : τ.Pub → Prop} (k : _ → Prog O RO Prop) (h : ∀ r, F r.1 → Leaves id (k r)) :
    FixedAndRandom fun E => E.Pr ((F ·.1) <$> S.setup) ≤ E.Pr (S.setup >>= k) := by
  refine (fixedAndRandom_le_sum ({()} : Finset Unit) ((F ·.1) <$> S.setup) (fun _ => S.setup >>= k) fun g => ?_).imp fun E q => by
    rwa [sum_singleton] at q
  rw [sum_singleton, Env.Pr_fixed, Env.Pr_fixed]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [fixed_bind, ← mean_ind_true, ← mean_ind_true, mean_bind, fixed_map, mean_map]
  refine mean_mono _ fun r _ => ?_
  by_cases f : F r.1
  · rw [mean_ind_true, fixed_true_of_support g (leaves_support g _ (h r f))]; exact ind_le_one _
  · rw [ind_neg f]; exact zero_le
theorem credulousJudgesLose : CredulousJudgesLose := by
  intro τ O RO S K M C t k i a hi
  have cl : ∀ w : Log S, Injective (S.card w.pub) → (∀ j, w.Corrupt j ↔ j ∈ C) → ∀ u : Task τ,
      ¬ u.Names k {S.card w.pub i} (¬ w.Clean ·) := fun w inj bad u ⟨_, _, c, hc, n⟩ => n (by
    rw [mem_singleton.1 hc]; exact ⟨⟨i, rfl, trivial⟩, fun ⟨j, e, q⟩ => hi (inj e ▸ (bad j).1 q)⟩)
  simp only [Court.slandered, Model.adv, Model.game, Model.play, Pg.bind_assoc]
  refine FixedAndRandom.and ?_ ?_ <;> refine setup_le _ fun r ⟨inj, _, k', P, kind, _, car, tol⟩ => leaves_bind _ _ ?_
  all_goals have kd : t r.1 = .keygen k' P ∨ ∃ x m, t r.1 = .sign ⟨x, k'⟩ P m ∧ S.given r.1 ⟨x, k'⟩ :=
    kind.imp (·.1) fun ⟨x, m, a₁, a₂, _⟩ => ⟨x, m, a₁, a₂⟩
  · have bad : ∀ j, (start C r).log.Corrupt j ↔ j ∈ C := fun j => by simp [Log.Corrupt]
    exact ⟨⟨_, List.mem_singleton_self _, cl (start C r).log inj bad _⟩,
      safe_of (w := (start C r).log) inj bad kd car tol (by simp) (by simp [Log.Started]), nofun⟩
  · rw [Pg.serve_map, Pg.serve_call, Model.answer, if_pos ⟨by simp [Log.Corrupt, hi], trivial, by simp [Log.Started]⟩, sample_bind]
    refine leaves_map _ _ fun c => leaves_bind _ _ (leaves_all _ fun ⟨⟨y, st⟩, z⟩ => ?_)
    let w : Log S := (start C r).log.add (.step i 0 (.inl (.other a)) y.1 y.2)
    have bad : ∀ j, w.Corrupt j ↔ j ∈ C := fun j => by simp [w, Log.Corrupt, Log.add]
    refine ⟨⟨_, List.mem_singleton_self _, cl w inj bad _⟩, safe_of (w := w) inj bad kd car tol (fun j _ _ _ _ q => ?_)
      (by simp [w, Log.Started, Log.add]), fun e he _ => ?_⟩
    · simp only [w, Log.add, List.mem_cons, Event.step.injEq, List.mem_map, reduceCtorEq, and_false, exists_false, or_false] at q
      exact q.1 ▸ hi
    · obtain rfl := List.mem_singleton.1 he
      exact ⟨i, rfl, y.2, List.mem_cons_self⟩
theorem guardPasses : GuardPasses := fun _ _ _ _ _ _ _ _ _ _ _ _ =>
  ⟨fun h => (if_neg fun q => h q.1).trans (if_pos (.inl h)),
    fun a h n => (if_neg fun q => n q.2).trans (if_neg fun q => q.elim (· h) fun q => q.1 a)⟩
theorem readings : Readings := by
  intro τ O RO S K M s w r l
  refine ⟨fun i b h hi => ⟨by simpa using hi, by simp, _, mem_singleton_self _, .inl fun q => q.2 ⟨i, rfl, h⟩⟩,
    fun c hc cl na => ⟨⟨by simpa using hc, by simp, c, mem_singleton_self _, .inr ⟨rfl, fun q => na q.1⟩⟩, ?_⟩,
    ⟨fun h P k Q D c q ne m => ⟨?_, fun hc => .inl ⟨D, m, hc⟩⟩, fun h c no => ⟨fun x => x.elim (fun ⟨D, m, _⟩ => absurd m (no _ _)) (·.2),
      fun x => .inr ⟨fun h' D m => absurd m (no _ _), x⟩⟩⟩,
    fun h P x c q hc p hp P' k Q h' D e m a => ?_, fun h P k Q mo q ne c hc rd no => ?_, fun c few => ?_,
    fun c cl had no => ⟨cl, had, fun ⟨⟨i, run, x, o, n, a, b⟩, _⟩ => a (no _ _ _ _ _ b)⟩⟩
  · rintro ⟨-, -, x, hx, a | ⟨a, -⟩⟩
    · exact a (mem_singleton.1 hx ▸ cl)
    · cases a
  · rintro (⟨D', ⟨⟨P', a | ⟨x, a⟩, -⟩, -⟩, -⟩ | ⟨a, -⟩)
    · rw [q] at a; cases a; exact ne rfl
    · rw [q] at a; cases a
    · exact (a _ D m).2 (h, P) (by rw [q]; rfl) rfl
  · have := a.2.1 (h, P) (by rw [q]; rfl) hc
    simp only [Record.Had, q] at this
    exact this.2.2 p hp ⟨_, _, _, e⟩ h' D m
  · simp only [Coordinator.done, q]
    rintro ⟨h', D, ⟨⟨⟨P', a | ⟨x, a⟩, -⟩, -⟩, -⟩, er⟩ <;> rw [q] at a <;> cases a
    exact no (er mo (h, P) rfl (fun e => ne (congrArg Holding.com e).symm) c hc rd)
  · rintro ⟨x, -, -, new, a, ⟨i, run, m, -, st⟩, pos, le⟩
    rcases few with few | few
    · have := (few _ _ _ _ _ st).1
      have := le.trans (card_le_card (t := {d ∈ new.parties | ¬ w.Clean d}) fun d hd => by
        rw [mem_filter] at hd ⊢
        exact ⟨hd.1, fun cl => let ⟨_, _, _, _, _, u, z, e⟩ := hd.2 cl; (few _ _ x.1 new a (e ▸ u)).2 z⟩)
      omega
    · exact (few _ _ _ _ _ st).elim (· m) pos.ne'
end Common.Threshold.Rounds
