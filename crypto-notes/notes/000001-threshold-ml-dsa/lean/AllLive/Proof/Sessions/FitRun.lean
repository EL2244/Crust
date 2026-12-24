import AllLive.Proof.Sessions.Fit
/-! # Two ways to answer that fit at each part fit on whole runs -/
noncomputable section
namespace AllLive.Proof.Couple
open Classical Function Common Common.Hop
variable {Q Q' σ σ' α β : Type} {R : Q → Type} {R' : Q' → Type} {G : Setting}
variable {h : Side R σ} {h' : Host R' σ'} {m : Sim G R} {m' : Sim G R'} {b : Fixed G} {I : Tie G σ σ'}

structure Both (I : Tie G σ σ') (s : Front G) (K : Kept G) (t : σ) (s' : Front G) (K' : Kept G) (t' : σ') : Prop where
  asked : s'.asked = s.asked
  dealt : s'.dealt = s.dealt
  loaded : s'.loaded = s.loaded
  bound : s'.bound = s.bound
  states : Match s.states s'.states
  tie : Level K K' ∧ I K.written s.states.length (waits s.states s'.states) t t'
/-- What a request leaves on the two sides. -/
def After (I : Tie G σ σ') (r : (β × Front G) × Kept G) (u : σ) (r' : (β × Front G) × Kept G) (u' : σ') : Prop :=
  r'.1.1 = r.1.1 ∧ Both I r.1.2 r.2 u r'.1.2 r'.2 u'
variable {s s' : Front G} {K K' K₁ K₂ : Kept G} {t u : σ} {t' u' : σ'}
theorem Both.same (B : Both I s K t s' K' t') (x : β) :
    Le h h' ((pure (x, s) : KS G R _) K) t ((pure (x, s') : KS G R' _) K') t' (After I) := Le.pure ⟨rfl, B⟩
/-- A state at place `n` gives way to one that waits no more. -/
theorem Both.gone (F : Fits h h' m m' b I) (B : Both I s K t s' K' t') {n i gid p p' S} (a : Twin n p p')
    (no : (∀ a e, p ≠ .revealed a e) ∧ ∀ a, p ≠ .committed a) (j : Level K₁ K₂ ∧ I K₁.written s.states.length S u u')
    (hS : ∀ w ∈ waits s.states s'.states, w.a.n ≠ n → w ∈ S) : Both I (s.put n i gid p) K₁ u (s'.put n i gid p') K₂ u' := by
  refine ⟨B.asked, B.dealt, B.loaded, B.bound, B.states.set a, j.1, F.mono _ _ _ _ _ _ _ j.2 (by simp [Front.put]) fun w hw => ?_⟩
  by_cases c : w.a.n = n
  · obtain ⟨-, -, ⟨-, e, he, -⟩ | he⟩ := waits_here B.states hw c
    · exact (no.1 _ _ he).elim
    · exact (no.2 _ he).elim
  · exact hS w (waits_set hw c) c
theorem Both.spent (F : Fits h h' m m' b I) (B : Both I s K t s' K' t') {n i gid} (x : β)
    (j : Level K₁ K₂ ∧ I K₁.written s.states.length (waits s.states s'.states) u u') :
    Le h h' ((pure (x, s.put n i gid .spent) : KS G R _) K₁) u ((pure (x, s'.put n i gid .spent) : KS G R' _) K₂) u' (After I) :=
  Le.pure ⟨rfl, B.gone F .spent ⟨nofun, nofun⟩ j fun _ hw _ => hw⟩
attribute [local irreducible] Row.steer digest onF noted opens ask known dealing acceptAt
variable (F : Fits h h' m m' b I) (B : Both I s K t s' K' t')
include F B
theorem Both.commit (i) : Le h h' (step m b (.commit i) s K) t (step m' b (.commit i) s' K') t' (After I) := by
  rcases e0 : s.loaded i with _ | gid
  · simp only [step, B.loaded, e0]; exact B.same _
  · simp only [step, B.loaded, B.states.len, e0]
    split
    · rename_i c
      refine Le.bind (Le.map (F.close gid i _ _ _ t t' B.tie.2 (fun w => waits_lt) c) (J' := fun o u o' u' => o.2 = K ∧ o'.2 = K' ∧
        ((o.1 = none ∧ o'.1 = none ∧ I K.written (s.states.length + 1) (waits s.states s'.states) u u') ∨ ∃ a a', o.1 = some a ∧
          o'.1 = some a' ∧ a.n = s.states.length ∧ a'.cm = a.cm ∧ a'.sw = a.sw ∧
          I K.written (s.states.length + 1) (insert ⟨i, gid, a, a', false⟩ (waits s.states s'.states)) u u'))
        fun _ _ _ _ j => ⟨rfl, rfl, j⟩) fun ⟨o, K₁⟩ v ⟨o', K₂⟩ v' ⟨e1, e2, j⟩ => ?_
      cases e1; cases e2
      rcases j with ⟨rfl, rfl, j⟩ | ⟨a, a', rfl, rfl, en, ec, es, j⟩
      · refine Le.pure ⟨rfl, B.asked, B.dealt, rfl, B.bound, B.states.append .spent, B.tie.1,
          F.mono _ _ _ _ _ _ _ j (by simp) fun w hw => (waits_append B.states hw).resolve_right ?_⟩
        rintro ⟨-, e⟩; split at e
        · obtain ⟨_, e⟩ := e; cases e
        · cases e.1
      · simp only [Option.elim, ec, es]
        refine Le.pure ⟨rfl, B.asked, B.dealt, rfl, B.bound, B.states.append (.committed en ec), B.tie.1.note ..,
          F.mono _ _ _ _ _ _ _ j (by simp) fun w hw => (waits_append B.states hw).symm.imp_left ?_⟩
        rintro ⟨-, e⟩; split at e
        · obtain ⟨_, e⟩ := e; cases e
        · rename_i o
          obtain ⟨e, e'⟩ := e
          cases w; cases e; cases e'; simp only [Bool.not_eq_true] at o; subst o; rfl
    · exact B.same _
theorem Both.reveal (n ctx msg cms sum) :
    Le h h' (step m b (.reveal n ctx msg cms sum) s K) t (step m' b (.reveal n ctx msg cms sum) s' K') t' (After I) := by
  rcases e : s.states[n]? with _ | ⟨i, gid, p⟩
  · simp only [step, e, B.states.none e]; exact B.same _
  obtain ⟨p', e', tw⟩ := B.states.rel _ _ _ _ e
  cases tw with
  | @committed a a' en ec =>
    simp only [step, e, e', B.bound, ec]
    split
    · split
      · refine (F.onF _).after B.tie fun mu K₁ K₂ v v' j => (F.noted _ _).after j fun ssid K₃ K₄ v v' j => ?_
        have hw : (⟨i, gid, a, a', false⟩ : Wait G) ∈ waits s.states s'.states := by simp [waits, en, e, e']
        refine Le.bind (Le.map (F.shown _ _ _ _ v v' j.2 (fun w => waits_lt) hw rfl) (J' := fun y u y' u' => y.2 = K₃ ∧ y'.2 = K₄ ∧
          y'.1 = { y.1 with fresh := y'.1.fresh } ∧ y.1.n = a.n ∧
          I (update K₃.written (gid, i, y.1.sd) (some (y.1.cm, y.1.sw - cellsOf b.k.a.2 y.1.y))) s.states.length
            (insert ⟨i, gid, y.1, y'.1, true⟩ {v ∈ waits s.states s'.states | v.a.n ≠ a.n}) u u')
          fun _ _ _ _ j => ⟨rfl, rfl, j⟩) fun ⟨y, K₅⟩ v ⟨y', K₆⟩ v' ⟨e1, e2, e3, e4, k⟩ => ?_
        cases e1; cases e2
        obtain ⟨x, rfl⟩ : ∃ x, y' = { y with fresh := x } := ⟨_, e3⟩
        refine Le.pure ⟨rfl, B.asked, B.dealt, B.loaded, rfl, B.states.set (.revealed (e4.trans en) rfl),
          ⟨congrArg (update · _ _) j.1.1, j.1.2, j.1.3⟩, F.mono _ _ _ _ _ _ _ k (by simp [Front.put]) fun w hw => ?_⟩
        by_cases c : w.a.n = n
        · obtain ⟨e1, e2, ⟨o, _, he, he'⟩ | he⟩ := waits_here B.states hw c
          · have f := (Phase.revealed.inj he).1; have f' := (Phase.revealed.inj he').1
            cases w; cases e1; cases e2; cases o; dsimp only at f f'; subst f f'; exact .inl rfl
          · cases he
        · exact .inr ⟨waits_set hw c, en ▸ c⟩
      · exact B.spent F _ B.tie
    · exact B.same _
  | _ => simp only [step, e, e']; exact B.same _
theorem Both.flag (n sds) : Le h h' (step m b (.flag n sds) s K) t (step m' b (.flag n sds) s' K') t' (After I) := by
  rcases e : s.states[n]? with _ | ⟨i, gid, p⟩
  · simp only [step, e, B.states.none e]; exact B.same _
  obtain ⟨p', e', tw⟩ := B.states.rel _ _ _ _ e
  cases tw with
  | @revealed a a' y en ey =>
    simp only [step, e, e', ey]
    refine (Calm.each fun _ => F.opens _ _ _).after B.tie fun o K₁ K₂ v v' j => ?_
    split
    · refine Calm.after (Calm.each fun _ => Calm.each fun _ => ?_) j fun pads K₁ K₂ v v' j => ?_
      · exact F.ask _
      refine (Calm.each fun _ => F.steer _ _ _ _).after j fun picks K₁ K₂ v v' j => (F.noted _ _).after j fun lb K₃ K₄ v v' j => ?_
      have hw : (⟨i, gid, a, a', true⟩ : Wait G) ∈ waits s.states s'.states := by simp [waits, en, e, e']
      refine Le.bind (Le.map (F.test _ lb _ _ _ v v' j.2 (fun w => waits_lt) hw rfl) (J' := fun y u y' u' => y'.1 = y.1 ∧ y.2 = K₃ ∧
        y'.2 = K₄ ∧ I K₃.written s.states.length {v ∈ waits s.states s'.states | v.a.n ≠ a.n} u u')
        fun _ _ _ _ j => ⟨j.1, rfl, rfl, j.2⟩) fun ⟨x, K₅⟩ v ⟨x', K₆⟩ v' ⟨e1, e2, e3, k⟩ => ?_
      cases e1; cases e2; cases e3
      cases x with
      | none => exact Le.pure ⟨rfl, B.gone F .spent ⟨nofun, nofun⟩ ⟨j.1, k⟩ fun w hw c => ⟨hw, en ▸ c⟩⟩
      | some x =>
        exact Le.pure ⟨rfl, B.gone F (.flagged ey) ⟨nofun, nofun⟩ ⟨⟨j.1.1, j.1.2, j.1.3⟩, k⟩ fun w hw c => ⟨hw, en ▸ c⟩⟩
    · exact B.spent F _ j
  | _ => simp only [step, e, e']; exact B.same _
theorem Both.respond (n want) : Le h h' (step m b (.respond n want) s K) t (step m' b (.respond n want) s' K') t' (After I) := by
  rcases e : s.states[n]? with _ | ⟨i, gid, p⟩
  · simp only [step, e, B.states.none e]; exact B.same _
  obtain ⟨p', e', tw⟩ := B.states.rel _ _ _ _ e
  cases tw with
  | @flagged a a' y lb picks bits ey =>
    simp only [step, e, e', ey]
    split
    · refine Calm.after (Calm.each fun k => ?_) B.tie fun z K₁ K₂ v v' j => B.spent F _ j
      split
      · exact .ite ((F.known _ _ _).bind fun _ => .map _ fun K K' t t' v j => F.mask _ _ _ _ _ K K' _ _ t t' v j) (.pure _)
      · exact .pure _
    · exact B.spent F _ B.tie
  | _ => simp only [step, e, e']; exact B.same _
theorem Both.step (x : Req G) : Le h h' (step m b x s K) t (step m' b x s' K') t' (After I) := by
  cases x with
  | deal ek =>
    simp only [Proof.step, B.asked]
    split
    · exact B.same _
    · split
      · exact Le.bind (F.dealing _ K K' t t' B.tie.1 B.tie.2) fun r u r' u' ⟨e, v, c, j⟩ =>
          Le.pure ⟨by rw [e], rfl, by rw [e], B.loaded, B.bound, B.states, v, c ▸ j⟩
      · exact Le.pure ⟨rfl, rfl, B.dealt, B.loaded, B.bound, B.states, B.tie⟩
  | load i p =>
    rcases e0 : s.dealt with _ | d
    · simp only [Proof.step, B.dealt, e0]; exact B.same _
    · simp only [Proof.step, B.dealt, B.loaded, e0]
      split
      · exact Le.bind (F.ask _ K K' t t' B.tie.1 B.tie.2) fun r u r' u' ⟨e, v, c, j⟩ =>
          Le.pure ⟨rfl, B.asked, rfl, by rw [e], B.bound, B.states, v, c ▸ j⟩
      · exact B.same _
  | commit i => exact B.commit F i
  | reveal n ctx msg cms sum => exact B.reveal F n ctx msg cms sum
  | flag n sds => exact B.flag F n sds
  | respond n want => exact B.respond F n want
omit B in
theorem Fits.run (p : Prog (Ora G.r G.κ ⊕ Req G) (Reply G) Output) : ∀ s K t s' K' t', Both I s K t s' K' t' →
    Le h h' (p.serve (reply m) (b, s, K)) t (p.serve (reply m') (b, s', K')) t' fun r u r' u' =>
      r'.1 = r.1 ∧ r.2.1 = b ∧ r'.2.1 = b ∧ Both I r.2.2.1 r.2.2.2 u r'.2.2.1 r'.2.2.2 u' := by
  induction p with
  | ret a => exact fun _ _ _ _ _ _ B => Le.pure ⟨rfl, rfl, rfl, B⟩
  | draw l k ih => exact fun _ _ _ _ _ _ B => Le.draw l fun y => ih y _ _ _ _ _ _ B
  | ask x k ih =>
    intro s K t s' K' t' B
    have keep {u u'} (j : I K.written s.states.length (waits s.states s'.states) u u') : Both I s K u s' K' u' :=
      ⟨B.asked, B.dealt, B.loaded, B.bound, B.states, B.tie.1, j⟩
    refine Le.bind (J := fun r u r' u' => r'.1 = r.1 ∧ r.2.1 = b ∧ r'.2.1 = b ∧ Both I r.2.2.1 r.2.2.2 u r'.2.2.1 r'.2.2.2 u') ?_
      fun ⟨y, b₁, s₁, K₁⟩ u ⟨y', b₂, s₂, K₂⟩ u' ⟨e1, e2, e3, j⟩ => ?_
    · rcases x with (y | x) | x
      · exact (F.f y _ _ _ _ _ B.tie.2).map fun _ _ _ _ j => ⟨j.1, rfl, rfl, keep j.2⟩
      · simp only [reply, B.tie.1.1]
        exact (F.read x _ _ _ _ _ B.tie.2).map fun _ _ _ _ j => ⟨j.1, rfl, rfl, keep j.2⟩
      · exact (B.step F x).map fun _ _ _ _ j => ⟨j.1, rfl, rfl, j.2⟩
    · cases e1; cases e2; cases e3; exact ih _ _ _ _ _ _ _ j
omit F B in
/-- The whole run. -/
theorem wholeRun_le {I : Fixed G → Tie G σ σ'} (F : ∀ b, Fits h h' m m' b (I b)) (i : ∀ b, I b (fun _ => none) 0 ∅ t t') (ρ sharp)
    (A : Adversary G) : Le h h' (wholeRun m ρ sharp A) t (wholeRun m' ρ sharp A) t' fun r _ r' _ => r' = r := by
  refine Le.draw _ fun k => Le.draw _ fun seeds => Le.draw _ fun table => ?_
  refine Le.bind ((F _).run _ _ _ _ _ _ _ ⟨rfl, rfl, rfl, rfl, ⟨rfl, fun _ _ _ _ e => by cases e⟩, ⟨rfl, rfl, rfl⟩,
    (F _).mono _ _ _ _ _ _ _ (i _) le_rfl fun w hw => by cases waits_lt hw⟩)
    fun ⟨o, b₁, s₁, K₁⟩ u ⟨o', b₂, s₂, K₂⟩ u' ⟨e1, e2, e3, j⟩ => ?_
  cases e1; cases e2; cases e3
  have d : s₂.dealt = s₁.dealt := j.dealt
  have bd : s₂.bound = s₁.bound := j.bound
  exact ((F _).onF _ _ _ _ _ j.tie.1 j.tie.2).map fun _ _ _ _ j => decide_eq_decide.2 (by simp only [d, bd, j.1, Kept.Apart, j.2.1.2])
omit F B in
theorem chance_stored (ρ even) (m : Sim G (Low.Ans (G := G))) (sharp) (A : Adversary G) : (stored ρ even m sharp).chance A =
    (avg (lawWith (lazyHost (Low.law even)) (wholeRun m ρ sharp A) fun _ => none) fun r => indB r.1).toReal := chance_lazy ..
end AllLive.Proof.Couple
