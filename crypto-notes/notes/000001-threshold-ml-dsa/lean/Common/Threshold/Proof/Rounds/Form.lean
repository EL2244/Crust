import Common.Threshold.Proof.Rounds.Tidy
/-! # The two goals that each claim bounds, where they are void

If the model's rule allows each step in the coordinator's runs, the game refuses a request only at a corrupt machine. If
no verdict announces a key, nobody is misled. -/
noncomputable section
namespace Common.Threshold.Rounds.Form
open Classical Finset Function Common Common.Threshold.Witness
open scoped ENNReal
variable {τ : Types} {O α : Type} {RO : O → Type} {S : Scheme τ O RO}
variable {g : (x : O) → RO x} {K : Coordinator S} {s : ℕ} {M : Model S} {t : Task τ} {l : List (Record S)}

variable (K s) in
structure Unbarred (past : List (Frame S)) (u : Mail S) (c : Config S) : Prop where
  open' : ∀ d x, u d = some (x, none) → K.link x.1 = s ∧ (x.2.isLeft → ∀ i, S.card c.log.pub i = d → ∀ t, ¬ c.log.Started i x.1 t)
  mail : ∀ d x, u d = some (x, some none) → c.log.Party d c.log.Corrupt
  frames : ∀ f ∈ past, f.step = some none → c.log.Party f.card c.log.Corrupt
theorem Unbarred.moves (free : ∀ w i run x, K.link run = s → M.allows w i run x) {past} {a b : Mail S × Config S}
    (h : Unbarred K s past a.1 a.2) (m : Moves g K s M a b) : Unbarred K s past b.1 b.2 := by
  have old : ∀ {d}, a.2.log.Party d a.2.log.Corrupt → b.2.log.Party d b.2.log.Corrupt :=
    fun x => party_suffix m.pub x fun _ y => m.suffix.subset y
  have step : ∀ {c c' : Config S} {i run x y j k t}, Steps g c i run x y c' → c'.log.Started j k t →
      (j = i ∧ k = run ∧ x.isLeft) ∨ c.log.Started j k t := by
    intro c c' i run x y j k t st ⟨o, n, q⟩
    rw [st.events] at q
    rcases List.mem_cons.1 q with q | q
    · cases q; exact .inl ⟨rfl, rfl, rfl⟩
    · exact .inr ⟨o, n, q⟩
  refine ⟨?_, ?_, fun f hf e => old (h.frames f hf e)⟩
  · intro d x e
    cases m with
    | foreign hn _ st =>
      refine ⟨(h.open' d x e).1, fun l j hj t q => (step st q).elim (fun q => hn (q.2.1 ▸ (h.open' d x e).1)) ?_⟩
      exact (h.open' d x e).2 l j (st.pub ▸ hj) t
    | replay _ hx _ st =>
      refine ⟨(h.open' d x e).1, fun l j hj t q => (step st q).elim (fun q => by
        have := q.2.2; rw [← Sum.not_isRight, hx] at this; exact this rfl) ?_⟩
      exact (h.open' d x e).2 l j (st.pub ▸ hj) t
    | @carry u c i run z y c' _ _ _ st =>
      have ne : d ≠ S.card c.log.pub i := fun q => by subst q; simp at e
      replace e : u d = some (x, none) := by simpa only [update_of_ne ne] using e
      refine ⟨(h.open' d x e).1, fun l j hj t q => (step st q).elim (fun q => ne ?_) ((h.open' d x e).2 l j (st.pub ▸ hj) t)⟩
      rw [← hj, st.pub, q.1]
    | @refused u c i run z _ _ _ =>
      have ne : d ≠ S.card c.log.pub i := fun q => by subst q; simp at e
      exact h.open' d x (by simpa only [update_of_ne ne] using e)
    | corrupt => exact ⟨(h.open' d x e).1, fun l j hj t q => (h.open' d x e).2 l j hj t ((started_corrupt _ _ _ _ _ _).1 q)⟩
    | ideal => exact h.open' d x e
  · intro d x e
    cases m with
    | @carry u c i run z y c' _ _ _ st =>
      have ne : d ≠ S.card c.log.pub i := fun q => by subst q; simp at e
      exact old (h.mail d x (by simpa only [update_of_ne ne] using e))
    | @refused u c i run z hl hu no =>
      by_cases q : d = S.card c.log.pub i
      · subst q
        exact ⟨i, rfl, not_not.1 fun n => no ⟨n, free _ _ _ _ hl, fun l => (h.open' _ _ hu).2 l i rfl⟩⟩
      · exact h.mail d x (by simpa only [update_of_ne q] using e)
    | _ => exact old (h.mail d x e)
theorem Unbarred.start (C : Finset τ.Id) (r) : Unbarred K s [] (fun _ => none) (start (S := S) C r) := ⟨nofun, nofun, nofun⟩
theorem Unbarred.round (free : ∀ w i run x, K.link run = s → M.allows w i run x) {ask u' c' said} {z : Place S}
    (set : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) (h : Unbarred K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (p : Plays g K s M (opened K s t l ask z.2.1 z.1, z.2.2) (u', c')) :
    let z' := after K s t l ask z.2.1 u' said c'; Unbarred K s (z'.2.1.flatten ++ l.flatMap (·.frames)) z'.1 z'.2.2 := by
  have o : Unbarred K s (z.2.1.flatten ++ l.flatMap (·.frames)) (opened K s t l ask z.2.1 z.1) z.2.2 := by
    refine ⟨fun d x e => ?_, fun d x e => ?_, h.frames⟩ <;> cases q : sent K s t l ask z.2.1 d
    · exact h.open' d x ((opened_none q).symm.trans e)
    · rw [opened_sent q] at e; cases e
      have f := (sent_some.1 q).2
      refine ⟨f.2.1, fun hl i hi t' => ?_⟩
      obtain ⟨run, y | y⟩ := x
      exacts [set.fresh (hi ▸ f) t', nomatch hl]
    · exact h.mail d x ((opened_none q).symm.trans e)
    · rw [opened_sent q] at e; cases e
  have T : Unbarred K s _ u' c' := Plays.keeps (I := fun a => Unbarred K s _ a.1 a.2) (fun _ _ h m => h.moves free m) p o
  refine ⟨fun d x e => T.open' d x (closed_sub e), fun d x e => T.mail d x (closed_sub e), fun f hf e => ?_⟩
  simp only [after, List.flatten_cons, List.append_assoc] at hf
  rcases List.mem_append.1 hf with hf | hf
  · exact T.mail _ _ (by have := due_sub (mem_framesOf.1 hf).2.1; rwa [e] at this)
  · exact T.frames f hf e
theorem Unbarred.leads (free : ∀ w i run x, K.link run = s → M.allows w i run x) (p : Prog (Act S) Act.Reply α) {z : Place S}
    (h : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2 ∧ Unbarred K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) :
    Leads g K s M t l p z fun _ z => Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2 ∧
      Unbarred K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2 :=
  leads_inv (I := fun z => Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2 ∧
      Unbarred K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (fun _ _ _ _ _ h p => ⟨h.1.round p, h.2.round free h.1 p⟩)
    (fun _ _ h _ _ _ => ⟨⟨⟨h.1.1.mail, h.1.1.frames, h.1.1.started⟩, h.1.2⟩, ⟨h.2.1, h.2.2, h.2.3⟩⟩) p z h
theorem adv_nonneg (B : Cheaters S) (E : Env O RO) (C n win) : 0 ≤ K.adv B M E C n win := Env.pr_nonneg _ _
/-- A goal that has chance 0 at each fixed function has chance 0 in the random oracle model. -/
theorem zero_of_fixed (B : Cheaters S) (C n win) (h : ∀ g, K.adv B M (.fixed g) C n win ≤ 0) :
    FixedAndRandom fun E => K.adv B M E C n win = 0 :=
  (fixedAndRandom_le _ h).imp fun E h => le_antisymm h (adv_nonneg B E C n win)
theorem leads_of_leaves {P : α → Prop} (p : Prog (Act S) Act.Reply α) (h : Leaves P p) (z : Place S) :
    Leads g K s M t l p z fun a _ => P a := by
  induction p generalizing z with
  | ret a => exact h
  | draw p k ih => exact fun b _ => ih b (h b) z
  | ask x k ih =>
    cases x with
    | oracle x => exact ih _ (h _) z
    | net x =>
      simp only [Leads]
      split_ifs
      exacts [fun r _ => ih _ (h _) _, ih _ (h _) z]
    | round ask => exact fun u c said _ => ih _ (h _) _
/-- **A rule that allows the coordinator's runs refuses no request to an able party.** -/
theorem refused_zero (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (free : ∀ w i run x, K.link run = B.name → M.allows w i run x) :
    FixedAndRandom fun E => K.adv B M E C n (K.refused M) = 0 := by
  refine zero_of_fixed B C n _ fun g => ?_
  refine (adv_le (ε := 0) B C n (fun s w r l _ => pure (K.Due w.pub r.task ∧ ∃ f ∈ r.frames, K.Able s w r l f.card ∧ f.step = some none))
    ENNReal.zero_ne_top (fun _ u (l : List (Record S)) c => Settled K B.name (l.flatMap Record.frames) u c ∧ Unbarred K B.name (l.flatMap Record.frames) u c)
    (fun r _ => ⟨.start C r, .start C r⟩) (fun _ _ _ _ h m => ⟨h.1.moves m, h.2.moves free m⟩)
    (fun m u l c t h => Unbarred.leads free _ (z := (u, [], c)) h) fun m u l c t h => ?_).trans_eq rfl
  refine ((Unbarred.leads free _ (z := (u, [], c)) h).mono fun x z h => (goal_zero fun _ _ d _ b hb => ?_).le).value_le
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  rintro ⟨-, f, hf, able, e⟩
  exact able.1.2 (h.2.frames f (List.mem_append_left _ hf) e)
/-- **A coordinator that announces no key misleads nobody.** -/
theorem misled_zero (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (keep)
    (none : ∀ pub s t m, Leaves (·.1.key = none) (K.lead pub s t m)) :
    FixedAndRandom fun E => K.adv B M E C n (K.misled M keep) = 0 := by
  refine zero_of_fixed B C n _ fun g => ?_
  refine (adv_le (ε := 0) B C n (fun s w r l _ => pure (∃ x ∈ r.verdict.key, ¬ ∃ h, K.Whole s w r l h x.2 ∧
      keep h.com ≤ #{c ∈ x.2 | w.Clean c ∧ (r.Took w h c ∨ r.Missed c) ∧ (K.remembers → ¬ K.Late r l c)}))
    ENNReal.zero_ne_top (fun _ _ _ _ => True) (fun _ _ => trivial) (fun _ _ _ _ _ _ => trivial)
    (fun m u l c t _ => (leads_of_leaves _ (none _ _ _ _) _).mono fun _ _ _ => trivial) fun m u l c t _ => ?_).trans_eq rfl
  refine ((leads_of_leaves _ (none _ _ _ _) _).mono fun x z h => (goal_zero fun _ _ d _ b hb => ?_).le).value_le
  simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hb
  subst hb
  rintro ⟨y, hy, -⟩
  rw [show (⟨t, z.2.1, x.1⟩ : Record S).verdict.key = Option.none from h] at hy
  cases hy
/-- **The form of a claim** follows from the law on committees and from bounds for all cheaters, where the rule allows each
step and no key is announced. -/
theorem claims_of {keep} {aims : List (Aim S)} {ε : Cheaters S → Finset τ.Id → ℕ → ℝ}
    (law : Leaves (fun z => (∀ h, S.given z.1 h → ∃ h', S.given z.1 h' ∧ h'.com.T = h.com.T ∧
        h'.com.parties = {c ∈ h.com.parties | ∃ i, S.card z.1 i = c}) ∧
      ∀ c, (∃ y, S.given z.1 ⟨y, c⟩) ∨ K.makes z.1 c ∨ K.moves z.1 c → 0 < c.T → c.T ≤ #c.parties →
        M.tolerates c ∅ ∧ ∀ a ∈ aims, a.needs.old c ≤ #c.parties ∧ a.needs.new c ≤ #c.parties) S.setup)
    (pos : ∀ B C n, 0 ≤ ε B C n) (refused : ∀ B C n, FixedAndRandom fun E => K.adv B M E C n (K.refused M) = 0)
    (misled : ∀ B C n, FixedAndRandom fun E => K.adv B M E C n (K.misled M keep) = 0)
    (rest : ∀ B C n, FixedAndRandom fun E => ∀ a ∈ aims, K.adv B M E C n (a.goal K M) ≤ ε B C n) :
    FixedAndRandom fun E => K.Claims M keep E aims ε := by
  have one (E) (a : ∀ B C n, K.adv B M E C n (K.refused M) = 0) (b : ∀ B C n, K.adv B M E C n (K.misled M keep) = 0)
      (c : ∀ B C n, ∀ a ∈ aims, K.adv B M E C n (a.goal K M) ≤ ε B C n) : K.Claims M keep E aims ε := by
    refine ⟨law, fun B C n win hw => ?_⟩
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (a B C n).trans_le (pos B C n)
    rcases List.mem_cons.1 hw with rfl | hw
    · exact (b B C n).trans_le (pos B C n)
    · obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hw; exact c B C n x hx
  exact ⟨fun g => one _ (fun B C n => (refused B C n).1 g) (fun B C n => (misled B C n).1 g) fun B C n => (rest B C n).1 g,
    fun k ν => one _ (fun B C n => (refused B C n).2 k ν) (fun B C n => (misled B C n).2 k ν) fun B C n => (rest B C n).2 k ν⟩
/-- Where a machine carries each card, each given committee is its own part with machines. -/
theorem carried {pub : τ.Pub} (all : ∀ c, ∃ i, S.card pub i = c) (h : Holding τ) (hg : S.given pub h) :
    ∃ h', S.given pub h' ∧ h'.com.T = h.com.T ∧ h'.com.parties = {c ∈ h.com.parties | ∃ i, S.card pub i = c} :=
  ⟨h, hg, rfl, (Finset.filter_true_of_mem fun c _ => all c).symm⟩
end Common.Threshold.Rounds.Form
