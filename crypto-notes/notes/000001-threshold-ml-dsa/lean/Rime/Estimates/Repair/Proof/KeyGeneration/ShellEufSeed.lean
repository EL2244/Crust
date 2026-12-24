import Common.Hops.Proof.LawVal
import Rime.Estimates.Repair.Proof.KeyGeneration.ShellEufPlan
open Common.Hop
noncomputable section
namespace Rime.Estimates.Repair.Still.Keygen.Shell
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {G : Setting} {T : Signer G} {α β : Type}

theorem countable_below (h : ∀ x, Countable (T.A x)) (z : Ora T ⊕ Cell G) : Countable (Below T z) := by
  rcases z with (x | x | x | x) | x
  · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance)
  · infer_instance
  · exact h x
  · infer_instance
  · cases x <;> first | infer_instance | (rename_i x; cases x <;> infer_instance) | (rename_i st _; cases st <;> infer_instance)
section Top
variable {Q σ τ : Type} {R : Q → Type} {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)}
  {fin : α → σ → ℝ≥0∞} {fin' : α → τ → ℝ≥0∞}
theorem val_le_top (Rel : σ → τ → Prop) (top : τ → Prop) (one : ∀ a s, fin a s ≤ 1) (won : ∀ a t, top t → fin' a t = 1)
    (stay : ∀ x t, top t → ∀ r ∈ (h' x t).support, top r.2) (last : ∀ a s t, Rel s t → fin a s ≤ fin' a t)
    (step : ∀ x s t F F', Rel s t → (∀ y, F y ≤ 1) → (∀ r t', top t' → F' (r, t') = 1) →
      (∀ r s' t', Rel s' t' → F (r, s') ≤ F' (r, t')) → avg (h x s) F ≤ avg (h' x t) F')
    (p : Prog Q R α) : ∀ s t, Rel s t → Hop.val h fin p s ≤ Hop.val h' fin' p t := by
  have full (p : Prog Q R α) : ∀ t, top t → Hop.val h' fin' p t = 1 := by
    induction p with
    | ret a => exact fun t e => (val_ret ..).trans (won a t e)
    | draw q k ih => exact fun t e => by rw [val_draw]; simp only [ih _ t e, avg_const]
    | ask x k ih =>
      intro t e; rw [val_ask, ← avg_const (h' x t) 1]
      exact le_antisymm (avg_le_avg fun r hr => (ih r.1 r.2 (stay x t e r hr)).le) (avg_le_avg fun r hr => (ih r.1 r.2 (stay x t e r hr)).ge)
  induction p with
  | ret a => intro s t e; rw [val_ret, val_ret]; exact last a s t e
  | draw q k ih => intro s t e; rw [val_draw, val_draw]; exact avg_le_avg fun b _ => ih b s t e
  | ask x k ih =>
    intro s t e; rw [val_ask, val_ask]
    exact step x s t _ _ e (fun y => val_le_falls (fun _ => 1) one (fun _ _ => (avg_const ..).le) _ _) (fun r t' e' => full _ t' e')
      fun r s' t' e' => ih r s' t' e'
end Top
theorem low_signer (p : Low T α) : (low p).via signer = p := by
  induction p with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext ih)
  | ask z k ih => exact congrArg (Prog.ask z) (funext ih)
theorem noDraw_base (z : Ora T) : NoDraw (base z) := noDraw_call _
theorem noDraw_priv (i : Party G) (z : Ora T) : NoDraw (priv i z) := by
  unfold priv; split <;> exact noDraw_call _
theorem leaves_fixed {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {P : α → Prop} {p : Prog Z V α} (h : Leaves P p) :
    ∀ a ∈ (fixed g p).support, P a := by
  induction p with
  | ret a => intro b hb; obtain rfl := (PMF.mem_support_pure_iff _ _).1 hb; exact h
  | draw p k ih => intro a ha; obtain ⟨b, -, hb⟩ := (PMF.mem_support_bind_iff _ _ _).1 ha; exact ih b (h b) a hb
  | ask z k ih => exact ih _ (h _)
theorem leaves_via {Q Q' : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {p : Prog Q R α} (r : (x : Q) → Prog Q' R' (R x))
    (h : Leaves P p) : Leaves P (p.via r) := by
  induction p with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact leaves_bind (leaves_true _) fun a _ => ih a (h a)
def Steady (s s' : State T) : Prop := s'.seed = s.seed ∧ s'.vk = s.vk ∧ ((∀ y ∈ s.runs, Honest y.1) → ∀ y ∈ s'.runs, Honest y.1)
theorem answer_steady (x : Call T) (s : State T) : Leaves (fun r => Steady s r.2) (Still.answer x s) := by
  have same : Steady s s := ⟨rfl, rfl, id⟩
  cases x <;> simp only [Still.answer]
  · exact leaves_map _ fun _ => same
  · show Steady s _; split_ifs <;> exact same
  · split
    · split_ifs with c
      all_goals first | exact same | refine leaves_map _ fun _ => ⟨rfl, rfl, fun e y hy => ?_⟩
      all_goals rcases List.mem_append.1 hy with hy | hy
      all_goals first | exact e y hy | (obtain rfl := List.mem_singleton.1 hy; exact c.1)
    · exact same
  · split
    · rename_i e'
      refine leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => ⟨rfl, rfl, fun e y hy => ?_⟩
      rcases List.mem_or_eq_of_mem_set hy with hy | rfl
      · exact e y hy
      · exact (e _ (List.mem_of_getElem? e') :)
    · exact same
  · split
    · split_ifs
      · exact leaves_bind (leaves_true _) fun _ _ => leaves_map _ fun _ => same
      · exact same
    · exact same
  · split
    · exact leaves_map _ fun _ => same
    · exact same
  · split_ifs
    · exact leaves_map _ fun _ => same
    · exact same
  · exact same
  · split
    · split_ifs
      · refine leaves_bind (leaves_true _) fun o _ => ?_
        split
        · exact leaves_map _ fun _ => ⟨rfl, rfl, id⟩
        · exact same
      · exact same
    · exact same
variable (g : (z : Ora T ⊕ Cell G) → Below T z)
theorem fixed_as (i : Party G) {p : Y T α} {n : ℕ} (h : Pl p n) :
    fixed g ((as i p).via signer) = .pure (Hop.eval (fun z => Hop.eval g (priv i z)) p.run) := by
  rw [as, low_signer, fixed_eval g (noDraw_via (plain_noDraw h) (noDraw_priv i)), eval_via]
theorem fixed_job (i : Party G) (h : Honest i) (j : Option (Job G.W.identity β)) : ∃ l,
    fixed g ((Job.run (T := T) (some (G.W.identity.gen (g (.inr (.seed i .host)))).1) i j).via signer) =
      .pure (j.bind fun j => Hop.eval (fun z => Hop.eval g (priv i z)) (j.text (T := T)).run, l) := by
  rcases j with _ | b | ⟨c, m, rnd, k⟩
  · exact ⟨_, rfl⟩
  · exact ⟨_, rfl⟩
  · refine ⟨(G.W.identity.sign (G.W.identity.gen (g (.inr (.seed i .host)))).2 (context c) m.bytes rnd).toList.map
      fun _ => (i, context c, m.bytes), ?_⟩
    simp only [Job.run, dif_pos h, Option.bind_some, eval_job, Hop.via_map, fixed_map, Option.mem_def, Option.some.injEq, exists_eq_left']
    refine (congrArg _ (show _ = PMF.pure (G.W.identity.sign (G.W.identity.gen (g (.inr (.seed i .host)))).2 (context c) m.bytes rnd) from rfl)).trans ?_
    simp only [Bool.decide_eq_true]
    exact PMF.pure_map ..
theorem noDraw_text (j : Job G.W.identity β) : NoDraw (j.text (T := T)).run := by
  rcases j with b | ⟨c, m, rnd, k⟩
  · trivial
  · refine noDraw_optionBind (noDraw_optionBind (fun _ => trivial) fun _ => noDraw_optionBind trivial fun _ =>
      noDraw_optionBind (plain_noDraw (pl_test (T := T) _)) fun _ => trivial) fun _ => trivial
def Same (s : State T) (t : Now T) : Prop := t.1 = s ∧ t.2.forged = none ∧ s.seed = 0 ∧ (∀ y ∈ s.runs, Honest y.1) ∧
  ∀ i, Honest i → s.vk i = some (G.W.identity.gen (g (.inr (.seed i .host)))).1
theorem work_law (x : Call T) (t : Now T) (h : Same g t.1 t) (o : ¬ x.isOra) : ∃ q : PMF (x.Reply × Now T),
    fixed g ((work' x t).via signer) = q ∧ fixed g (answer₁ x t.1) = q.map (fun r => (r.1, r.2.1)) ∧ ∀ r ∈ q.support, r.2.2.forged = none := by
  obtain ⟨-, nf, s0, hon, vk⟩ := h
  have plain (f : x.Reply × State T → Ghost G) (e : ∀ r, (f r).forged = none) : ∃ q : PMF (x.Reply × Now T),
      fixed g (((fun r => (r.1, r.2, f r)) <$> low (answer₁ x t.1)).via signer) = q ∧
      fixed g (answer₁ x t.1) = q.map (fun r => (r.1, r.2.1)) ∧ ∀ r ∈ q.support, r.2.2.forged = none := by
    refine ⟨_, rfl, ?_, ?_⟩ <;> rw [Hop.via_map, low_signer, fixed_map]
    · rw [PMF.map_comp]; exact (PMF.map_id _).symm
    · intro r hr; obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr; exact e a
  cases x with
  | ora z => exact (o rfl).elim
  | name p => exact plain _ fun _ => nf
  | start i => exact plain _ fun r => by split <;> exact nf
  | recover i r => exact plain _ fun _ => nf
  | request n l x => exact plain _ fun _ => nf
  | spare n o q => exact plain _ fun _ => nf
  | adopt r q l => exact plain _ fun _ => nf
  | step m r =>
    simp only [work']
    split
    · rename_i p i a hp hi
      have hh := hon _ (List.mem_of_getElem? hi)
      obtain ⟨l, e⟩ := fixed_job g i hh ((Hop.eval (fun z => Hop.eval g (priv i z)) (plan (T := T) p i a r).run).map (·.1))
      have sp (o : Option (Message G × Option (Repair.Run G))) : fixed g ((o.elim (as i (a.spill i r)) fun x => pure (some x.1)).via signer) =
          .pure (o.elim (Hop.eval (fun z => Hop.eval g (priv i z)) (a.spill (T := T) i r).run) fun x => some x.1) := by
        cases o
        · exact fixed_as g i (pl_spill ..)
        · rfl
      have sp' (o : Option (Message G × Option (Repair.Run G))) : fixed g ((o.elim (a.spill (T := T) i r).run fun x => pure (some x.1)).via (priv i)) =
          .pure (o.elim (Hop.eval (fun z => Hop.eval g (priv i z)) (a.spill (T := T) i r).run) fun x => some x.1) := by
        cases o
        · exact (fixed_eval g (noDraw_via (plain_noDraw (pl_spill ..)) (noDraw_priv i))).trans (congrArg _ (eval_via ..))
        · rfl
      simp only [hp, Hop.via_bind, fixed_bind, fixed_as g i (pl_plan ..), PMF.pure_bind, vk i hh, e, sp, Hop.via_pure, fixed_pure]
      refine ⟨_, rfl, ?_, fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact nf⟩
      have nd : NoDraw (a.step (T := T) p 0 i r).run := step_plan p i a r ▸ noDraw_optionBind (plain_noDraw (pl_plan ..)) fun _ => noDraw_text _
      simp only [answer₁, Still.answer, Call.isOra, partyOf, hp, hi, Bool.false_eq_true, if_false, Option.map_some, Option.getD_some, s0, Pi.zero_apply, Hop.via_bind, fixed_bind, Hop.via_map, fixed_map, sp']
      rw [fixed_eval g (noDraw_via nd (noDraw_priv i)), eval_via, step_plan, eval_optionBind, PMF.pure_bind, PMF.pure_map, PMF.pure_map, Option.bind_map]
      rfl
    · rename_i no
      refine ⟨_, rfl, ?_, fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact nf⟩
      have e : Still.answer (.step m r) t.1 = pure (none, t.1) := by
        simp only [Still.answer]
      rw [answer₁, e]; exact (PMF.pure_map (fun r : Option (Message G) × Now T => (r.1, r.2.1)) (none, t)).symm
  | away i x =>
    simp only [work', answer₁, Still.answer, Call.isOra, partyOf, Bool.false_eq_true, if_false]
    split_ifs with c
    · obtain ⟨l, e⟩ := fixed_job g i c.1 (Hop.eval (fun z => Hop.eval g (priv i z)) (planAway (T := T) (t.1.vk i) x).run)
      simp only [Hop.via_bind, fixed_bind, fixed_as g i (pl_away ..), PMF.pure_bind, Hop.via_pure, fixed_pure]
      rw [vk i c.1] at e ⊢
      simp only [e, PMF.pure_bind]
      refine ⟨_, rfl, ?_, fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact nf⟩
      have nd : NoDraw (x.answer (T := T) 0).run := by
        have r z := plain_noDraw (pl_root (T := T) z); have v z := plain_noDraw (pl_trail (T := T) z)
        have s c m rnd : NoDraw (identitySign (T := T) 0 c m rnd).run := noDraw_optionBind (fun _ => trivial) fun _ =>
          noDraw_optionBind trivial fun _ => noDraw_optionBind (plain_noDraw (pl_test (T := T) _)) fun _ => trivial
        have b {β} {x : Point G} {f : x.Ans → Y T β} (h : ∀ a, NoDraw (f a).run) : NoDraw (H x >>= f).run :=
          noDraw_optionBind (fun _ => trivial) h
        cases x
        · exact noDraw_optionBind (r _) fun _ _ => trivial
        · exact noDraw_optionBind (v _) fun _ => b fun _ => s _ _ _
        · exact noDraw_optionBind (r _) fun _ => b fun _ => b fun _ => b fun _ => b fun _ => noDraw_optionBind (s _ _ _) fun _ => trivial
        · exact noDraw_optionBind (r _) fun _ => b fun _ => b fun _ => b fun _ =>
            noDraw_optionBind (plain_noDraw (pl_test (T := T) _)) fun _ _ => trivial
        · exact s _ _ _
      simp only [s0, Pi.zero_apply, Hop.via_map, fixed_map]
      rw [fixed_eval g (noDraw_via nd (noDraw_priv i)), eval_via, away_plan, eval_optionBind, PMF.pure_map, PMF.pure_map]
      rfl
    · exact ⟨_, rfl, (PMF.pure_map (fun r : Option x.Reply × Now T => (r.1, r.2.1)) (none, t)).symm, fun r hr => by obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact nf⟩
theorem refused_fixed (x : Call T) : ∃ y, fixed g ((refused x).via signer) = .pure y ∧
    ∀ s, x.isOra → fixed g (answer₁ x s) = .pure (y, s) := by
  cases x <;> exact ⟨_, rfl, fun s h => by first | rfl | cases h⟩
theorem fixed_brought (s : State T) (x : Call T) : ∃ l, fixed g ((low ((brought s x).run.via base)).via signer) = .pure l :=
  ⟨_, by rw [low_signer, fixed_eval g (noDraw_via (plain_noDraw (pl_brought s x)) noDraw_base)]⟩
theorem fixed_found (f : Forgery G) (s : Now T) : ∃ y, fixed g (found f s) = .pure y ∧ (s.2.forged.isSome → y.isSome) := by
  unfold found
  cases s.2.forged with
  | none =>
    refine ⟨_, fixed_eval g (noDraw_map _ (noDraw_via (plain_noDraw (pl_elim (pl_pure _) fun _ => pl_seals ..)) noDraw_base)), ?_⟩
    simp
  | some y => exact ⟨_, rfl, fun _ => rfl⟩
theorem fixed_ending (c : Win) (f : Forgery G) (s : Now T) : ∃ (y : Option (Forged G)) (k : Option Dig), (s.2.forged.isSome → y.isSome) ∧
    fixed g (found f s) = .pure y ∧
    fixed g (ending c f s) = (fixed g ((raise ((game T c).last f s.1)).via base)).map fun b => ⟨b, k, y.isSome⟩ := by
  obtain ⟨y, e, h⟩ := fixed_found g f s
  have nd : NoDraw ((s.1.description.elim (pure none) fun p => (check (T := T) p f.recoveryData).run).via base) := by
    refine noDraw_via ?_ noDraw_base
    cases s.1.description
    · trivial
    · exact plain_noDraw (pl_check ..)
  refine ⟨y, (Hop.eval g ((s.1.description.elim (pure none) fun p => (check (T := T) p f.recoveryData).run).via base)).map (·.gid), h, e, ?_⟩
  simp only [ending, fixed_bind, e, PMF.pure_bind, fixed_eval g nd, fixed_pure]
  rfl
theorem lazy_le' {Z : Type} {V : Z → Type} [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (p p' : Prog Z V Bool)
    (h : ∀ g, fixed g p true ≤ fixed g p' true) : lazy ν p (fun _ => none) true ≤ lazy ν p' (fun _ => none) true := by
  simpa [lazy_pure] using lazy_le ν p p' (pure false) 1 0 fun g => by simpa using (h g).trans le_self_add
theorem seeded_le (hc : ∀ x, Countable (T.A x)) (c : Win) (A : Attacker T) :
    (seeded T c).chance A ≤ (noted T c fun e _ => e.win ∨ e.forged).chance A := by
  have := countable_below hc
  rw [seeded, noted, chance_on, chance_on]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) (lazy_le' _ _ _ fun g => ?_)
  rw [(fixes _ _ _ _ _ _ _ (laws Ora.law Cell.law) _ _ _ A).1 g, (fixes _ _ _ _ _ _ _ (laws Ora.law Cell.law) _ _ _ A).1 g]
  have nd (i : Party G) {γ} (f : Key → γ) (d : γ) : NoDraw (if Honest i then f <$> cell (T := T) (.seed i .host) else pure d) := by
    split_ifs
    · exact fun _ => trivial
    · trivial
  rw [fixed_eval g (noDraw_bind (noDraw_each fun i => nd i _ _) fun _ => ?_), opening,
    fixed_eval g (noDraw_map _ (noDraw_each fun i => by simpa using nd i id 0)), avg_pure, avg_pure]
  swap
  · trivial
  have e : (fun i => (Hop.eval g (if Honest i then some <$> cell (T := T) (.seed i .host) else pure none)).map fun x => (G.W.identity.gen x).1) =
      fun i => if h : Honest i then some (G.W.identity.gen (Hop.eval g (if Honest i then cell (T := T) (.seed i .host) else pure 0))).1 else none := by
    funext i; split_ifs <;> rfl
  simp only [eval_bind, eval_map, eval_each, eval_pure, begin, e]
  refine val_le_top (Same g) (·.2.forged.isSome) (fun _ _ => PMF.coe_le_one ..) (fun a t h => ?_) (fun x t h r hr => ?_)
    (fun a s t h => ?_) (fun x s t F F' h one top rel => ?_) _ _ _ ⟨rfl, rfl, rfl, by simp, fun i h => by simp only [h, dif_pos, if_pos]; rfl⟩
  · obtain ⟨y, k, hy, -, e⟩ := fixed_ending g c a t
    rw [fixed_map, e, PMF.map_comp, map_true, ← avg_const (fixed g _) 1]
    exact congrArg _ (funext fun b => by simp [hy h, indB])
  · obtain ⟨y, e, -⟩ := refused_fixed g x
    rw [serve, if_pos (.inr h), Hop.via_map, fixed_map, e, PMF.pure_map] at hr
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact h
  · obtain ⟨y, k, -, -, e⟩ := fixed_ending g c a t
    rw [fixed_map, e, PMF.map_comp, map_true, ← h.1, ← avg_true]
    exact avg_le_avg fun b _ => by cases b <;> simp [indB]
  · obtain rfl := h.1
    obtain ⟨y, e, e'⟩ := refused_fixed g x
    by_cases o : x.isOra
    · rw [serve, if_pos (.inl o), Hop.via_map, fixed_map, e, e' _ o, PMF.pure_map, avg_pure, avg_pure]; exact rel _ _ _ h
    obtain ⟨l, el⟩ := fixed_brought g t.1 x
    rw [serve, if_neg (by simp [o, h.2.1]), Hop.via_bind, fixed_bind, el, PMF.pure_bind]
    split
    · rw [Hop.via_map, fixed_map, e, PMF.pure_map, avg_pure, top _ _ rfl, ← avg_const (fixed g _) 1]; exact avg_le_avg fun _ _ => one _
    · obtain ⟨q, e₁, e₂, nf⟩ := work_law g x t h o
      have st := leaves_fixed g (leaves_via (if x.isOra then base else priv (partyOf t.1 x)) (answer_steady x t.1))
      rw [e₁, e₂, avg_map]
      refine avg_le_avg fun r hr => rel _ _ _ ?_
      have := st (r.1, r.2.1) (by rw [← answer₁, e₂]; exact (PMF.mem_support_map_iff ..).2 ⟨r, hr, rfl⟩)
      exact ⟨rfl, nf r hr, this.1.trans h.2.2.1, this.2.2 h.2.2.2.1, fun i hi => (congrFun this.2.1 i).trans (h.2.2.2.2 i hi)⟩
end Rime.Estimates.Repair.Still.Keygen.Shell
