import Common.Threshold.Statement.Rounds.Evidence
import Common.Threshold.Proof.Rounds.GivingUp
import Common.Threshold.Proof.VotesForge
/-! # A valid charge against an honest party, on a string that it never signed, is a forgery -/
noncomputable section
namespace Common.Threshold.Rounds.Evidence
open Classical Finset Function Common Common.Threshold.Witness Common.Threshold.Witness.GiveUp Sigs
open scoped ENNReal
variable {Q α : Type} {R : Q → Type} {N : ℕ} {Γ : SigScheme Q R} {code : ℕ × Ballot N → Bytes} {tag : ℕ → ℕ}
variable (g : (x : Q) → R x)

/-- Two hosts agree through a map of states until a bad event, after which the first payoff is 0. -/
theorem mean_serve_sim {Q' σ σ' : Type} {R' : Q' → Type} (H₁ : (x : Q') → σ → Prog Q R (R' x × σ))
    (H₂ : (x : Q') → σ' → Prog Q R (R' x × σ')) (ψ : σ' → σ) (I : σ' → Prop) (Bad : σ → Prop)
    (agree : ∀ x s, I s → (fixed g (H₁ x (ψ s)) = (fixed g (H₂ x s)).map (fun r => (r.1, ψ r.2)) ∧
      ∀ r ∈ (fixed g (H₂ x s)).support, I r.2) ∨ ∀ r ∈ (fixed g (H₁ x (ψ s))).support, Bad r.2)
    (stay : ∀ x s, Bad s → ∀ r ∈ (fixed g (H₁ x s)).support, Bad r.2) (φ₁ : α × σ → ℝ≥0∞) (φ₂ : α × σ' → ℝ≥0∞)
    (zero : ∀ a s, Bad s → φ₁ (a, s) = 0) (le : ∀ a s, I s → φ₁ (a, ψ s) ≤ φ₂ (a, s)) (p : Prog Q' R' α) (s : σ') (hs : I s) :
    mean (fixed g (p.serve H₁ (ψ s))) φ₁ ≤ mean (fixed g (p.serve H₂ s)) φ₂ := by
  induction p generalizing s with
  | ret a => simpa [Prog.serve] using le a s hs
  | draw p f ih => simp only [Prog.serve, fixed_draw, mean_bind]; exact mean_mono _ fun b _ => ih b s hs
  | ask x f ih =>
    simp only [Prog.serve, fixed_bind', mean_bind]
    rcases agree x s hs with ⟨e, i⟩ | b
    · rw [e, mean_map]; exact mean_mono _ fun r hr => ih r.1 r.2 (i r hr)
    · exact (mean_le _ fun r hr => mean_le _ fun y hy =>
        (zero y.1 y.2 (serve_keeps g H₁ Bad stay _ _ (b r hr) y hy)).le).trans zero_le

variable (code tag) in
/-- One step, as a program on the oracles alone. -/
def act (i : Fin N) (run : ℕ) (x : Command (types N Γ) ⊕ Charge N Γ) (d : Γ.SK × Option (Charge N Γ)) :
    Prog Q R (((Option Γ.Sig × Option (Charge N Γ)) × List (Note (types N Γ))) × Γ.SK × Option (Charge N Γ)) := match x with
  | .inl y => match job code tag i run y with
    | some m => (fun s => (((s, d.2), [.release ()]), d)) <$> Γ.sign d.1 m
    | none => pure (((none, none), []), d)
  | .inr x => pure (((none, none), []), d.1, some x)
theorem step_act (bad : Fin N → Prop) (i : Fin N) (run : ℕ) (x) (d) :
    ((scheme (Γ := Γ) code tag).step i run x () d).serve ((scheme code tag).link bad i) () = (·, ()) <$> act code tag i run x d := by
  rcases x with y | x
  · simp only [act]
    cases job code tag i run y with
    | none => rfl
    | some m => dsimp only; rw [serve_onOracles, Pg.map_map]; rfl
  · rfl
variable (M : Model (scheme (Γ := Γ) code tag))
/-- The state after a step with the result `y`. -/
def stepped (c : Config (scheme (Γ := Γ) code tag)) (i : Fin N) (run : ℕ)
    (x : Command (types N Γ) ⊕ Charge N Γ) (y : ((Option Γ.Sig × Option (Charge N Γ)) × List (Note (types N Γ))) × Γ.SK × Option (Charge N Γ)) : Config (scheme (Γ := Γ) code tag) :=
  ⟨c.log.add (.step i run x y.1.1 y.1.2), fun k => if k = i then y.2 else c.state k, ()⟩
theorem answer_act {c : Config (scheme (Γ := Γ) code tag)} {i run x} (h : May M c i run x) :
    fixed g (M.answer (.step i run x) c) = (fixed g (act code tag i run x (c.state i))).map fun y => (some y.1, stepped c i run x y) := by
  rw [Model.answer_step _ _ _ _ _ h, sample_bind, fixed_draw, PMF.pure_bind, ← fixed_map]
  obtain ⟨log, st, ⟨⟩⟩ := c
  rw [step_act, Pg.bind_map, Pg.map_eq]
  refine congrArg (fun k => fixed g (act code tag i run x (st i) >>= k)) (funext fun y => ?_)
  show Prog.ret _ = Prog.ret _
  congr 2
  unfold stepped
  congr 1
  funext k
  simp only [update_apply]
  congr
theorem answer_calls {c : ℕ} (hc : Costs Γ c) (x : Move (scheme (Γ := Γ) code tag)) (cf) :
    (M.answer x cf).Calls (fun _ => true) ((Move.isOracle x).toNat + c * (Move.isStep x).toNat) := by
  cases x with
  | oracle o => exact ((Prog.Calls.call_one o).map).mono (by simp [Move.isOracle])
  | corrupt i => simp only [Model.answer]; split_ifs <;> exact trivial
  | ideal _ x => exact x.elim
  | step i run z =>
    by_cases h : May M cf i run z
    · rw [Model.answer_step _ _ _ _ _ h]
      refine Prog.Calls.sample_bind fun u => ?_
      obtain ⟨log, st, ⟨⟩⟩ := cf
      cases u
      rw [step_act]
      refine Prog.Calls.bind_le (a := c) (b := 0) (Prog.Calls.map ?_) (fun _ => trivial) (by simp [Move.isStep])
      rcases z with y | y
      · simp only [act]
        cases job code tag i run y with
        | none => exact trivial
        | some m => exact (hc.2.1 _ _).map
      · exact trivial
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact trivial

variable (j : Fin N) (sk : Γ.SK)
theorem answerAt_cases (x : Move (scheme (Γ := Γ) code tag)) (c : Config (scheme (Γ := Γ) code tag)) :
    (answerAt M j x c = beside (M.answer x c) ∧
      ∀ run y m, x = .step j run (.inl y) → job code tag j run y = some m → ¬ May M c j run (.inl y)) ∨
    ∃ run y m, job code tag j run y = some m ∧ May M c j run (.inl y) ∧ ∃ e : x = .step j run (.inl y),
      e ▸ answerAt M j x c = (fun s => (some ((s, (c.state j).2), [.release ()]),
          { c with log := c.log.add (.step j run (.inl y) (s, (c.state j).2) [.release ()]) })) <$>
        call (R := Two R fun _ : Bytes => Option Γ.Sig) (.inr m) := by
  rcases x with o | ⟨i, run, y | y⟩ | i | ⟨w, y⟩
  · exact .inl ⟨rfl, nofun⟩
  · cases hj : job code tag i run y with
    | none => exact .inl ⟨by simp only [answerAt, hj], fun _ _ _ e q => by cases e; rw [hj] at q; cases q⟩
    | some m =>
      by_cases h : i = j ∧ ¬ c.log.Corrupt i ∧ M.allows c.log i run (.inl y) ∧ ∀ t, ¬ c.log.Started i run t
      · obtain ⟨rfl, h1, h2, h3⟩ := h
        refine .inr ⟨run, y, m, hj, ⟨h1, h2, fun _ => h3⟩, rfl, ?_⟩
        show answerAt M i _ c = _
        simp only [answerAt, hj]
        rw [if_pos ⟨trivial, h1, h2, h3⟩]; rfl
      · exact .inl ⟨by simp only [answerAt, hj, if_neg h], fun _ _ _ e _ a => by cases e; exact h ⟨rfl, a.1, a.2.1, a.2.2 rfl⟩⟩
  all_goals exact .inl ⟨rfl, nofun⟩
/-- The real state that a state of the reduction stands for. -/
def withKey (c : Config (scheme (Γ := Γ) code tag)) : Config (scheme (Γ := Γ) code tag) :=
  ⟨c.log, fun i => if i = j then (sk, (c.state i).2) else c.state i, ()⟩
def forgeHost (x : Move (scheme (Γ := Γ) code tag)) (t : Config (scheme (Γ := Γ) code tag) × List (Bytes × Option Γ.Sig)) :
    Prog Q R (Move.Reply x × (Config (scheme (Γ := Γ) code tag) × List (Bytes × Option Γ.Sig))) :=
  (fun r => (r.1.1, (r.1.2, r.2))) <$> (answerAt M j x t.1).serve (Γ.oracle sk) t.2
/-- The public keys stay, and each string that the signing oracle got is one that `j` signed in the log. -/
def Asked (p₀ : Fin N → Γ.PK) (t : Config (scheme (Γ := Γ) code tag) × List (Bytes × Option Γ.Sig)) : Prop :=
  t.1.log.pub = p₀ ∧ ∀ p ∈ t.2, ∃ run y o n, .step j run (.inl y) o n ∈ t.1.log.events ∧ job code tag j run y = some p.1
theorem forge_agree (p₀) (x : Move (scheme (Γ := Γ) code tag)) (t) (I : Asked j p₀ t) :
    (fixed g (M.answer x (withKey j sk t.1)) = (fixed g (forgeHost M j sk x t)).map (fun r => (r.1, withKey j sk r.2.1)) ∧
      ∀ r ∈ (fixed g (forgeHost M j sk x t)).support, Asked j p₀ r.2) ∨
    ∀ r ∈ (fixed g (M.answer x (withKey j sk t.1))).support, r.2.log.Corrupt j := by
  obtain ⟨c, L⟩ := t
  by_cases hx : x = .corrupt j ∧ M.corruptible c.log j ∧ ¬ c.log.Corrupt j
  · obtain ⟨rfl, h⟩ := hx
    refine .inr fun r hr => ?_
    simp only [Model.answer, withKey, if_pos h, Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at hr
    subst hr; exact List.mem_cons_self
  left
  rcases answerAt_cases M j x c with ⟨e, h⟩ | ⟨run, y, m, hj, may, rfl, e⟩
  · have e' : forgeHost M j sk x (c, L) = (fun r => (r.1, (r.2, L))) <$> M.answer x c := by
      rw [forgeHost, e, beside_serve, Pg.map_map]; rfl
    rw [e', fixed_map, PMF.map_comp]
    refine ⟨?_, fun r hr => ?_⟩
    · cases x with
      | oracle o => simp [Model.answer, Pg.map_eq, PMF.pure_map]
      | corrupt i =>
        simp only [Model.answer, Pg.pure_eq, fixed_ret, PMF.pure_map, withKey, Function.comp_apply]
        split_ifs with a b
        · exact (hx ⟨by rw [b], b ▸ a⟩).elim
        · rfl
        · rfl
      | ideal _ y => exact y.elim
      | step i run z =>
        by_cases hr : May M c i run z
        · rw [answer_act g M (c := withKey j sk c) hr, answer_act g M hr, PMF.map_comp]
          by_cases hi : i = j
          · subst hi
            rw [show (withKey i sk c).state i = (sk, (c.state i).2) from if_pos rfl]
            rcases z with y | y
            · cases hj : job code tag i run y with
              | some m => exact (h run y m rfl hj hr).elim
              | none =>
                simp only [act, hj, Pg.pure_eq, fixed_ret, PMF.pure_map, Function.comp_apply, stepped, withKey]
                congr 3; funext k; by_cases hk : k = i <;> simp [hk]
            · simp only [act, Pg.pure_eq, fixed_ret, PMF.pure_map, Function.comp_apply, stepped, withKey]
              congr 3; funext k; by_cases hk : k = i <;> simp [hk]
          · rw [show (withKey j sk c).state i = c.state i from if_neg hi]
            congr 1; funext y
            simp only [Function.comp_apply, stepped, withKey]
            congr 2; funext k
            by_cases hk : k = i
            · simp only [hk, hi, if_true, if_false]
            · simp only [hk, if_false]
        · rw [Model.answer_step_no _ (withKey j sk c) _ _ _ hr, Model.answer_step_no _ _ _ _ _ hr]; simp [PMF.pure_map]
    · obtain ⟨r', hr', rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      have ev := leaves_support g _ (answer_events M x c) r' hr'
      refine ⟨ev.1.trans I.1, fun p hp => ?_⟩
      obtain ⟨run, y, o, n, a, b⟩ := I.2 p hp
      refine ⟨run, y, o, n, ?_, b⟩
      rcases ev.2 with q | ⟨_, q⟩ | ⟨_, _, _, _, _, _, _, q⟩ <;> simp only [q]
      exacts [a, List.mem_cons_of_mem _ a, List.mem_cons_of_mem _ a]
  · have e' : forgeHost M j sk (.step j run (.inl y)) (c, L) = (fun s => (some ((s, (c.state j).2), [.release ()]),
        { c with log := c.log.add (.step j run (.inl y) (s, (c.state j).2) [.release ()]) }, (m, s) :: L)) <$> Γ.sign sk m := by
      rw [forgeHost, show answerAt M j _ c = _ from e, Pg.serve_map, Pg.serve_call, Pg.map_map]
      show _ <$> ((fun s => (s, (m, s) :: L)) <$> Γ.sign sk m) = _
      rw [Pg.map_map]; rfl
    rw [e', fixed_map, PMF.map_comp]
    refine ⟨?_, fun r hr => ?_⟩
    · rw [answer_act g M (c := withKey j sk c) may, show (withKey j sk c).state j = (sk, (c.state j).2) from if_pos rfl]
      simp only [act, hj, fixed_map, PMF.map_comp]
      congr 1; funext s
      simp only [Function.comp_apply, stepped, withKey]
      congr 2; funext k; by_cases hk : k = j <;> simp [hk]
    · obtain ⟨s, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
      refine ⟨I.1, fun p hp => ?_⟩
      rcases List.mem_cons.1 hp with rfl | hp
      · exact ⟨run, y, _, _, List.mem_cons_self, hj⟩
      · obtain ⟨run', y', o, n, a, b⟩ := I.2 p hp
        exact ⟨run', y', o, n, List.mem_cons_of_mem _ a, b⟩

/-- Party `j` was never corrupted, a charge against it verifies, and it signed the string of no charge. -/
def Forged (l : List (Record (scheme (Γ := Γ) code tag))) (w : Log (scheme (Γ := Γ) code tag)) : Prop :=
  ¬ w.Corrupt j ∧ (∃ x ∈ (charges j l).take N, Sure g (Γ.verify (w.pub j) x.1 x.2)) ∧
    ∀ x ∈ charges j l, ∀ run y o n, .step j run (.inl y) o n ∈ w.events → job code tag j run y ≠ some x.1
/-- The first entry that passes a check passes it. -/
theorem first_valid (hD : DetVerifier Γ) (pk : Γ.PK) (l : List (Bytes × Γ.Sig)) (d) (h : ∃ x ∈ l, Sure g (Γ.verify pk x.1 x.2))
    (good) (hg : good ∈ (fixed g (l.mapM fun x => (fun ok : Prop => if ok then some x else none) <$> Γ.verify pk x.1 x.2)).support) :
    good.reduceOption.headD d ∈ l ∧ Sure g (Γ.verify pk (good.reduceOption.headD d).1 (good.reduceOption.headD d).2) := by
  have f := support_mapM g _ _ _ hg
  have one : ∀ {x : Bytes × Γ.Sig} {y}, y ∈ (fixed g ((fun ok : Prop => if ok then some x else none) <$> Γ.verify pk x.1 x.2)).support →
      y = if Sure g (Γ.verify pk x.1 x.2) then some x else none := fun hy => by
    rw [fixed_map, verify_pure hD, PMF.pure_map] at hy; simpa using hy
  obtain ⟨x, hx, v⟩ := h
  obtain ⟨y, hy, e⟩ := forall₂_left f hx
  rw [one e, if_pos v] at hy
  have ne : good.reduceOption ≠ [] := List.ne_nil_of_mem (List.reduceOption_mem_iff.2 hy)
  obtain ⟨a, rest, e'⟩ := List.exists_cons_of_ne_nil ne
  obtain ⟨x', hx', e₂⟩ := forall₂_right f (List.reduceOption_mem_iff.1 (e' ▸ List.mem_cons_self : a ∈ good.reduceOption))
  have := one e₂
  rw [e', List.headD_cons]
  split_ifs at this with v'
  cases this; exact ⟨hx', v'⟩

variable [Nonempty Γ.Sig] (C : Finset (Fin N)) (A : Adversary (scheme (Γ := Γ) code tag) (List (Record (scheme (Γ := Γ) code tag))))
/-- **The reduction wins at least as often as a charge is forged.** -/
theorem forged_le (hD : DetVerifier Γ) (hj : j ∉ C) :
    M.adv (.fixed g) C (fun l c => pure (Forged g j l c.log)) A ≤ Γ.euf (.fixed g) (toEuf M C A j) := by
  rw [SigScheme.euf, Model.adv, Env.Pr_fixed, Env.Pr_fixed]
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [← mean_ind_true, ← mean_ind_true, Model.game, Model.play, fixed_bind, mean_bind, fixed_bind, mean_bind, fixed_bind, mean_bind,
    show (scheme (Γ := Γ) code tag).setup = _ <$> each N fun _ => Γ.keygen from rfl, fixed_map, mean_map, fixed_each_update g j,
    mean_bind]
  refine mean_mono _ fun k _ => ?_
  rw [mean_map, fixed_bind, mean_bind, toEuf, Pg.serve_bind, beside_serve, Pg.bind_map, fixed_bind, mean_bind]
  refine mean_mono _ fun ks _ => ?_
  dsimp only
  rw [Pg.serve_bind, Pg.serve_serve, Pg.bind_map, fixed_bind, mean_bind]
  have ep : (fun i => (update ks j k i).1) = update (fun i => (ks i).1) j k.1 := by
    funext i; by_cases h : i = j
    · subst h; simp
    · simp [update_of_ne h]
  have ei : ∀ p f, (∀ i, f i = if i ∈ C then some ((ks i).2, none) else none) →
      A (p, f) = A (p, fun i => if i ∈ C then some ((ks i).2, none) else none) := fun p f h => by rw [funext h]
  have ec : (⟨⟨update (fun i => (ks i).1) j k.1, C.toList.map .corrupt⟩, fun i => ((update ks j k i).2, none), ()⟩ :
      Config (scheme (Γ := Γ) code tag)) = withKey j k.2 ⟨⟨update (fun i => (ks i).1) j k.1, C.toList.map .corrupt⟩,
        fun i => ((ks i).2, none), ()⟩ := by
    simp only [withKey]
    congr 1; funext i
    by_cases h : i = j
    · subst h; simp
    · simp [h]
  rw [ep, ei, ec]
  swap
  · intro i; split_ifs with h
    · rw [update_of_ne fun e : i = j => hj (e ▸ h)]
    · rfl
  refine mean_serve_sim g M.answer (forgeHost M j k.2) (fun t => withKey j k.2 t.1) (Asked j (update (fun i => (ks i).1) j k.1))
    (fun c => c.log.Corrupt j) (forge_agree g M j k.2 _) (fun x c h r hr => ?_) _ _ (fun a c h => ?_) (fun a t I => ?_) _ (_, [])
    ⟨rfl, nofun⟩
  · rcases (leaves_support g _ (answer_events M x c) r hr).2 with q | ⟨_, q⟩ | ⟨_, _, _, _, _, _, _, q⟩ <;>
      simp only [Log.Corrupt, q]
    exacts [h, List.mem_cons_of_mem _ h, List.mem_cons_of_mem _ h]
  · simp only [Pg.pure_eq, fixed_ret, mean_pure]; exact ind_neg fun a => a.1 h
  · simp only [Pg.pure_eq, fixed_ret, mean_pure]
    by_cases F : Forged g j a (withKey j k.2 t.1).log
    swap
    · exact (ind_neg F).le.trans zero_le
    refine (ind_le_one _).trans ?_
    rw [Pg.serve_bind, beside_serve, Pg.bind_map, fixed_bind, mean_bind]
    refine le_mean _ fun good hg => ?_
    have hp : (withKey j k.2 t.1).log.pub j = k.1 := by rw [show (withKey j k.2 t.1).log.pub = _ from I.1, update_self]
    obtain ⟨m, v⟩ := first_valid g hD k.1 _ ([], Classical.arbitrary _) (hp ▸ F.2.1) good hg
    simp only [Prog.serve, fixed_ret, mean_pure, fixed_bind, mean_bind]
    refine le_mean _ fun b hb => (ind_pos ⟨v b hb, fun q => ?_⟩).ge
    obtain ⟨p, hp', e⟩ := List.mem_map.1 q
    obtain ⟨run, y, o, n, a', b'⟩ := I.2 p hp'
    exact F.2.2 _ (List.mem_of_mem_take m) run y o n a' (e ▸ b')
end Common.Threshold.Rounds.Evidence
