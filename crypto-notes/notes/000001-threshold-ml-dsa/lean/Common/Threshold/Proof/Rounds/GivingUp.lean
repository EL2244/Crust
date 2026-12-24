import Common.Threshold.Proof.GiveUp
import Common.Threshold.Proof.Simulate
import Common.Threshold.Proof.Rounds.Obey
/-! # A machine that signs in given runs fails in all of them with a small chance

Fix a machine and a set `D` of runs. If each signature fails with chance at most `δ` from each state that can occur, then
all runs of `D` start on a command to sign and fail with chance at most `δ ^ #D`, whatever the adversary does. -/
noncomputable section
namespace Common.Threshold.Rounds.Sigs
open Classical Finset Function Common Common.Threshold.Witness Common.Threshold.Witness.GiveUp
open scoped ENNReal
variable {τ : Types} {Q σ α : Type} {R : Q → Type} {S : Scheme τ Q R} {Γ : SigScheme Q R} {N : ℕ}

/-- How machine `i` of the scheme signs with `Γ`: `job` is the string that a command makes it sign, and `got` reads the
signature from its output. Its keys are those with the number `j` among `N` fresh pairs. -/
structure Signer (S : Scheme τ Q R) (Γ : SigScheme Q R) (N : ℕ) where
  (i : τ.Id) (j : Fin N) (pk : τ.Pub → Γ.PK) (sk : S.State → Γ.SK) (job : ℕ → Command τ → Option Bytes)
  (got : S.Out → Option Γ.Sig) (mk' : (Fin N → Γ.PK × Γ.SK) → τ.Pub × (τ.Id → S.State) × S.Shared)
  setup : S.setup = mk' <$> each N fun _ => Γ.keygen
  keys : ∀ ks, pk (mk' ks).1 = (ks j).1 ∧ sk ((mk' ks).2.1 i) = (ks j).2
  keep : ∀ bad run x k st z, Leaves (fun y => sk y.1.2 = sk st) ((S.step i run x k st).serve (S.link bad i) z)
  signs : ∀ run y m, job run y = some m → ∀ bad k st z, ∃ f, (S.step i run (.inl y) k st).serve (S.link bad i) z =
    f <$> Γ.sign (sk st) m ∧ ∀ s, got (f s).1.1.1 = s
variable (Z : Signer S Γ N) (D : Finset ℕ) (g : (x : Q) → R x)
namespace Signer
/-- The output holds no valid signature on the string of the command. -/
def Fails (pk : Γ.PK) (run : ℕ) (y : Command τ) (o : S.Out) : Prop :=
  ∃ m ∈ Z.job run y, ¬ ∃ s ∈ Z.got o, Sure g (Γ.verify pk m s)
/-- Each run of `D` that started failed. -/
def AllFail (pk : Γ.PK) (l : List (Event S)) : Prop :=
  ∀ run ∈ D, ∀ y o n, .step Z.i run (.inl y) o n ∈ l → Z.Fails g pk run y o
/-- Each run of `D` started and failed. -/
def Slipped (w : Log S) : Prop := Z.AllFail D g (Z.pk w.pub) w.events ∧ ∀ run ∈ D, ∃ t, w.Started Z.i run t
def checkOne (pk : Γ.PK) : Event S → Prog Q R Prop
  | .step i run (.inl y) o _ => if i = Z.i ∧ run ∈ D then
      (Z.job run y).elim (pure False) fun m => (Z.got o).elim (pure True) fun s => Not <$> Γ.verify pk m s
    else pure True
  | _ => pure True
def check (pk : Γ.PK) : List (Event S) → Prog Q R Prop
  | [] => pure True
  | e :: l => checkOne Z D pk e >>= fun a => (a ∧ ·) <$> check pk l
/-- The goal that tells whether the machine slipped. -/
def slip : Goal S α := fun _ c => (· ∧ ∀ run ∈ D, ∃ t, c.log.Started Z.i run t) <$> Z.check D (Z.pk c.log.pub) c.log.events
/-- The runs of `D` that have not started. -/
def left (w : Log S) : ℕ := #{run ∈ D | ∀ t, ¬ w.Started Z.i run t}
variable {Z D g}
theorem allFail_cons {pk e l} : Z.AllFail D g pk (e :: l) ↔
    (∀ run ∈ D, ∀ y o n, e = .step Z.i run (.inl y) o n → Z.Fails g pk run y o) ∧ Z.AllFail D g pk l :=
  ⟨fun h => ⟨fun r a y o n e => h r a y o n (e ▸ List.mem_cons_self), fun r a y o n e => h r a y o n (List.mem_cons_of_mem _ e)⟩,
    fun h r a y o n e => (List.mem_cons.1 e).elim (fun e => h.1 r a y o n e.symm) (h.2 r a y o n)⟩
theorem checkOne_fixed (hD : DetVerifier Γ) (pk) (e : Event S) : fixed g (Z.checkOne D pk e) =
    PMF.pure (∀ run ∈ D, ∀ y o n, e = .step Z.i run (.inl y) o n → Z.Fails g pk run y o) := by
  have quiet : (∀ run ∈ D, ∀ y o n, e ≠ .step Z.i run (.inl y) o n) →
      PMF.pure True = PMF.pure (∀ run ∈ D, ∀ y o n, e = .step Z.i run (.inl y) o n → Z.Fails g pk run y o) := fun h =>
    congrArg _ (propext ⟨fun _ r a y o n e => (h r a y o n e).elim, fun _ => trivial⟩)
  rcases e with ⟨i, run, y | y, o, n⟩ | i
  · by_cases h : i = Z.i ∧ run ∈ D
    · obtain ⟨rfl, h⟩ := h
      have one : (∀ run' ∈ D, ∀ y' o' n', Event.step Z.i run (.inl y) o n = .step Z.i run' (.inl y') o' n' → Z.Fails g pk run' y' o') =
          Z.Fails g pk run y o := propext ⟨fun a => a run h y o n rfl, fun a _ _ _ _ _ e => by cases e; exact a⟩
      rw [one]
      simp only [checkOne, h, and_self, if_true, Fails]
      cases Z.job run y with
      | none => simp
      | some m =>
        cases Z.got o with
        | none => simp
        | some s => rw [Option.elim_some, Option.elim_some, fixed_map, verify_pure hD, PMF.pure_map]; simp
    · simp only [checkOne, if_neg h]
      exact quiet fun r a y' o' n' e => h (by cases e; exact ⟨rfl, a⟩)
  · exact quiet nofun
  · exact quiet nofun
theorem check_fixed (hD : DetVerifier Γ) (pk) (l : List (Event S)) : fixed g (Z.check D pk l) = PMF.pure (Z.AllFail D g pk l) := by
  induction l with
  | nil => exact congrArg PMF.pure (propext ⟨fun _ => nofun, fun _ => trivial⟩)
  | cons e l ih => rw [check, fixed_bind, checkOne_fixed hD, PMF.pure_bind, fixed_map, ih, PMF.pure_map, propext allFail_cons]
theorem slip_fixed (hD : DetVerifier Γ) (a : α) (c : Config S) : fixed g (Z.slip D a c) = PMF.pure (Z.Slipped D g c.log) := by
  rw [slip, fixed_map, check_fixed hD, PMF.pure_map]; rfl
/-- The number of steps in a log. -/
def steps (l : List (Event S)) : ℕ := l.countP (· matches .step ..)
theorem check_calls {c : ℕ} (hc : Costs Γ c) (pk) (l : List (Event S)) : (Z.check D pk l).Calls (fun _ => true) (c * steps l) := by
  induction l with
  | nil => exact Prog.Calls.pure _ _
  | cons e l ih =>
    have one : (Z.checkOne D pk e).Calls (fun _ => true) (c * (e matches .step ..).toNat) := by
      rcases e with ⟨i, run, y | y, o, n⟩ | i
      · simp only [checkOne]
        split_ifs
        · cases Z.job run y with
          | none => exact Prog.Calls.pure _ _
          | some m =>
            cases Z.got o with
            | none => exact Prog.Calls.pure _ _
            | some s => simpa using (hc.2.2 pk m s).map
        · exact Prog.Calls.pure _ _
      all_goals exact Prog.Calls.pure _ _
    refine Prog.Calls.bind_le one (fun _ => ih.map) (le_of_eq ?_)
    rw [steps, steps, List.countP_cons, Nat.mul_add, Nat.add_comm]
    cases e <;> rfl
end Signer

variable (M : Model S)
/-- The step may run. -/
abbrev May (c : Config S) (i : τ.Id) (run : ℕ) (x : Command τ ⊕ S.In) : Prop :=
  ¬ c.log.Corrupt i ∧ M.allows c.log i run x ∧ (x.isLeft → ∀ t, ¬ c.log.Started i run t)
/-- A move keeps the public value and adds at most one event: a corruption, or the step that it names. -/
theorem answer_events (x : Move S) (c : Config S) : Leaves (fun y => y.2.log.pub = c.log.pub ∧ (y.2.log.events = c.log.events ∨
    (∃ j, y.2.log.events = .corrupt j :: c.log.events) ∨
    ∃ i run z o n, x = .step i run z ∧ May M c i run z ∧ y.2.log.events = .step i run z o n :: c.log.events)) (M.answer x c) := by
  cases x with
  | oracle o => exact leaves_map _ _ (leaves_all _ fun _ => ⟨rfl, .inl rfl⟩)
  | corrupt i =>
    simp only [Model.answer]
    split_ifs
    exacts [⟨rfl, .inr (.inl ⟨i, rfl⟩)⟩, ⟨rfl, .inl rfl⟩]
  | ideal who x =>
    simp only [Model.answer]
    split_ifs
    exacts [leaves_map _ _ (leaves_all _ fun _ => ⟨rfl, .inl rfl⟩), ⟨rfl, .inl rfl⟩]
  | step i run z =>
    by_cases h : May M c i run z
    · rw [Model.answer_step _ _ _ _ _ h]
      exact leaves_bind _ _ fun _ => leaves_bind _ _ (leaves_all _ fun _ => ⟨rfl, .inr (.inr ⟨i, run, z, _, _, rfl, h, rfl⟩)⟩)
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact ⟨rfl, .inl rfl⟩
theorem answer_key (x : Move S) (c : Config S) : Leaves (fun y => Z.sk (y.2.state Z.i) = Z.sk (c.state Z.i)) (M.answer x c) := by
  cases x with
  | oracle o => exact leaves_map _ _ (leaves_all _ fun _ => rfl)
  | corrupt i => simp only [Model.answer]; split_ifs <;> exact rfl
  | ideal who x =>
    simp only [Model.answer]
    split_ifs
    exacts [leaves_map _ _ (leaves_all _ fun _ => rfl), rfl]
  | step i run z =>
    by_cases h : May M c i run z
    · rw [Model.answer_step _ _ _ _ _ h]
      refine leaves_bind _ _ fun k => leaves_bind _ _ ?_
      by_cases e : i = Z.i
      · subst e
        exact leaves_mono _ (Z.keep _ run z k _ _) fun r hr => leaves_ret _ (by dsimp only; rw [@update_self _ _ (_)]; exact hr)
      · exact leaves_all _ fun r => congrArg Z.sk (update_of_ne (Ne.symm e) ..)
    · rw [Model.answer_step_no _ _ _ _ _ h]; exact rfl

/-- One signature fails. -/
def failing (Γ : SigScheme Q R) (k : Γ.PK × Γ.SK) (m : Bytes) : Prog Q R Prop := Not <$> (Γ.sign k.2 m >>= verifyOpt Γ k m)
/-- A bound by one game at each fixed function holds under the host, from each state. -/
def Mixes₁ (h : (x : Q) → σ → PMF (R x × σ)) : Prop := ∀ s (p p' : Prog Q R Prop),
  (∀ g, fixed g p True ≤ fixed g p' True) → odds h p s ≤ odds h p' s
/-- `Room p c s` says that from here on each signature fails with chance at most `δ`, also after a check of the log. -/
structure Roomy (h : (x : Q) → σ → PMF (R x × σ)) (k : Γ.PK × Γ.SK) (δ : ℝ≥0∞)
    (Room : Prog (Move S) Move.Reply α → Config S → σ → Prop) : Prop where
  draw : ∀ {β} (p : PMF β) f c s, Room (.draw p f) c s → ∀ b, Room (f b) c s
  ask : ∀ x f c s, Room (.ask x f) c s → ∀ r ∈ (lawWith h (M.answer x c) s).support, Room (f r.1.1) r.1.2 r.2
  signs : ∀ p c s, Room p c s → ∀ r ∈ (lawWith h (Z.check D k.1 c.log.events) s).support, ∀ m, odds h (failing Γ k m) r.2 ≤ δ

variable {Z D M}
theorem move_odds (hD : DetVerifier Γ) {h : (x : Q) → σ → PMF (R x × σ)} (mix : Mixes₁ h) {k : Γ.PK × Γ.SK} {δ : ℝ≥0∞}
    {c : Config S} {s : σ} (hk : Z.sk (c.state Z.i) = k.2)
    (room : ∀ r ∈ (lawWith h (Z.check D k.1 c.log.events) s).support, ∀ m, odds h (failing Γ k m) r.2 ≤ δ) (x : Move S) :
    mean (lawWith h (M.answer x c) s) (fun r => δ ^ Z.left D r.1.2.log * odds h (Z.check D k.1 r.1.2.log.events) r.2) ≤
      δ ^ Z.left D c.log * odds h (Z.check D k.1 c.log.events) s := by
  by_cases hit : ∃ run y, x = .step Z.i run (.inl y) ∧ run ∈ D ∧ May M c Z.i run (.inl y)
  · obtain ⟨run, y, rfl, hr, may⟩ := hit
    have ev : Leaves (fun r => ∃ o n, r.2.log = c.log.add (.step Z.i run (.inl y) o n)) (M.answer (.step Z.i run (.inl y)) c) := by
      rw [Model.answer_step _ _ _ _ _ may]
      exact leaves_bind _ _ fun _ => leaves_bind _ _ (leaves_all _ fun _ => ⟨_, _, rfl⟩)
    have less : ∀ o n, Z.left D (c.log.add (.step Z.i run (.inl y) o n)) + 1 = Z.left D c.log := by
      intro o n
      have : ({r ∈ D | ∀ t, ¬ (c.log.add (.step Z.i run (.inl y) o n)).Started Z.i r t} : Finset ℕ) =
          ({r ∈ D | ∀ t, ¬ c.log.Started Z.i r t} : Finset ℕ).erase run := by
        ext r
        simp only [mem_filter, mem_erase, Log.add, started_step]
        constructor
        · rintro ⟨a, b⟩; exact ⟨fun e => b y (.inl ⟨trivial, e.symm, rfl⟩), a, fun t q => b t (.inr q)⟩
        · rintro ⟨a, b, d⟩; exact ⟨b, fun t q => q.elim (fun q => a q.2.1.symm) (d t)⟩
      rw [Signer.left, this, Signer.left, card_erase_add_one (mem_filter.2 ⟨hr, may.2.2 rfl⟩)]
    obtain ⟨e, he⟩ : ∃ e, Z.left D c.log = e + 1 :=
      Nat.exists_eq_succ_of_ne_zero (card_ne_zero.2 ⟨run, mem_filter.2 ⟨hr, may.2.2 rfl⟩⟩)
    rw [mean_congr _ (g' := fun r => δ ^ e * odds h (Z.check D k.1 r.1.2.log.events) r.2) fun r hr' => by
      obtain ⟨o, n, q⟩ := lawWith_leaves ev s r hr'
      have := less o n
      rw [← q, he] at this; rw [Nat.succ_injective this], mean_mul,
      ← odds_bind h (M.answer (.step Z.i run (.inl y)) c) fun y => Z.check D k.1 y.2.log.events, he, pow_succ, mul_assoc]
    refine mul_le_mul_right ((mix s _ (Z.check D k.1 c.log.events >>= fun b =>
      if b then (Z.job run y).elim (pure False) (failing Γ k) else pure False) fun g => ?_).trans ?_) _
    · rw [← mean_ind_true, fixed_bind, mean_bind, fixed_bind, Signer.check_fixed hD, PMF.pure_bind]
      simp only [Signer.check_fixed hD, mean_pure]
      split_ifs with ha
      swap
      · refine (mean_le _ fun r hr' => ?_).trans zero_le
        obtain ⟨o, n, q⟩ := leaves_support g _ ev r hr'
        exact (ind_neg fun a => ha (Signer.allFail_cons.1 (by rwa [q] at a)).2).le
      cases hj : Z.job run y with
      | none =>
        refine (mean_le _ fun r hr' => ?_).trans zero_le
        obtain ⟨o, n, q⟩ := leaves_support g _ ev r hr'
        refine (ind_neg fun a => ?_).le
        obtain ⟨m, hm, -⟩ := (Signer.allFail_cons.1 (by rwa [q] at a)).1 run hr y o n rfl
        rw [hj] at hm; cases hm
      | some m =>
        rw [Model.answer_step _ _ _ _ _ may, sample_bind, fixed_draw, mean_bind, Option.elim_some]
        refine mean_le _ fun co _ => ?_
        obtain ⟨f, ef, hf⟩ := Z.signs run y m hj c.log.Corrupt co (c.state Z.i) c.shared
        rw [ef, Pg.bind_map, fixed_bind, mean_bind, hk, failing, ← mean_ind_true, fixed_map, mean_map, fixed_bind, mean_bind]
        refine mean_mono _ fun o _ => ?_
        simp only [Pg.pure_eq, fixed_ret, mean_pure, Log.add]
        cases o with
        | none => simp [verifyOpt, ind_le_one]
        | some o =>
          rw [verifyOpt, verify_pure hD, mean_pure]
          refine ind_mono fun a hv => ?_
          obtain ⟨m', hm, hx⟩ := (Signer.allFail_cons.1 a).1 run hr y _ _ rfl
          rw [hj] at hm; cases hm
          exact hx ⟨o, hf _, hv⟩
    · rw [odds_bind, odds, ← mean_mul]
      refine mean_mono _ fun r hr' => ?_
      split_ifs with hb
      · rw [ind_pos hb, mul_one]
        cases Z.job run y with
        | none => exact (odds_never h (p := pure False) id _).le.trans zero_le
        | some m => exact room r hr' m
      · exact (odds_never h (p := pure False) id _).le.trans zero_le
  · have ev : Leaves (fun r => Z.left D r.2.log = Z.left D c.log ∧ ∀ g, Z.AllFail D g k.1 r.2.log.events →
        Z.AllFail D g k.1 c.log.events) (M.answer x c) := by
      refine leaves_mono _ (answer_events M x c) fun r ⟨_, hr⟩ => ?_
      rcases hr with e | ⟨j, e⟩ | ⟨i, run, z, o, n, ex, may, e⟩
      · exact ⟨congrArg card (filter_congr fun _ _ => by simp only [Log.Started, e]), fun g a => e ▸ a⟩
      · exact ⟨by simp [Signer.left, Log.Started, e], fun g a => (Signer.allFail_cons.1 (e ▸ a)).2⟩
      · refine ⟨congrArg card (filter_congr fun r' a => forall_congr' fun t => not_congr ?_), fun g a => (Signer.allFail_cons.1 (e ▸ a)).2⟩
        simp only [Log.Started, e, List.mem_cons, Event.step.injEq]
        constructor
        · rintro ⟨o', n', ⟨rfl, rfl, rfl, -⟩ | q⟩
          exacts [(hit ⟨_, _, ex, a, may⟩).elim, ⟨o', n', q⟩]
        · rintro ⟨o', n', q⟩; exact ⟨o', n', .inr q⟩
    rw [mean_congr _ (g' := fun r => δ ^ Z.left D c.log * odds h (Z.check D k.1 r.1.2.log.events) r.2) fun r hr' => by
      rw [(lawWith_leaves ev s r hr').1], mean_mul,
      ← odds_bind h (M.answer x c) fun y => Z.check D k.1 y.2.log.events]
    refine mul_le_mul_right (mix s _ _ fun g => ?_) _
    rw [← mean_ind_true, fixed_bind, mean_bind]
    simp only [Signer.check_fixed hD, mean_pure, pure_true]
    exact mean_le _ fun r hr' => ind_mono ((leaves_support g _ ev r hr').2 g)
theorem chain_odds (hD : DetVerifier Γ) {h : (x : Q) → σ → PMF (R x × σ)} (mix : Mixes₁ h) {k : Γ.PK × Γ.SK} {δ : ℝ≥0∞}
    {Room : Prog (Move S) Move.Reply α → Config S → σ → Prop} (H : Roomy Z D M h k δ Room) (p : Prog (Move S) Move.Reply α)
    (c : Config S) (s : σ) (hk : Z.pk c.log.pub = k.1 ∧ Z.sk (c.state Z.i) = k.2) (hr : Room p c s) :
    odds h (p.serve M.answer c >>= fun y => Z.slip D y.1 y.2) s ≤ δ ^ Z.left D c.log * odds h (Z.check D k.1 c.log.events) s := by
  induction p generalizing c s with
  | ret a =>
    show odds h (Z.slip D a c) s ≤ _
    by_cases all : ∀ run ∈ D, ∃ t, c.log.Started Z.i run t
    · rw [show Z.left D c.log = 0 from card_eq_zero.2 (filter_false_of_mem fun r a n => (all r a).elim n), pow_zero, one_mul]
      exact mix s _ _ fun g => by
        rw [Signer.slip_fixed hD, Signer.check_fixed hD, pure_true, pure_true, ← hk.1]; exact ind_mono And.left
    · exact (odds_never h (leaves_map _ _ (leaves_all _ fun _ a => all a.2)) s).le.trans zero_le
  | draw p f ih => exact (mean_bind _ _ _).le.trans (mean_le _ fun b _ => ih b c s hk (H.draw p f c s hr b))
  | ask x f ih =>
    rw [Prog.serve, Pg.bind_eq, Pg.bind_assoc, odds_bind]
    refine (mean_mono _ fun r hr' => ih r.1.1 r.1.2 r.2 ⟨?_, ?_⟩ (H.ask x f c s hr r hr')).trans
      (move_odds hD mix hk.2 (H.signs _ c s hr) x)
    · rw [(lawWith_leaves (answer_events M x c) s r hr').1]; exact hk.1
    · exact (lawWith_leaves (answer_key Z M x c) s r hr').trans hk.2

variable (Z D M) (C : Finset τ.Id) (A : Adversary S α)
/-- The game from the drawn pairs of keys. -/
def Signer.rest (ks : Fin N → Γ.PK × Γ.SK) : Prog Q R Prop :=
  (A ((Z.mk' ks).1, fun i => if i ∈ C then some ((Z.mk' ks).2.1 i) else none)).serve M.answer (start C (Z.mk' ks)) >>= fun y =>
    Z.slip D y.1 y.2
theorem Signer.game_eq : M.game C (Z.slip D) A = each N (fun _ => Γ.keygen) >>= Z.rest D M C A := by
  rw [Model.game, Model.play, Z.setup, Pg.bind_map, Pg.bind_assoc]; rfl
variable {Z D M C A}
theorem check_start (pk) (l : List τ.Id) : Z.check D pk (l.map .corrupt) = pure True := by
  induction l with
  | nil => rfl
  | cons a l ih => rw [List.map_cons, Signer.check, ih]; simp [Signer.checkOne, Pg.map_eq]
theorem slip_le (hD : DetVerifier Γ) {h : (x : Q) → σ → PMF (R x × σ)} (mix : Mixes h) {G : Γ.PK × Γ.SK → Prop} {δ : ℝ≥0∞}
    {Room : Prog (Move S) Move.Reply α → Config S → σ → Prop} (H : ∀ k, G k → Roomy Z D M h k δ Room) (s : σ)
    (hs : ∀ r ∈ (lawWith h (each N fun _ => Γ.keygen) s).support, ∀ x, Room (A x) (start C (Z.mk' r.1)) r.2) :
    odds h (M.game C (Z.slip D) A) s ≤ odds h ((¬ G ·) <$> Γ.keygen) s + δ ^ #D := by
  have mix₁ : Mixes₁ h := fun s p p' a => by
    have := mix s p p' (pure False) fun g => (a g).trans le_self_add
    rwa [odds_never h (p := pure False) id, add_zero] at this
  refine (mix s _ ((¬ G ·) <$> Γ.keygen) (each N (fun _ => Γ.keygen) >>= fun ks =>
    if G (ks Z.j) then Z.rest D M C A ks else pure False) fun g => ?_).trans (add_le_add le_rfl ?_)
  · rw [Signer.game_eq, ← mean_ind_true, ← mean_ind_true, ← mean_ind_true, fixed_bind, fixed_bind, mean_bind, mean_bind,
      fixed_map, mean_map, add_comm, show mean (fixed g Γ.keygen) (fun a => ind (¬ G a)) =
        mean (fixed g (each N fun _ => Γ.keygen)) (fun ks => ind (¬ G (ks Z.j))) from
        (mean_each g (fun _ => Γ.keygen) Z.j fun k => ind (¬ G k)).symm]
    exact mean_le_add_bad _ (fun ks => mean_le_one _ ind_le_one) fun ks _ hG => by rw [if_pos (not_not.1 hG)]
  · rw [odds_bind]
    refine mean_le _ fun r hr => ?_
    split_ifs with hG
    · refine (chain_odds hD mix₁ (H _ hG) _ _ r.2 (Z.keys r.1) (hs r hr _)).trans ?_
      have : Z.left D (start C (Z.mk' r.1)).log = #D := congrArg card (filter_true_of_mem fun _ _ t ⟨o, n, q⟩ => by simp at q)
      rw [this]
      exact mul_le_of_le_one_right' (mean_le_one _ fun _ => ind_le_one _)
    · exact (odds_never h (p := pure False) id _).le.trans zero_le
theorem close_pow {a k : ℝ≥0∞} {ε δ : ℝ} {n : ℕ} (hδ : 0 ≤ δ) (hk : k ≠ ⊤) (hε : k.toReal ≤ ε)
    (h : a ≤ k + ENNReal.ofReal δ ^ n) : a.toReal ≤ ε + δ ^ n := by
  have := toReal_le_add hk (ENNReal.pow_ne_top ENNReal.ofReal_ne_top) h
  rw [ENNReal.toReal_pow, ENNReal.toReal_ofReal hδ] at this
  linarith
/-- **At fixed oracles.** -/
theorem slip_fixed_le (hD : DetVerifier Γ) {G : Γ.PK × Γ.SK → Prop} {ε δ : ℝ} (δ0 : 0 ≤ δ) (hε : RareOutside Γ (.fixed g) G ε)
    (hδ : SignsUnder Γ g G δ) : M.adv (.fixed g) C (Z.slip D) A ≤ ε + δ ^ #D := by
  rw [RareOutside, Env.Pr_fixed] at hε
  rw [Model.adv, Env.Pr_fixed]
  refine close_pow δ0 (PMF.apply_ne_top _ _) hε ?_
  rw [← odds_fixed _ (), ← odds_fixed _ ()]
  refine slip_le hD mixes_fixed (Room := fun _ _ _ => True) (fun k hG => ⟨fun _ _ _ _ _ _ => trivial,
    fun _ _ _ _ _ _ _ => trivial, fun _ _ _ _ r _ m => ?_⟩) () fun _ _ _ => trivial
  rw [odds_fixed, failing, fixed_map]
  exact fails_le (hδ k hG m)
/-- **In the random oracle model**, if each move makes one oracle call if it is one and at most `c` if it is a step. -/
theorem slip_random_le [∀ x, Countable (R x)] (ν : (x : Q) → PMF (R x)) (hD : DetVerifier Γ) {G : Γ.PK × Γ.SK → Prop} {ε δ : ℝ}
    {s h c : ℕ} (hc : Costs Γ c) (δ0 : 0 ≤ δ) (hε : RareOutside Γ (.random ν) G ε)
    (hδ : SignsUnderRandom Γ ν G (h + c * (N + 2 * s)) δ) (hA : ∀ x, (A x).Calls Move.isStep s ∧ (A x).Calls Move.isOracle h)
    (calls : ∀ x cf, (M.answer x cf).Calls (fun _ => true) ((Move.isOracle x).toNat + c * (Move.isStep x).toNat)) :
    M.adv (.random ν) C (Z.slip D) A ≤ ε + δ ^ #D := by
  rw [RareOutside, Env.Pr, Env.law_random] at hε
  rw [Model.adv, Env.Pr, Env.law_random]
  refine close_pow δ0 (PMF.apply_ne_top _ _) hε ?_
  rw [← odds_lazy, ← odds_lazy]
  refine slip_le hD (mixes_lazy ν) (Room := fun p cf T => ∃ s' h' : ℕ, p.Calls Move.isStep s' ∧ p.Calls Move.isOracle h' ∧
    Tab.size T + (h' + c * (2 * s' + Signer.steps cf.log.events) : ℕ) ≤ (h + c * (N + 2 * s) : ℕ)) (fun k hG => ⟨?_, ?_, ?_⟩) _ ?_
  · rintro β p f cf T ⟨s', h', a, b, e⟩ y
    exact ⟨s', h', a y, b y, e⟩
  · rintro x f cf T ⟨s', h', a, b, e⟩ r hr
    refine ⟨_, _, a.2 _, b.2 _, le_trans ?_ e⟩
    refine (add_le_add (ro_table_grows ν (calls x cf).law (fun _ => rfl) T r hr) le_rfl).trans ?_
    rw [add_assoc, ← Nat.cast_add]
    refine add_le_add le_rfl (Nat.cast_le.2 ?_)
    have st : Signer.steps r.1.2.log.events ≤ Signer.steps cf.log.events + (Move.isStep x).toNat := by
      rcases (lawWith_leaves (answer_events M x cf) T r hr).2 with e | ⟨j, e⟩ | ⟨i, run, z, o, n, rfl, -, e⟩ <;>
        simp [e, Signer.steps, Move.isStep]
    have e1 := Nat.add_sub_cancel' a.1
    have e2 := Nat.add_sub_cancel' b.1
    have := Nat.mul_le_mul_left c st
    generalize s' - (Move.isStep x).toNat = u at *
    generalize h' - (Move.isOracle x).toNat = v at *
    rw [← e1, ← e2]
    nlinarith
  · rintro p cf T ⟨s', h', -, -, e⟩ r hr m
    rw [odds_lazy, failing, lazy_map]
    refine fails_le (hδ k hG m r.2 (le_trans ?_ e))
    refine (ro_table_grows ν (Signer.check_calls hc k.1 cf.log.events).law (fun _ => rfl) T r hr).trans (add_le_add le_rfl ?_)
    exact Nat.cast_le.2 (by nlinarith [Nat.zero_le (c * s'), Nat.zero_le h'])
  · intro r hr x
    refine ⟨s, h, (hA x).1, (hA x).2, ?_⟩
    have := ro_table_grows ν (Prog.Calls.each (n := N) fun _ => hc.1).law (fun _ => rfl) _ r hr
    rw [show Tab.size (V := R) (fun _ => none) = 0 by simp [Tab.size, Tab.dom], zero_add] at this
    refine (add_le_add this le_rfl).trans ?_
    rw [← Nat.cast_add, show Signer.steps (start C (Z.mk' r.1)).log.events = 0 by simp [Signer.steps]]
    exact Nat.cast_le.2 (le_of_eq (by ring))

/-! ## Ends of the joint game -/
variable {g} {K : Coordinator S}
/-- An invariant holds between sessions, so each end of the game meets what each session makes true. -/
theorem life_ends (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (Inv : K.Mem → Mail S → List (Record S) → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv K.fresh (fun _ => none) [] (start C r))
    (between : ∀ m l a b, Inv m a.1 l a.2 → Moves g K B.name M a b → Inv m b.1 l b.2)
    (session : ∀ m u l c t, Inv m u l c → Leads g K B.name M t l (K.lead c.log.pub B.name t m) (u, [], c) fun x z =>
      Inv x.2 z.1 (closing t l x.1 z) z.2.2) :
    ∀ y ∈ (fixed g (M.play C (K.beside B n))).support, y.1.length = n ∧ ∃ m u, Inv m u y.1 y.2 := by
  intro y hy
  rw [Model.play, mem_support_fixed_bind] at hy
  obtain ⟨r, hr, hy⟩ := hy
  let V (k : ℕ) (m : K.Mem) (u : Mail S) (l : List (Record S)) (c : Config S) : ℝ≥0∞ := ind (¬ (l.length + k = n ∧ Inv m u l c))
  have := mean_life_le (g := g) (M := M) B V (fun l c => ind (¬ (l.length = n ∧ ∃ m u, Inv m u l c)))
    (fun m u l c => ind_mono fun a b => a ⟨b.1, m, u, b.2⟩) (fun k m u l c p => by
      by_cases h : l.length + (k + 1) = n ∧ Inv m u l c
      · refine (mean_le _ fun y hy => ?_).trans zero_le
        have pl := plays_of_guarded p u c y hy
        rw [← show y.2.log.pub = c.log.pub from pl.pub]
        exact ((session _ _ _ _ _ (Plays.keeps (I := fun a => Inv m a.1 l a.2) (between m l) pl h.2)).mono fun _ _ i =>
          (ind_neg (not_not.2 ⟨by rw [← h.1, List.length_cons]; omega, i⟩)).le).value_le
      · rw [show V (k + 1) m u l c = 1 from ind_pos h]
        exact mean_le _ fun y _ => (Leads.value_mono (leads_inv (I := fun _ => True) (fun _ _ _ _ _ _ _ => trivial)
          (fun _ _ _ _ _ _ => trivial) _ _ trivial |>.mono fun _ _ _ => ind_le_one _)).trans (value_const _ _ 1))
    n K.fresh (B.first (r.1, fun i => if i ∈ C then some (r.2.1 i) else none)) (fun _ => none) [] (start C r)
  rw [show V n K.fresh (fun _ => none) [] (start C r) = 0 from ind_neg (not_not.2 ⟨by simp, init r hr⟩)] at this
  exact not_not.1 ((mean_ind_eq_zero _ _).1 (le_zero_iff.1 this) y hy)
/-- If each win of a goal makes one of finitely many goals sure, their chances bound its chance. -/
theorem game_le_sum {ι : Type} (I : Finset ι) (win : Goal S α) (q : ι → Goal S α) (A : Adversary S α) (C : Finset τ.Id)
    (leaf : ∀ y ∈ (fixed g (M.play C A)).support, True ∈ (fixed g (win y.1 y.2)).support → ∃ i ∈ I, Sure g (q i y.1 y.2)) :
    M.adv (.fixed g) C win A ≤ ∑ i ∈ I, M.adv (.fixed g) C (q i) A := by
  simp only [Model.adv, Env.Pr_fixed]
  rw [← ENNReal.toReal_sum fun _ _ => PMF.apply_ne_top _ _]
  refine ENNReal.toReal_mono (ENNReal.sum_ne_top.2 fun _ _ => PMF.apply_ne_top _ _) ?_
  simp only [Model.game, fixed_bind, ← mean_ind_true, mean_bind]
  rw [← mean_sum]
  refine mean_mono _ fun y hy => ?_
  by_cases hw : True ∈ (fixed g (win y.1 y.2)).support
  · obtain ⟨i, hi, sure⟩ := leaf y hy hw
    refine (mean_le_one _ ind_le_one).trans (le_trans ?_ (single_le_sum (f := fun i => mean (fixed g (q i y.1 y.2)) ind)
      (fun _ _ => zero_le) hi))
    exact le_mean _ fun b hb => (ind_pos (sure b hb)).ge
  · exact (mean_le _ fun b hb => (ind_neg fun t => hw (eq_true t ▸ hb)).le).trans zero_le
/-- If each end makes the goal or one of finitely many others sure, their chances add up to 1 or more. -/
theorem one_le_game {ι : Type} (I : Finset ι) (win : Goal S α) (q : ι → Goal S α) (A : Adversary S α) (C : Finset τ.Id)
    (leaf : ∀ y ∈ (fixed g (M.play C A)).support, Sure g (win y.1 y.2) ∨ ∃ i ∈ I, Sure g (q i y.1 y.2)) :
    (Env.fixed g).Pr (Not <$> M.game C win A) ≤ ∑ i ∈ I, M.adv (.fixed g) C (q i) A := by
  rw [show Not <$> M.game C win A = M.game C (fun a c => Not <$> win a c) A by rw [Model.game, Model.game, Pg.map_bind]]
  refine game_le_sum I _ q A C fun y hy hw => (leaf y hy).resolve_left fun sure => ?_
  rw [fixed_map, PMF.mem_support_map_iff] at hw
  obtain ⟨b, hb, e⟩ := hw
  exact (e.symm ▸ trivial : ¬ b) (sure b hb)
/-- Beside the cheaters `B`, `Inv k` holds when `k` sessions are left. -/
theorem runs_ends (B : Cheaters S) (C : Finset τ.Id) (n : ℕ) (Inv : ℕ → K.Mem → B.σ → Mail S → List (Record S) → Config S → Prop)
    (init : ∀ r ∈ (fixed g S.setup).support, Inv n K.fresh (B.first (r.1, fun i => if i ∈ C then some (r.2.1 i) else none))
      (fun _ => none) [] (start C r))
    (session : ∀ k m b u l c, Inv (k + 1) m b u l c → ∀ y ∈ (guarded g K B.name M (l.flatMap (·.frames)) (B.pick l b) u c).support,
      Runs g K M y.1.1.1 l B (K.lead c.log.pub B.name y.1.1.1 m) y.1.1.2 (y.1.2, [], y.2) fun x b z =>
        Inv k x.2 b z.1 (closing y.1.1.1 l x.1 z) z.2.2) :
    ∀ y ∈ (fixed g (M.play C (K.beside B n))).support, ∃ m b u, Inv 0 m b u y.1 y.2 := by
  intro y hy
  have := adv_eq_one (g := g) (M := M) B C n (fun _ l c => pure (∃ m b u, Inv 0 m b u l c)) Inv init session
    fun m b u l c h a ha => by simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at ha; exact ha ▸ ⟨m, b, u, h⟩
  rw [Coordinator.adv, Model.adv, Env.Pr_fixed, ENNReal.toReal_eq_one_iff, PMF.apply_eq_one_iff] at this
  have m : (∃ m b u, Inv 0 m b u y.1 y.2) ∈ (fixed g (M.game C (fun l c => pure (∃ m b u, Inv 0 m b u l c))
      (K.beside B n))).support := by
    rw [Model.game, mem_support_fixed_bind]; exact ⟨y, hy, by simp⟩
  rw [this, Set.mem_singleton_iff] at m
  exact m ▸ trivial
/-- A goal that is won shows its premises and a true answer. -/
theorem goal_won {s} {P : Log S → Record S → List (Record S) → Prop → Prog Q R Prop} {l : List (Record S)} {c : Config S}
    (h : True ∈ (fixed g (K.goal s M P l c)).support) : ∃ r l', l = r :: l' ∧ r.task.Safe M c.log ∧
      (K.authentic → Authentic c.log (r :: l')) ∧ ∃ d ∈ (fixed g (K.done s M c.log r l')).support, ∃ b ∈ (fixed g (P c.log r l' d)).support, b := by
  rcases l with _ | ⟨r, l⟩
  · simp [Coordinator.goal] at h
  · simp only [Coordinator.goal] at h
    rw [mem_support_fixed_bind] at h
    obtain ⟨d, hd, h⟩ := h
    rw [mem_support_fixed_bind] at h
    obtain ⟨b, hb, h⟩ := h
    simp only [Pg.pure_eq, fixed_ret, PMF.support_pure, Set.mem_singleton_iff] at h
    obtain ⟨x, y, z⟩ := of_eq_true h.symm
    exact ⟨r, l, rfl, x, y, d, hd, b, hb, z⟩

/-! ## Small facts on coordinators and logs -/
variable {s : ℕ} {t : Task τ} {l : List (Record S)}
theorem leads_oracles (p : Prog Q R α) (z : Place S) (P : α → Place S → Prop) :
    Leads g K s M t l (p.via fun x => call (Act.oracle x)) z P ↔ ∀ a ∈ (fixed g p).support, P a z := by
  induction p with
  | ret a => simp [Prog.via, Leads]
  | draw p k ih => simp only [Prog.via, Leads, ih, fixed_draw, PMF.mem_support_bind_iff]; exact ⟨fun h a ⟨b, x, y⟩ => h b x a y, fun h b x a y => h a ⟨b, x, y⟩⟩
  | ask x k ih => exact ih _
theorem runs_oracles {B : Cheaters S} (p : Prog Q R α) (b : B.σ) (z : Place S) (P : α → B.σ → Place S → Prop) :
    Runs g K M t l B (p.via fun x => call (Act.oracle x)) b z P ↔ ∀ a ∈ (fixed g p).support, P a b z := by
  induction p with
  | ret a => simp [Prog.via, Runs]
  | draw p k ih => simp only [Prog.via, Runs, ih, fixed_draw, PMF.mem_support_bind_iff]; exact ⟨fun h a ⟨b, x, y⟩ => h b x a y, fun h b x a y => h a ⟨b, x, y⟩⟩
  | ask x k ih => exact ih _
theorem oracles_rounds (p : Prog Q R α) :
    (p.via fun x => call (R := Act.Reply) (Act.oracle (S := S) x)).Calls Act.isRound 0 := by
  induction p with
  | ret a => trivial
  | draw p k ih => exact ih
  | ask x k ih => exact ⟨le_rfl, ih⟩
/-- Each run has one command in the log. -/
def Once (w : Log S) : Prop := ∀ i run y y' o o' n n', .step i run (.inl y) o n ∈ w.events → .step i run (.inl y') o' n' ∈ w.events →
  y = y' ∧ o = o'
theorem Once.moves {a b : Mail S × Config S} (h : Once a.2.log) (m : Moves g K s M a b) : Once b.2.log := by
  have step : ∀ {c c' : Config S} {i run x y}, Once c.log → Steps g c i run x y c' → Once c'.log := by
    intro c c' i run x y h st j k z z' o o' n n' a b
    rw [st.events] at a b
    rcases List.mem_cons.1 a with a' | a' <;> rcases List.mem_cons.1 b with b' | b'
    · cases a'; cases b'; exact ⟨rfl, rfl⟩
    · cases a'; exact absurd ⟨_, _, b'⟩ (st.2.1 rfl z')
    · cases b'; exact absurd ⟨_, _, a'⟩ (st.2.1 rfl z)
    · exact h _ _ _ _ _ _ _ _ a' b'
  cases m with
  | foreign _ _ st | carry _ _ _ st | replay _ _ _ st => exact step h st
  | corrupt => exact fun j k z z' o o' n n' a b => h j k z z' o o' n n' (by simpa [Log.add] using a) (by simpa [Log.add] using b)
  | ideal | refused => exact h
theorem Once.start (C : Finset τ.Id) (r) : Once (start (S := S) C r).log := fun _ _ _ _ _ _ _ _ a => by simp at a
theorem Once.leads (p : Prog (Act S) Act.Reply α) {z : Place S} (h : Once z.2.2.log) :
    Leads g K s M t l p z fun _ z => Once z.2.2.log :=
  leads_inv (I := fun z => Once z.2.2.log) (fun _ _ _ _ _ h p => Plays.keeps (I := fun a => Once a.2.log) (fun _ _ h m => h.moves m) p h)
    (fun _ _ h _ _ _ => h) p z h
/-- If no session announced a key, a party holds what the set-up gave. -/
theorem holds_given {w : Log S} {l : List (Record S)} (h : ∀ r ∈ l, r.verdict.key = none) (x : Holding τ) (c : τ.Card) :
    Holds w l x c ↔ S.given w.pub x := by
  induction l with
  | nil => rfl
  | cons r l ih =>
    have no : ∀ h' D, ¬ r.Made w h' D := fun h' D ⟨_, e, _⟩ => by rw [h r List.mem_cons_self] at e; cases e
    simp only [Holds, no, false_and, exists_false, false_or, false_imp_iff, implies_true, true_and]
    exact ih fun r' a => h r' (List.mem_cons_of_mem _ a)
/-- The frames so far lie in runs with a number below `k`. -/
def Below (k : ℕ) (past : List (Frame S)) : Prop := ∀ f ∈ past, f.input.1.unpair.2 < k
theorem Below.round {ask u' c' said k} {z : Place S} (set : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (h : Below k (z.2.1.flatten ++ l.flatMap (·.frames))) (hk : ∀ c x, ask c = some x → x.1.unpair.2 = k)
    (p : Plays g K s M (opened K s t l ask z.2.1 z.1, z.2.2) (u', c')) :
    Below (k + 1) ((after K s t l ask z.2.1 u' said c').2.1.flatten ++ l.flatMap (·.frames)) := by
  intro f hf
  simp only [after, List.flatten_cons, List.append_assoc] at hf
  rcases List.mem_append.1 hf with hf | hf
  · have e := due_sub (mem_framesOf.1 hf).2.1
    cases q : sent K s t l ask z.2.1 f.card with
    | some x =>
      obtain ⟨y, e', -⟩ := frame_of_sent (said := said) q p
      rw [show f.input = x from congrArg Prod.fst (Option.some.inj (e.symm.trans e')), hk _ _ (sent_some.1 q).1]
      exact Nat.lt_succ_self _
    | none =>
      have : ∃ x', z.1 f.card = some x' ∧ x'.1 = f.input := by
        rcases p.mail f.card with r | ⟨x', y, r, r'⟩
        · exact ⟨_, (opened_none q).symm.trans (r.symm.trans e), rfl⟩
        · exact ⟨_, (opened_none q).symm.trans r, congrArg Prod.fst (Option.some.inj (r'.symm.trans e))⟩
      obtain ⟨x', a, b⟩ := this
      obtain ⟨f', hf', -, e₂⟩ := set.2 _ x' a
      rw [← b, ← e₂]; exact (h f' hf').trans (Nat.lt_succ_self _)
  · exact (h f hf).trans (Nat.lt_succ_self _)

/-! ## Under a rule that allows the coordinator's steps, only a corrupt machine is refused -/
variable (K s) in
structure Heeded (past : List (Frame S)) (u : Mail S) (c : Config S) : Prop where
  open' : ∀ d x, u d = some (x, none) → K.link x.1 = s ∧ (x.2.isLeft → ∀ i, S.card c.log.pub i = d → ∀ t, ¬ c.log.Started i x.1 t)
  mail : ∀ d x, u d = some (x, some none) → c.log.Party d c.log.Corrupt
  frames : ∀ f ∈ past, f.step = some none → c.log.Party f.card c.log.Corrupt
theorem Heeded.moves (free : ∀ w i run x, K.link run = s → M.allows w i run x) {past} {a b : Mail S × Config S}
    (h : Heeded K s past a.1 a.2) (m : Moves g K s M a b) : Heeded K s past b.1 b.2 := by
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
theorem Heeded.start (C : Finset τ.Id) (r) : Heeded K s [] (fun _ => none) (start (S := S) C r) := ⟨nofun, nofun, nofun⟩
theorem Heeded.round (free : ∀ w i run x, K.link run = s → M.allows w i run x) {ask u' c' said} {z : Place S}
    (set : Settled K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) (h : Heeded K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (p : Plays g K s M (opened K s t l ask z.2.1 z.1, z.2.2) (u', c')) :
    let z' := after K s t l ask z.2.1 u' said c'; Heeded K s (z'.2.1.flatten ++ l.flatMap (·.frames)) z'.1 z'.2.2 := by
  have o : Heeded K s (z.2.1.flatten ++ l.flatMap (·.frames)) (opened K s t l ask z.2.1 z.1) z.2.2 := by
    refine ⟨fun d x e => ?_, fun d x e => ?_, h.frames⟩ <;> cases q : sent K s t l ask z.2.1 d
    · exact h.open' d x ((opened_none q).symm.trans e)
    · rw [opened_sent q] at e; cases e
      have f := (sent_some.1 q).2
      refine ⟨f.2.1, fun hl i hi t' => ?_⟩
      obtain ⟨run, y | y⟩ := x
      exacts [set.fresh (hi ▸ f) t', nomatch hl]
    · exact h.mail d x ((opened_none q).symm.trans e)
    · rw [opened_sent q] at e; cases e
  have T : Heeded K s _ u' c' := Plays.keeps (I := fun a => Heeded K s _ a.1 a.2) (fun _ _ h m => h.moves free m) p o
  refine ⟨fun d x e => T.open' d x (closed_sub e), fun d x e => T.mail d x (closed_sub e), fun f hf e => ?_⟩
  simp only [after, List.flatten_cons, List.append_assoc] at hf
  rcases List.mem_append.1 hf with hf | hf
  · exact T.mail _ _ (by have := due_sub (mem_framesOf.1 hf).2.1; rwa [e] at this)
  · exact T.frames f hf e
variable (K s) in
/-- What holds between rounds for each coordinator. -/
structure Sane (past : List (Frame S)) (u : Mail S) (c : Config S) : Prop where
  (set : Settled K s past u c) (heed : Heeded K s past u c) (once : Once c.log)
theorem Sane.moves (free : ∀ w i run x, K.link run = s → M.allows w i run x) {past} {a b : Mail S × Config S}
    (h : Sane K s past a.1 a.2) (m : Moves g K s M a b) : Sane K s past b.1 b.2 := ⟨h.1.moves m, h.2.moves free m, h.3.moves m⟩
theorem Sane.start (C : Finset τ.Id) (r) : Sane K s [] (fun _ => none) (start (S := S) C r) := ⟨.start C r, .start C r, .start C r⟩
theorem Sane.leads (free : ∀ w i run x, K.link run = s → M.allows w i run x) (p : Prog (Act S) Act.Reply α) {z : Place S}
    (h : Sane K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2) :
    Leads g K s M t l p z fun _ z => Sane K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2 :=
  leads_inv (I := fun z => Sane K s (z.2.1.flatten ++ l.flatMap (·.frames)) z.1 z.2.2)
    (fun _ _ _ _ _ h p => ⟨h.1.round p, h.2.round free h.1 p, Plays.keeps (I := fun a => Once a.2.log) (fun _ _ h m => h.moves m) p h.3⟩)
    (fun _ _ h _ _ _ => ⟨⟨⟨h.1.1.mail, h.1.1.frames, h.1.1.started⟩, h.1.2⟩, ⟨h.2.1, h.2.2, h.2.3⟩, h.3⟩) p z h
/-- A clean party whose reply was heard took the step. -/
theorem Sane.step {past u c} (h : Sane K s past u c) {f : Frame S} (hf : f ∈ past) (cl : c.log.Clean f.card) (k : f.Kept) :
    ∃ y : S.Out × List (Note τ), f.heard = some y.1 ∧ c.log.Party f.card fun i => .step i f.input.1 f.input.2 y.1 y.2 ∈ c.log.events := by
  unfold Frame.Kept at k
  rcases e : f.step with _ | _ | y <;> rw [e] at k
  · cases k
  · exact (cl.2 (h.heed.frames f hf e)).elim
  · exact ⟨y, (Option.some.inj k).symm, h.set.1.frames f hf y e⟩
/-- Each command in a run of the coordinator has a frame. -/
theorem Sane.command {past u c} (h : Sane K s past u c) {i run y} (hl : K.link run = s) (hs : c.log.Started i run y) :
    ∃ f ∈ past, f.card = S.card c.log.pub i ∧ f.input = (run, .inl y) :=
  (h.set.1.started i run y hl hs).elim id fun ⟨_, e⟩ => h.set.2 _ _ e
theorem fits_fresh (hl : ∀ run, K.link run = run.unpair.1) {past c k y}
    (hc : c ∈ t.parties) (hy : t.Covers y) (h : Below k past) : K.Fits s t past c (Nat.pair s k, .inl y) := by
  refine ⟨hc, by simp [hl], fun y' e => ⟨by cases e; exact hy, fun f hf _ q => ?_⟩⟩
  have := h f hf
  rw [q, Nat.unpair_pair] at this
  exact absurd this (lt_irrefl _)
/-- If no move of a key was ordered, a given holding whose committee bears its unclean parties is safe to sign with. -/
theorem safe_sign {w : Log S} {h : Holding τ} {P m} (inj : Injective (S.card w.pub)) (hm : ¬ M.mobile) (given : S.given w.pub h)
    (fit : M.Fitting w h.com) (no : ∀ i run h c a, ¬ w.Started i run (.reshare h c a)) : (Task.sign h P m).Safe M w := by
  refine ⟨inj, nofun, fun x hx => ?_⟩
  cases hx
  refine ⟨fit, ⟨h, rfl, .inl given, fun h' r => ?_⟩, fun i run h c a q => (no _ _ _ _ _ q).elim⟩
  obtain rfl : h' = h := by
    cases r with
    | first => rfl
    | next _ a => obtain ⟨_, c, -, i, -, run, q⟩ := a; exact (no _ _ _ _ _ q).elim
  unfold Model.Fit
  unfold Model.Fitting at fit
  convert fit using 3
  simp [Model.Honest, Log.Clean, hm]

/-- A whole committee that reaches its threshold meets the default need. -/
theorem has_whole {h : Holding τ} {m} (hT : h.com.T ≤ #h.com.parties) : (Task.sign h h.com.parties m).Has {} := by
  refine ⟨fun x hx => ?_, nofun⟩
  cases hx
  exact hT.trans (card_le_card fun c hc => by simpa using hc)
theorem has_old {need : Need τ} {P : τ.Card → Prop} (h : t.Has need P) {x} (hx : t.old = some x) :
    ∃ X ⊆ x.2, need.old x.1.com ≤ #X ∧ ∀ c ∈ X, P c := ⟨_, filter_subset _ _, h.1 x hx, fun _ hc => (mem_filter.1 hc).2⟩

/-! ## Counting calls under an invariant -/
def asks : Act S → Bool | .oracle _ => true | _ => false
section
variable {Q' β : Type} {R' : Q' → Type} {o : Q → Bool} {o' : Q' → Bool}
theorem calls_bind {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {a b : ℕ} (hp : p.Calls o a) (hP : Leaves P p)
    (hf : ∀ x, P x → (f x).Calls o b) : (p >>= f).Calls o (a + b) := by
  induction p generalizing a with
  | ret x => exact (hf x hP).mono (Nat.le_add_left _ _)
  | draw p k ih => exact fun y => ih y (hp y) (hP y)
  | ask x k ih => exact ⟨hp.1.trans (Nat.le_add_right _ _), fun y => (ih y (hp.2 y) (hP y)).mono (by have := hp.1; omega)⟩
theorem calls_serve {o₁ o₂ : Q → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} {k₁ k₂ : ℕ}
    (hh : ∀ x s, I s → (h x s).Calls o' (k₁ * (o₁ x).toNat + k₂ * (o₂ x).toNat) ∧ Leaves (fun r => I r.2) (h x s))
    {p : Prog Q R α} {m₁ m₂ : ℕ} (h₁ : p.Calls o₁ m₁) (h₂ : p.Calls o₂ m₂) {s : σ} (hs : I s) :
    (p.serve h s).Calls o' (k₁ * m₁ + k₂ * m₂) := by
  induction p generalizing s m₁ m₂ with
  | ret x => trivial
  | draw p k ih => exact fun y => ih y (h₁ y) (h₂ y) hs
  | ask x k ih =>
    refine (calls_bind (hh x s hs).1 (hh x s hs).2 fun r hr => ih r.1 (h₁.2 _) (h₂.2 _) hr).mono (le_of_eq ?_)
    conv_rhs => rw [← Nat.add_sub_cancel' h₁.1, ← Nat.add_sub_cancel' h₂.1]
    ring
end
theorem guard_calls {o : Move S → Bool} {pub past} {p : Prog (Move S) Move.Reply α} {m : ℕ} (hp : p.Calls o m) (u : Mail S) :
    (p.serve (K.guard s pub past) u).Calls o m := by
  refine one_mul m ▸ Prog.Calls.serve (k := 1) (fun x u => ?_) hp u
  rw [one_mul]
  cases x with
  | step i run x => simp only [Coordinator.guard]; split_ifs; exacts [(Prog.Calls.call _).map, (Prog.Calls.call _).map, trivial]
  | _ => exact (Prog.Calls.call _).map
theorem oracles_asks {p : Prog Q R α} {c : ℕ} (hp : p.Calls (fun _ => true) c) :
    (p.via fun x => call (R := Act.Reply) (Act.oracle (S := S) x)).Calls asks c :=
  one_mul c ▸ Prog.Calls.via (k := 1) (fun _ => Prog.Calls.call_one _) hp
theorem obey_calls {i : τ.Id} {p : Prog (Q ⊕ S.Ask) (Two R S.Ans) α} {c : ℕ} (hp : p.Calls (fun _ => true) c) :
    (obey i p).Calls Move.isOracle c ∧ (obey i p).Calls Move.isStep 0 := by
  induction p generalizing c with
  | ret a => exact ⟨trivial, trivial⟩
  | draw p k ih => exact ⟨fun b => (ih b (hp b)).1, fun b => (ih b (hp b)).2⟩
  | ask x k ih =>
    cases x with
    | inl x => exact ⟨⟨hp.1, fun y => (ih y (hp.2 y)).1⟩, le_rfl, fun y => (ih y (hp.2 y)).2⟩
    | inr x =>
      simp only [obey]
      refine ⟨⟨Nat.zero_le _, fun y => ?_⟩, le_rfl, fun y => ?_⟩ <;> cases y
      exacts [trivial, (ih _ (hp.2 _)).1.mono (by simp [Move.isOracle]), trivial, (ih _ (hp.2 _)).2]
/-- Obedient cheaters make one step or the calls of one step for each card of their list. -/
theorem obedient_calls {c : ℕ} (hc : ∀ i run x k st, (S.step i run x k st).Calls (fun _ => true) c) (pub ask) (l : List τ.Card) (y) :
    (l.foldlM (obeyAt (S := S) pub ask) y).Calls Move.isStep l.length ∧ (l.foldlM (obeyAt pub ask) y).Calls Move.isOracle (c * l.length) := by
  induction l generalizing y with
  | nil => exact ⟨trivial, trivial⟩
  | cons d l ih =>
    have one : (obeyAt pub ask y d).Calls Move.isStep 1 ∧ (obeyAt pub ask y d).Calls Move.isOracle c := by
      unfold obeyAt
      split_ifs
      · dsimp only
        split
        · exact ⟨(Prog.Calls.call_one _).map, (Prog.Calls.call_zero rfl _).map⟩
        · exact ⟨Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (obey_calls (hc ..)).2 (b := 0) (fun _ => trivial) (by omega),
            Prog.Calls.sample_bind fun _ => Prog.Calls.bind_le (obey_calls (hc ..)).1 (b := 0) (fun _ => trivial) le_rfl⟩
      · exact ⟨trivial, trivial⟩
    rw [List.foldlM_cons, List.length_cons]
    exact ⟨Prog.Calls.bind_le one.1 (fun y => (ih y).1) (by omega),
      Prog.Calls.bind_le one.2 (fun y => (ih y).2) (by rw [Nat.mul_add]; omega)⟩
/-- The counts of a life beside obedient cheaters, for sessions of `L` rounds and `h` oracle calls among `N` cards. -/
theorem life_calls [Fintype τ.Card] {c L h : ℕ} (hc : ∀ i run x k st, (S.step i run x k st).Calls (fun _ => true) c)
    (hL : ∀ pub s t m, (K.lead pub s t m).Calls Act.isRound L ∧ (K.lead pub s t m).Calls asks h)
    (name next pub n m b u l) : let p := K.life (obedient name next) pub n m b u l
    p.Calls Move.isStep (n * (Fintype.card τ.Card * L)) ∧ p.Calls Move.isOracle (n * (c * Fintype.card τ.Card * L + h)) := by
  induction n generalizing m b u l with
  | zero => exact ⟨trivial, trivial⟩
  | succ n ih =>
    have host : ∀ (o : Move S → Bool) (k₁ k₂ : ℕ), (∀ x, (o (.oracle x)).toNat ≤ k₂) → (∀ w x, o (.ideal w x) = false) →
        (∀ pub ask (l : List τ.Card) y, l.length ≤ Fintype.card τ.Card → (l.foldlM (obeyAt (S := S) pub ask) y).Calls o k₁) →
        ∀ t (b' : τ.Pub × (τ.Id → Option S.State)), ((K.lead pub name t m).serve (K.host (obedient name next) pub t l) ((b'.1, b'.2, t.parties.toList), u, [])).Calls o
          (k₁ * L + k₂ * h) := by
      intro o k₁ k₂ h₁ h₂ h₃ t b'
      refine calls_serve (I := fun z => z.1.2.2.length ≤ Fintype.card τ.Card) (fun x z hz => ?_) (hL ..).1 (hL ..).2
        (by simpa using card_le_univ _)
      cases x with
      | oracle x => exact ⟨((Prog.Calls.call _).mono (by simpa [Act.isRound, asks] using h₁ x)).map, leaves_map _ _ (leaves_all _ fun _ => hz)⟩
      | net x =>
        simp only [Coordinator.host]
        split_ifs
        exacts [⟨(Prog.Calls.call_zero (h₂ ..) _).map, leaves_map _ _ (leaves_all _ fun _ => hz)⟩, ⟨trivial, hz⟩]
      | round ask =>
        refine ⟨Prog.Calls.bind_le (guard_calls (Prog.Calls.map (h₃ _ _ _ _ hz)) _) (b := 0) (fun _ => trivial) (by simp [Act.isRound]),
          leaves_bind _ _ (leaves_mono _ (leaves_served _ _ (P := fun y => y.2.2.2.length ≤ Fintype.card τ.Card)
            (leaves_map _ _ (leaves_all _ fun _ => hz)) _) fun _ h => h)⟩
    have e : K.life (obedient name next) pub (n + 1) m b u l = (K.lead pub name (next b.1 l) m).serve
        (K.host (obedient name next) pub (next b.1 l) l) ((b.1, b.2.1, (next b.1 l).parties.toList), u, []) >>= fun y =>
          K.life (obedient name next) pub n y.1.2 y.2.1 y.2.2.1 (⟨next b.1 l, y.2.2.2, y.1.1⟩ :: l) := rfl
    rw [e]
    constructor
    · refine Prog.Calls.bind_le (host Move.isStep (Fintype.card τ.Card) 0 (fun _ => le_rfl) (fun _ _ => rfl)
        (fun _ _ l y hl => (obedient_calls hc _ _ l y).1.mono hl) _ (b.1, b.2.1)) (fun _ => (ih ..).1) (le_of_eq (by ring))
    · refine Prog.Calls.bind_le (host Move.isOracle (c * Fintype.card τ.Card) 1 (fun _ => le_rfl) (fun _ _ => rfl)
        (fun _ _ l y hl => (obedient_calls hc _ _ l y).2.mono (Nat.mul_le_mul_left _ hl)) _ (b.1, b.2.1)) (fun _ => (ih ..).2)
        (le_of_eq (by ring))
end Common.Threshold.Rounds.Sigs
