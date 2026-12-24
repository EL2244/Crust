import RimeCapped.Levers.Proof.Any.Front.LinkTake
import RimeCapped.Levers.Proof.Front.LinkRefine
/-! # Any T of N: Refine, in the middle game and in the front with the core -/
noncomputable section
namespace RimeCapped.Levers.Any.Middle
open Classical Finset Function Common Levers.Row
open scoped ENNReal
open RimeCapped.Mid (folds folds_inv mean_each_succ mean_each_both)
variable {G : Sharing} {D : Draws G} {α β : Type} {key : Key G}

/-- In a loop, the draws may come after all calls. -/
theorem mean_each_late {n : ℕ} (d : Fin n → Code D α) (p : Fin n → α → PMF β) (T : Table D) (F : (Fin n → α × β) × Table D → ℝ≥0∞) :
    mean (run (each n fun j => d j >>= fun x => (x, ·) <$> sample (p j x)) T) F =
      mean (run (each n d) T) fun r => mean (each n fun j => p j (r.1 j)) fun v => F (fun j => (r.1 j, v j), r.2) := by
  induction n generalizing T with
  | zero => simp only [each_zero, mean_run_pure, mean_pure']; exact congrArg (fun x => F (x, T)) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, each_succ (f := d)]
    simp only [mean_run_bind, mean_run_map, mean_run_sample, mean_run_pure, ih, mean_each_succ]
    refine congrArg _ (funext fun x => (mean_comm _ _ _).trans (congrArg _ (funext fun r => ?_)))
    refine congrArg _ (funext fun v => congrArg _ (funext fun w => congrArg (fun y => F (y, r.2)) (funext fun j => ?_)))
    exact Fin.cases rfl (fun _ => rfl) j

namespace Refining
abbrev Result (G : Sharing) := Option (Vec 6 Fq × G.ρ.Places × Vec 6 ℤ)
/-- The core's call on a drawn attempt w, whose offset and set are c. -/
theorem core_refine (a : Rho × Mat) (f : Front.State D) (s : Core.State G) (T : Table D) (n : Name G) (how : Fin G.ρ.J ⊕ G.ρ.Places)
    {w : Core.Attempt G Pair} (hs : s.log.attempts n = some w) (hw : w.stage = .drawn) (c : Option (Vec 6 Fq × G.ρ.Places))
    (tag : Option (Fin G.ρ.J)) (hc : s.log.choose w how = some (c.map fun c => (tag, c.2)))
    (Φ : Option G.ρ.Fine → World D → ℝ≥0∞) :
    (after a.2 key (Front.core D (.refine n how)) (world T f s) fun v s' => after a.2 key (test (v = true) : OptionT (Front.Code D) _).run s'
      fun o s' => o.elim (Φ none s') fun _ => after a.2 key (Front.fresh D (unif G.ρ.Fine)).run s' Φ) =
      mean (outcome (D := D) a w.val c) fun r => mean (unif G.ρ.Fine) fun v => Φ (r.map fun _ => v) (world T f { s with log := s.log.put n { w with
        stage := if r.isSome then .kept else .dropped, kept := r.map fun r => ⟨tag, r.2.1, r.2.2⟩ } }) := by
  simp only [Option.elim_some, Option.elim_none, after_test, after_fresh]
  refine (after_core _ (.refine n how) _).trans ?_
  show mean (lawWith _ (Core.answer D.laws a.2 key (.refine n how) s) T.hashes) _ = _
  simp only [Core.answer, hs, Option.filter_some, hw, decide_true, if_true, Option.elim_some, hc, outcome]
  rcases c with _ | ⟨e, I⟩
  · simp only [Option.map_none, Option.elim_none, pure_bind, mean_lawWith_pure, mean_pure', Option.isSome_none, Bool.false_eq_true, if_false,
      mean_const]; rfl
  simp only [Option.map_some, Option.elim_some, bind_map_left, mean_lawWith_sample_seq, mean_lawWith_pure, mean_map']
  refine congrArg _ (funext fun r => ?_)
  rcases r with _ | r
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.map_none, mean_const]; rfl
  · simp only [Option.isSome_some, if_true, Option.map_some]; rfl

variable (a : Rho × Mat) (ν : Names G) (t : St G) (u : Rec G) (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J))
  (lows : Fin G.ρ.T → LowPads G.ρ) (j : Fin G.ρ.K)
/-- The offset and the set of one attempt. -/
def setOf : Code D (Option (Vec 6 Fq × G.ρ.Places)) := (t.joined u.vw).elim ((es j).elim (pure none) fun e =>
    (fun keys => offer (G.ρ.offsets u.pk u.file) (low (u.sums j) - ∑ m, lows m j) keys e) <$> Code.ask D (.order u.vw sds j))
  fun J => pure ((es j).bind (offer J.os (J.x j) (J.keys j)))
theorem sets_eq : sets (D := D) t u sds es lows = each G.ρ.K (setOf t u sds es lows) := by
  unfold sets setOf
  cases t.joined u.vw
  · rfl
  · exact (each_pure _).symm
/-- The attempt after Refine, for the set c and the outcome r. -/
def after' (c : Option (Vec 6 Fq × G.ρ.Places)) (r : Result G) : Core.Attempt G Pair :=
  { attempt t ν u j .drawn with
    stage := if r.isSome then .kept else if (es j).isSome ∧ ((t.joined u.vw).isSome ∨ c.isSome) then .dropped else .drawn
    kept := r.map fun r => ⟨(t.joined u.vw).bind fun _ => es j, r.2.1, r.2.2⟩ }
/-- One pass of the front's loop. -/
def pass (D : Draws G) (sh : Front.Shadow G) : Front.Code D (Option G.ρ.Fine) := OptionT.run do
  let e ← need (es j)
  let how ← if sh.seeds.isSome then pure (.inl e) else
    (Sum.inr ·.2) <$> need (offer (G.ρ.offsets sh.pk sh.file) (low (sh.sums j) - ∑ m, lows m j) (← Front.look D (.order sh.vw sds j)) e)
  test (← Front.core D (.refine (sh.i, sh.start + j) how)); Front.fresh D (unif G.ρ.Fine)
variable {ν t u}
theorem after_pass (p : u.passed = 2) (hk : u.kept j = none) (f : Front.State D) (s : Core.State G)
    (hs : s.log.attempts (ν.of u j) = some (attempt t ν u j .drawn))
    (ht : ∀ J ∈ t.joined u.vw, Teamed t ν u.vw J j (s.log.teams (ν.team u.vw j))) (T : Table D) (Φ : Option G.ρ.Fine → World D → ℝ≥0∞) :
    after a.2 key (pass sds es lows j D (shadow t ν u)) (world T f s) Φ =
      mean (run (setOf t u sds es lows j >>= fun c => (c, ·) <$> sample ((outcome (D := D) a (u.y j) c).bind fun r => (unif G.ρ.Fine).map (r, ·))) T)
        fun r => Φ (r.1.2.1.map fun _ => r.1.2.2) (world r.2 f { s with log := s.log.put (ν.of u j) (after' ν t u es j r.1.1 r.1.2.1) }) := by
  have idle (T : Table D) (q : ¬ ((es j).isSome ∧ (t.joined u.vw).isSome)) : Φ none (world T f s) =
      mean (outcome (D := D) a (u.y j) none) fun r => mean (unif G.ρ.Fine) fun v => Φ (r.map fun _ => v)
        (world T f { s with log := s.log.put (ν.of u j) (after' ν t u es j none r) }) := by
    have : after' ν t u es j none none = attempt t ν u j .drawn := by simp [after', attempt, hk, q]
    simp only [outcome, Option.elim_none, mean_pure', Option.map_none, mean_const, this, Core.Record.put, ← hs, update_eq_self]
  simp only [mean_run_bind, mean_run_map, mean_run_sample, mean_bind, mean_map, pass, setOf, after_obind, after_need]
  rcases he : es j with _ | e
  · have := idle T (by simp [he])
    cases t.joined u.vw <;> exact this.trans (mean_run_pure none T fun r => mean (outcome (D := D) a (u.y j) r.1) fun r' => mean (unif G.ρ.Fine)
      fun v => Φ (r'.map fun _ => v) (world r.2 f { s with log := s.log.put (ν.of u j) (after' ν t u es j r.1 r') })).symm
  rcases hj : t.joined u.vw with _ | J
  · have e1 : (shadow t ν u).seeds.isSome = false := by simp [shadow, hj]
    simp only [Option.elim_some, Option.elim_none, e1, Bool.false_eq_true, if_false, after_obind, after_lift, mean_run_map]
    rw [Mirrors.look]
    refine congrArg _ (funext fun r => ?_)
    show after a.2 key ((Sum.inr ·.2) <$> need (offer (G.ρ.offsets u.pk u.file) (low (u.sums j) - ∑ m, lows m j) r.1 e) : OptionT (Front.Code D) _).run _ _ = _
    rcases offer (G.ρ.offsets u.pk u.file) (low (u.sums j) - ∑ m, lows m j) r.1 e with _ | ⟨o, I⟩
    · exact (after_need _ _ none).trans (idle r.2 (by simp [hj]))
    refine (after_need _ _ (some (Sum.inr I))).trans ((core_refine a f s r.2 _ (.inr I) hs rfl (some (o, I)) none
      (by simp [Core.Record.choose, attempt, hj]) Φ).trans ?_)
    simp only [after', he, hj, Option.map_some, Option.isSome_some, or_true, and_self, if_true, Option.map_none]; rfl
  · have e1 : (shadow t ν u).seeds.isSome = true := by simp [shadow, hj, p]
    obtain ⟨num, aim, val, a1, -⟩ := ht J hj
    simp only [Option.elim_some, e1, if_true, after_obind, after_lift, after_opure, mean_run_pure, Option.bind_some]
    refine (core_refine a f s T _ (.inl e) hs rfl (offer J.os (J.x j) (J.keys j) e) (some e)
      (by simp [Core.Record.choose, attempt, hj, a1, Function.comp_def]) Φ).trans ?_
    simp only [after', he, hj, Option.map_some, Option.isSome_some, true_or, and_self, if_true]; rfl
end Refining

variable {ν : Names G} {t : St G} {f : Front.State D} {c : Core.State G}
open Refining in
theorem refine_sim (_hn : 1 ≤ G.ρ.ns) (_hK : G.ρ.ns ≤ G.ρ.K) (a : Rho × Mat) (L : Tied key ν t f c) (s : t.Fine) (T : Table D) (h : ℕ)
    (sds : Fin G.ρ.T → Seed) (es : Fin G.ρ.K → Option (Fin G.ρ.J)) :
    Sim a.2 key (answer D a key (.refine h sds es) (t, T)) (Front.answer D a (.refine h sds es)) (world T f c) (Moved key) := by
  refine take_sim L s.2 T h 2 _ _ fun u g hu _ p _ F Φ hF => ?_
  have mu := List.mem_of_getElem? hu
  obtain ⟨S, -, hS, -⟩ := (s.2.well u mu).listed p.ge
  show _ ≤ after a.2 key (do
    let S ← need u.S
    let lows ← each _ fun m => do let x ← Front.look D (.low g (S.at m) (sds m)); test (x.1 = (u.list m).1); need x.2
    test (∀ x ∈ (shadow t ν u).seeds, x = sds)
    let kept ← (each _ fun j => pass sds es lows j D (shadow t ν u) : Front.Code D _)
    pure (kept, { shadow t ν u with passed := 3, lows := lows, kept := kept, last := ← Front.look D (.view2 u.vw sds es) }) :
      OptionT (Front.Code D) _).run _ Φ
  simp only [refine, hS, Option.elim_some, mean_bind', after_obind, after_need, Mirrors.lows g S u.list sds T f c]
  refine mean_mono _ fun l _ => ?_
  rcases l with ⟨_ | lows, T'⟩
  · simp only [Option.elim_none, mean_pure']; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  have q : (∀ x ∈ (shadow t ν u).seeds, x = sds) ↔ ∀ J ∈ t.joined u.vw, J.seeds = sds := by
    cases hj : t.joined u.vw <;> simp [shadow, p, hj]
  simp only [Option.elim_some, after_test, q]
  split_ifs
  swap; · simp only [Option.elim_none, mean_pure']; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  have old (j : Fin G.ρ.K) : c.log.attempts (ν.of u j) = some (attempt t ν u j .drawn) :=
    let ⟨_, g1, g2⟩ := L.attempts u mu p.ge j; g1.1 p ▸ g2
  let I : ℕ → Core.State G → Prop := fun m s => (s.key = c.key ∧ s.books = c.books ∧ s.log.teams = c.log.teams ∧ s.log.aimed = c.log.aimed ∧
    s.log.flagged = c.log.flagged) ∧ ∀ j : Fin G.ρ.K, m ≤ j → s.log.attempts (ν.of u j) = some (attempt t ν u j .drawn)
  have keep (j : Fin G.ρ.K) (s : Core.State G) (w : Core.Attempt G Pair) (hI : I j s) : I (j + 1) { s with log := s.log.put (ν.of u j) w } :=
    ⟨hI.1, fun j' l => (update_of_ne ((ν.of_inj u).ne fun e => by subst e; omega) _ _).trans (hI.2 j' (by omega))⟩
  have start : I 0 c := ⟨⟨rfl, rfl, rfl, rfl, rfl⟩, fun j _ => old j⟩
  simp only [Option.elim_some, after_obind, after_lift, after_opure, mean_bind', mean_pure']
  rw [after_each _ (fun j => setOf t u sds es lows j >>= fun c => (c, ·) <$> sample ((outcome (D := D) a (u.y j) c).bind fun r =>
      (unif G.ρ.Fine).map (r, ·))) (fun _ r => r.2.1.map fun _ => r.2.2)
    (fun j r s => { s with log := s.log.put (ν.of u j) (after' ν t u es j r.1 r.2.1) }) I f
    (fun j s hI T Φ => after_pass a sds es lows j p (L.early u mu (by omega) j) f s (hI.2 j le_rfl)
      (fun J hJ => hI.1.2.2.1 ▸ L.teams _ J hJ j) T Φ) (fun j s r => keep j s _) start, mean_each_late, sets_eq]
  refine mean_mono _ fun z _ => ?_
  rw [mean_each_both, ← unif_pi]
  refine mean_mono _ fun r _ => mean_mono _ fun v _ => ?_
  rw [Mirrors.look]
  refine mean_mono _ fun w _ => hF _ _ _ (.inr ⟨_, _, rfl, .inr ⟨_, ν, f, _, rfl, rfl, ?_⟩⟩)
  let step (j : Fin G.ρ.K) (s : Core.State G) : Core.State G := { s with log := s.log.put (ν.of u j) (after' ν t u es j (z.1 j) (r j)) }
  obtain ⟨⟨k1, k2, k3, k4, k5⟩, -⟩ := folds_inv (g := step) I (fun j s => keep j s _) start
  obtain ⟨e1, e2⟩ := folds_at (fun s : Core.State G => s.log.attempts) (ν.of_inj u) (g := step)
    (new := fun j => some (after' ν t u es j (z.1 j) (r j))) I (fun j s => keep j s _) (fun _ _ _ => rfl) start
  have n : u.Then (u.refined sds es lows r v w.1) := ⟨rfl, rfl, fun _ => ⟨by simp [Rec.refined], rfl, rfl, rfl⟩, by omega, by omega⟩
  have no : ¬ 4 ≤ (u.refined sds es lows r v w.1).passed := by simp [Rec.refined]
  refine L.set s.2.shape hu rfl n rfl rfl (fun _ _ => rfl) rfl (fun _ => ⟨.inl ⟨p.ge, rfl⟩, L.room u mu p.ge⟩) (absurd · no) (fun _ => le_rfl)
    (fun _ _ _ _ _ => .rfl) (fun m z => e2 m (z (by simp [Rec.refined]))) k3 (fun _ j => ⟨(after' ν t u es j (z.1 j) (r j)).stage, ?_, (e1 j).trans ?_⟩)
    (by simp [Rec.refined]) L.key₁ (k1.trans L.key₂) L.gid (k2.trans L.books) L.given L.next (k4 ▸ L.aimed) (k5 ▸ L.flagged) ?_
    (L.owed.put s.2.shape hu rfl n rfl rfl rfl) (L.listed.put s.2.shape hu rfl (fun _ => id) fun z => absurd (by omega) no)
    (L.tags.put s.2.shape hu rfl n (absurd · no) rfl)
  · refine ⟨by simp [Rec.refined], fun _ => ?_, by simp [Rec.refined], by simp [Rec.refined]⟩
    cases hr : r j <;> simp [Rec.refined, after', hr]
    tauto
  · cases hr : r j <;> simp [Rec.refined, after', attempt, hr, St.put, Names.team]
  · refine congrArg (f.sessions.set h) ?_
    simp only [shadow, Rec.refined, p, St.put, Option.map_map, Front.Shadow.mk.injEq, true_and, and_true]
    refine ⟨by simp, by simp, funext fun j => ?_⟩
    cases r j <;> simp
end RimeCapped.Levers.Any.Middle
