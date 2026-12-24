import RimeCapped.Proof.Front.LinkRel
/-! # Refine, in the middle game and in the front with the core -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β : Type}

theorem mean_each_both {n : ℕ} (p : Fin n → PMF α) (q : Fin n → PMF β) (g : (Fin n → α × β) → ℝ≥0∞) :
    mean (each n fun j => (p j).bind fun r => (q j).map (r, ·)) g = mean (each n p) fun r => mean (each n q) fun v => g fun j => (r j, v j) := by
  induction n with
  | zero => simp only [each_zero, mean_pure']; exact congrArg g (Subsingleton.elim _ _)
  | succ n ih =>
    simp only [mean_each_succ, mean_bind, mean_map, ih]
    refine congrArg _ (funext fun r => ?_)
    rw [mean_comm]
    refine congrArg _ (funext fun rs => congrArg _ (funext fun v => congrArg _ (funext fun vs => congrArg g (funext fun j => ?_))))
    exact Fin.cases rfl (fun _ => rfl) j

/-- The core's stage of an attempt after Refine. -/
def stageOf (e : Option (Fin ρ.J)) (r : Option (Fin ρ.J × Places ρ.m × Vec 6 ℤ)) : Core.Stage ρ :=
  r.elim (e.elim .drawn fun _ => .dropped) fun r => .kept r.1 r.2.1 r.2.2
/-- One pass of the front's loop. -/
theorem refine_one (a : Rho × Mat) (x : Pair) (f : Front.State D) (s : Core.State ρ) (T : Table D) (m ℓ : ℕ) (base : ρ.Low) (keys : ρ.Keys) (y : Pair)
    (e : Option (Fin ρ.J)) (hs : s.attempts m = some ⟨ℓ, some base, keys, y, .drawn⟩) (Φ : Option ρ.Fine → World D → ℝ≥0∞) :
    after a.2 x (OptionT.run do test (← Front.core D (.refine m (← need e))); Front.fresh D (unif ρ.Fine) : Front.Code D _) (world T f s) Φ =
      mean (outcome (D := D) a y base keys e) fun r => mean (unif ρ.Fine) fun v => Φ (r.map fun _ => v)
        (world T f { s with attempts := update s.attempts m (some ⟨ℓ, some base, keys, y, stageOf e r⟩) }) := by
  simp only [after_obind, after_need]
  rcases e with _ | e
  · simp only [Option.elim_none, outcome, mean_pure', mean_const, Option.map_none, stageOf, ← hs, update_eq_self]
  simp only [Option.elim_some, after_lift, after_core, after_obind, after_test, after_fresh, outcome]
  refine (after_core _ (.refine m e) _).trans ?_
  show mean (lawWith hashHost (Core.answer D.laws a.2 x (.refine m e) s) T.hashes) _ = _
  simp only [Core.answer, hs, idx]
  rcases places a.2 (low (index (image a.2 y)) + base) keys e with _ | I
  · simp only [Option.elim_none, mean_lawWith_pure, mean_pure', Bool.false_eq_true, if_false, Option.map_none, mean_const]; rfl
  simp only [Option.elim_some, mean_lawWith_map, mean_lawWith_sample, mean_map']
  refine congrArg _ (funext fun r => ?_)
  rcases r with _ | r
  · simp only [Option.isSome_none, Bool.false_eq_true, if_false, Option.elim_none, Option.map_none, mean_const]; rfl
  · simp only [Option.isSome_some, if_true, Option.elim_some, Option.map_some]; rfl

variable {t : St ρ} {f : Front.State D} {c : Core.State ρ}
theorem refine_sim (hn : 1 ≤ ρ.ns) (i : Fin ρ.T) (a : Rho × Mat) (x : Pair) (L : Tied t f c) (T : Table D) (h : ℕ) (sds : Fin ρ.T → Seed)
    (es : Fin ρ.K → Option (Fin ρ.J)) :
    Sim a.2 x (Mid.answer D i a x (.refine h sds es) (t, T)) (Front.answer D i a (.refine h sds es)) (world T f c) Moved := by
  refine take_sim hn L T h 2 _ _ (fun k sh g hk hs hst hg => ?_) fun k hk hs => ?_
  swap
  · have m := L.recs h k hk
    rcases e : f.sessions.getD h none with _ | sh <;> rw [e] at m hs <;> cases hl : t.log k <;> rw [hl] at m <;> try rfl
    · exact m.elim
    · exact absurd m.1 (hs sh rfl)
  have m := L.recs h k hk
  rw [hs] at m
  cases hl : t.log k <;> rw [hl] at m <;> try first | exact m.elim | exact absurd (m.1.symm.trans hst) (by decide)
  rename_i u sent others keys
  obtain ⟨-, ⟨s1, s2, s3, s4, s5⟩, hseeds, hatt⟩ := m
  intro F Φ hF
  simp only [hg, Option.elim_some, refine, mean_bind', after_obind, s4, Mirrors.lows g u.list sds T f c]
  refine mean_mono _ fun l _ => ?_
  rcases l with ⟨_ | lows, T'⟩
  · simp only [Option.elim_none, mean_pure']; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  simp only [Option.elim_some, after_test, hseeds]
  by_cases q : others.map (fun o l => (o l).1) = some sds
  swap
  · have : (others.filter fun o => (fun l => (o l).1) = sds) = none := by
      rcases others with _ | o
      · rfl
      · simpa [Option.filter] using q
    simp only [this, q, if_false, Option.elim_none, mean_pure']; exact hF _ _ _ (.inl ⟨rfl, rfl, rfl⟩)
  obtain ⟨o, rfl, ho⟩ := Option.map_eq_some_iff.1 q
  have hf : ((some o).filter fun o => (fun l => (o l).1) = sds) = some o := by simp [Option.filter, ho]
  let base : Fin ρ.K → ρ.Low := fun j => low (u.S j) - low (sent j) - ∑ l, (o l).2 j
  let new : Fin ρ.K → Option (Fin ρ.J × Places ρ.m × Vec 6 ℤ) → Option (Core.Attempt ρ) := fun j r =>
    some ⟨u.first + j % ρ.ns, some (base j), keys j, u.y j, stageOf (es j) r⟩
  let I : ℕ → Core.State ρ → Prop := fun m s => (s.key = c.key ∧ s.books = c.books ∧ s.aimed = c.aimed ∧ s.flagged = c.flagged) ∧
    ∀ j : Fin ρ.K, m ≤ j → s.attempts (sh.start + j) = some ⟨u.first + j % ρ.ns, some (base j), keys j, u.y j, .drawn⟩
  have keep (j : Fin ρ.K) (s : Core.State ρ) (w : Option (Core.Attempt ρ)) (hI : I j s) :
      I (j + 1) { s with attempts := update s.attempts (sh.start + j) w } :=
    ⟨hI.1, fun j' l => (update_of_ne (by omega) _ _).trans (hI.2 j' (by omega))⟩
  have start : I 0 c := ⟨⟨rfl, rfl, rfl, rfl⟩, fun j _ => hatt j⟩
  simp only [hf, q, if_true, Option.elim_some, after_obind, after_lift, after_opure, mean_bind', mean_pure']
  rw [after_each _ (fun j => sample ((outcome (D := D) a (u.y j) (base j) (keys j) (es j)).bind fun r => (unif ρ.Fine).map (r, ·)))
    (fun _ r => r.1.map fun _ => r.2) (fun j r s => { s with attempts := update s.attempts (sh.start + j) (new j r.1) }) I f
    (fun j s hI T Φ => by rw [refine_one a x f s T _ _ _ _ _ _ (hI.2 j le_rfl), mean_run_sample, mean_bind]; simp only [mean_map]; rfl)
    (fun j s r => keep j s _) start, mean_run_samples, mean_each_both, ← unif_pi]
  refine mean_mono _ fun r _ => mean_mono _ fun v _ => hF _ _ _ (.inr ⟨_, _, _, _, rfl, rfl, rfl, ?_⟩)
  have e1 := folds_inv (g := fun j s => { s with attempts := update s.attempts (sh.start + j) (new j (r j)) }) I (fun j s => keep j s _) start
  have e2 := folds_attempts (g := fun j s => { s with attempts := update s.attempts (sh.start + j) (new j (r j)) }) (b := sh.start)
    (new := fun j => new j (r j)) I (fun j s => keep j s _) (fun _ _ _ => rfl) start
  obtain ⟨⟨k1, k2, k3, k4⟩, -⟩ := e1
  refine L.set hn hk (L.far_own hs hst.ge) ⟨rfl, rfl, rfl, rfl, rfl⟩ k1 (k2.trans L.books) ⟨le_rfl, le_rfl, fun _ _ m => m⟩ L.next
    (k3 ▸ L.aimed) (k4 ▸ L.flagged) e2.2 ⟨rfl, ⟨s1, s2, s3, rfl, s5⟩, rfl, fun j => ⟨_, _, _, e2.1 j, ?_⟩⟩ ?_
  · rcases e : r j with _ | ⟨e', I', r'⟩
    · refine .inl ⟨by simp [refined, e], by simp [e], ?_⟩
      cases es j <;> simp [stageOf]
    · exact .inr ⟨e', I', r', by simp [refined, e], by simp [refined, e], rfl⟩
  · rintro _ ⟨⟩
    exact ⟨fun _ => L.room h sh hs hst.ge, fun _ => rfl⟩
end RimeCapped.Mid
