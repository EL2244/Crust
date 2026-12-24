import RimeCapped.Proof.Front.Mid
/-! # Means over the front's code, run on the core and the hash -/
noncomputable section
namespace RimeCapped.Mid
open Classical Finset Function Common Row
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β γ δ : Type}

abbrev Hashes := Tab fun _ : Bytes => Out
abbrev hashHost : (y : Bytes) → Hashes → PMF (Out × Hashes) := ro fun _ : Bytes => unif Out
abbrev World (D : Draws ρ) := Front.State D × Core.State ρ × Hashes
def Table.cells (T : Table D) : (c : Cell ρ) → Option (c.Ans D) := fun c => T (cell c)
def Table.hashes (T : Table D) : Hashes := fun y => T (.inl y)
/-- The states of front and core with the two parts of the table T. -/
def world (T : Table D) (f : Front.State D) (c : Core.State ρ) : World D := ({ f with table := T.cells }, c, T.hashes)
section
variable [DecidableEq (Spot ρ)]
theorem cells_cell (T : Table D) (c : Cell ρ) (v : Option (c.Ans D)) : Table.cells (update T (cell c) v) = update T.cells c v := by
  funext c'
  by_cases e : c' = c
  · subst e; simp [Table.cells]
  · rw [update_of_ne e]; exact update_of_ne (by simpa using e) _ _
theorem hashes_cell (T : Table D) (c : Cell ρ) (v : Option (c.Ans D)) : Table.hashes (update T (cell c) v) = T.hashes :=
  funext fun _ => update_of_ne (by simp) _ _
theorem cells_hash (T : Table D) (y : Bytes) (v : Option Out) : Table.cells (update T (.inl y) v) = T.cells :=
  funext fun _ => update_of_ne (by simp) _ _
theorem hashes_hash [DecidableEq Bytes] (T : Table D) (y : Bytes) (v : Option Out) : Table.hashes (update T (.inl y) v) = update T.hashes y v := by
  funext y'
  by_cases e : y' = y
  · subst e; simp [Table.hashes]
  · rw [update_of_ne e]; exact update_of_ne (by simpa using e) _ _
end

/-! ## Means over code on one table -/
theorem mean_run_pure (v : α) (T : Table D) (F : α × Table D → ℝ≥0∞) : mean (run (pure v) T) F = F (v, T) := mean_pure _ _
theorem mean_run_bind (d : Code D α) (k : α → Code D β) (T : Table D) (F : β × Table D → ℝ≥0∞) :
    mean (run (d >>= k) T) F = mean (run d T) fun r => mean (run (k r.1) r.2) F := mean_lawWith_seq _ _ _ _ _
theorem mean_run_map (g : α → β) (d : Code D α) (T : Table D) (F : β × Table D → ℝ≥0∞) :
    mean (run (g <$> d) T) F = mean (run d T) fun r => F (g r.1, r.2) := mean_lawWith_map _ _ _ _ _
theorem mean_run_sample (p : PMF α) (T : Table D) (F : α × Table D → ℝ≥0∞) :
    mean (run (sample p) T) F = mean p fun v => F (v, T) := mean_lawWith_sample _ _ _ _
theorem mean_each_succ {n : ℕ} (p : Fin (n + 1) → PMF α) (g : (Fin (n + 1) → α) → ℝ≥0∞) :
    mean (each (n + 1) p) g = mean (p 0) fun v => mean (each n fun j => p j.succ) fun w => g (Fin.cons v w) := by
  simp only [each_succ, mean_bind', mean_pure']
theorem mean_run_samples {n : ℕ} (p : Fin n → PMF α) (T : Table D) (F : (Fin n → α) × Table D → ℝ≥0∞) :
    mean (run (each n fun j => sample (p j)) T) F = mean (each n p) fun v => F (v, T) := by
  induction n with
  | zero => simp only [each_zero, mean_run_pure, mean_pure']
  | succ n ih => simp only [each_succ, mean_run_bind, mean_run_sample, ih, mean_run_pure, mean_bind', mean_pure']
/-- Code that calls H alone reads and writes that part of the table. -/
theorem mean_run_via (d : P α) (T : Table D) (Ψ : α → ((c : Cell ρ) → Option (c.Ans D)) → Hashes → ℝ≥0∞) :
    mean (run (d.via (Code.hash D)) T) (fun r => Ψ r.1 r.2.cells r.2.hashes) =
      mean (lawWith hashHost d T.hashes) fun r => Ψ r.1 T.cells r.2 := by
  induction d using Prog.induction_do generalizing T with
  | hp v => simp only [via_pure, mean_run_pure, mean_lawWith_pure]
  | hs β l k ih => simp only [via_bind, via_sample, mean_run_bind, mean_run_sample, mean_lawWith_sample_seq, ih]
  | hc y k ih =>
    simp only [via_bind, via_call, mean_run_bind, mean_lawWith_call_seq, ih]
    rw [run, Code.hash, lawWith_call]
    rcases e : T (.inl y) with _ | o
    · rw [ro_none _ e, hashHost, ro_none _ (show T.hashes y = none from e), mean_map, mean_map]
      simp only [cells_hash]; congr! 4; exact @hashes_hash _ _ (fun _ _ => propDecidable _) (fun _ _ => propDecidable _) _ _ _
    · rw [ro_some _ e, hashHost, ro_some _ (show T.hashes y = some o from e), mean_pure, mean_pure]

/-! ## Means over the front's code -/
variable (A : Mat) (x : Pair)
abbrev coreHost (D : Draws ρ) := under hashHost (Core.answer D.laws A x)
/-- The mean of Φ at the end of the code c, from the states s. -/
def after (c : Front.Code D β) (s : World D) (Φ : β → World D → ℝ≥0∞) : ℝ≥0∞ :=
  mean (lawWith (coreHost A x D) (c.run s.1) s.2) fun r => Φ r.1.1 (r.1.2, r.2)
variable {A x} (s : World D) (Φ : β → World D → ℝ≥0∞)
theorem after_pure (v : β) : after A x (pure v) s Φ = Φ v s := mean_pure _ _
theorem after_bind (c : Front.Code D α) (k : α → Front.Code D β) :
    after A x (c >>= k) s Φ = after A x c s fun v s' => after A x (k v) s' Φ := mean_lawWith_seq _ _ _ _ _
theorem after_map (g : α → β) (c : Front.Code D α) : after A x (g <$> c) s Φ = after A x c s fun v s' => Φ (g v) s' := by
  rw [← bind_pure_comp, after_bind]; simp only [after_pure]
theorem after_discard (c : Front.Code D α) (Φ : Unit → World D → ℝ≥0∞) :
    after A x (discard c) s Φ = after A x c s fun _ s' => Φ () s' := after_map s Φ (fun _ => ()) c
theorem after_get (Φ : Front.State D → World D → ℝ≥0∞) : after A x get s Φ = Φ s.1 s := mean_pure _ _
theorem after_modify (g : Front.State D → Front.State D) (Φ : Unit → World D → ℝ≥0∞) :
    after A x (modify g) s Φ = Φ () (g s.1, s.2) := mean_pure _ _
theorem after_draw (p : PMF β) : after A x (Front.draw D p) s Φ = mean p fun v => Φ v s := by
  rw [after, Front.draw, st_lift, mean_lawWith_map, mean_lawWith_sample]
theorem after_core (c : Core.Call ρ) (Φ : c.Reply → World D → ℝ≥0∞) : after A x (Front.core D c) s Φ =
    mean (lawWith hashHost (Core.answer D.laws A x c s.2.1) s.2.2) fun r => Φ r.1.1 (s.1, r.1.2, r.2) := by
  rw [after, Front.core, st_lift, mean_lawWith_map, lawWith_call, coreHost, under, mean_map]
theorem after_mono (c : Front.Code D β) {Φ Φ' : β → World D → ℝ≥0∞} (h : ∀ v s, Φ v s ≤ Φ' v s) : after A x c s Φ ≤ after A x c s Φ' :=
  mean_mono _ fun _ _ => h _ _
theorem after_write [DecidableEq (Spot ρ)] (T : Table D) (f : Front.State D) (c : Core.State ρ) (z : Cell ρ) (v : z.Ans D) (Φ : Unit → World D → ℝ≥0∞) :
    after A x (Front.write D z v) (world T f c) Φ = Φ () (world (update T (cell z) (some v)) f c) := by
  rw [Front.write, after_modify, world, world, cells_cell, hashes_cell]
/-! Steps that may fail. -/
section
variable (Φ : Option β → World D → ℝ≥0∞)
theorem after_opure (v : β) : after A x (pure v : OptionT (Front.Code D) β).run s Φ = Φ (some v) s := mean_pure _ _
theorem after_fail : after A x (failure : OptionT (Front.Code D) β).run s Φ = Φ none s := mean_pure _ _
theorem after_obind (c : OptionT (Front.Code D) α) (k : α → OptionT (Front.Code D) β) : after A x (c >>= k).run s Φ =
    after A x c.run s fun o s' => o.elim (Φ none s') fun v => after A x (k v).run s' Φ := by
  rw [OptionT.run_bind, Option.elimM, after_bind]
  congr 1; funext o s'; cases o <;> simp only [Option.elim, after_pure]
theorem after_need (o : Option β) : after A x (need o : OptionT (Front.Code D) β).run s Φ = Φ o s := mean_pure _ _
theorem after_test (p : Prop) (Φ : Option Unit → World D → ℝ≥0∞) :
    after A x (test p : OptionT (Front.Code D) Unit).run s Φ = if p then Φ (some ()) s else Φ none s := by
  rw [test, after_need]; split <;> rfl
theorem after_lift (c : Front.Code D β) :
    after A x (liftM c : OptionT (Front.Code D) β).run s Φ = after A x c s fun v s' => Φ (some v) s' := by
  show after A x (c >>= fun v => pure (some v)) s Φ = _
  simp only [after_bind, after_pure]
theorem after_fresh (p : PMF β) : after A x (Front.fresh D p).run s Φ = mean p fun v => Φ (some v) s :=
  (after_lift s Φ (Front.draw D p)).trans (after_draw _ _ _)
theorem after_oget (Φ : Option (Front.State D) → World D → ℝ≥0∞) :
    after A x (get : OptionT (Front.Code D) (Front.State D)).run s Φ = Φ (some s.1) s := mean_pure _ _
theorem after_omodify (g : Front.State D → Front.State D) (Φ : Option Unit → World D → ℝ≥0∞) :
    after A x (modify g : OptionT (Front.Code D) Unit).run s Φ = Φ (some ()) (g s.1, s.2) := mean_pure _ _
theorem after_odiscard (c : OptionT (Front.Code D) α) (Φ : Option Unit → World D → ℝ≥0∞) :
    after A x (discard c).run s Φ = after A x c.run s fun o s' => Φ (o.map fun _ => ()) s' := by
  show after A x ((fun _ => ()) <$> c).run s Φ = _
  rw [← bind_pure_comp, after_obind]
  congr 1; funext o s'; cases o <;> simp only [Option.elim, Option.map, after_opure]
end

/-! ## Code of the front that only reads the hashes -/
variable (A x)
def Mirrors (c : Front.Code D α) (d : Code D α) : Prop :=
  ∀ T f s Φ, after A x c (world T f s) Φ = mean (run d T) fun r => Φ r.1 (world r.2 f s)
variable {A x}
namespace Mirrors
theorem pure (v : α) : Mirrors (D := D) A x (pure v) (pure v) := fun _ _ _ _ => by rw [after_pure, mean_run_pure]
theorem bind {c : Front.Code D α} {d : Code D α} {k : α → Front.Code D β} {k' : α → Code D β} (h : Mirrors A x c d)
    (h' : ∀ v, Mirrors A x (k v) (k' v)) : Mirrors A x (c >>= k) (d >>= k') := fun T f s Φ => by
  rw [after_bind, h, mean_run_bind]; exact congrArg _ (funext fun r => h' _ _ _ _ _)
theorem hash (y : Bytes) : Mirrors A x (Front.core D (.hash y)) (Code.hash D y) := fun T f s Φ => by
  have := mean_run_via (call y) T fun v t h => Φ v ({ f with table := t }, s, h)
  rw [via_call] at this
  rw [after_core]; exact (mean_lawWith_map _ _ _ _ _).trans this.symm
theorem look (z : Cell ρ) : Mirrors A x (Front.look D z) (Code.ask D z) := fun T f s Φ => by
  rw [Front.look, after_bind, after_get, run, Code.ask, lawWith_call]
  rcases e : T (cell z) with _ | v
  · rw [ro_none _ e, mean_map, show (world T f s).1.table z = none from e]
    simp only [Option.elim, after_bind, after_draw, @after_write _ _ _ _ (fun _ _ => propDecidable _), after_pure]; rfl
  · rw [ro_some _ e, mean_pure, show (world T f s).1.table z = some v from e]; exact after_pure _ _ _
theorem obind {c : OptionT (Front.Code D) α} {d : Step D α} {k : α → OptionT (Front.Code D) β} {k' : α → Step D β}
    (h : Mirrors A x c.run d.run) (h' : ∀ v, Mirrors A x (k v).run (k' v).run) : Mirrors A x (c >>= k).run (d >>= k').run := by
  rw [OptionT.run_bind, OptionT.run_bind, Option.elimM, Option.elimM]
  exact h.bind fun o => by cases o; exacts [pure _, h' _]
theorem lift {c : Front.Code D α} {d : Code D α} (h : Mirrors A x c d) :
    Mirrors A x (liftM c : OptionT (Front.Code D) α).run (liftM d : Step D α).run := h.bind fun _ => pure _
theorem oeach {n : ℕ} {c : Fin n → OptionT (Front.Code D) α} {d : Fin n → Step D α} (h : ∀ j, Mirrors A x (c j).run (d j).run) :
    Mirrors A x (each n c).run (each n d).run := by
  induction n with
  | zero => exact pure _
  | succ n ih => exact (h 0).obind fun _ => (ih fun j => h j.succ).obind fun _ => pure _
theorem lows (g : Dig) (list : Fin ρ.T → Dig × Dig) (sds : Fin ρ.T → Seed) : Mirrors A x
    (each _ fun l => do let x ← Front.look D (.low g l (sds l)); test (x.1 = (list l).1); need x.2 : OptionT (Front.Code D) _).run
    (lows D g list sds).run := oeach fun _ => (look _).lift.obind fun _ => obind (pure _) fun _ => pure _
theorem highs (g : Dig) (list : Fin ρ.T → Dig × Dig) (sds : Fin ρ.T → Seed) : Mirrors A x
    (each _ fun l => do let x ← Front.look D (.high g l (sds l)); test (x.1 = (list l).2); need x.2 : OptionT (Front.Code D) _).run
    (highs' D g list sds).run := oeach fun _ => (look _).lift.obind fun _ => obind (pure _) fun _ => pure _
theorem digest (k : PK) (msg : Bytes) : Mirrors A x (digest (fun y => Front.core D (.hash y)) k msg) (digest (Code.hash D) k msg) :=
  (hash _).bind fun _ => (hash _).bind fun _ => pure _
end Mirrors

/-! ## Loops that change the core's state -/
/-- The state after the changes of a loop. -/
def folds {σ : Type} : (n : ℕ) → (Fin n → σ → σ) → σ → σ
  | 0, _, s => s
  | n + 1, g, s => folds n (fun j => g j.succ) (g 0 s)
theorem folds_inv {σ : Type} {n : ℕ} {g : Fin n → σ → σ} (I : ℕ → σ → Prop) (h : ∀ (j : Fin n) s, I j s → I (j + 1) (g j s)) {s : σ}
    (hs : I 0 s) : I n (folds n g s) := by
  induction n generalizing I s with
  | zero => exact hs
  | succ n ih => exact ih (fun m => I (m + 1)) (fun j s => h j.succ s) (h 0 s hs)
theorem after_each {n : ℕ} (c : Fin n → Front.Code D β) (d : Fin n → Code D γ) (out : Fin n → γ → β)
    (g : Fin n → γ → Core.State ρ → Core.State ρ) (I : ℕ → Core.State ρ → Prop) (f : Front.State D)
    (step : ∀ (j : Fin n) s, I j s → ∀ T Φ, after A x (c j) (world T f s) Φ = mean (run (d j) T) fun r => Φ (out j r.1) (world r.2 f (g j r.1 s)))
    (keep : ∀ (j : Fin n) s v, I j s → I (j + 1) (g j v s)) {s : Core.State ρ} (hs : I 0 s) (T : Table D)
    (Φ : (Fin n → β) → World D → ℝ≥0∞) : after A x (each n c) (world T f s) Φ =
      mean (run (each n d) T) fun r => Φ (fun j => out j (r.1 j)) (world r.2 f (folds n (fun j => g j (r.1 j)) s)) := by
  induction n generalizing I s T with
  | zero => rw [each_zero, each_zero, after_pure, mean_run_pure]; exact congrArg (Φ · _) (Subsingleton.elim _ _)
  | succ n ih =>
    rw [each_succ, each_succ, after_bind, step 0 s hs, mean_run_bind]
    refine congrArg _ (funext fun r => ?_)
    rw [after_bind, mean_run_bind, ih _ (fun j => d j.succ) (fun j => out j.succ) (fun j => g j.succ) (fun m => I (m + 1))
      (fun j => step j.succ) (fun j => keep j.succ) (keep 0 s r.1 hs)]
    refine congrArg _ (funext fun r' => ?_)
    rw [after_pure, mean_run_pure]
    refine congrArg₂ Φ (funext fun j => ?_) rfl
    exact Fin.cases rfl (fun _ => rfl) j
/-- A loop whose pass j writes the attempt with the number b + j. -/
theorem folds_attempts {n b : ℕ} {g : Fin n → Core.State ρ → Core.State ρ} {new : Fin n → Option (Core.Attempt ρ)} (I : ℕ → Core.State ρ → Prop)
    (keep : ∀ (j : Fin n) s, I j s → I (j + 1) (g j s)) (h : ∀ (j : Fin n) s, I j s → (g j s).attempts = update s.attempts (b + j) (new j))
    {s : Core.State ρ} (hs : I 0 s) : (∀ j : Fin n, (folds n g s).attempts (b + j) = new j) ∧
      ∀ m, m < b ∨ b + n ≤ m → (folds n g s).attempts m = s.attempts m := by
  have := folds_inv (g := g) (fun k s' => I k s' ∧ (∀ j : Fin n, j.val < k → s'.attempts (b + j) = new j) ∧
    ∀ m, m < b ∨ b + n ≤ m → s'.attempts m = s.attempts m) (fun j s' ⟨i1, i2, i3⟩ => ⟨keep j s' i1, fun j' l => ?_, fun m l => ?_⟩)
    ⟨hs, fun _ l => absurd l (Nat.not_lt_zero _), fun _ _ => rfl⟩
  · exact ⟨fun j => this.2.1 j j.2, this.2.2⟩
  · rw [h j s' i1]
    by_cases e : j' = j
    · rw [e, update_self]
    · have : j'.val ≠ j.val := Fin.val_ne_of_ne e
      rw [update_of_ne (by omega), i2 j' (by omega)]
  · have := j.2; rw [h j s' i1, update_of_ne (by omega), i3 m l]
end RimeCapped.Mid
