import RimeCapped.Levers.Proof.Front.Rules
/-! # Commit in the game and in the middle game -/
noncomputable section
namespace RimeCapped.Levers.Mid
open Classical Finset Function Common Levers.Row
open RimeCapped.Mid (each_map_law mean_every)
open scoped ENNReal
variable {ρ : Row} {D : Draws ρ} {α β γ : Type} {i : Fin ρ.T} {a : Rho × Mat} {x : Pair} {b N Q : ℕ} {t : St ρ} {ω : Hidden ρ}
  {T T' : Table D} {g : Dig}

/-- The reply and the pads p'' of a Commit with the nonces y, from its two streams. -/
def made (A : Mat) (y : Fin ρ.K → Pair) (lo : Dig × Option (LowPads ρ)) (hi : Dig × Option (HighPads ρ)) :
    Option ((Dig × Dig × (Fin ρ.K → ρ.Index)) × (Fin ρ.K → ρ.Fine)) :=
  lo.2.bind fun p => hi.2.map fun p' => ((lo.1, hi.1, fun j => idx A (y j) + pad (p j) (p' j).1), fun j => (p' j).2)
/-- The last three calls of Commit. -/
def streams (D : Draws ρ) (i : Fin ρ.T) (g tk : Dig) (f : Seed × Seed → Dig × Option (LowPads ρ) → Dig × Option (HighPads ρ) → α) : Code D α :=
  call (cell (.seeds tk)) >>= fun s : Seed × Seed => call (cell (.low g i s.1)) >>= fun lo => call (cell (.high g i s.2)) >>= fun hi =>
    pure (f s lo hi)
def result (A : Mat) (tk : Dig) (o : Option (Fin ρ.K → Pair)) (s : Seed × Seed) (lo : Dig × Option (LowPads ρ)) (hi : Dig × Option (HighPads ρ)) :
    Option ((Dig × Dig × (Fin ρ.K → ρ.Index)) × Committed ρ) :=
  o.bind fun y => (made A y lo hi).map fun v => (v.1, ⟨tk, s.1, s.2, v.1.1, v.1.2.1, v.2, y⟩)
theorem commit_run (A : Mat) : (Levers.commit D i A g).run = (sample (unif Seed) >>= fun fr => call (cell (.token g i fr)) >>= fun lb : Dig =>
    call (.inr (.inr lb)) >>= fun tk : Dig => each ρ.K (fun j => D.nonce A <$> Code.ask D (.draw tk 0 j)) >>= fun ys =>
      (every ys).elim (pure none) fun y => streams D i g tk (result A tk (some y)) : Code D _) := by
  simp only [Levers.commit, need, OptionT.run_bind, OptionT.run_monadLift, OptionT.run_mk, Option.elimM, bind_map_left, Option.elim_some,
    pure_bind, monadLift_self, streams]
  refine bind_congr fun fr => bind_congr fun lb => bind_congr fun tk => bind_congr fun ys => ?_
  rcases every ys with _ | y
  · rfl
  refine bind_congr fun s => bind_congr fun lo => bind_congr fun hi => ?_
  obtain ⟨cm, _ | p⟩ := lo
  · rfl
  obtain ⟨cm', _ | p'⟩ := hi <;> rfl

/-! ## The law of the middle game -/
/-- The state after Commit, for the reply r. -/
def entered (t : St ρ) (r : Option (Dig × Dig × (Fin ρ.K → ρ.Index))) : St ρ := r.elim
  { t.put t.count (.gone false false) with count := t.count + 1 } fun r =>
  { t.put t.count (.committed r.1 r.2.1 r.2.2) with count := t.count + 1, handles := t.handles ++ [t.count] }
/-- The reply, the state and the secrets after Commit, from all its draws. -/
def landed (A : Mat) (t : St ρ) (T' : Table D) (ω : Hidden ρ) (fr : Seed) (tk : Dig) (o : Option (Fin ρ.K → Pair)) (s : Seed × Seed)
    (lo : Dig × Option (LowPads ρ)) (hi : Dig × Option (HighPads ρ)) :
    (Option (Dig × Dig × (Fin ρ.K → ρ.Index)) × St ρ × Table D) × Hidden ρ :=
  let v := o.bind fun y => made A y lo hi
  ((v.map (·.1), entered t (v.map (·.1)), T'), update ω t.count ⟨fr, tk, s.1, s.2, o.getD 0, (v.map (·.2)).getD 0⟩)
def eagerCommit (D : Draws ρ) (A : Mat) (t : St ρ) (T' : Table D) (ω : Hidden ρ) :=
  (unif Seed).bind fun fr => (unif Dig).bind fun _ => (unif Dig).bind fun tk => (each ρ.K fun _ => D.coins).bind fun w =>
    (unif (Seed × Seed)).bind fun s => (padded D.short _).bind fun lo => (padded D.short' _).bind fun hi =>
      pure (landed A t T' ω fr tk (every fun j => D.nonce A (w j)) s lo hi)
theorem mean_streams (A : Mat) (y : Fin ρ.K → Pair) (Ψ : Option ((Dig × Dig × (Fin ρ.K → ρ.Index)) × (Fin ρ.K → ρ.Fine)) → ℝ≥0∞) :
    (mean (padded D.short (LowPads ρ)) fun lo => mean (padded D.short' (HighPads ρ)) fun hi => Ψ (made A y lo hi)) =
      mean D.short fun out => mean D.short' fun out' => mean (unif (Dig × Dig × (Fin ρ.K → ρ.Index))) fun r =>
        mean (unif (Fin ρ.K → ρ.Fine)) fun f => Ψ (if ¬ out ∧ ¬ out' then some (r, f) else none) := by
  simp only [padded, mean_bind', mean_pure', mean_unif_prod (α := Dig)]
  simp only [mean_comm (unif Dig) D.short, mean_comm (unif Dig) D.short', mean_comm (unif (LowPads ρ)) D.short',
    mean_comm (unif (LowPads ρ)) (unif Dig)]
  refine congrArg _ (funext fun out => congrArg _ (funext fun out' => congrArg _ (funext fun cm => congrArg _ (funext fun cm' => ?_))))
  cases out
  · cases out'
    · exact mean_pads y fun s p p' => Ψ (some ((cm, cm', s), fun j => (p' j).2))
    · simp [made]
  · simp [made]
theorem commit_law (hg : t.gid.isSome) (Φ : Option (Dig × Dig × (Fin ρ.K → ρ.Index)) × St ρ × Table D → Hidden ρ → ℝ≥0∞)
    (hΦ : ∀ r ω ω', Agree r.2.1 ω ω' → Φ r ω = Φ r ω') :
    mean (hidden D a.2 t.count) (fun ω => mean (eagerCommit D a.2 t T' ω) fun r => Φ r.1 r.2) =
      mean (answer D i a x .commit (t, T')) fun r => mean (hidden D a.2 r.2.1.count) (Φ r) := by
  have e : ∀ r, (entered t r).count = t.count + 1 := fun r => by cases r <;> rfl
  have R : mean (answer D i a x .commit (t, T')) (fun r => mean (hidden D a.2 r.2.1.count) (Φ r)) =
      mean (every <$> each ρ.K fun _ => D.nonce a.2 <$> D.coins) fun o => mean D.short fun out => mean D.short' fun out' =>
        mean (unif (Dig × Dig × (Fin ρ.K → ρ.Index))) fun r => mean (hidden D a.2 t.count) fun ω => mean (secret D a.2) fun σ =>
          let v := if o.isSome ∧ ¬ out ∧ ¬ out' then some r else none
          Φ (v, entered t v, T') (update ω t.count σ) := by
    simp only [answer, if_pos hg, commit, mean_map', mean_bind', mean_pure']
    refine congrArg _ (funext fun o => congrArg _ (funext fun out => congrArg _ (funext fun out' => congrArg _ (funext fun r => ?_))))
    split_ifs <;> simp only [hidden, mean_bind, mean_map] <;> rfl
  rw [R]
  simp only [mean_comm _ (hidden D a.2 t.count)]
  refine congrArg _ (funext fun ω => ?_)
  have L : mean (eagerCommit D a.2 t T' ω) (fun r => Φ r.1 r.2) = mean (unif Seed) fun fr => mean (unif Dig) fun tk =>
      mean (every <$> each ρ.K fun _ => D.nonce a.2 <$> D.coins) fun o => mean (each ρ.K fun _ => D.laws.nonce a.2) fun y =>
        mean (unif Seed) fun sd => mean (unif Seed) fun sd' => mean D.short fun out => mean D.short' fun out' =>
          mean (unif (Dig × Dig × (Fin ρ.K → ρ.Index))) fun r => mean (unif (Fin ρ.K → ρ.Fine)) fun f =>
            let v := if o.isSome ∧ ¬ out ∧ ¬ out' then some r else none
            Φ (v, entered t v, T') (update ω t.count ⟨fr, tk, sd, sd', y, f⟩) := by
    simp only [eagerCommit, mean_bind, mean_pure', mean_const]
    refine congrArg _ (funext fun fr => congrArg _ (funext fun tk => ?_))
    let g : Option (Fin ρ.K → Pair) → ℝ≥0∞ := fun o => mean (unif (Seed × Seed)) fun s => mean (padded D.short _) fun lo =>
      mean (padded D.short' _) fun hi => Φ (landed a.2 t T' ω fr tk o s lo hi).1 (landed a.2 t T' ω fr tk o s lo hi).2
    have : mean (each ρ.K fun _ => D.coins) (fun w => g (every fun j => D.nonce a.2 (w j))) =
        mean (every <$> each ρ.K fun _ => D.nonce a.2 <$> D.coins) g := by
      rw [each_map_law D.coins fun _ => D.nonce a.2, mean_map', mean_map']
    refine this.trans ((mean_every _ g).trans ?_)
    refine congrArg _ (funext fun o => congrArg _ (funext fun y => ?_))
    simp only [g, mean_unif_prod (α := Seed)]
    refine congrArg _ (funext fun sd => congrArg _ (funext fun sd' => ?_))
    have idle : ∀ y y' f f', Φ (none, entered t none, T') (update ω t.count ⟨fr, tk, sd, sd', y, f⟩) =
        Φ (none, entered t none, T') (update ω t.count ⟨fr, tk, sd, sd', y', f'⟩) := fun y y' f f' => hΦ _ _ _ fun k _ => by
      by_cases c : k = t.count
      · subst c; simp [entered, St.put, Rec.Same]
      · simp only [update_of_ne c]
        refine ⟨rfl, rfl, fun _ => rfl, fun _ => rfl, ?_⟩
        split <;> simp
    rcases o with _ | y₀
    · simp only [landed, Option.map_none, Option.bind_none, Option.isSome_none, Bool.false_eq_true, false_and, if_false, mean_const,
        idle _ y _ 0]
    · refine (mean_streams a.2 y fun v => Φ (v.map (·.1), entered t (v.map (·.1)), T')
        (update ω t.count ⟨fr, tk, sd, sd', y, (v.map (·.2)).getD 0⟩)).trans ?_
      refine congrArg _ (funext fun out => congrArg _ (funext fun out' => congrArg _ (funext fun r => congrArg _ (funext fun f => ?_))))
      simp only [Option.isSome_some, true_and]
      split_ifs
      · rfl
      · exact idle _ _ _ _
  rw [L]
  generalize (every <$> each ρ.K fun _ => D.nonce a.2 <$> D.coins) = O
  simp only [secret, mean_bind', mean_pure']
  generalize (each ρ.K fun _ => D.laws.nonce a.2) = Y
  generalize unif (Dig × Dig × (Fin ρ.K → ρ.Index)) = R'
  simp only [mean_comm Y (unif Seed), mean_comm _ O, mean_comm Y D.short, mean_comm Y D.short', mean_comm Y R',
    mean_comm (unif Seed) D.short, mean_comm (unif Seed) D.short', mean_comm (unif Seed) R',
    mean_comm (unif Dig) D.short, mean_comm (unif Dig) D.short', mean_comm (unif Dig) R']
end RimeCapped.Levers.Mid
