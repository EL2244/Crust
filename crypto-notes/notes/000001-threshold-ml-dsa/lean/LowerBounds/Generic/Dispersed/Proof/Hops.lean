import LowerBounds.Generic.Dispersed.Proof.HopsCache
import LowerBounds.Generic.Dispersed.Proof.ManyKeys
/-! # Games G4 and G5 of proofs/generic-dispersed.md -/
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common LowerBounds.Exact
open scoped ENNReal
namespace Wrap
variable {S : Signer} {F : Type} [Field F] [Fintype F] (ω : Wrap S F) (A : ω.Opener)

/-- The host below the run after G4: fresh coins, a table for `w`, and real tokens. -/
def half (k : S.Γ.PK × S.Γ.SK) (ks : Fin ω.N → Key F) :
    (x : ω.Low) → Tab (fun _ : Bytes => Key F) → PMF (x.Ans × Tab fun _ : Bytes => Key F)
  | .sign msg, T => (law (S.Γ.sign k.2 msg)).map (·, T)
  | .cell (.wrap mu), T => ro (fun _ => unif (Key F)) mu T
  | .cell (.token i x), T => PMF.pure (ω.token (ks i) x, T)
  | .cell (.helper ..), T | .block _, T => PMF.pure (0, T)
/-- The host below the run in G5: one table of cells. -/
def full (k : S.Γ.PK × S.Γ.SK) (ks : Fin ω.N → Key F) :
    (x : ω.Low) → Tab (fun _ : ω.Cell => Key F) → PMF (x.Ans × Tab fun _ : ω.Cell => Key F)
  | .sign msg, T => (law (S.Γ.sign k.2 msg)).map (·, T)
  | .block _, T => PMF.pure (0, T)
  | .cell (.token i x), T =>
    if i ∈ A.corrupt then PMF.pure (ω.token (ks i) x, T) else ro (fun _ => unif (Key F)) (Cell.token i x) T
  | .cell c, T => ro (fun _ => unif (Key F)) c T
def halfMean (k : S.Γ.PK × S.Γ.SK) (eta : Key F) (ks : Fin ω.N → Key F) : ℝ≥0∞ :=
  mean (lawWith (ω.half k ks) (ω.judged A k.1 eta ks) fun _ => none) fun r => ind r.1
def fullMean (k : S.Γ.PK × S.Γ.SK) (eta : Key F) (ks : Fin ω.N → Key F) : ℝ≥0∞ :=
  mean (lawWith (ω.full A k ks) (ω.judged A k.1 eta ks) fun _ => none) fun r => ind r.1

theorem master_real : Env.closed.Pr (do let key ← sample (unif (Key F)); (ω.toMaster A).via fun x => pure (ω.master key x)) =
    Env.closed.Pr (ω.game A) := by
  rw [pr_closed, pr_closed, game]
  simp only [toMaster, via_bind, via_via, via_each, via_call, via_sample, each_pure, pure_bind, mean_lawWith_seq,
    mean_lawWith_sample, lawWith_empty, mean_map]
  rw [lawWith_nil, mean_map, mean_comm]
  refine congrArg _ (congrArg _ (funext fun k => congrArg _ (funext fun key => congrArg _ (funext fun eta => ?_))))
  refine Eq.trans ?_ (ω.opened_eq A k key eta).symm
  refine congrArg (fun g => mean (lawWith nil (Prog.via g _) ()) _) (funext fun x => ?_)
  rcases x with msg | x | (mu | ⟨i, x⟩ | ⟨B, e⟩) <;> simp [realLow, sigAt]

theorem master_ideal (hS : S.Hedged) : (Env.random fun _ => unif (Key F)).Pr (ω.toMaster A) =
    (mean (law S.Γ.keygen) fun k => mean (unif (Key F)) fun eta => mean (unif (Fin ω.N → Key F)) (ω.halfMean A k eta)).toReal := by
  rw [pr_random, toMaster, mean_lawWith_seq, lawWith_empty, mean_map]
  refine congrArg _ (mean_congr _ fun k hk => ?_)
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun eta => ?_)
  rw [mean_lawWith_seq]
  refine each_fresh (fun i => Use.key eta i) (fun i j h => by injection h) _ (fun _ => rfl) _ _ fun ks T hT => ?_
  rw [lawWith_via, halfMean]
  refine ω.judged_match _ _ A k.1 eta ks (fun K T₁ T₂ => (∀ mu, T₁ (.wrap mu) = T₂ mu) ∧ ∀ mu, ¬ K mu → T₁ (.rnd mu) = none)
    (fun K c T₁ T₂ h => ?_) (fun K msg T₁ T₂ h hK => ?_) ⟨fun _ => hT _ (by simp), fun _ _ => hT _ (by simp)⟩
  · rcases c with mu | x
    · simp only [lift, lawWith_call, half]
      refine Match.ro (unif _) (o := T₂ mu) (g₁ := put T₁ (.wrap mu)) h (fun v => ⟨fun m => ?_, fun m hm => ?_⟩)
        (by rw [ro_elim, h.1]) (ro_elim _ _ _)
      · by_cases e : m = mu
        · subst e; rw [put_self, put_self]
        · rw [put_ne _ (by simpa using e), put_ne _ e, h.1]
      · rw [put_ne _ (by simp), h.2 m hm]
    · simp only [lift, lawWith_call, half]
      exact Match.pure _ h
  · simp only [half, lawWith_map, lawWith_call, ro_elim, h.2 _ hK, Option.elim, hS k hk msg, PMF.map_comp]
    rw [← unif_map_equiv ω.coins, PMF.map_comp]
    refine Match.map (unif (Key F)) (fun c => S.signMu k.2 (ω.coins c) (S.rep k.1 msg)) (g₁ := put T₁ (.rnd (S.rep k.1 msg)))
      (g₂ := fun _ => T₂) fun c => ⟨fun m => ?_, fun m hm => ?_⟩
    · rw [put_ne _ (by simp), h.1]
    · rw [put_ne _ (by simpa using fun e => hm (.inr e)), h.2 m fun e => hm (.inl e)]

theorem tokens_real :
    Env.closed.Pr (do
      let ks ← sample (unif (Fin ω.N → Key F))
      (ω.withTokens A ks).via fun x : Fin ω.N × Bytes × Finset (Fin ω.N) => pure (ω.token (ks x.1) x.2)) =
    (mean (unif (Fin ω.N → Key F)) fun ks => mean (law S.Γ.keygen) fun k => mean (unif (Key F)) fun eta =>
      ω.halfMean A k eta ks).toReal := by
  rw [pr_closed, mean_lawWith_sample_seq]
  refine congrArg _ (congrArg _ (funext fun ks => ?_))
  rw [lawWith_via, withTokens, mean_lawWith_seq, lawWith_empty, mean_map]
  refine congrArg _ (funext fun k => ?_)
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun eta => ?_)
  rw [mean_aside, lawWith_via, halfMean]
  refine ω.judged_match _ _ A k.1 eta ks (fun _ u T => u.1 = T) (fun K c u T h => ?_) (fun K msg u T h _ => ?_) rfl
  · subst h
    rcases c with mu | x
    · simp only [lift, lawWith_call, half]
      exact Match.ro (unif _) (o := u.1 mu) (s₁ := u) (s₂ := u.1) rfl (fun _ => rfl) rfl (ro_elim _ _ _)
    · simp only [lift, lawWith_call, half, side, lawWith_pure, PMF.pure_map]
      exact Match.pure _ rfl
  · simp only [half, lawWith_empty]
    exact Match.map _ id fun _ => h

theorem tokens_mixed : Env.closed.Pr (mixed ω.token A.corrupt (ω.withTokens A) ω.N) =
    (mean (unif (Fin ω.N → Key F)) fun ks => mean (law S.Γ.keygen) fun k => mean (unif (Key F)) fun eta =>
      ω.fullMean A k eta ks).toReal := by
  rw [pr_mixed]
  refine congrArg _ (congrArg _ (funext fun ks => ?_))
  rw [mixedMean, withTokens, mean_lawWith_seq, lawWith_empty, mean_map]
  refine congrArg _ (funext fun k => ?_)
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun eta => ?_)
  rw [mean_aside, lawWith_via, fullMean]
  refine ω.judged_match _ _ A k.1 eta ks (fun _ u T => (∀ mu, u.1 mu = T (.wrap mu)) ∧ ∀ i x, u.2 (i, x) = T (.token i x))
    (fun K c u T h => ?_) (fun K msg u T h _ => ?_) ⟨fun _ => rfl, fun _ _ => rfl⟩
  · rcases c with mu | ⟨i, x⟩
    · simp only [lift, lawWith_call, full]
      refine Match.ro (unif _) (o := u.1 mu) (g₁ := fun v => (put u.1 mu v, u.2)) (g₂ := put T (.wrap mu)) h
        (fun v => ⟨fun m => ?_, fun j y => ?_⟩) rfl (by rw [ro_elim, h.1])
      · by_cases e : m = mu
        · subst e; rw [put_self]; exact put_self ..
        · rw [put_ne _ (by simpa using e), ← h.1]; exact put_ne _ e _
      · rw [put_ne _ (by simp), ← h.2]
    · simp only [lift, lawWith_call, full, side, mixedHost, Fin.is_lt, and_true]
      by_cases hi : i ∈ A.corrupt
      · rw [if_pos hi, if_neg (not_not.2 hi), PMF.pure_map]
        exact Match.pure _ h
      · rw [if_neg hi, if_pos hi]
        refine Match.ro (unif _) (o := u.2 (i, x)) (g₁ := fun v => (u.1, put u.2 (i, x) v)) (g₂ := put T (.token i x)) h
          (fun v => ⟨fun m => ?_, fun j y => ?_⟩) ?_ (by rw [ro_elim, h.2])
        · rw [put_ne _ (by simp), ← h.1]
        · by_cases e : (j, y) = (i, x)
          · cases e; rw [put_self]; exact put_self ..
          · rw [put_ne _ (by simpa using e), ← h.2]; exact put_ne _ e _
        · rw [ro_elim]
          rcases u.2 (i, x) with _ | v
          exacts [PMF.map_comp _ _ _, PMF.pure_map _ _]
  · simp only [full, lawWith_empty]
    exact Match.map _ id fun _ => h

theorem last_eq : Env.closed.Pr (ω.last A) = (mean (law S.Γ.keygen) fun k => mean (unif (Key F)) fun eta =>
    mean (unif (Fin ω.N → Key F)) (ω.fullMean A k eta)).toReal := by
  rw [pr_closed, last, mean_lawWith_seq, lawWith_nil, mean_map]
  refine congrArg _ (congrArg _ (funext fun k => ?_))
  rw [mean_lawWith_seq, ideal, mean_lawWith_sample_seq]
  refine congrArg _ (funext fun eta => ?_)
  rw [mean_lawWith_sample_seq]
  refine congrArg _ (funext fun ks => ?_)
  rw [mean_aside, lawWith_via, fullMean, judged, mean_lawWith_seq]
  refine Match.run (Rel := fun u T => u.1 = T) (fun x u T h => ?_) _ rfl _ _ ?_
  · subst h
    rcases x with msg | x | (mu | ⟨i, x⟩ | ⟨B, e⟩)
    · simp only [full, lawWith_empty]
      exact Match.map _ id fun _ => rfl
    · exact Match.pure _ rfl
    · simp only [full, lawWith_call]
      exact Match.ro (unif _) (o := u.1 (.wrap mu)) (s₁ := u) (s₂ := u.1) rfl (fun _ => rfl) rfl (ro_elim _ _ _)
    · simp only [full]
      split_ifs
      · exact Match.pure _ rfl
      · rw [lawWith_call]
        exact Match.ro (unif _) (o := u.1 (.token i x)) (s₁ := u) (s₂ := u.1) rfl (fun _ => rfl) rfl (ro_elim _ _ _)
    · simp only [full, lawWith_call]
      exact Match.ro (unif _) (o := u.1 (.helper B e)) (s₁ := u) (s₂ := u.1) rfl (fun _ => rfl) rfl (ro_elim _ _ _)
  · rintro ⟨out, bk⟩ u T -
    simp only [mean_lawWith_seq, lawWith_empty, lawWith_unit, mean_map]
    rcases bk.kept (S.rep k.1 out.1) with _ | e
    · simp only [Option.elim, lawWith_call, full, mean_map, law_bind, mean_bind]
    · simp only [Option.elim, lawWith_pure, pure_bind, mean_pure]

omit [Field F] [Fintype F] in
theorem held_congr {α : Type} {C : Finset (Fin ω.N)} {s s' : Fin ω.N → α} (h : ∀ i ∈ C, s i = s' i) :
    ω.held C s = ω.held C s' := funext fun i => by unfold held; split_ifs with hi; exacts [by rw [h i hi], rfl]

/-- **G4 and G5.** -/
theorem hops_eq (hS : S.Hedged) : Env.closed.Pr (ω.game A) = Env.closed.Pr (ω.last A) + ω.hops A := by
  have many := manyKeys ω.token A.corrupt (ω.withTokens A) fun ks ks' h => by
    simp only [withTokens, judged, played, ω.held_congr h]
  rw [tokens_real, tokens_mixed] at many
  have swap : ∀ G : S.Γ.PK × S.Γ.SK → Key F → (Fin ω.N → Key F) → ℝ≥0∞,
      (mean (unif (Fin ω.N → Key F)) fun ks => mean (law S.Γ.keygen) fun k => mean (unif (Key F)) fun eta => G k eta ks) =
        mean (law S.Γ.keygen) fun k => mean (unif (Key F)) fun eta => mean (unif (Fin ω.N → Key F)) (G k eta) := fun G => by
    rw [mean_comm]; exact congrArg _ (funext fun k => mean_comm _ _ _)
  rw [swap, swap] at many
  rw [hops, keyed, master_real, master_ideal _ _ hS, last_eq, many]
  ring
theorem hops_le (hS : S.Hedged) : Env.closed.Pr (ω.game A) ≤ Env.closed.Pr (ω.last A) + ω.hops A := (ω.hops_eq A hS).le

end Wrap
end LowerBounds.Generic.Dispersed
