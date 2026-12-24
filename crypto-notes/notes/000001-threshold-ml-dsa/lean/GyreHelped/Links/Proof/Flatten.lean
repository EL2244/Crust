import GyreHelped.Links.Proof.Steps
/-! # The game on ideal links as one program on all tables -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open scoped ENNReal

section General
variable {A I C α τ : Type} {RA : A → Type} {VI : I → Type} {VC : C → Type}
  (νI : (i : I) → PMF (VI i)) (νC : (c : C) → PMF (VC c))
/-- Two random oracles side by side. -/
def both : (x : I ⊕ C) → Tab VI × Tab VC → PMF (Two VI VC x × Tab VI × Tab VC)
  | .inl i, u => (ro νI i u.1).map fun r => (r.1, r.2, u.2)
  | .inr c, u => (ro νC c u.2).map fun r => (r.1, u.1, r.2)
/-- A table on two families as two tables. -/
def halves (T : Tab (Two VI VC)) : Tab VI × Tab VC := (fun i => T (.inl i), fun c => T (.inr c))
theorem ro_both (ν : (x : I ⊕ C) → PMF (Two VI VC x)) (h₁ : ∀ i, ν (.inl i) = νI i) (h₂ : ∀ c, ν (.inr c) = νC c)
    (x : I ⊕ C) (T : Tab (Two VI VC)) : (ro ν x T).map (fun r => (r.1, halves r.2)) = both νI νC x (halves T) := by
  rcases x with i | c
  · cases h : T (.inl i) with
    | some v => rw [ro_some ν h, both, ro_some νI (T := (halves T).1) h, PMF.pure_map, PMF.pure_map]
    | none =>
      rw [ro_none ν h, both, ro_none νI (T := (halves T).1) h, PMF.map_comp, PMF.map_comp, h₁]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun c => ?_)))
      · by_cases e : j = i
        · subst e; simp [halves]
        · simp [halves, e]
      · simp [halves]
  · cases h : T (.inr c) with
    | some v => rw [ro_some ν h, both, ro_some νC (T := (halves T).2) h, PMF.pure_map, PMF.pure_map]
    | none =>
      rw [ro_none ν h, both, ro_none νC (T := (halves T).2) h, PMF.map_comp, PMF.map_comp, h₂]
      refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (Prod.ext (funext fun j => ?_) (funext fun d => ?_)))
      · simp [halves]
      · by_cases e : d = c
        · subst e; simp [halves]
        · simp [halves, e]
/-- The host `k` for the first family of calls, with the second passed on, on both tables. -/
def jointly (k : (a : A) → τ → Prog C VC (RA a × τ)) : (x : A ⊕ I) → τ → Prog (I ⊕ C) (Two VI VC) (Two RA VI x × τ)
  | .inl a, t => (k a t).via fun c => call (R := Two VI VC) (.inr c)
  | .inr i, t => (·, t) <$> call (R := Two VI VC) (.inl i)
theorem both_right {β : Type} (d : Prog C VC β) (u : Tab VI × Tab VC) :
    lawWith (both νI νC) (d.via fun c => call (R := Two VI VC) (.inr c)) u =
      (lawWith (ro νC) d u.2).map fun r => (r.1, u.1, r.2) := by
  rw [lawWith_via]
  simp only [lawWith_call]
  exact (lawWith_abs (h := ro νC) (fun T => (u.1, T)) (h' := fun c u => both νI νC (.inr c) u) (fun _ _ => rfl) d u.2).symm
/-- Private oracles under a host on random oracles are one program on both. -/
theorem aside_flat (ν : (x : I ⊕ C) → PMF (Two VI VC x)) (h₁ : ∀ i, ν (.inl i) = νI i) (h₂ : ∀ c, ν (.inr c) = νC c)
    (k : (a : A) → τ → Prog C VC (RA a × τ)) (c : Prog (A ⊕ I) (Two RA VI) α) (t : τ) (φ : α × τ → ℝ≥0∞) :
    mean (lazy νC ((aside νI c).serve k t) fun _ => none) φ = mean (lazy ν (c.serve (jointly k) t) fun _ => none) φ := by
  rw [lazy_eq_lawWith, lazy_eq_lawWith, mean_map, mean_map]
  have e := lawWith_abs halves (ro_both νI νC ν h₁ h₂) (c.serve (jointly k) t) fun _ => none
  have e' : mean (lawWith (ro ν) (c.serve (jointly k) t) fun _ => none) (fun r => φ r.1) =
      mean (lawWith (both νI νC) (c.serve (jointly k) t) (fun _ => none, fun _ => none)) fun r => φ r.1 := by
    rw [show ((fun _ => none, fun _ => none) : Tab VI × Tab VC) = halves fun _ => none from rfl, ← e, mean_map]
  refine Eq.trans ?_ e'.symm
  show mean (lawWith (ro νC) _ (fun _ => none : Tab VC)) (fun r => φ r.1) = _
  rw [mean_lawWith_serve, aside, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve]
  have := lawWith_abs (h := under (under (ro νC) k) (keeps νI)) (fun u : Tab VI × τ × Tab VC => (u.2.1, u.1, u.2.2))
    (h' := under (both νI νC) (jointly k)) (fun x u => ?_) c (fun _ => none, t, fun _ => none)
  · rw [← this, mean_map]
  · rcases x with a | i
    · simp only [under, keeps, jointly, lawWith_map, lawWith_call, both_right, PMF.map_comp]; rfl
    · simp only [under, keeps, jointly, lawWith_map, lawWith_call, both, PMF.map_comp]
      cases h : u.1 i with
      | some v => simp only [ro_some νI h, lawWith_pure, PMF.pure_map]; rfl
      | none => simp only [ro_none νI h, lawWith_map, lawWith_sample, PMF.map_comp]; rfl
end General

/-- The verifier on a fixed hash returns one verdict, whatever calls surround it. -/
theorem accepts_fixed {Q : Type} {R : Q → Type} (H : Bytes → Out) (pk : (Rho × Mat) × Vec 6 Fq) (m : Bytes) (σ : Sig) :
    accepts (fun x => (pure (H x) : Prog Q R Out)) 55 (PK.of pk.1 pk.2) m σ = pure (Accepted H pk m σ) := by
  obtain ⟨b, hb⟩ : ∃ b : Prop, accepts (fun x => (pure (H x) : Prog Empty Nil Out)) 55 (PK.of pk.1 pk.2) m σ = pure b := by
    simp only [accepts, verify, recompute, digest, pure_bind]; exact ⟨_, rfl⟩
  have e := congrArg (fun c : Prog Empty Nil Prop => c.via (Q' := Q) (R' := R) fun x => x.elim) hb
  simp only [via_accepts', via_pure] at e
  rw [e, Accepted, hb, Env.Pr, Env.law_pure]
  refine congrArg _ (propext ?_)
  by_cases h : b
  · simp [eq_true h]
  · simp [eq_false h]

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key}
theorem wired_jointly {S : ℕ} (z : Seeds p L κ S) (x : Call p L κ) (b : (net p L).Book κ) :
    (wired x).serve (jointly (Net.ideal z)) b = host₂ z x b := by
  rcases x with x | x | x
  · exact serve_call ..
  · exact serve_call ..
  · rfl
theorem flattens : Flattens := fun p L sl κ cap H E 𝒜 count n _ _ _ _ _ _ _ _ => by
  show Net.chance _ _ = _
  unfold Net.chance Env.Pr
  rw [Env.law_sample_seq, ← mean_ind_true, mean_bind]
  refine congrArg _ (mean_congr _ fun z _ => ?_)
  have : ((game cap.n H E sl count n 𝒜 fun a => (z.keys (none, a)).1).serve (Net.ideal z) .empty >>= fun y =>
      pure (y.1 ∨ y.2.Clash)) = (fun y => Wins H E count n y.1.1 y.1.2 ∨ y.2.Clash) <$>
        (aside In.law ((served cap.n H E sl 𝒜 (Seeds.keys₀ z)).via wired)).serve (Net.ideal z) .empty := by
    simp only [game, accepts_fixed, pure_bind, serve_seq, serve_pure, bind_assoc, ← bind_pure_comp]
    rfl
  rw [this, Env.law_map, mean_map, Env.law_random,
    aside_flat In.law Net.Cell.law Own.law (fun _ => rfl) (fun _ => rfl), serve_via]
  simp only [wired_jointly]
  rfl
end GyreHelped.Links
