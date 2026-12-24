import GyreHelped.Links.Proof.Follow.Opening
/-! # From the moves to `Follows` -/
noncomputable section
namespace GyreHelped.Links
open Classical Finset Function Common Common.Channels GyreHelped.Engine
open scoped ENNReal
variable {Z Z' Q α σ τ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

theorem fixed_via (g : (z : Z') → V' z) {k : (z : Z) → Prog Z' V' (V z)} (hk : ∀ z, Still (fun _ => True) (k z)) (c : Prog Z V α) :
    fixed g (c.via k) = fixed (fun z => eval g (k z)) c := by
  induction c with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext ih)
  | ask z f ih => exact (fixed_seq g (k z) _).trans (by rw [fixed_still g (hk z), PMF.pure_bind]; exact ih _)
/-- Two hosts that agree until the first is bad. -/
theorem until_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : σ → Prop}
    (stays : ∀ x s, Bad s → ∀ r ∈ (h x s).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => Bad r.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  induction c generalizing s t with
  | ret a => exact Coupled.pure (.inr ⟨rfl, hs⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' e => by subst e; exact ih b hs
  | ask x k ih =>
    simpa [lawWith] using (hh x s t hs).bind (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2)
      fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · intro F F' _ hF
          rw [one_mul, add_zero]
          exact mean_le _ fun a ha => le_mean _ fun b _ => hF a b (.inl (lawWith_inv (Inv := Bad) stays _ e a ha))
        · have := ih r.1 e2; rwa [e1] at this ⊢

variable {p : Setup} {L : Layer.LockField} {κ : Capsule Key} (X : Ctx p L κ)
theorem hostA_bad (x : Call p L κ) (u) (hb : u.2.bad) : ∀ r ∈ (fixed X.far (hostA X.cap X.z x u)).support, r.2.2.bad := by
  have key (x : Call p L κ) : ∀ r ∈ (fixed X.far ((fun y => (y.1.1, y.1.2, y.2)) <$>
      (host₂ X.z x u.1).serve (watch X.cap) u.2 : Prog _ _ (x.Reply × (net p L).Book κ × Ghost p L κ))).support, r.2.2.bad := by
    intro r hr
    rw [fixed_map', fixed_served] at hr
    obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
    refine lawWith_inv (Inv := fun u : Ghost p L κ => u.bad) (fun w s hs r hr => ?_) _ hb y hy
    obtain rfl := (PMF.mem_support_pure_iff ..).1 hr
    exact Ghost.step_bad _ hs _ _
  rcases x with x | x | x
  · exact key (.inl x)
  · exact key (.inr (.inl x))
  · intro r hr; obtain rfl := (PMF.mem_support_pure_iff ..).1 hr; exact hb
/-- The hosts of the adversary in both games. -/
def stepL (mv : Move p L κ) (u : State p L × (net p L).Book κ × Ghost p L κ) :
    PMF (mv.Reply × State p L × (net p L).Book κ × Ghost p L κ) :=
  fixed X.far ((fun r => (r.1.1, r.1.2, r.2)) <$> (answerWith (fun _ => True) X.cap.n X.H X.E X.sl mv u.1).serve (hostA X.cap X.z) u.2)
def stepR (mv : Move p L κ) (v : State p L × ((net p L).Book κ × Core p) × Engine.State p L) :
    PMF (mv.Reply × State p L × ((net p L).Book κ × Core p) × Engine.State p L) :=
  fixed X.g ((fun r => (r.1.1, r.1.2, r.2)) <$>
    (answerWith Role.Bad X.cap.n X.H X.E X.sl mv v.1).serve (hostI X.cap X.H X.E X.sl X.z X.ω) v.2)
def Tied (u : State p L × (net p L).Book κ × Ghost p L κ) (v : State p L × ((net p L).Book κ × Core p) × Engine.State p L) : Prop :=
  Rel X ⟨u.2.1, u.2.2, v.2.1.1, v.2.1.2, v.2.2⟩ u.1 v.1
variable {X}
theorem step_coupled (hm : ∀ mv : Move p L κ, mv.Firm → Moves X mv) (mv u v) (h : Tied X u v) :
    Coupled (fun r r' => r.2.2.2.bad ∨ r.1 = r'.1 ∧ Tied X r.2 r'.2) 1 0 (stepL X mv u) (stepR X mv v) := by
  by_cases f : mv.Firm
  · rw [stepL, stepR, fixed_map', fixed_map',
      fixed_still _ ((still_answer _ _ _ _ _ mv f _).serve (fun x s k => still_hostA _ _ x k s) _),
      fixed_still _ ((still_answer _ _ _ _ _ mv f _).serve (fun x s k => still_hostI _ _ _ _ _ _ x k s) _), eval_serve, eval_serve]
    exact Coupled.map (Coupled.pure (or_iff_not_imp_left.2 (hm mv f _ _ _ h)))
  · have two (x) (hx : Opening x) : Coupled (fun r r' => r.2.2.2.bad ∨ r.1 = r'.1 ∧ Tied X r.2 r'.2) 1 0
        (fixed X.far ((fun r => (r.1.1, r.1.2, r.2)) <$> ((·, u.1) <$> links x).serve (hostA X.cap X.z) u.2))
        (fixed X.g ((fun r => (r.1.1, r.1.2, r.2)) <$> ((·, v.1) <$> links x).serve (hostI X.cap X.H X.E X.sl X.z X.ω) v.2)) := by
      simp only [links, serve_map, serve_call, Functor.map_map, fixed_map']
      exact Coupled.map ((opening_coupled h x hx).mono (fun _ _ e => .inr e) le_rfl le_rfl)
    cases mv <;> first | exact (f trivial).elim | exact two (.first ..) trivial | exact two (.second ..) trivial
theorem rel_empty : Rel X ⟨.empty, .empty, .empty, .empty, .empty⟩ .empty .empty := by
  have no {γ : Type} {P : γ → Prop} : ∀ x ∈ ([] : List γ), P x := fun _ h => by cases h
  exact {
    wire := ⟨id, rfl, rfl, rfl, rfl, rfl, fun _ _ => .inl rfl, fun _ => ⟨fun h => (by cases h), fun h => (by cases h)⟩, no, no, no, no,
      fun _ _ _ h => (by cases h), fun _ _ h => (by cases h), no, no, .nil, .nil, fun _ _ h => (by cases h), fun _ _ _ h => (by cases h), no⟩
    shadow := ⟨rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩
    reached := Relation.ReflTransGen.refl
    coins := ⟨no, no⟩
    batches := rfl, keys := rfl, born := rfl, spent := rfl, nonces := rfl, accepted := rfl, takes := .nil, starts := rfl
    issued := rfl, caps := ⟨Nat.zero_le _, Nat.zero_le _, Nat.zero_le _⟩, batch := no, key := no
    kids := fun _ _ h => (by cases h), stored := no, storedOnce := .nil, made := fun _ _ _ _ h => (by cases h), rounds := no
    chain := fun _ _ h => (by cases h), begun := fun _ h => (by cases h)
    order := ⟨fun _ h => h.elim (fun h => by cases h) fun h => (by cases h), fun _ _ h => h.elim (fun h => by cases h) fun h => (by cases h)⟩
    dealt := no }
theorem Wire.calm {w : St p L κ} (h : Wire X w) : ¬ w.b.Clash := fun ⟨x, hx, y, hy, e, ne⟩ =>
  ne (Option.some.inj ((h.used x hx).symm.trans (by rw [e]; exact h.used y hy)))
/-- The adversary's calls of the oracle. -/
theorem moves_oracle (O : Ops X) (F : Facts X) (x) : Moves X (.oracle x) := fun w s t h => by
  have done {w'} (a : Wire X w') (b : Calm ∅ w w') := F.calm w w' s t ∅ h a b fun _ _ _ _ e => e.elim
  cases x with
  | hash y => exact .map ((O.hash w y h.wire).mono fun _ _ _ e => ⟨e.1.trans e.2.1.symm, done e.2.2.2.1 e.2.2.2.2⟩)
  | coin d k => exact .map ((O.coin w d k h.wire).mono fun _ _ _ e => ⟨e.1, done e.2.2.1 e.2.2.2⟩)
  | lock d j v => exact .map ((O.lock w d j v h.wire).mono fun _ _ _ e => ⟨e.1, done e.2.1 e.2.2⟩)
theorem moves_raw (O : Ops X) (F : Facts X) (x) : Moves X (.raw x) := fun w s t h =>
  .map ((O.raw w x h.wire).mono fun _ _ w' e => ⟨e.1, F.calm w w' s t ∅ h e.2.1 e.2.2 fun _ _ _ _ e => e.elim⟩)
theorem runA_eq (𝒜 : Adversary p L κ) : fixed X.g ((runA X.cap X.H X.E X.sl 𝒜 X.z).via (down X.ω)) =
    (lawWith (stepL X) (𝒜 X.z.keys₀) (.empty, .empty, .empty)).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [fixed_via X.g (still_down X.ω), runA, served, serve_serve_pair, fixed_map', fixed_served]; rfl
theorem runI_eq (𝒜 : Adversary p L κ) : fixed X.g (runI X.cap X.H X.E X.sl 𝒜 X.z X.ω) =
    (lawWith (stepR X) (𝒜 X.z.keys₀) (.empty, (.empty, .empty), .empty)).map fun r => ((r.1, r.2.1), r.2.2) := by
  rw [runI, serve_serve_pair, fixed_map', fixed_served]; rfl
theorem stepL_bad (mv u) (hb : u.2.2.bad) : ∀ r ∈ (stepL X mv u).support, r.2.2.2.bad := fun r hr => by
  rw [stepL, fixed_map', fixed_served] at hr
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff ..).1 hr
  exact lawWith_inv (Inv := fun u : (net p L).Book κ × Ghost p L κ => u.2.bad) (hostA_bad X) _ hb y hy
theorem follows_at (hm : ∀ mv : Move p L κ, mv.Firm → Moves X mv) {W : Result p → State p L → Prop}
    {W' : Result p → Engine.State p L → Prop} (he : ∀ w s t y, Rel X w s t → W y s → W' y w.I) (𝒜 : Adversary p L κ) :
    mean (fixed X.g ((runA X.cap X.H X.E X.sl 𝒜 X.z).via (down X.ω))) (fun y => ind ((W y.1.1 y.1.2 ∨ y.2.1.Clash) ∧ ¬ y.2.2.bad)) ≤
      mean (fixed X.g (runI X.cap X.H X.E X.sl 𝒜 X.z X.ω)) fun y => ind (W' y.1.1 y.2.2) := by
  rw [runA_eq, runI_eq, mean_map, mean_map]
  have := until_bad (Inv := Tied X) (Bad := fun u => u.2.2.bad) stepL_bad (step_coupled hm) (𝒜 X.z.keys₀)
    (s := (.empty, .empty, .empty)) (t := (.empty, (.empty, .empty), .empty)) rel_empty
    (fun r => ind ((W r.1 r.2.1 ∨ r.2.2.1.Clash) ∧ ¬ r.2.2.2.bad)) (fun r => ind (W' r.1 r.2.2.2)) (fun _ => ind_le_one _)
    fun r r' e => ind_mono fun k => by
      obtain ⟨e1, e2⟩ := e.resolve_left k.2
      exact e1 ▸ he _ _ _ _ e2 (k.1.resolve_right e2.wire.calm)
  rwa [one_mul, add_zero] at this
theorem follows_of (hm : ∀ p L κ (X : Ctx p L κ) (mv : Move p L κ), mv.Firm → Moves X mv)
    (he : ∀ p L κ (X : Ctx p L κ) w s t count n y, Rel X w s t → Wins X.H X.E count n y s → IdealWins X.H X.E count n X.ω y w.I) :
    Follows := fun p L sl κ cap H E 𝒜 count n _ _ _ _ _ _ ok _ z ω g =>
  follows_at (X := ⟨cap, H, E, sl, z, ω, g, ok⟩) (hm p L κ _) (fun w s t y => he p L κ _ w s t count n y) 𝒜
end GyreHelped.Links
