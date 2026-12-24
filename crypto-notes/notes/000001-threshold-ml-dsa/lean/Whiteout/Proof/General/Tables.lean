import Whiteout.Proof.General.Games
/-! # A uniform hash as a table that is filled early -/

open scoped ENNReal BigOperators Classical Matrix
namespace Whiteout.General
namespace Tables

lemma unif_map_equiv {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] (e : X ≃ Y) :
    (unif X).map e = unif Y := by
  ext y
  rw [PMF.map_apply, tsum_eq_single (e.symm y)]
  · simp [unif, PMF.uniformOfFintype_apply, Fintype.card_congr e]
  · intro x hx
    rw [if_neg]
    rintro rfl
    exact hx (by simp)

lemma unif_prod {X Y : Type} [Fintype X] [Nonempty X] [Fintype Y] [Nonempty Y] :
    unif (X × Y) = (unif X).bind fun x => (unif Y).map (Prod.mk x) := by
  ext ⟨x, y⟩
  rw [PMF.bind_apply, tsum_eq_single x]
  · rw [PMF.map_apply, tsum_eq_single y]
    · simp only [unif, PMF.uniformOfFintype_apply, Fintype.card_prod, Nat.cast_mul, if_true]
      rw [ENNReal.mul_inv] <;> simp
    · intro b hb
      rw [if_neg]
      intro h
      exact hb (Prod.ext_iff.1 h).2.symm
  · intro a ha
    rw [PMF.map_apply]
    refine mul_eq_zero_of_right _ (ENNReal.tsum_eq_zero.2 fun b => ?_)
    rw [if_neg]
    intro h
    exact ha (Prod.ext_iff.1 h).1.symm

lemma comm {A B C : Type} (p : PMF A) (q : PMF B) (F : A → B → C) :
    (p.bind fun a => q.map (F a)) = q.bind fun b => p.map fun a => F a b := by
  exact PMF.bind_comm p q fun a b => PMF.pure (F a b)

lemma map_const' {A B : Type} (p : PMF A) (b : B) : (p.map fun _ => b) = PMF.pure b :=
  PMF.map_const p b

variable {τ : Ty}

noncomputable def mix (E : Set τ.Pt) (g g' : τ.Pt → τ.CT) : τ.Pt → τ.CT :=
  fun p => if p ∈ E then g p else g' p

noncomputable def mixEquiv (E : Set τ.Pt) :
    ((τ.Pt → τ.CT) × (τ.Pt → τ.CT)) ≃ ((τ.Pt → τ.CT) × (τ.Pt → τ.CT)) where
  toFun x := (mix E x.1 x.2, mix E x.2 x.1)
  invFun x := (mix E x.1 x.2, mix E x.2 x.1)
  left_inv x := by
    ext p <;> by_cases h : p ∈ E <;> simp [mix, h]
  right_inv x := by
    ext p <;> by_cases h : p ∈ E <;> simp [mix, h]

lemma mix_unif (E : Set τ.Pt) :
    ((unif (τ.Pt → τ.CT)).bind fun g => (unif (τ.Pt → τ.CT)).map (mix E g)) = unif (τ.Pt → τ.CT) := by
  have h1 : ((unif ((τ.Pt → τ.CT) × (τ.Pt → τ.CT))).map (mixEquiv E)).map Prod.fst
      = (unif (τ.Pt → τ.CT)).bind fun g => (unif (τ.Pt → τ.CT)).map (mix E g) := by
    rw [PMF.map_comp, unif_prod, PMF.map_bind]
    congr 1
    funext g
    rw [PMF.map_comp]
    rfl
  rw [← h1, unif_map_equiv, unif_prod, PMF.map_bind]
  have : ∀ g : τ.Pt → τ.CT, ((unif (τ.Pt → τ.CT)).map (Prod.mk g)).map Prod.fst = PMF.pure g := fun g => by
    rw [PMF.map_comp]
    exact map_const' _ g
  simp only [this, PMF.bind_pure]
def ext (t : Tab τ) (g : τ.Pt → τ.CT) : τ.Pt → τ.CT := fun p => (t p).getD (g p)

noncomputable def pin (t : Tab τ) (E : Set τ.Pt) (H : τ.Pt → τ.CT) : Tab τ :=
  fun p => if p ∈ E then some (H p) else t p

lemma pin_get (t : Tab τ) (E : Set τ.Pt) (H : τ.Pt → τ.CT) {p : τ.Pt} (hp : p ∈ E) :
    (pin t E H).get p = H p := by simp [pin, Tab.get, hp]

lemma fill_eq (t : Tab τ) (E : Set τ.Pt) :
    fill t E = (unif (τ.Pt → τ.CT)).map fun g => pin t E (ext t g) := rfl

lemma fill_bind {β : Type} (t : Tab τ) (E : Set τ.Pt) (K : Tab τ → (τ.Pt → τ.CT) → PMF β) :
    ((fill t E).bind fun t' => (unif (τ.Pt → τ.CT)).bind fun g => K t' (ext t' g))
      = (unif (τ.Pt → τ.CT)).bind fun g => K (pin t E (ext t g)) (ext t g) := by
  conv_rhs => rw [← mix_unif E]
  rw [fill_eq, PMF.bind_map, PMF.bind_bind]
  congr 1
  funext g
  rw [PMF.bind_map]
  simp only [Function.comp_def]
  congr 1
  funext g'
  have e1 : ext (pin t E (ext t g)) g' = ext t (mix E g g') := by
    funext p
    by_cases h : p ∈ E <;> simp [ext, pin, mix, h]
  have e2 : pin t E (ext t g) = pin t E (ext t (mix E g g')) := by
    funext p
    by_cases h : p ∈ E <;> simp [ext, pin, mix, h]
  rw [e1, ← e2]

variable (P : Par τ) (𝒜 : Adv τ)

noncomputable def φ (s : S3 τ) : PMF (Sd τ) :=
  (unif (τ.Pt → τ.CT)).map fun g => ⟨s.b, s.a, s.df, s.sh, ext s.th g⟩

lemma φ_bind {β : Type} (s : S3 τ) (K : Sd τ → PMF β) :
    (φ s).bind K = (unif (τ.Pt → τ.CT)).bind fun g => K ⟨s.b, s.a, s.df, s.sh, ext s.th g⟩ := by
  rw [φ, PMF.bind_map]; rfl

lemma map_φ {B : Type} (q : PMF B) (fb : B → Base τ) (fa : B → Ans τ) (df : Dfr τ)
    (sh : τ.Pa → τ.V) (t : Tab τ) :
    ((q.map fun x => (⟨fb x, fa x, df, sh, t⟩ : S3 τ)).bind φ)
      = (unif (τ.Pt → τ.CT)).bind fun g => q.map fun x => (⟨fb x, fa x, df, sh, ext t g⟩ : Sd τ) := by
  rw [comm, PMF.bind_map]; rfl

lemma pure_φ (b : Base τ) (a : Ans τ) (df : Dfr τ) (sh : τ.Pa → τ.V) (t : Tab τ) :
    ((PMF.pure (⟨b, a, df, sh, t⟩ : S3 τ)).bind φ)
      = (unif (τ.Pt → τ.CT)).bind fun g => PMF.pure (⟨b, a, df, sh, ext t g⟩ : Sd τ) := by
  rw [PMF.pure_bind]; rfl

lemma step (s : S3 τ) : (φ s).bind (stepd P 𝒜) = (step3 P 𝒜 s).bind φ := by
  rw [φ_bind]
  obtain ⟨b, a, df, sh, th⟩ := s
  simp only [stepd, step3]
  cases hq : 𝒜.next b.view with
  | hcm i wh => exact (map_φ _ id (fun _ => a) df sh th).symm
  | h p =>
    simp only
    rw [PMF.bind_map]
    have := fill_bind th {p} fun t' H =>
      PMF.pure (⟨b.say (.h p) (.ct (t'.get p)), a, df, sh, H⟩ : Sd τ)
    refine Eq.trans ?_ this.symm
    congr 1
    funext g
    rw [pin_get _ _ _ (Set.mem_singleton p)]
  | s1 i kc => exact (map_φ _ id (fun _ => a) df sh th).symm
  | s2 i ct =>
    simp only
    by_cases hc : b.can2 P i ct
    · simp only [hc, if_true]
      rw [comm, PMF.bind_bind]
      congr 1
      funext x
      by_cases hl : b.liveLast P i ct
      · simp only [hl, if_true]
        rw [PMF.bind_map]
        exact (fill_bind th _ fun _ H =>
          PMF.pure (⟨b.bind2 P i ct x.1 x.2.1, a, x.2.2, sh, H⟩ : Sd τ)).symm
      · simp only [hl, if_false]
        rw [PMF.pure_map, PMF.pure_bind]
        rfl
    · simp only [hc, if_false]
      exact (pure_φ _ _ _ _ _).symm
  | s3 i ct whs =>
    simp only
    cases ho : b.opn i ct with
    | none => exact (pure_φ _ _ _ _ _).symm
    | some r =>
      simp only
      by_cases hc : b.chk3 P ct whs
      · simp only [hc, if_true]
        rw [PMF.bind_bind]
        have := fill_bind th (Set.range (P.pts b.view.1.1 ct (P.W ct whs))) fun t' H =>
          (match P.chosen ct b.view.1.1 (P.W ct whs)
              fun j => t'.get (P.pts b.view.1.1 ct (P.W ct whs) j) with
            | none => PMF.pure (⟨b.close P i ct whs none .bot, a, df, sh, H⟩ : Sd τ)
            | some c => (a.answer P ct i (P.con sh ct i r c)).map fun v =>
                (⟨b.close P i ct whs (some c) (.z v), a.put ct i (P.con sh ct i r c) v, df, sh, H⟩
                  : Sd τ))
        refine Eq.trans ?_ (this.symm.trans ?_)
        · congr 1
          funext g
          have e : (fun j => (pin th (Set.range (P.pts b.view.1.1 ct (P.W ct whs))) (ext th g)).get
              (P.pts b.view.1.1 ct (P.W ct whs) j))
              = fun j => ext th g (P.pts b.view.1.1 ct (P.W ct whs) j) :=
            funext fun j => pin_get _ _ _ ⟨j, rfl⟩
          rw [e]
          rfl
        · congr 1
          funext t'
          cases P.chosen ct b.view.1.1 (P.W ct whs)
              fun j => t'.get (P.pts b.view.1.1 ct (P.W ct whs) j) with
          | none => exact (pure_φ _ _ _ _ _).symm
          | some c => exact (map_φ _ _ _ df sh t').symm
      · simp only [hc, if_false]
        exact (pure_φ _ _ _ _ _).symm
  | ex i ct => exact (pure_φ _ _ _ _ _).symm

lemma init : initd P = (init3 P).bind φ := by
  rw [initd, init3, PMF.bind_map]
  rfl

lemma run_eq (n : ℕ) : run (stepd P 𝒜) (initd P) n = (run (step3 P 𝒜) (init3 P) n).bind φ := by
  induction n with
  | zero => exact init P
  | succ n ih =>
    rw [run, run, ih, PMF.bind_bind, PMF.bind_bind]
    congr 1
    funext s
    exact step P 𝒜 s

lemma Pr_map {S T : Type} (p : PMF S) (f : S → T) (E : T → Prop) :
    Pr (p.map f) E = Pr p fun s => E (f s) := by
  rw [Pr, PMF.toOuterMeasure_map_apply]; rfl

theorem view_eq (n : ℕ) : (run (stepd P 𝒜) (initd P) n).map (fun s => s.b.view)
    = (run (step3 P 𝒜) (init3 P) n).map fun s => s.b.view := by
  rw [run_eq, PMF.map_bind]
  have : ∀ s : S3 τ, (φ s).map (fun s => s.b.view) = PMF.pure s.b.view := fun s => by
    rw [φ, PMF.map_comp]
    exact map_const' (unif (τ.Pt → τ.CT)) s.b.view
  simp only [this]
  rfl

end Tables
variable {τ : Ty} (P : Par τ) (𝒜 : Adv τ)

theorem wind_eq_win3 (n : ℕ) : wind P 𝒜 n = win3 P 𝒜 n := by
  rw [wind, win3, ← Tables.Pr_map _ (fun s : Sd τ => s.b.view) (Win P 𝒜),
    ← Tables.Pr_map _ (fun s : S3 τ => s.b.view) (Win P 𝒜), Tables.view_eq]
theorem hopd3 : Hopd3 P 𝒜 := fun n => (wind_eq_win3 P 𝒜 n).le

end Whiteout.General
