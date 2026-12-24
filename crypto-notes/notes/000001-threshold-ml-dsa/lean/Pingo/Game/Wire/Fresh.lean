import Pingo.Game.Wire.Events

/-! # Pingo: values that are minted once are fresh draws -/
noncomputable section
namespace Pingo.Game
open Classical Finset Function
open Common Common.Threshold
open scoped ENNReal
variable {Γ : Family} {α : Type}

/-- The input of FIPS 204's hash that a call of an oracle names, if any. -/
def IsFips (z : Ora Γ) : Prop := ∃ y, z = .other (.fips y)
/-- Reads the calls of the mirror with no table but that of FIPS 204's hash: each other value is drawn afresh. -/
def freshly : (c : Cal Γ) → Common.P c.Ans
  | .fips y => call y
  | .mint (.other (.fips y)) => call y
  | .mint z => sample (lawOf z)
  | .bytes => sample (unif Salt)
  | .note _ => pure ()
theorem freshly_mint {z : Ora Γ} (h : ¬ IsFips z) : freshly (.mint z) = sample (lawOf z) := by
  rcases z with _ | _ | _ | _ | (_ | _ | _ | _ | _ | y)
  any_goals rfl
  exact absurd ⟨y, rfl⟩ h

/-- The inputs that were minted. -/
def Rec.minted (L : Rec Γ) : List (Ora Γ) := L.filterMap fun | ⟨.mint z, _⟩ => some z | _ => none
theorem Rec.Once.tail {L L' : Rec Γ} (h : L'.Once) (s : L <:+ L') : L.Once := (s.sublist.filterMap _).nodup h

theorem logged_grows (p : Common.Prog (Cal Γ) Cal.Ans α) (L : Rec Γ) : Leaves (fun r => L <:+ r.2) (p.serve logged L) := by
  have weaken {L L' : Rec Γ} (s : L <:+ L') (q : Common.Prog (Ora Γ) Ora.Ans (α × Rec Γ)) (h : Leaves (fun r => L' <:+ r.2) q) :
      Leaves (fun r => L <:+ r.2) q := by
    induction q with
    | ret a => exact s.trans h
    | draw l k ih => exact fun b => ih b (h b)
    | ask x k ih => exact fun b => ih b (h b)
  induction p generalizing L with
  | ret a => exact List.suffix_rfl
  | draw l k ih => exact fun b => ih b L
  | ask x k ih =>
    cases x with
    | fips y => exact fun b => weaken (List.suffix_cons _ _) _ (ih b _)
    | mint z => exact fun b => weaken (List.suffix_cons _ _) _ (ih b _)
    | bytes => exact fun b => weaken (List.suffix_cons _ _) _ (ih b _)
    | note d => exact weaken (List.suffix_cons _ _) _ (ih () _)

/-- The table of FIPS 204's hash within the table of all oracles. -/
def fipsOf (T : Tab (Ora.Ans (Γ := Γ))) (y : Bytes) : Option Out := T (.other (.fips y))
theorem fipsOf_fips (T : Tab (Ora.Ans (Γ := Γ))) (y : Bytes) (v : Out) :
    fipsOf (@update _ _ (fun _ _ => propDecidable _) T (.other (.fips y)) (some v)) =
      @update _ _ (fun _ _ => propDecidable _) (fipsOf T) y (some v) := by
  funext y'; by_cases e : y' = y
  · subst e
    exact (@update_self _ _ (fun _ _ => propDecidable _) _ _ _).trans
      (@update_self _ (fun _ => Option Out) (fun _ _ => propDecidable _) y' (some v) (fipsOf T)).symm
  · exact (@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (by simpa) _ _).trans
      (@update_of_ne _ (fun _ => Option Out) (fun _ _ => propDecidable _) _ _ e (some v) (fipsOf T)).symm
theorem fipsOf_other (T : Tab (Ora.Ans (Γ := Γ))) {z : Ora Γ} (h : ¬ IsFips z) (v) :
    fipsOf (@update _ _ (fun _ _ => propDecidable _) T z v) = fipsOf T := by
  funext y; exact @update_of_ne _ _ (fun _ _ => propDecidable _) _ _ (fun e => h ⟨y, e.symm⟩) _ _

theorem lazy_some {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {T : Tab V} {z v} (h : T z = some v)
    (k : V z → Common.Prog Z V α) : lazy ν (.ask z k) T = lazy ν (k v) T := by rw [lazy, h]
theorem lazy_none {Z : Type} {V : Z → Type} (ν : (z : Z) → PMF (V z)) {T : Tab V} {z} (h : T z = none)
    (k : V z → Common.Prog Z V α) : lazy ν (.ask z k) T =
      (ν z).bind fun v => lazy ν (k v) (@update _ _ (fun _ _ => propDecidable _) T z (some v)) := by rw [lazy, h]

/-- Under the random oracles, a mean that counts only runs with no input minted twice is at most the mean under fresh draws. -/
theorem once_le (p : Common.Prog (Cal Γ) Cal.Ans α) (φ : α → ℝ≥0∞) (L : Rec Γ) (T : Tab (Ora.Ans (Γ := Γ)))
    (hT : ∀ z, ¬ IsFips z → T z ≠ none → z ∈ L.minted) :
    mean (lazy lawOf (p.serve logged L) T) (fun r => ind r.2.Once * φ r.1) ≤
      mean (lazy (fun _ => unif Out) (p.via freshly) (fipsOf T)) φ := by
  induction p generalizing L T with
  | ret a => exact (mean_pure _ _).le.trans ((mul_le_of_le_one_left' (ind_le_one _)).trans (Eq.ge (mean_pure _ _)))
  | draw l k ih =>
    exact (mean_bind _ _ _).le.trans ((mean_mono _ fun b _ => ih b L T hT).trans (mean_bind _ _ _).ge)
  | ask x k ih =>
    have fips (y : Bytes) (k : Out → Common.Prog (Cal Γ) Cal.Ans α) (e : Out → Σ c : Cal Γ, c.Ans)
        (ih : ∀ r L T, (∀ z, ¬ IsFips z → T z ≠ none → z ∈ Rec.minted L) →
          mean (lazy lawOf ((k r).serve logged L) T) (fun r => ind r.2.Once * φ r.1) ≤
          mean (lazy (fun _ => unif Out) ((k r).via freshly) (fipsOf T)) φ) :
        mean (lazy lawOf (.ask (.other (.fips y)) fun r : Out => (k r).serve logged (e r :: L)) T) (fun r => ind r.2.Once * φ r.1) ≤
          mean (lazy (fun _ => unif Out) (.ask y fun r => (k r).via freshly) (fipsOf T)) φ := by
      have more (r) {z} (h : z ∈ L.minted) : z ∈ Rec.minted (e r :: L) := ((List.sublist_cons_self _ _).filterMap _).subset h
      cases h : T (.other (.fips y)) with
      | some v =>
        rw [lazy_some _ (T := fipsOf T) h]
        exact (congrArg (mean · _) (lazy_some _ h _)).trans_le (ih v _ T fun z a b => more _ (hT z a b))
      | none =>
        rw [lazy_none _ (T := fipsOf T) h]
        refine (congrArg (mean · _) (lazy_none _ h _)).trans_le ?_
        refine (mean_bind _ _ _).le.trans ((mean_mono _ fun v _ => ?_).trans (mean_bind _ _ _).ge)
        refine (ih v _ _ fun z a b => more _ (hT z a ?_)).trans_eq
          (congrArg (fun U => mean (lazy _ _ U) φ) (fipsOf_fips T y v))
        rwa [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ fun e => a ⟨y, e⟩] at b
    cases x with
    | fips y => exact fips y k (fun a => ⟨.fips y, a⟩) ih
    | bytes =>
      show mean ((unif Salt).bind fun b => lazy lawOf ((k b).serve logged (⟨.bytes, b⟩ :: L)) T) _ ≤
        mean ((unif Salt).bind fun b => lazy _ ((k b).via freshly) _) φ
      rw [mean_bind, mean_bind]
      exact mean_mono _ fun b _ => ih b _ T hT
    | note d => exact ih () _ T hT
    | mint z =>
      by_cases f : IsFips z
      · obtain ⟨y, rfl⟩ := f; exact fips y k (fun a => ⟨.mint (.other (.fips y)), a⟩) ih
      show mean (lazy lawOf (.ask z fun r => (k r).serve logged (⟨.mint z, r⟩ :: L)) T) _ ≤
        mean (lazy _ ((freshly (.mint z)).bind fun r => (k r).via freshly) _) φ
      rw [freshly_mint f]
      cases h : T z with
      | some v =>
        rw [lazy_some _ h]
        refine (mean_le _ fun r hr => ?_).trans zero_le
        rw [lazy_eq_lawWith, PMF.mem_support_map_iff] at hr
        obtain ⟨u, hu, rfl⟩ := hr
        have s := lawWith_leaves (logged_grows (k v) _) _ u hu
        rw [ind_neg fun o => (List.nodup_cons.1 (o.tail s)).1 (hT z f (by simp [h])), zero_mul]
      | none =>
        rw [lazy_none _ h]
        refine (mean_bind _ _ _).le.trans ((mean_mono _ fun v _ => ?_).trans (mean_bind _ _ _).ge)
        refine (ih v _ _ fun z' a b => ?_).trans_eq (by rw [fipsOf_other _ f]; rfl)
        by_cases e : z' = z
        · exact e ▸ List.mem_cons_self
        · rw [@update_of_ne _ _ (fun _ _ => propDecidable _) _ _ e] at b
          exact List.mem_cons_of_mem _ (hT z' a b)

/-- The same for an event. -/
theorem once_pr (p : Common.Prog (Cal Γ) Cal.Ans α) (E : α → Prop) :
    (rom Γ).Pr ((fun r => r.2.Once ∧ E r.1) <$> p.serve logged []) ≤ Common.Pr (E <$> p.via freshly) := by
  refine ENNReal.toReal_mono (PMF.apply_ne_top _ _) ?_
  rw [law_eq_lazy, ← Env.law_random, Env.law_map, Env.law_map, ← mean_ind_true, ← mean_ind_true, mean_map, mean_map]
  simp only [ind_and]
  have := once_le p (fun a => ind (E a)) [] (fun _ => none) fun _ _ h => absurd rfl h
  rw [← Env.law_random] at this
  exact this.trans_eq (congrArg (mean · _) (Env.law_random _ _).symm)
end Pingo.Game
