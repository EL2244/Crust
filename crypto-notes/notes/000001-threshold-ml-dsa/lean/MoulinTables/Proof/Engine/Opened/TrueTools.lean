import Common.Tools.OracleTable
import Common.Tools.Coupled
import Common.KeyOnly.Proof.Whole
import Common.KeyOnly.Proof.Fixed

/-! # Families of random oracles as one family, and runs under fixed functions -/
noncomputable section
namespace MoulinTables.Opened.Flat
open Common Common.KeyOnly Function Classical Common.Prog
open scoped ENNReal
variable {Z Z' Q α σ τ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type}

/-- Two laws as one. -/
def sum (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) : (z : Z ⊕ Z') → PMF (Two V V' z) | .inl z => ν z | .inr z => ν' z
/-- Two tables as one. -/
def join (T : Tab V) (T' : Tab V') : Tab (Two V V') | .inl z => T z | .inr z => T' z
theorem join_left (T : Tab V) (T' : Tab V') (z : Z) (v) : join (update T z v) T' = update (join T T') (.inl z) v := by
  funext y; rcases y with y | y
  · by_cases h : y = z
    · subst h; simp [join]
    · rw [update_of_ne (by simpa using h)]; exact update_of_ne h _ _
  · rw [update_of_ne (by simp)]; rfl
theorem join_right (T : Tab V) (T' : Tab V') (z : Z') (v) : join T (update T' z v) = update (join T T') (.inr z) v := by
  funext y; rcases y with y | y
  · rw [update_of_ne (by simp)]; rfl
  · by_cases h : y = z
    · subst h; simp [join]
    · rw [update_of_ne (by simpa using h)]; exact update_of_ne h _ _
theorem lazy_ro (ν : (z : Z) → PMF (V z)) (p : Prog Z V α) (T : Tab V) : lazy ν p T = (lawWith (ro ν) p T).map Prod.fst := lazy_eq_lawWith ν p T
/-- Private oracles beside an oracle are one oracle. -/
theorem lazy_aside (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) :
    lazy ν (aside ν' p) (fun _ => none) = lazy (sum ν ν') p fun _ => none := by
  have e := lawWith_abs (h := under (ro ν) (keeps ν')) (h' := ro (sum ν ν')) (fun s : Tab V' × Tab V => join s.2 s.1) (by
    rintro (z | z) ⟨T', T⟩
    · have : under (ro ν) (keeps ν') (.inl z) (T', T) = (ro ν z T).map fun r => (r.1, T', r.2) := by
        show (lawWith (ro ν) ((·, T') <$> call z) T).map _ = _
        rw [lawWith_map, lawWith_call, PMF.map_comp]; rfl
      rw [this]
      rcases h : T z with _ | v
      · rw [ro_none _ h, ro_none (sum ν ν') (z := .inl z) h, PMF.map_comp, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun v => by simp only [comp]; rw [join_left]; congr!)
      · rw [ro_some _ h, ro_some (sum ν ν') (z := .inl z) h, PMF.pure_map, PMF.pure_map]
    · rcases h : T' z with _ | v
      · rw [ro_none (sum ν ν') (z := .inr z) h]
        simp only [under, keeps, h, lawWith_map, lawWith_sample, PMF.map_comp]
        exact congrArg (PMF.map · _) (funext fun v => by simp only [comp]; rw [join_right]; congr!)
      · rw [ro_some (sum ν ν') (z := .inr z) h]
        simp only [under, keeps, h]
        exact (congrArg _ (PMF.pure_map ..)).trans (PMF.pure_map ..)) p (fun _ => none, fun _ => none)
  have j : join (V := V) (V' := V') (fun _ => none) (fun _ => none) = fun _ => none := by funext z; cases z <;> rfl
  rw [lazy_ro, lazy_ro, aside, lawWith_map, lawWith_serve, PMF.map_comp, PMF.map_comp, ← j, ← e, PMF.map_comp]; rfl
/-- A family may be renamed. -/
theorem lazy_rename (ν : (z : Z) → PMF (V z)) (ν' : (z : Z') → PMF (V' z)) (e : Z → Z') (inj : Injective e) (c : ∀ z, V' (e z) → V z)
    (law : ∀ z, (ν' (e z)).map (c z) = ν z) (p : Prog Z V α) :
    lazy ν' (p.via fun z => c z <$> call (e z)) (fun _ => none) = lazy ν p fun _ => none := by
  have a := lawWith_abs (h := fun z T => lawWith (ro ν') (c z <$> call (e z) : Prog Z' V' _) T) (h' := ro ν)
    (fun T z => (T (e z)).map (c z)) (fun z T => by
      rw [lawWith_map, lawWith_call, PMF.map_comp]
      rcases h : T (e z) with _ | v
      · rw [ro_none _ h, ro_none ν (by simp only [h]; rfl), ← law, PMF.map_comp, PMF.map_comp]
        refine congrArg (PMF.map · _) (funext fun v => Prod.ext rfl (funext fun y => ?_))
        by_cases d : y = z
        · subst d; simp
        · simp [update_of_ne d, update_of_ne (inj.ne d)]
      · rw [ro_some _ h, ro_some ν (v := c z v) (by simp only [h]; rfl), PMF.pure_map]; rfl) p fun _ => none
  rw [lazy_ro, lazy_ro, lawWith_via]
  exact ((congrArg (PMF.map Prod.fst) a).symm.trans (PMF.map_comp ..)).symm
theorem lazy_le [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) {p p' : Prog Z V Prop} (h : ∀ g, fixed g p True ≤ fixed g p' True) :
    lazy ν p (fun _ => none) True ≤ lazy ν p' (fun _ => none) True := by
  have z (g : (z : Z) → V z) : fixed g (pure False : Prog Z V Prop) True = 0 := by
    rw [fixed_pure]; exact PMF.pure_apply_of_ne _ _ (by simp)
  have z' : lazy ν (pure False : Prog Z V Prop) (fun _ => none) True = 0 := PMF.pure_apply_of_ne _ _ (by simp)
  have := Whole.lift ν p p' (pure False) (pure False) 1 0 fun g => by simpa [z] using h g
  simpa [z'] using this
theorem lazy_sample (ν : (z : Z) → PMF (V z)) (l : PMF σ) (f : σ → Prog Z V α) (T) :
    lazy ν (sample l >>= f) T = l.bind fun b => lazy ν (f b) T := rfl
theorem fixed_serve (g : (z : Z) → V z) (k : (x : Q) → σ → Prog Z V (R x × σ)) (D : Prog Q R α) (s : σ) :
    fixed g (D.serve k s) = lawWith (fun x s => fixed g (k x s)) D s := by
  induction D generalizing s with
  | ret a => rfl
  | draw l f ih => exact congrArg l.bind (funext fun b => ih b s)
  | ask x f ih =>
    show fixed g (k x s >>= fun r => (f r.1).serve k r.2) = _
    rw [fixed_bind]; exact congrArg (PMF.bind _) (funext fun r => ih r.1 r.2)
/-- Hosts that agree on the unmarked calls agree on a program that makes no marked call. -/
theorem run {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {J : σ → τ → Prop} {o : Q → Bool}
    (e : ∀ x s t, o x = false → J s t → Coupled (fun r r' => r.1 = r'.1 ∧ J r.2 r'.2) 1 0 (h x s) (h' x t))
    {p : Prog Q R α} (hp : p.Calls o 0) {s : σ} {t : τ} (j : J s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ J r.2 r'.2) 1 0 (lawWith h p s) (lawWith h' p t) := by
  induction p generalizing s t with
  | ret a => exact Coupled.pure ⟨rfl, j⟩
  | draw l k ih =>
    have := (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t) fun b b' e => by
      subst e; exact ih b (hp b) j
    simpa [lawWith] using this
  | ask x k ih =>
    have hx : o x = false := by simpa using hp.1
    have := (e x s t hx j).bind (f := fun r => lawWith h (k r.1) r.2) (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
      obtain ⟨e1, e2⟩ := e
      have := ih r.1 (by simpa [hx] using hp.2 r.1) e2; rwa [e1] at this ⊢
    simpa [lawWith] using this
theorem seq {β β' γ γ' : Type} {J : β → β' → Prop} {K : γ → γ' → Prop} {p : PMF β} {p' : PMF β'} {f : β → PMF γ} {f' : β' → PMF γ'}
    (a : Coupled J 1 0 p p') (b : ∀ x y, J x y → Coupled K 1 0 (f x) (f' y)) : Coupled K 1 0 (p.bind f) (p'.bind f') := by
  simpa using a.bind b
/-- The results that a program can give may be added to the relation. -/
theorem leaves {h : (x : Q) → σ → PMF (R x × σ)} {β : Type} {J : β → α × σ → Prop} {q : PMF β} {p : Prog Q R α} {s : σ} {L : α → Prop}
    (a : Coupled J 1 0 q (lawWith h p s)) (l : Leaves L p) : Coupled (fun x y => J x y ∧ L y.1) 1 0 q (lawWith h p s) := by
  intro F F' h1 hF
  refine (a F (fun y => if L y.1 then F' y else 1) h1 fun x y j => ?_).trans (le_of_eq ?_)
  · split_ifs with c
    exacts [hF x y ⟨j, c⟩, h1 x]
  · rw [mean_congr _ fun y hy => if_pos (lawWith_leaves l s y hy)]

section Lift
variable {Q' Q₁ Q₂ : Type} {A' : Q' → Type} {A₁ : Q₁ → Type} {A₂ : Q₂ → Type}
theorem swap {k : (c : Q) → τ → Prog Q₁ A₁ (R c × τ)} {L : (c : Q₁) → σ → Prog Q₂ A₂ (A₁ c × σ)}
    {t : (c : Q) → σ → Prog Q' A' (R c × σ)} {k' : (c : Q') → τ → Prog Q₂ A₂ (A' c × τ)}
    (e : ∀ c h s, (k c h).serve L s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (t c s).serve k' h) (P : Prog Q R α) (h : τ) (s : σ) :
    (P.serve k h).serve L s = (fun r => ((r.1.1, r.2), r.1.2)) <$> (P.serve t s).serve k' h := by
  induction P using Prog.induction_do generalizing h s with
  | hp a => rfl
  | hs β l f ih => simp only [serve_seq, serve_sample, serve_map, bind_map_left, map_bind, ih]
  | hc x f ih => simp only [serve_seq, serve_call, e, bind_map_left, map_bind, ih]
/-- The host on the first family of calls. The second passes. -/
def lift (b : (c : Q) → σ → Prog Q' A' (R c × σ)) : (c : Q ⊕ Z) → σ → Prog (Q' ⊕ Z) (Two A' V) (Two R V c × σ)
  | .inl c, s => (b c s).via fun z => call (R := Two A' V) (.inl z)
  | .inr z, s => (·, s) <$> call (R := Two A' V) (.inr z)
theorem aside_serve (ν : (z : Z) → PMF (V z)) (b : (c : Q) → σ → Prog Q' A' (R c × σ)) (P : Prog (Q ⊕ Z) (Two R V) α) (s : σ) :
    (aside ν P).serve b s = aside ν (P.serve (lift b) s) := by
  rw [aside, aside, serve_map, swap (t := lift b) (k' := keeps ν), Functor.map_map]
  rintro (c | z) T s
  · simp only [keeps, lift, serve_map, serve_call, serve_via]
    rw [serve_still call, via_self, Functor.map_map]
  · simp only [lift, serve_map, serve_call, keeps]
    split <;> simp only [serve_pure, map_pure, serve_map, serve_sample, Functor.map_map]
theorem map_aside {β : Type} (ν : (z : Z) → PMF (V z)) (f : α → β) (x : Prog (Q ⊕ Z) (Two R V) α) : f <$> aside ν x = aside ν (f <$> x) := by
  simp only [aside, serve_map, Functor.map_map]
theorem aside_sample (ν : (z : Z) → PMF (V z)) (l : PMF σ) (f : σ → Prog (Q ⊕ Z) (Two R V) α) :
    aside ν (sample l >>= f) = sample l >>= fun b => aside ν (f b) := rfl
/-- A host with a second family that a fixed function answers. -/
def beside (h : (c : Q) → σ → PMF (R c × σ)) (g : (z : Z) → V z) : (c : Q ⊕ Z) → σ → PMF (Two R V c × σ)
  | .inl c, s => h c s
  | .inr z, s => .pure (g z, s)
theorem under_lift (h : (c : Q') → τ → PMF (A' c × τ)) (g : (z : Z) → V z) (b : (c : Q) → σ → Prog Q' A' (R c × σ)) :
    under (beside h g) (lift b) = beside (under h b) g := by
  funext c s
  rcases c with c | z
  · simp only [under, lift, lawWith_via, lawWith_call, beside]
  · simp only [under, lift, lawWith_map, lawWith_call, beside, PMF.pure_map]
theorem fixed_lift (g : (z : Q' ⊕ Z) → Two A' V z) (b : (c : Q) → σ → Prog Q' A' (R c × σ)) :
    (fun c s => fixed g (lift b c s)) = beside (fun c s => fixed (fun z => g (.inl z)) (b c s)) fun z => g (.inr z) := by
  funext c s
  rcases c with c | z
  · exact fixed_via g _ _ (fun _ => rfl) _
  · simp only [lift, fixed_map, fixed_call, PMF.pure_map, beside]
theorem lawWith_served (g : (y : Q') → τ → PMF (A' y × τ)) (k : (x : Q) → σ → Prog Q' A' (R x × σ)) (p : Prog Q R α) (s : σ) (t : τ) :
    (lawWith g (Prod.fst <$> p.serve k s) t).map Prod.fst = (lawWith (under g k) p (s, t)).map Prod.fst := by
  rw [lawWith_map, lawWith_serve, PMF.map_comp, PMF.map_comp]; rfl
end Lift

end MoulinTables.Opened.Flat
