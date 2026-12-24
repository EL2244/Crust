import Common.Tools.OracleTable
import Common.Tools.Same
/-! # General lemmas on runs under a host: related states, two phases, hidden values and early draws -/
set_option linter.unusedSectionVars false
noncomputable section
namespace LowerBounds.Generic.Dispersed
open Classical Finset Function Common
open scoped ENNReal
variable {Q α β σ σ' τ θ θ' : Type} {R : Q → Type}

/-- Two hosts whose steps keep a relation on states give related runs. -/
theorem mean_rel_le {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → σ' → PMF (R x × σ')} (Rel : σ → σ' → Prop)
    (step : ∀ x s s', Rel s s' → ∀ (ψ : R x × σ → ℝ≥0∞) (ψ' : R x × σ' → ℝ≥0∞),
      (∀ r t t', Rel t t' → ψ (r, t) ≤ ψ' (r, t')) → mean (h x s) ψ ≤ mean (h' x s') ψ')
    {φ : α × σ → ℝ≥0∞} {φ' : α × σ' → ℝ≥0∞} (ends : ∀ a t t', Rel t t' → φ (a, t) ≤ φ' (a, t'))
    (p : Prog Q R α) {s : σ} {s' : σ'} (hs : Rel s s') : mean (lawWith h p s) φ ≤ mean (lawWith h' p s') φ' := by
  induction p generalizing s s' with
  | ret a => simpa [lawWith] using ends a s s' hs
  | draw l k ih => simp only [lawWith, mean_bind]; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih => simp only [lawWith, mean_bind]; exact step x s s' hs _ _ fun r t t' ht => ih r ht

/-- Two families of hosts that agree, and read no parameter, until one step that is compared with all that follows it. -/
theorem two_phase (Pre : σ → Prop) (l : PMF θ) (h : θ → (x : Q) → σ → PMF (R x × σ)) (l' : PMF θ')
    (h' : θ' → (x : Q) → σ → PMF (R x × σ)) (φ : θ → α × σ → ℝ≥0∞) (φ' : θ' → α × σ → ℝ≥0∞)
    (step : ∀ x s, Pre s → (∃ q : PMF (R x × σ), (∀ t, h t x s = q) ∧ (∀ t, h' t x s = q) ∧ ∀ r ∈ q.support, Pre r.2) ∨
      ∀ k : R x → Prog Q R α, (mean l fun t => mean (lawWith (h t) (.ask x k) s) (φ t)) ≤
        mean l' fun t => mean (lawWith (h' t) (.ask x k) s) (φ' t))
    (ends : ∀ a s, Pre s → (mean l fun t => φ t (a, s)) ≤ mean l' fun t => φ' t (a, s))
    (p : Prog Q R α) {s : σ} (hs : Pre s) :
    (mean l fun t => mean (lawWith (h t) p s) (φ t)) ≤ mean l' fun t => mean (lawWith (h' t) p s) (φ' t) := by
  induction p generalizing s with
  | ret a => simpa [lawWith] using ends a s hs
  | draw d k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm l, mean_comm l']; exact mean_mono _ fun b _ => ih b hs
  | ask x k ih =>
    rcases step x s hs with ⟨q, e, e', hq⟩ | hk
    · simp only [lawWith, mean_bind, e, e']
      rw [mean_comm l, mean_comm l']; exact mean_mono _ fun r hr => ih r.1 (hq r hr)
    · exact hk k

section Hidden
variable {I V : Type} [Fintype I] [DecidableEq I] [Fintype V] [Nonempty V]

/-- The values `τ` at the known places, and `v` at the others. -/
def merge (K : I → Prop) (τ v : I → V) (i : I) : V := if K i then τ i else v i

/-- One coordinate of a uniform vector may be drawn again. -/
theorem mean_resample (i : I) (g : (I → V) → ℝ≥0∞) :
    mean (unif (I → V)) g = mean (unif V) fun a => mean (unif (I → V)) fun v => g (update v i a) := by
  let e : (V × (I → V)) ≃ (V × (I → V)) :=
    ⟨fun x => (x.2 i, update x.2 i x.1), fun x => (x.2 i, update x.2 i x.1), fun x => by simp, fun x => by simp⟩
  rw [← mean_unif_prod (g := fun x : V × (I → V) => g (update x.2 i x.1))]
  have := mean_unif_equiv e fun x => g x.2
  simp only [e, Equiv.coe_fn_mk] at this
  rw [this, mean_unif_prod]; simp

/-- **Hidden values under adaptive requests.** The host reads the vector only where a step shows one of its entries. A
weight whose mean is `c` whenever the known places are not bad is then independent of the run, for tests that vanish on
bad states. -/
theorem hidden_weight (H : (I → V) → (x : Q) → σ → PMF (R x × σ)) (rev : σ → I → Prop) (Bad : (I → Prop) → Prop)
    (mono : ∀ K K', (∀ i, K i → K' i) → Bad K → Bad K') (Λ : (I → V) → ℝ≥0∞) (c : ℝ≥0∞)
    (hΛ : ∀ K τ, ¬ Bad K → mean (unif (I → V)) (fun v => Λ (merge K τ v)) = c) (Inv : σ → Prop)
    (step : ∀ x s, Inv s → (∃ q : PMF (R x × σ), (∀ v, H v x s = q) ∧ ∀ r ∈ q.support, Inv r.2 ∧ ∀ i, rev s i → rev r.2 i) ∨
      ∃ (z : I) (ans : V → R x) (s' : σ), (∀ v, H v x s = .pure (ans (v z), s')) ∧ Inv s' ∧ rev s' z ∧ ∀ i, rev s i → rev s' i)
    (φ : α × σ → ℝ≥0∞) (hφ : ∀ a s, Inv s → Bad (rev s) → φ (a, s) = 0)
    (p : Prog Q R α) {s : σ} (hs : Inv s) {K : I → Prop} (τ : I → V) (hK : ∀ i, K i → rev s i) :
    mean (unif (I → V)) (fun v => Λ (merge K τ v) * mean (lawWith (H (merge K τ v)) p s) φ) =
      c * mean (unif (I → V)) fun v => mean (lawWith (H (merge K τ v)) p s) φ := by
  induction p generalizing s K τ with
  | ret a =>
    simp only [lawWith, mean_pure, mean_const]
    by_cases hb : Bad (rev s)
    · simp [hφ a s hs hb]
    · rw [mean_mul_const, hΛ K τ fun hk => hb (mono _ _ hK hk)]
  | draw d k ih =>
    simp only [lawWith, mean_bind, ← mean_mul]
    rw [mean_comm, mean_comm (unif _) d]
    refine congrArg _ (funext fun b => ?_)
    simp only [mean_mul]; exact ih b hs τ hK
  | ask x k ih =>
    rcases step x s hs with ⟨q, e, hq⟩ | ⟨z, ans, s', e, hs', hz, hr⟩
    · simp only [lawWith, mean_bind, e, ← mean_mul]
      rw [mean_comm, mean_comm (unif _) q]
      refine mean_congr _ fun r hr => ?_
      simp only [mean_mul]; exact ih r.1 (hq r hr).1 τ fun i hi => (hq r hr).2 i (hK i hi)
    · simp only [lawWith, mean_bind, e, mean_pure]
      by_cases hk : K z
      · simp only [merge, if_pos hk]
        exact ih (ans (τ z)) hs' τ fun i hi => hr i (hK i hi)
      · have em : ∀ a v, merge K τ (update v z a) = merge (fun i => K i ∨ i = z) (update τ z a) v := fun a v => by
          funext i
          by_cases hi : i = z
          · subst hi; simp [merge, hk]
          · simp [merge, hi]
        have ez : ∀ a v, merge (fun i => K i ∨ i = z) (update τ z a) v z = a := fun a v => by simp [merge]
        rw [mean_resample z, mean_resample z (fun v => mean (lawWith (H (merge K τ v)) (k (ans (merge K τ v z))) s') φ),
          ← mean_mul]
        refine congrArg _ (funext fun a => ?_)
        simp only [em, ez]
        exact ih (ans a) hs' _ fun i hi => hi.elim (fun h => hr i (hK i h)) fun h => h ▸ hz
end Hidden

section Fill
variable {Z ι V : Type} [Fintype V] [Nonempty V]
/-- A table of values drawn at their first use. -/
abbrev Table (Z V : Type) := Tab fun _ : Z => V
/-- The random oracle with uniform values. -/
abbrev fresh (Z V : Type) [Fintype V] [Nonempty V] : Z → Table Z V → PMF (V × Table Z V) := ro fun _ => unif V
theorem fresh_none {z : Z} {T : Table Z V} (h : T z = none) :
    fresh Z V z T = (unif V).map fun v => (v, update T z (some v)) := ro_none _ h
theorem fresh_some {z : Z} {T : Table Z V} {v : V} (h : T z = some v) : fresh Z V z T = .pure (v, T) := ro_some _ h
/-- The same with the points of a family read from `v`. -/
def reads (fam : ι → Z) (v : ι → V) (z : Z) (T : Table Z V) : PMF (V × Table Z V) :=
  if h : ∃ i, fam i = z then .pure (v h.choose, T) else fresh Z V z T
theorem reads_fam {fam : ι → Z} (hf : Injective fam) (v : ι → V) (i : ι) (T : Table Z V) :
    reads fam v (fam i) T = .pure (v i, T) := by
  have h : ∃ j, fam j = fam i := ⟨i, rfl⟩
  rw [reads, dif_pos h, hf h.choose_spec]
theorem reads_off {fam : ι → Z} (v : ι → V) {z : Z} (h : ∀ i, fam i ≠ z) (T : Table Z V) :
    reads fam v z T = fresh Z V z T := dif_neg fun ⟨i, e⟩ => h i e

/-- A host over a table, given what answers its cells: each call leaves the table alone or reads one cell. -/
def Over (h : (Z → Table Z V → PMF (V × Table Z V)) → (x : Q) → Table Z V × τ → PMF (R x × Table Z V × τ)) : Prop :=
  ∀ x, (∃ q : τ → PMF (R x × τ), ∀ cl T t, h cl x (T, t) = (q t).map fun r => (r.1, T, r.2)) ∨
    ∃ (z : Z) (e : V → R x), ∀ cl T t, h cl x (T, t) = (cl z T).map fun r => (e r.1, r.2, t)

variable {h : (Z → Table Z V → PMF (V × Table Z V)) → (x : Q) → Table Z V × τ → PMF (R x × Table Z V × τ)}
theorem reads_blind (ho : Over h) {fam : ι → Z} (v : ι → V) (ψ : α × τ → ℝ≥0∞) (p : Prog Q R α) {T T' : Table Z V} (t : τ)
    (hT : ∀ z, (∀ i, fam i ≠ z) → T z = T' z) :
    (mean (lawWith (h (reads fam v)) p (T, t)) fun r => ψ (r.1, r.2.2)) =
      mean (lawWith (h (reads fam v)) p (T', t)) fun r => ψ (r.1, r.2.2) := by
  induction p generalizing T T' t with
  | ret a => simp [lawWith]
  | draw d k ih => simp only [lawWith, mean_bind]; exact congrArg _ (funext fun b => ih b t hT)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases ho x with ⟨q, e⟩ | ⟨z, f, e⟩
    · simp only [e, mean_map]; exact congrArg _ (funext fun r => ih r.1 r.2 hT)
    · simp only [e, mean_map]
      by_cases hz : ∃ i, fam i = z
      · simp only [reads, dif_pos hz, mean_pure]; exact ih _ t hT
      · have hz' : ∀ i, fam i ≠ z := fun i e => hz ⟨i, e⟩
        rw [reads_off v hz', reads_off v hz']
        rcases e' : T' z with _ | w
        · rw [fresh_none e', fresh_none ((hT z hz').trans e'), mean_map, mean_map]
          refine congrArg _ (funext fun a => ih _ t fun y hy => ?_)
          by_cases hyz : y = z
          · subst hyz; simp
          · simp [update_of_ne hyz, hT y hy]
        · rw [fresh_some e', fresh_some ((hT z hz').trans e'), mean_pure, mean_pure]; exact ih _ t hT

/-- **Early draws.** The empty cells of a finite family may be drawn before the run. -/
theorem fill [Fintype ι] [DecidableEq ι] (ho : Over h) {fam : ι → Z} (hf : Injective fam) (ψ : α × τ → ℝ≥0∞) (p : Prog Q R α) (T : Table Z V) (t : τ) :
    (mean (lawWith (h (fresh Z V)) p (T, t)) fun r => ψ (r.1, r.2.2)) = mean (unif (ι → V)) fun v =>
      mean (lawWith (h (reads fam fun i => (T (fam i)).getD (v i))) p (T, t)) fun r => ψ (r.1, r.2.2) := by
  induction p generalizing T t with
  | ret a => simp [lawWith]
  | draw d k ih =>
    simp only [lawWith, mean_bind]
    rw [mean_comm]; exact congrArg _ (funext fun b => ih b T t)
  | ask x k ih =>
    simp only [lawWith, mean_bind]
    rcases ho x with ⟨q, e⟩ | ⟨z, f, e⟩
    · simp only [e, mean_map]
      rw [mean_comm]; exact congrArg _ (funext fun r => ih r.1 T r.2)
    · simp only [e, mean_map]
      by_cases hz : ∃ i, fam i = z
      · obtain ⟨i, rfl⟩ := hz
        simp only [reads_fam hf, mean_pure]
        rcases e' : T (fam i) with _ | w
        · rw [fresh_none e', mean_map, mean_resample i]
          refine congrArg _ (funext fun a => ?_)
          rw [ih]
          refine congrArg _ (funext fun v => ?_)
          have em : (fun j => (update T (fam i) (some a) (fam j)).getD (v j)) = fun j => (T (fam j)).getD (update v i a j) := by
            funext j
            by_cases hj : j = i
            · subst hj; simp [e']
            · simp [update_of_ne hj, update_of_ne (hf.ne hj)]
          simp only [em, Option.getD_none, update_self]
          exact reads_blind ho _ ψ _ t fun y hy => update_of_ne (hy i).symm _ _
        · rw [fresh_some e', mean_pure, ih]; simp
      · have hz' : ∀ i, fam i ≠ z := fun i e => hz ⟨i, e⟩
        simp only [reads_off _ hz']
        rw [mean_comm]
        refine mean_congr _ fun r hr => ?_
        rw [ih]
        have : ∀ i, r.2 (fam i) = T (fam i) := fun i => by
          rcases e' : T z with _ | w
          · rw [fresh_none e'] at hr
            obtain ⟨a, -, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 hr
            exact update_of_ne (hz' i) _ _
          · rw [fresh_some e'] at hr
            obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
            rfl
        simp only [this]

/-- Calls at different empty cells get uniform values. -/
theorem each_empty {n : ℕ} {pts : Fin n → Z} (hp : Injective pts) (T : Table Z V) (hT : ∀ i, T (pts i) = none)
    (g : (Fin n → V) → ℝ≥0∞) :
    (mean (lawWith (fresh Z V) (each n fun i => call (R := fun _ => V) (pts i)) T) fun r => g r.1) = mean (unif (Fin n → V)) g := by
  induction n generalizing T with
  | zero =>
    simp only [each_zero, mean_lawWith_pure]
    rw [show g = fun _ => g Fin.elim0 from funext fun v => congrArg g (Subsingleton.elim _ _), mean_const]
  | succ n ih =>
    rw [each_succ, mean_lawWith_call_seq, fresh_none (hT 0), mean_map]
    rw [← mean_unif_congr (Fin.consEquiv fun _ : Fin (n + 1) => V), mean_unif_prod]
    refine congrArg _ (funext fun a => ?_)
    simp only [mean_lawWith_seq, mean_lawWith_pure]
    exact ih (fun i j e => Fin.succ_injective _ (hp e)) _
      (fun i => by rw [update_of_ne (hp.ne (Fin.succ_ne_zero i))]; exact hT _) fun v => g (Fin.cons a v)
end Fill

end LowerBounds.Generic.Dispersed
