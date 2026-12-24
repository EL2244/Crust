import Common.OracleGames.Proof.WholeTop
import Common.Tools.Coupled
import Common.Tools.OracleTable
import Common.Hops.Proof.Basic
/-! # General tools: whole tables, two hosts until a bad state, values drawn early -/
noncomputable section
namespace Graupel.Outside
open Common Classical Finset Function
open scoped ENNReal
variable {Z Z' Q Q' α β σ τ ι Y : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {R' : Q' → Type}

/-- A bound for each whole table gives a bound for tables drawn as they are read. -/
theorem lazy_le_of_fixed [∀ z, Countable (V z)] (ν : (z : Z) → PMF (V z)) (c : Prog Z V α) (c' : Prog Z V β)
    (F : α → ℝ≥0∞) (F' : β → ℝ≥0∞) (h : ∀ g, mean (fixed g c) F ≤ mean (fixed g c') F') :
    mean (lazy ν c fun _ => none) F ≤ mean (lazy ν c' fun _ => none) F' := by
  let _ : ∀ z, MeasurableSpace (V z) := fun _ => ⊤
  have _ : ∀ z, DiscreteMeasurableSpace (V z) := fun _ => ⟨fun _ => trivial⟩
  unfold mean at *
  rw [Common.drawn _ _ _ ν c F, Common.drawn _ _ _ ν c' F']
  exact MeasureTheory.lintegral_mono h
/-- Two hosts that agree until the second is bad. -/
theorem until_bad {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop} {Bad : τ → Prop}
    (stays : ∀ x t, Bad t → ∀ r ∈ (h' x t).support, Bad r.2)
    (hh : ∀ x s t, Inv s t → ¬ Bad t → Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Bad t ∨ Inv s t) :
    Coupled (fun r r' => Bad r'.2 ∨ r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) := by
  have bad (c : Prog Q R α) {β : Type} (l : PMF β) (Rel : β → α × τ → Prop) (t) (hb : Bad t) :
      Coupled (fun r r' => Bad r'.2 ∨ Rel r r') 1 0 l (lawWith h' c t) :=
    Coupled.of_forall _ fun b hb' _ => .inl (lawWith_inv (Inv := Bad) stays c hb b hb')
  induction c generalizing s t with
  | ret a => exact Coupled.pure (hs.imp id fun i => ⟨rfl, i⟩)
  | draw l k ih =>
    simpa [lawWith] using (Coupled.refl l).bind (f := fun b => lawWith h (k b) s) (f' := fun b => lawWith h' (k b) t)
      fun b b' e => by subst e; exact ih b hs
  | ask x k ih =>
    by_cases hb : Bad t
    · exact bad _ _ _ t hb
    simpa [lawWith] using (hh x s t (hs.resolve_left hb) hb).bind (f := fun r => lawWith h (k r.1) r.2)
      (f' := fun r => lawWith h' (k r.1) r.2) fun r r' e => by
        rcases e with e | ⟨e1, e2⟩
        · exact bad _ _ _ _ e
        · have := ih r.1 (.inr e2); rwa [e1] at this ⊢
/-- Two hosts that agree on related states. -/
theorem alongside {h : (x : Q) → σ → PMF (R x × σ)} {h' : (x : Q) → τ → PMF (R x × τ)} {Inv : σ → τ → Prop}
    (hh : ∀ x s t, Inv s t → Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (h x s) (h' x t))
    (c : Prog Q R α) {s : σ} {t : τ} (hs : Inv s t) :
    Coupled (fun r r' => r.1 = r'.1 ∧ Inv r.2 r'.2) 1 0 (lawWith h c s) (lawWith h' c t) :=
  (until_bad (Bad := fun _ => False) (fun _ _ b => b.elim)
    (fun x s t i _ => (hh x s t i).mono (fun _ _ r => .inr r) le_rfl le_rfl) c (.inr hs)).mono
    (fun _ _ r => r.resolve_left id) le_rfl le_rfl
theorem couple_congr {Rel : α → β → Prop} {p q : PMF α} {p' q' : PMF β} {k ε : ℝ≥0∞} (e : p = q) (e' : p' = q')
    (c : Coupled Rel k ε q q') : Coupled Rel k ε p p' := e ▸ e' ▸ c
theorem couple_le {Rel : α → β → Prop} {p : PMF α} {p' : PMF β} (c : Coupled Rel 1 0 p p') {F : α → ℝ≥0∞} {F' : β → ℝ≥0∞}
    (h1 : ∀ a, F a ≤ 1) (h : ∀ a b, Rel a b → F a ≤ F' b) : mean p F ≤ mean p' F' := by simpa using c F F' h1 h
/-- One law under two maps. -/
theorem coupled_maps {γ : Type} {Rel : α → β → Prop} (l : PMF γ) (f : γ → α) (g : γ → β) (h : ∀ c ∈ l.support, Rel (f c) (g c)) :
    Coupled Rel 1 0 (l.map f) (l.map g) := fun F F' _ hF => by
  rw [one_mul, add_zero, mean_map, mean_map]; exact mean_mono _ fun c hc => hF _ _ (h c hc)

/-! ## Private oracles under fixed functions -/
/-- Calls of the first family get the values of f. -/
def filled (f : (z : Z) → V z) : (c : Z ⊕ Z') → Prog Z' V' (Two V V' c) | .inl z => pure (f z) | .inr z => call z
theorem fixed_keeps (f : (z : Z) → V z) (ν : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (T : Tab V') :
    fixed f (p.serve (keeps ν) T) = lawWith (ro ν) (p.via (filled f)) T := by
  rw [fixed_serve, lawWith_via]
  congr 1; funext c T
  rcases c with z | z
  · rfl
  · show _ = lawWith (ro ν) (call z) T
    rw [lawWith_call]
    cases h : T z with
    | some v => rw [ro_some ν h]; simp only [keeps, h]; rfl
    | none => rw [ro_none ν h]; simp only [keeps, h]; rfl
theorem fixed_map' (g : (z : Z) → V z) (p : Prog Z V α) (f : α → β) : fixed g (f <$> p) = (fixed g p).map f :=
  fixed_bind' g p _
theorem fixed_pure' (g : (z : Z) → V z) (a : α) : fixed g (pure a) = PMF.pure a := rfl
theorem fixed_each_pure {n : ℕ} (g : (z : Z) → V z) (f : Fin n → Prog Z V α) (v : Fin n → α)
    (e : ∀ i, fixed g (f i) = .pure (v i)) : fixed g (each n f) = .pure v := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, Prog.bind_eq, fixed_bind', e, PMF.pure_bind, Prog.bind_eq, fixed_bind', ih _ (fun i => v i.succ) fun i => e _,
      PMF.pure_bind]
    show PMF.pure (Fin.cons (v 0) (Fin.tail v)) = _
    rw [Fin.cons_self_tail]
theorem ro_at {ν : (z : Z) → PMF (V z)} {x : Z} {T : Tab V} {r : V x × Tab V} (hr : r ∈ (ro ν x T).support) : r.2 x = some r.1 := by
  rw [(mem_ro _ hr).1, update_self]
theorem ro_off {ν : (z : Z) → PMF (V z)} {x z : Z} {T : Tab V} {r : V x × Tab V} (hr : r ∈ (ro ν x T).support) (e : z ≠ x) :
    r.2 z = T z := by rw [(mem_ro _ hr).1, update_of_ne e]
theorem mean_fixed_aside (f : (z : Z) → V z) (ν : (z : Z') → PMF (V' z)) (p : Prog (Z ⊕ Z') (Two V V') α) (φ : α → ℝ≥0∞) :
    mean (fixed f (aside ν p)) φ = mean (lawWith (ro ν) (p.via (filled f)) fun _ => none) fun r => φ r.1 := by
  rw [aside, fixed_map', fixed_keeps, mean_map]
theorem lawWith_each_pure {n : ℕ} (h : (x : Q) → σ → PMF (R x × σ)) (f : Fin n → Prog Q R α) (v : Fin n → α) (s : σ)
    (e : ∀ i, lawWith h (f i) s = .pure (v i, s)) : lawWith h (each n f) s = .pure (v, s) := by
  induction n with
  | zero => rw [Subsingleton.elim v Fin.elim0]; rfl
  | succ n ih =>
    rw [each_succ, lawWith_seq, e, PMF.pure_bind, lawWith_seq, ih _ (fun i => v i.succ) fun i => e _, PMF.pure_bind]
    show PMF.pure (Fin.cons (v 0) (Fin.tail v), s) = _
    rw [Fin.cons_self_tail]
/-- What each action keeps, all of them keep. -/
theorem lawWith_each_inv {n : ℕ} (h : (x : Q) → σ → PMF (R x × σ)) (f : Fin n → Prog Q R α) {Inv : σ → Prop}
    (e : ∀ i s, Inv s → ∀ r ∈ (lawWith h (f i) s).support, Inv r.2) (s : σ) (hs : Inv s) :
    ∀ r ∈ (lawWith h (each n f) s).support, Inv r.2 := by
  induction n generalizing s with
  | zero => intro r hr; rw [each_zero, mem_lawWith_pure] at hr; exact hr ▸ hs
  | succ n ih =>
    intro r hr
    rw [each_succ, mem_lawWith_seq] at hr
    obtain ⟨x, hx, hr⟩ := hr
    rw [mem_lawWith_seq] at hr
    obtain ⟨y, hy, hr⟩ := hr
    rw [mem_lawWith_pure] at hr
    exact hr ▸ ih _ (fun i => e _) _ (e 0 s hs x hx) y hy

/-! ## Counts -/
theorem calls_mono {o : Q → Bool} {p : Prog Q R α} {n m : ℕ} (h : Law.Calls o p n) (l : n ≤ m) : Law.Calls o p m := by
  induction p generalizing n m with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (h b hb) l
  | ask x k ih => exact ⟨h.1.trans l, fun r => ih r (h.2 r) (by omega)⟩
theorem calls_serve {o : Q → Bool} {o' : Q' → Bool} {h : (x : Q) → σ → Prog Q' R' (R x × σ)}
    (hh : ∀ x s, Law.Calls o' (h x s) (o x).toNat) {p : Prog Q R α} {n : ℕ} (hp : Law.Calls o p n) (s : σ) :
    Law.Calls o' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (hp b hb) s
  | ask x k ih => exact Hop.calls_le (hh x s) (fun r => ih r.1 (hp.2 r.1) r.2) (by have := hp.1; omega)
theorem calls_map {o : Q → Bool} {p : Prog Q R α} {n : ℕ} (f : α → β) (h : Law.Calls o p n) : Law.Calls o (f <$> p) n :=
  Hop.calls_le (f := fun a => pure (f a)) (m := 0) h (fun _ => trivial) le_rfl

/-! ## Uniform tables -/
section
variable [Fintype ι] [DecidableEq ι] [Fintype Y] [Nonempty Y]
theorem resample (i : ι) (f : (ι → Y) → ℝ≥0∞) :
    mean (unif (ι → Y)) f = mean (unif Y) fun v => mean (unif (ι → Y)) fun g => f (update g i v) := by
  let e : Y × (ι → Y) ≃ Y × (ι → Y) := Involutive.toPerm (fun y => (y.2 i, update y.2 i y.1)) fun y => by simp
  have := mean_unif_equiv e fun y => f y.2
  rw [mean_unif_prod, mean_unif_prod] at this
  exact (this.trans (mean_const _ (mean (unif (ι → Y)) f))).symm
theorem mean_unif_at (i : ι) (f : Y → ℝ≥0∞) : mean (unif (ι → Y)) (fun g => f (g i)) = mean (unif Y) f := by
  rw [resample i]; simp
/-- Two uniform tables, read at disjoint places, are one uniform table. -/
theorem mean_merge (P : ι → Prop) (f : (ι → Y) → ℝ≥0∞) :
    mean (unif (ι → Y)) (fun a => mean (unif (ι → Y)) fun b => f fun i => if P i then a i else b i) = mean (unif (ι → Y)) f := by
  let e : (ι → Y) × (ι → Y) ≃ (ι → Y) × (ι → Y) := Involutive.toPerm
    (fun y => (fun i => if P i then y.1 i else y.2 i, fun i => if P i then y.2 i else y.1 i)) fun y => by
      ext i <;> by_cases h : P i <;> simp [h]
  have := mean_unif_equiv e fun y => f y.1
  rw [mean_unif_prod, mean_unif_prod] at this
  exact this.trans (congrArg _ (funext fun a => mean_const _ (f a)))
/-- Values at many points may be drawn before the run. -/
theorem fill_early (ν : (z : Z) → PMF (V z)) (pt : ι → Z) (c : (i : ι) → Y → V (pt i)) (hν : ∀ i, ν (pt i) = (unif Y).map (c i))
    (put : (ι → Y) → Finset ι → Tab V) (T : Tab V) (h0 : ∀ w, put w ∅ = T)
    (h1 : ∀ w S i a, i ∉ S → put (update w i a) (insert i S) = update (put w S) (pt i) (some (c i a)))
    (h2 : ∀ w S i, i ∉ S → put w S (pt i) = none) (p : Prog Z V α) (φ : α → ℝ≥0∞) (S : Finset ι) :
    mean (lawWith (ro ν) p T) (fun r => φ r.1) = mean (unif (ι → Y)) fun w => mean (lawWith (ro ν) p (put w S)) fun r => φ r.1 := by
  induction S using Finset.induction_on with
  | empty => simp only [h0, mean_const]
  | insert i S hi ih =>
    rw [ih, resample i fun w => mean (lawWith (ro ν) p (put w (insert i S))) fun r => φ r.1, mean_comm]
    refine congrArg _ (funext fun w => ?_)
    rw [ro_early ν (pt i) p _ (h2 w S i hi) (φ := fun r => φ r.1) fun _ _ _ => rfl, hν, mean_map]
    simp only [h1 _ _ _ _ hi]
end
end Graupel.Outside
