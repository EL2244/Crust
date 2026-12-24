import Quantum.Extract.Proof.ExactTable
import Quantum.Extract.Proof.ExactServe
import Quantum.Proof.BuiltTableOwn
import Quantum.Lift.Proof.Mixture
/-! # The simulated player keeps its counts, and with no extraction the simulation is exact -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Quantum.Extract
open Classical Common Matrix Function Finset
open scoped ENNReal
variable {C T Q Y α σ : Type} {R : Q → Type} {S : Regs}

section
variable {B : Type} [Fintype B] [Nonempty B] {op : B → Matrix S.Basis S.Basis ℂ} {k : B → Tree S Q R α}
theorem one_eq {n : Type} (i j : DecidableEq n) : @OfNat.ofNat (Matrix n n ℂ) 1 (@One.toOfNat1 _ (@Matrix.one _ _ i _ _)) =
    @OfNat.ofNat (Matrix n n ℂ) 1 (@One.toOfNat1 _ (@Matrix.one _ _ j _ _)) := by rw [Subsingleton.elim i j]
theorem caps_measuring {o ok q d n} (h : ∑ b, (op b)ᴴ * op b = 1) (hk : ∀ b, (k b).Caps o ok q d n) :
    (measuring op k).Caps o ok q d n := ⟨(Equiv.sum_comp _ fun b => (op b)ᴴ * op b).trans h, fun _ => hk _⟩
theorem form_measuring (h : (x : Q) → σ → PMF (R x × σ)) (val φ ψ s) :
    (measuring op k).form h val φ ψ s = ∑ b, (k b).form h val φ (op b *ᵥ ψ) s :=
  Equiv.sum_comp _ fun b => (k b).form h val φ (op b *ᵥ ψ) s
end
variable [Fintype C] [LinearOrder C] [Fintype Y] [Inhabited Y] (mark : C → Y → T)
theorem caps_compress {t : Player S C T Y R α} {o : Q → Bool} {c : Q → Bool} {j q d n : ℕ} (L : Finset C)
    (ht : t.Caps (fun | .other x => c x | _ => false) (Slot o j) q d n) : (compress mark t L).Caps c (Law.Plain o · j) q d n := by
  induction t generalizing q d n L with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b L (ht b hb)
  | ask x k ih =>
    cases x with
    | hash x => exact caps_measuring ((look_keeps L x).trans (one_eq _ _)) fun v => ih _ _ (ht.2 _)
    | extract τ => exact caps_measuring ((find_keeps _).trans (one_eq _ _)) fun v => ih _ _ (ht.2 _)
    | other x => exact ⟨ht.1, fun r => ih r L (ht.2 r)⟩
  | act m op k ih => exact ⟨(onOwn_keeps ht.1).trans (one_eq _ _), fun i => ih i L (ht.2 i)⟩
  | layer l f k ih =>
    exact ⟨(Fin.sum_univ_one _).trans ((query_keeps l f L).trans (one_eq _ _)), fun _ =>
      ⟨fun x => plain_rest (S := regs S C Y) (ht.1 x), ht.2.1, ht.2.2.1, ih L ht.2.2.2⟩⟩
theorem stays : Stays := fun _ _ _ _ _ _ _ _ _ _ _ mark _ ψ _ _ _ _ _ _ L => ⟨mass_empty ψ, caps_compress mark L⟩
theorem caps_skip {t : Player S C T Y R α} {ok q d} (ht : t.Caps (fun _ => false) ok q d 0) :
    (skip t).Caps (fun _ => false) ok q d 0 := by
  induction t generalizing q d with
  | ret a => trivial
  | draw p k ih => exact fun b hb => ih b (ht b hb)
  | ask x k ih =>
    cases x with
    | hash x => exact ⟨ht.1, fun y => ih y (ht.2 y)⟩
    | extract τ => exact ih _ (ht.2 _)
    | other x => exact ⟨ht.1, fun r => ih r (ht.2 r)⟩
  | act m op k ih => exact ⟨ht.1, fun i => ih i (ht.2 i)⟩
  | layer l f k ih => exact ⟨ht.1, ht.2.1, ht.2.2.1, ih ht.2.2.2⟩

variable (host : (x : Q) → σ → PMF (R x × σ)) (val : σ → Prog Q R S.V → S.V) (φ : α × σ → ℝ≥0∞)
/-- The host beside the fixed function H. -/
def beneath (H : C → Y) : (x : Call C T Q) → σ → PMF (x.Reply Y R × σ)
  | .hash c, s => .pure (H c, s)
  | .extract _, s => .pure (none, s)
  | .other x, s => host x s
def valued (H : C → Y) (s : σ) (f : Code C T Y R S.V) : S.V := hashed f (full H) + val s (rest (S := regs S C Y) f)
theorem turn_turn (L : Finset C) (χ : (regs S C Y).Basis → ℂ) : onDB (turn L) *ᵥ (onDB (turn L) *ᵥ χ) = χ := by
  rw [mulVec_mulVec, onDB_mul, turn_mul, onDB_one, one_mulVec]
/-- The run on compressed databases is the sum of the runs on the tables. -/
theorem form_tab (t : Player S C T Y R α) (L : Finset C) (Ψ : (C → Y) → S.Basis → ℂ) (s : σ) :
    Tree.form (S := regs S C Y) host val φ (compress mark (skip t) L) (onDB (turn L) *ᵥ tab Ψ) s =
      ∑ H, t.form (beneath host H) (valued val H) φ (Ψ H) s := by
  induction t generalizing L Ψ s with
  | ret a =>
    have m : mass (onDB (turn L) *ᵥ tab Ψ) = ∑ H, mass (Ψ H) := by
      rw [mass_keeps (by rw [onDB_conj, turn_conj, onDB_mul, turn_mul, onDB_one]; exact one_eq _ _), mass_eq, sum_comm]
      refine (sum_of_injOn full (full_injective.injOn) (fun _ _ => mem_univ _) (fun D _ hD => ?_) fun H _ => ?_).symm
      · exact sum_eq_zero fun b _ => by
          rw [tab_other Ψ (z := mk b D) fun H e => hD ⟨H, by simp, Eq.symm e⟩]; simp
      · exact sum_congr rfl fun b _ => by rw [tab_full]
    show φ (a, s) * .ofReal _ = ∑ H, φ (a, s) * .ofReal (mass (Ψ H))
    rw [m, ENNReal.ofReal_sum_of_nonneg fun H _ => mass_nonneg _, mul_sum]
  | draw p k ih =>
    show ∑' b, p b * Tree.form (S := regs S C Y) host val φ (compress mark (skip (k b)) L) _ s = ∑ H, ∑' b, p b * _
    simp only [ih, mul_sum]
    exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  | ask x k ih =>
    cases x with
    | hash c =>
      have step (v : Y ⊕ Y) : look L c v *ᵥ (onDB (turn L) *ᵥ tab Ψ) = onDB (turn (insert c L)) *ᵥ (onDB (settle c v) *ᵥ tab Ψ) := by
        rw [look, ← onDB_mul, ← onDB_mul, ← mulVec_mulVec, ← mulVec_mulVec, turn_turn]
      show Tree.form (S := regs S C Y) host val φ (measuring _ _) _ s = ∑ H : C → Y, ∑' r : Y × σ, PMF.pure (H c, s) r * (k r.1).form (beneath host H) (valued val H) φ (Ψ H) r.2
      rw [form_measuring, Fintype.sum_sum_type]
      simp only [step, settle_inr_tab, mulVec_zero, form_zero, sum_const_zero, add_zero, tsum_pure_mul']
      simp only [settle, part_tab, Sum.elim_inl, id]
      rw [sum_congr rfl fun y _ => ih y (insert c L) _ s, sum_comm]
      refine sum_congr rfl fun H _ => ?_
      rw [sum_eq_single (H c)]
      · rw [if_pos (show full H c = some (H c) from rfl)]
      · intro y _ hy
        rw [if_neg fun e : full H c = some y => hy (Option.some_injective _ e).symm, form_zero]
      · simp
    | extract τ =>
      show Tree.form (S := regs S C Y) host val φ (compress mark (skip (k none)) L) _ s = ∑ H : C → Y, ∑' r : Option C × σ, PMF.pure (none, s) r * (k r.1).form (beneath host H) (valued val H) φ (Ψ H) r.2
      simp only [tsum_pure_mul']
      exact ih none L Ψ s
    | other x =>
      show ∑' r, host x s r * Tree.form (S := regs S C Y) host val φ (compress mark (skip (k r.1)) L) _ r.2 = ∑ H, ∑' r, host x s r * _
      simp only [ih, mul_sum]
      exact Summable.tsum_finsetSum fun _ _ => ENNReal.summable
  | act m op k ih =>
    show ∑ i, Tree.form (S := regs S C Y) host val φ (compress mark (skip (k i)) L) (onOwn (op i) *ᵥ _) s = ∑ H, ∑ i, _
    rw [sum_comm]
    refine sum_congr rfl fun i _ => ?_
    rw [mulVec_mulVec, ← onDB_onOwn, ← mulVec_mulVec, onOwn_tab, ih]
  | layer l f k ih =>
    show ∑ _i : Fin 1, Tree.form (S := regs S C Y) host val φ (compress mark (skip k) L) (shift (S := regs S C Y) l _ (query L l f *ᵥ _)) s = _
    rw [Fin.sum_univ_one, query, ← mulVec_mulVec, ← mulVec_mulVec, turn_turn, adds_tab, shift_onDB, shift_tab, ih]
    exact sum_congr rfl fun H _ => by rw [shift_shift]; rfl
theorem law_lift (H : C → Y) (g : Prog Q R α) (s : σ) : lawWith (beneath (T := T) host H) (lift g) s = lawWith host g s := by
  induction g generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih => exact congrArg (host x s).bind (funext fun r => ih r.1 r.2)
theorem law_fixSide (H : C → Y) (p : Code C T Y R α) (s : σ) : lawWith host (fixSide (V := fun _ : C => Y) H <|
    p.via fun | .hash c => call (Sum.inr c) | .extract _ => pure none | .other x => call (Sum.inl x)) s =
      lawWith (beneath host H) p s := by
  induction p generalizing s with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext fun b => ih b s)
  | ask x k ih =>
    cases x with
    | hash c => exact (ih (H c) s).trans (PMF.pure_bind (H c, s) fun r => lawWith (beneath host H) (k r.1) r.2).symm
    | extract τ => exact (ih none s).trans (PMF.pure_bind (none, s) fun r => lawWith (beneath host H) (k r.1) r.2).symm
    | other x => exact congrArg (host x s).bind (funext fun r => ih r.1 r.2)
theorem exact : Exact := by
  intro C T Q Y α σ R S _ _ _ _ mark t ψ o j q d host s hψ ht hs
  let val : σ → Prog Q R S.V → S.V := value host
  have hv : ∀ f s, Law.Plain o f j → lawWith host f s = .pure (val s f, s) := fun f s u => Lifting.law_value hs u s
  have hv' (H : C → Y) : ∀ f s, Slot o j f → lawWith (beneath (T := T) host H) f s = .pure (valued val H s f, s) := by
    rintro f s (⟨c, e, rfl⟩ | ⟨g, hg, rfl⟩)
    · exact (PMF.pure_bind (H c, s) _).trans (congrArg (fun v => PMF.pure (v, s)) (add_zero _).symm)
    · rw [law_lift, hv g s hg, valued, hashed_lift, rest_lift (S := regs S C Y), zero_add]
  refine Lifting.eq_of_means fun φ => ?_
  have c' := caps_compress mark (c := fun _ => false) ∅ (t := skip t) (o := o) (j := j) (q := q) (d := d) (n := 0)
    (by convert caps_skip ht using 2 with x; cases x <;> rfl)
  have right := mean_eq_form (S := regs S C Y) host val φ c' hv ((mass_empty (C := C) (Y := Y) ψ).trans hψ) s
  rw [empty_eq, form_tab, ← empty_eq] at right
  refine Eq.trans ?_ right.symm
  rw [real, ← same_whole (i := inferInstance) _ σ host s]
  show ∑' a, ((unif (C → Y)).bind _) a * φ a = _
  rw [tsum_bind_mul', tsum_fintype]
  refine sum_congr rfl fun H _ => ?_
  rw [form_smul, ← mean_eq_form _ _ φ ht (hv' H) hψ s]
  refine congrArg₂ _ ?_ (congrArg (fun p : PMF (α × σ) => ∑' a, p a * φ a) (law_fixSide host H _ s))
  have N : (0 : ℝ) < Fintype.card Y := by exact_mod_cast Fintype.card_pos
  rw [PMF.uniformOfFintype_apply, norm_pow, ← pow_mul, mul_comm, pow_mul, norm_div, norm_one, Complex.norm_real,
    Real.norm_eq_abs, div_pow, sq_abs, Real.sq_sqrt N.le, one_pow, one_div, inv_pow, ENNReal.ofReal_inv_of_pos (pow_pos N _),
    Fintype.card_fun, ENNReal.ofReal_pow N.le, ENNReal.ofReal_natCast, Nat.cast_pow]
end Quantum.Extract
