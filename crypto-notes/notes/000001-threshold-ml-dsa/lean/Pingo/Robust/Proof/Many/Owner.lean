import Pingo.Robust.Proof.Many.Side
import Pingo.Robust.Proof.Owner.Hides
import Pingo.Robust.Proof.Rings.Tosses

/-! # Many signer sets: the simulator, tests with no showing, and guesses -/
noncomputable section
namespace Pingo.Robust.Proof.Many
open Finset Function Classical Common Common.Subgaussian Seeds Seeds.Proof Robust.Owner Proof.Owner Proof.Rings
open scoped Polynomial ENNReal
variable {ι W M F B α β : Type} {n d : ℕ} [Field F] [Fintype W] [Fintype M] [Fintype B] [Nonempty B]

/-! ## One set, call by call -/
section One
variable {S : Setting W M F n d} {π : Places n F} {fe : B → F} {γ : ℝ≥0∞}

/-- Protocol and simulator differ on tests alone, by `1/|𝔽|` for each. -/
lemma step_call [Fintype F] (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (x : Call W M F n) {r b μ} (f : Fit S π r b μ) :
    Step (fun x P r => stepOf S π P x r) (S.simulate π) (Fit S π) β x r b μ (x.tests.toNat * (Fintype.card F : ℝ≥0∞)⁻¹) := by
  obtain ⟨l, rfl, h⟩ := f
  cases x with
  | value m => exact (step_value h m).mono zero_le
  | «show» w s χ => exact (step_show hC hn h w s χ).mono zero_le
  | test j x y => exact (step_test hC hn h j x y).mono (by split_ifs <;> simp [Call.tests])

variable (S π fe) in
/-- No test and no guess has been noted, the polynomials are independent, and each blind with no showing has its first distribution. -/
def Calm (u : ((W → Option (Scene M F)) × Prop) × Prop) (μ : PMF (W ⊕ M → F[X])) : Prop :=
  ∃ r l, u = ((r, False), False) ∧ μ = Subgaussian.pi l ∧ ∀ w, r w = none → l (.inl w) = first S π fe (.inl w)

/-- A call whose answer reads no blind of a summary that is still unshown costs nothing. -/
lemma rare_quiet {x : Call W M F n ⊕ Finset W × F} {u} {r : W → Option (Scene M F)} {l : W ⊕ M → PMF F[X]}
    (hl : ∀ w, r w = none → l (.inl w) = first S π fe (.inl w)) (a : (W ⊕ M → F[X]) → Two (Call.Ans d) (fun _ => Prop) x)
    (e : ∀ P ∈ (Subgaussian.pi l).support, guessOf S π P x u = (a P, (r, False), False))
    (ha : ∀ P P', (∀ m, P (.inr m) = P' (.inr m)) → (∀ w, r w ≠ none → P (.inl w) = P' (.inl w)) → a P = a P') :
    Rare (fun x P u => guessOf S π P x u) (Calm S π fe) x u (Subgaussian.pi l) 0 := fun Φ ε _ H => by
  rw [zero_add]
  exact (mean_congr _ fun P hP => by simp only [e P hP]).le.trans
    (quiet π fe hl a (fun b => Φ b ((r, False), False)) ha fun b l hl => H b _ _ ⟨r, l, rfl, rfl, hl⟩)

/-- A test or a guess is noted with chance at most `γ`, and other calls note nothing. -/
lemma rare_call (hC : #S.corrupt ≤ d) (hn : d + 2 ≤ n) (hγ : ∀ x, piece fe x ≤ γ) (x : Call W M F n ⊕ Finset W × F) {u μ} (f : Calm S π fe u μ) :
    Rare (fun x P u => guessOf S π P x u) (Calm S π fe) x u μ ((x.elim Call.tests fun _ => false).toNat * γ + x.isRight.toNat * γ) := by
  obtain ⟨r, l, rfl, rfl, hl⟩ := f
  rcases x with (v | ⟨w, s, χ⟩ | ⟨j, x, y⟩) | ⟨s, y⟩
  · exact (rare_quiet hl (fun P => (P (.inr v)).eval 0) (fun _ _ => rfl) fun P P' a _ => by rw [a]).mono zero_le
  · by_cases h : S.Shows (fun w => (r w).map (·.mask)) w s
    · refine (rare_quiet (r := update r w (some s)) (fun w' z => hl w' ?_) (fun P => (stepOf S π P (.show w s χ) (r, False)).1)
        (fun P _ => by simp only [guessOf, stepOf, if_pos h]) fun P P' a b => ?_).mono zero_le
      · rwa [update_of_ne (by rintro rfl; simp at z)] at z
      · simp only [stepOf, if_pos h]
        rw [a, b w (by simp)]
    · exact (rare_quiet hl (fun _ => none) (fun P _ => by simp only [guessOf, stepOf, if_neg h]) fun _ _ _ _ => rfl).mono zero_le
  · by_cases h : ∃ p, ∃ i ∈ x p, r i.sm = none
    · refine (Rare.of_bad (a := False) _ (guess_le π fe hC hn hγ hl (j := j) y h) (fun P _ z => ?_) ⟨r, l, rfl, rfl, hl⟩).mono (by simp [Call.tests])
      simp only [guessOf, stepOf, eq_false z, false_and, or_false]
    · refine (rare_quiet hl (fun P => S.Tests j x ∧ y = ∑ p, (x p).elim 0 (termOf π P r j)) (fun P _ => ?_)
        fun P P' a b => by rw [terms_congr π a b h]).mono zero_le
      simp only [guessOf, stepOf, eq_false h, and_false, or_false]
  · by_cases h : ∃ w ∈ s, S.owner (.inl w) ∉ S.corrupt ∧ r w = none
    · refine (Rare.of_bad (a := False) _ (sum_le π fe hC hn hγ hl y h) (fun P _ z => ?_) ⟨r, l, rfl, rfl, hl⟩).mono (by simp)
      simp only [guessOf, eq_false z, false_and, or_false]
    · refine (rare_quiet hl (fun P => y = ∑ w ∈ s, if r w = none then value (without (S.owner (.inl w)) (S.known (.inl w))) else (P (.inl w)).eval 0)
        (fun P hP => ?_) fun P P' _ e => congrArg (y = ·) (sum_congr rfl fun w _ => ite_congr rfl (fun _ => rfl) fun z => by rw [e w z])).mono zero_le
      simp only [guessOf, eq_false h, and_false, or_false]
      rw [sum_congr rfl fun w hw => show (P (.inl w)).eval 0 = if r w = none then _ else _ by
        split_ifs with z
        · exact value_corrupt π fe (not_not.1 fun o => h ⟨w, hw, o, z⟩) (hl w z ▸ mem_pi hP _)
        · rfl]

variable (S π fe) in
/-- The polynomials of one set are independent. -/
lemma polys : (unif (W ⊕ M → Sets n d → B)).map (fun t => S.poly π fun u => fe ∘ t u) = Subgaussian.pi (first S π fe) := by
  unfold first
  rw [pi_map, ← unif_eq_pi]
  rfl
end One

/-! ## All sets -/
variable [Fintype ι] (π : ι → Places n F) (S : ι → Setting W M F n d) (fe : B → F)

/-- The polynomials of all sets are independent. -/
lemma all_polys : (Subgaussian.pi fun _ : ι => unif (W ⊕ M → Sets n d → B)).map (fun t i => (S i).poly (π i) fun u => fe ∘ t i u) =
    Subgaussian.pi fun i => Subgaussian.pi (first (S i) (π i) fe) := by
  simp only [← polys, pi_map]

/-- The protocols, side by side, run on the polynomials. The strings of all sets have the joint distribution `ν`. -/
lemma reals_run (ν : PMF (ι → W ⊕ M → Sets n d → B)) (A : Prog (ι × Call W M F n) (fun x => Call.Ans d x.2) α) :
    ((ν.map fun t i => (fun u => fe ∘ t i u, fun _ => none, False)).bind fun u => (lawWith
      (sideBySide (fun i => ((S i).real (π i) fe).start) fun i => ((S i).real (π i) fe).answer).answer A u).map Prod.fst) =
    (ν.map fun t i => (S i).poly (π i) fun u => fe ∘ t i u).bind fun P =>
      (lawWith (fun x r => .pure (tapes (fun i x P r => stepOf (S i) (π i) P x r) x P r)) A fun _ => (fun _ => none, False)).map fun z => z.1 :=
  tapes_run _ ν (fun t r => (fun u => fe ∘ t u, r)) (fun i t => (S i).poly (π i) fun u => fe ∘ t u) _
    (fun i x t r => by simp only [← step_eq]; rfl) A _ (fun a _ => a) fun _ _ _ => rfl

/-- The same with guesses. The result may read what was noted under each name. -/
lemma guessings_run (ν : PMF (ι → W ⊕ M → Sets n d → B))
    (A : Prog (ι × (Call W M F n ⊕ Finset W × F)) (fun x => Two (Call.Ans d) (fun _ => Prop) x.2) α) (out : α → (ι → Prop × Prop) → β) :
    ((ν.map fun t i => ((fun u => fe ∘ t i u, fun _ => none, False), False)).bind fun u => (lawWith
      (sideBySide (σ := ((W ⊕ M → Sets n d → F) × (W → Option (Scene M F)) × Prop) × Prop) (fun i => ((S i).guessing (π i) fe).start)
        fun i => ((S i).guessing (π i) fe).answer).answer A u).map fun z => out z.1 fun i => ((z.2 i).1.2.2, (z.2 i).2)) =
    (ν.map fun t i => (S i).poly (π i) fun u => fe ∘ t i u).bind fun P =>
      (lawWith (fun x r => .pure (tapes (fun i x P r => guessOf (S i) (π i) P x r) x P r)) A fun _ => ((fun _ => none, False), False)).map
        fun z => out z.1 fun i => ((z.2 i).1.2, (z.2 i).2) := by
  refine tapes_run _ ν (fun t (r : (_ × Prop) × Prop) => ((fun u => fe ∘ t u, r.1), r.2)) (fun i t => (S i).poly (π i) fun u => fe ∘ t u)
    ((fun _ => none, False), False) (fun i x t r => ?_) A (fun z => out z.1 fun i => ((z.2 i).1.2.2, (z.2 i).2)) (fun a r => out a fun i => ((r i).1.2, (r i).2)) fun _ _ _ => rfl
  rcases x with x | ⟨s, y⟩
  · simp only [Setting.guessing, Setting.real, PMF.pure_map, step_eq]
    rfl
  · rfl

/-- With independent strings the protocols run on independent polynomials. -/
lemma reals_law (A : Prog (ι × Call W M F n) (fun x => Call.Ans d x.2) α) :
    (sideBySide (fun i => ((S i).real (π i) fe).start) fun i => ((S i).real (π i) fe).answer).law A =
    (Subgaussian.pi fun i => Subgaussian.pi (first (S i) (π i) fe)).bind fun P =>
      (lawWith (fun x r => .pure (tapes (fun i x P r => stepOf (S i) (π i) P x r) x P r)) A fun _ => (fun _ => none, False)).map fun z => z.1 := by
  rw [← all_polys, ← reals_run]
  exact congrArg (PMF.bind · _) (side_start _ fun _ => rfl)

lemma guessings_law (A : Prog (ι × (Call W M F n ⊕ Finset W × F)) (fun x => Two (Call.Ans d) (fun _ => Prop) x.2) α) (out : α → (ι → Prop × Prop) → β) :
    let E := sideBySide (σ := ((W ⊕ M → Sets n d → F) × (W → Option (Scene M F)) × Prop) × Prop) (fun i => ((S i).guessing (π i) fe).start)
      fun i => ((S i).guessing (π i) fe).answer
    (E.start.bind fun u => (lawWith E.answer A u).map fun z => out z.1 fun i => ((z.2 i).1.2.2, (z.2 i).2)) =
    (Subgaussian.pi fun i => Subgaussian.pi (first (S i) (π i) fe)).bind fun P =>
      (lawWith (fun x r => .pure (tapes (fun i x P r => guessOf (S i) (π i) P x r) x P r)) A fun _ => ((fun _ => none, False), False)).map
        fun z => out z.1 fun i => ((z.2 i).1.2, (z.2 i).2) := by
  intro E
  rw [← all_polys, ← guessings_run]
  exact congrArg (PMF.bind · _) (side_start (f := fun t : W ⊕ M → Sets n d → B => ((fun u => fe ∘ t u, fun _ => none, False), False)) _
    fun _ => PMF.map_comp ..)

theorem hidesMany : HidesMany := by
  intro n d ι W M F α _ _ _ _ _ π S A m hC hn hm
  have := excess_run (h := tapes fun i x P r => stepOf (S i) (π i) P x r)
    (h' := (sideBySide (fun i => ((S i).simulated (π i)).start) fun i => (S i).simulate (π i)).answer)
    (Fit := fun r b => Each (fun i (u : _ × _) => Fit (S i) (π i) u.1 u.2) fun i => (r i, b i)) (p := fun _ => false) (q := fun x => x.2.tests)
    (δ := 0) (γ := (Fintype.card F : ℝ≥0∞)⁻¹)
    (fun x r b μ ⟨l, e, f⟩ => e ▸ (step_side _ f (step_call (hC x.1) hn x.2 (f x.1))).mono le_add_self)
    (fun a _ => a) (fun a _ => a) (fun _ _ _ _ _ => rfl) A 0 m (calls_false A) hm (fun _ => (fun _ => none, False))
    (fun _ => (fun _ => none, fun _ => none)) _ ⟨_, rfl, fun i => ⟨_, rfl, fits_start (hC i) hn⟩⟩
  rw [← reals_law, mul_zero, zero_add] at this
  refine (statDist_le_toReal (ENNReal.mul_ne_top (by simp) (by simp)) (le_of_eq_of_le ?_ this)).trans (by simp [div_eq_mul_inv])
  congr 1
  exact side_pure _ (fun _ => rfl) A

theorem unguessedMany : UnguessedMany := by
  intro n d ι W M F B α _ _ _ _ _ _ π S fe γ A m k hC hn hγ hm hk E
  have := rare_run (h := tapes fun i x P r => guessOf (S i) (π i) P x r) (Fit := Each fun i => Calm (S i) (π i) fe)
    (fun x r μ ⟨l, e, f⟩ => e ▸ Rare.side f (rare_call (hC x.1) hn hγ x.2 (f x.1))) (fun r => ∃ i, (r i).1.2 ∨ (r i).2)
    (fun r μ ⟨l, _, f⟩ ⟨i, b⟩ => by obtain ⟨_, _, e, -⟩ := f i; simp [e] at b) A m k hm hk (fun _ => ((fun _ => none, False), False))
    (Subgaussian.pi fun i => Subgaussian.pi (first (S i) (π i) fe)) ⟨_, rfl, fun i => ⟨_, _, rfl, rfl, fun _ _ => rfl⟩⟩
  refine le_of_eq_of_le ?_ (this.trans_eq (add_mul ..).symm)
  refine (congrArg (fun p : PMF Prop => p True) (guessings_law π S fe A fun _ r => ∃ i, (r i).1 ∨ (r i).2)).trans ?_
  simp only [← mean_ind_true, mean_bind, mean_map]

end Pingo.Robust.Proof.Many
