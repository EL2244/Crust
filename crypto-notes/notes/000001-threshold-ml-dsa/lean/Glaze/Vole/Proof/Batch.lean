import Glaze.Vole.Statement.Batch
import Glaze.Vole.Proof.Check
import Common.Tools.Law
/-! # A batch -/
noncomputable section
namespace Glaze.Vole.Batch
open Common Finset Function Code
open scoped Classical ENNReal

theorem prover : Prover := by
  intro F K Λ _ _ _ _ _ e U α
  refine ⟨fun v χ β Δ mₐ x x' m => ?_, fun k k' => ext_mean fun g => ?_, fun c v v' n Δ h => ?_⟩
  · intro s v'
    have one (l) : v l = v' l + (if l = α then β else 0) • Δ := by
      by_cases h : l = α
      · subst h
        simp only [v', patched, update_self, s, if_true, ← sum_erase_add univ v (mem_univ l)]; ring
      · simp [v', patched, update_of_ne h, h]
    refine ⟨one, ?_⟩
    rw [sum_congr rfl fun l _ => by rw [one l]]
    have p : ∑ b, e b * (m b + x b • Δ + x' b • Δ) = ∑ b, e b * m b + pack e (x' + x) * Δ := by
      rw [pack, sum_mul, ← sum_add_distrib]
      exact sum_congr rfl fun b _ => by simp only [Algebra.smul_def, Pi.add_apply, map_add]; ring
    rw [p]
    simp only [mul_add, sum_add_distrib, ite_smul, zero_smul, mul_ite, mul_zero, sum_ite_eq']
    split_ifs
    · simp only [Algebra.smul_def]; ring
    · ring
  · rw [mean_map, mean_map, ← mean_unif_equiv (Equiv.addRight (Pi.single α (k - k')))]
    refine mean_congr _ fun v _ => congrArg g (Prod.ext (funext fun l => ?_) ?_)
    · by_cases h : l = α
      · subst h; simp
      · simp [update_of_ne h, Pi.single_eq_of_ne h]
    · simp [sum_add_distrib]; ring
  · simp only [h, smul_add, sum_add_distrib, sum_smul, smul_assoc]

variable {F : Type} [Field F] [Fintype F] {C : Code F}
theorem chance_id (p : PMF Prop) : chance p id = (mean p ind).toReal := chance_eq p id
theorem fin (p : PMF Prop) : mean p ind ≠ ⊤ := mean_ne_top _ ind_le_one
theorem gap_eq {a b c a' b' : ℝ≥0∞} (ha : a ≠ ⊤) (hb : b ≠ ⊤) (h : a' = a + c) (h' : b' = b + c) (hc : a' ≠ ⊤) : |a'.toReal - b'.toReal| = |a.toReal - b.toReal| := by
  have : c ≠ ⊤ := ne_top_of_le_ne_top hc (h ▸ le_add_self)
  rw [h, h', ENNReal.toReal_add ha this, ENNReal.toReal_add hb this, add_sub_add_right_eq_sub]

theorem shared : Shared := by
  intro F _ _ C A
  have key {ρ : Type} (α : C.Places) (g : ρ → ℝ≥0∞) (p : Prog C.Sets (fun _ => Option C.Places) ρ) : ∀ (ok : Prop) (J : C.Sets), (ok ↔ ∀ t, α t ∈ J t) →
      mean (lawWith (fun I ok => pure (if ∀ t, α t ∈ I t then (none, ok) else (some α, False))) p ok) (fun r => ind r.2 * g r.1) =
      mean (lawWith (fun (I : C.Sets) (J : C.Sets) => (pure (none, fun t => J t ∩ I t) : PMF (Option C.Places × C.Sets))) p J) fun r => ind (∀ t, α t ∈ r.2 t) * g r.1 := by
    induction p with
    | ret a => intro ok J h; simp only [lawWith, mean_pure, ind_congr h]
    | draw p k ih => intro ok J h; simp only [lawWith, mean_bind, ih _ ok J h]
    | ask I k ih =>
      intro ok J h
      simp only [lawWith, mean_bind, mean_pure']
      split_ifs with c
      · exact ih _ _ _ (h.trans (forall_congr' fun t => (and_iff_left (c t)).symm))
      · have z : ∀ {σ : Type} (H : C.Sets → σ → PMF (Option C.Places × σ)) (E : σ → Prop), (∀ I s, ¬ E s → ∀ r ∈ (H I s).support, ¬ E r.2) → ∀ o s, ¬ E s →
            mean (lawWith H (k o) s) (fun r => ind (E r.2) * g r.1) = 0 := fun H E keep o s hs =>
          (mean_congr _ fun r hr => by rw [ind_neg (lawWith_inv (Inv := fun s => ¬ E s) keep _ hs r hr), zero_mul]).trans (mean_const _ 0)
        refine (z _ id (fun I s hs r hr => ?_) _ _ id).trans (z _ (fun J : C.Sets => ∀ t, α t ∈ J t) (fun I s hs r hr => ?_) _ _ fun a => c fun t => (a t).2).symm
        · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
          split_ifs; exacts [hs, id]
        · obtain rfl := (PMF.mem_support_pure_iff _ _).1 hr
          exact fun a => hs fun t => (a t).1
  have split (real : Prop) : mean (A.game real) ind = mean (A.solver.game real) ind + mean (unif C.H) fun h => mean (unif C.Places) fun α =>
      mean (lawWith (fun I ok => pure (if ∀ t, α t ∈ I t then (none, ok) else (some α, False))) (A.run h) True) fun r => ind (¬ (r.2 ∧ A.closes r.1)) * mean (A.dropped r.1) ind := by
    simp only [Shared.game, Solver.game, mean_bind', ← mean_add]
    refine mean_congr _ fun h _ => mean_congr _ fun α _ => ?_
    have := key α (fun r => ind (A.closes r) * mean (C.given real h α) fun u => mean (A.used r u) ind) (A.run h) True (fun _ => .univ) (by simp)
    refine Eq.trans ?_ (congrArg (· + _) (this.trans (mean_congr _ fun r _ => ?_)))
    · rw [← mean_add]
      refine mean_congr _ fun r _ => ?_
      by_cases a : r.2 <;> by_cases b : A.closes r.1 <;> simp [a, b]
    · by_cases a : ∀ t, α t ∈ r.2 t <;> by_cases b : A.closes r.1 <;> simp [a, b, Shared.solver]
  simp only [Solver.advantage, chance_id]
  exact gap_eq (fin _) (fin _) (split _) (split _) (fin _)

section
variable {K : Type} [Field K] [Algebra F K] [Fintype K] (e : Module.Basis (Fin 5) F K) {A : C.Verifier K}
open Code.Verifier
/-- The end of step 3 for a prover at the places `α` with the values `β`, in the simulator's terms. -/
def ends (s : A.Seen) (α : C.Places) (β : C.T → Fˣ) : ℝ≥0∞ := if A.value s.ρ = some fun t => s.test e t (α t) then
  mean (A.passed s.ρ (C.map s.h (C.noise α β)) fun o => C.map s.h (fun t => s.fit t (α t)) o - C.map s.h (C.noise α β) o • A.Δ s.σ) ind
  else mean (A.failed s.ρ fun t => s.test e t (α t)) ind
theorem real_eq : mean (A.real e) ind = mean (unif C.H) fun h => mean (seen h) fun s => mean (unif C.Places) fun α => mean (unif (C.T → Fˣ)) (ends e (A := A) s α) := by
  have step : mean (A.real e) ind = mean (unif C.H) fun h => mean (A.keys h) fun σ => mean (unif C.Places) fun α => mean (unif (C.T → Fˣ)) fun β => mean (unif (C.T → F)) fun d => mean (A.trees σ d) fun τ =>
      mean (unif _) fun χ => mean (unif (C.T → Fin 5 → F)) fun x => mean (A.commit τ χ x) fun ρ => ends e ⟨σ, d, τ, χ, x, ρ, h⟩ α β := by
    simp only [real, mean_bind']
    refine mean_congr _ fun h _ => mean_congr _ fun σ _ => mean_congr _ fun α _ => mean_congr _ fun β _ => ?_
    rw [← mean_unif_equiv (Equiv.subLeft fun t => (β t : F))]
    refine mean_congr _ fun d _ => ?_
    simp only [Equiv.subLeft_apply, Pi.sub_apply, sub_sub_cancel]
    rw [mean_comm]
    refine mean_congr _ fun τ _ => (mean_comm ..).trans (mean_congr _ fun χ _ => ?_)
    rw [← mean_unif_equiv (Equiv.subLeft fun t b => β t * e.repr (χ t (α t)) b)]
    refine mean_congr _ fun x _ => ?_
    simp only [Equiv.subLeft_apply, Pi.sub_apply, sub_sub_cancel]
    refine mean_congr _ fun ρ _ => ?_
    have leaf (t) (l : C.used t) : patched (A.leaf τ t (α t)) (α t) (A.kₐ σ t - (β t - d t) • A.Δ σ - A.sum τ t) l =
        Seen.fit (A := A) ⟨σ, d, τ, χ, x, ρ, h⟩ t (α t) l - C.noise α β t l • A.Δ σ := by
      by_cases c : l = α t
      · subst c; simp only [Seen.fit, patched, update_self, noise, if_true, sub_smul]; ring
      · simp [Seen.fit, patched, update_of_ne (Subtype.coe_ne_coe.2 c), noise, c]
    have test (t) : ∑ l, χ t l * (Seen.fit (A := A) ⟨σ, d, τ, χ, x, ρ, h⟩ t (α t) l - C.noise α β t l • A.Δ σ) - ∑ b, e b * (A.k σ t b - (β t * e.repr (χ t (α t)) b - x t b) • A.Δ σ) =
        Seen.test (A := A) e ⟨σ, d, τ, χ, x, ρ, h⟩ t (α t) := by
      have r : ∑ b, e b * ((β t * e.repr (χ t (α t)) b) • A.Δ σ) = χ t (α t) * ((β t : F) • A.Δ σ) := by
        conv_rhs => rw [← e.sum_repr (χ t (α t)), sum_mul]
        exact sum_congr rfl fun b _ => by simp only [Algebra.smul_def, map_mul]; ring
      simp only [Seen.test, mul_sub, sum_sub_distrib, noise, ite_smul, zero_smul, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, sub_smul, r, mul_add, sum_add_distrib]
      ring
    simp only [leaf, test, ends]
    split_ifs
    · refine congrArg (mean · ind) (congrArg _ (funext fun o => ?_))
      simp only [Code.map, smul_sub, sum_sub_distrib, sum_smul, smul_assoc]
    · rfl
  rw [step]
  simp only [seen, mean_bind', mean_pure']
  simp only [mean_comm (unif (C.T → Fˣ))]
  simp only [mean_comm (unif C.Places)]
theorem seen_h {h : C.H} {s : A.Seen} (hs : s ∈ (seen h).support) : s.h = h := by
  simp only [seen, bind, pure, PMF.mem_support_bind_iff, PMF.mem_support_pure_iff] at hs
  obtain ⟨_, -, _, -, _, -, _, -, _, -, _, -, rfl⟩ := hs; rfl
omit [Fintype F] [Fintype K] in
theorem ok_iff [Nonempty C.T] (s : A.Seen) (α : C.Places) : (A.value s.ρ = some fun t => s.test e t (α t)) ↔ ∀ t, α t ∈ s.sets e t := by
  refine ⟨fun h t => ⟨_, h, rfl⟩, fun h => ?_⟩
  obtain ⟨V, hV, -⟩ := h (Classical.arbitrary _)
  refine hV.trans (congrArg _ (funext fun t => ?_))
  obtain ⟨V', hV', x⟩ := h t
  rw [x, Option.some.inj (hV.symm.trans hV')]
/-- Some place has other keys and the same value. -/
def Twin (s : A.Seen) (α : C.Places) : Prop := ∃ t ∈ (univ : Finset C.T), ∃ a ∈ (univ : Finset (C.used t)), s.fit t a ≠ s.fit t (α t) ∧ s.test e t a = s.test e t (α t)
theorem twin_le (h : C.H) (α : C.Places) : mean (seen (A := A) h) (fun s => ind (Twin e s α)) ≤ (∑ t, #(C.used t) : ℕ) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
  simp only [seen, mean_bind', mean_pure']
  refine mean_le _ fun σ _ => mean_le _ fun d _ => mean_le _ fun τ _ => ?_
  let v (t) (a l : C.used t) := patched (A.leaf τ t a) a (A.kₐ σ t + d t • A.Δ σ - A.sum τ t) l
  refine (mean_mono (g' := fun χ => ind (∃ t ∈ (univ : Finset C.T), ∃ a ∈ (univ : Finset (C.used t)), v t a ≠ v t (α t) ∧ ∑ l, (v t a - v t (α t)) l • χ t l = 0)) _
    fun χ _ => mean_le _ fun x _ => mean_le _ fun ρ _ => ind_mono ?_).trans ?_
  · rintro ⟨t, m, a, m', n, z⟩
    refine ⟨t, m, a, m', n, ?_⟩
    simp only [Pi.sub_apply, smul_eq_mul, sub_mul, sum_sub_distrib, sub_eq_zero, mul_comm (v _ _ _)]
    exact sub_left_injective z
  rw [Nat.cast_sum, sum_mul]
  refine (mean_ind_exists_le ..).trans (sum_le_sum fun t _ => (mean_ind_exists_le ..).trans ((sum_le_card_nsmul _ _ (Fintype.card K : ℝ≥0∞)⁻¹ fun a _ => ?_).trans_eq (by simp)))
  by_cases n : v t a = v t (α t)
  · simp [n]
  · refine (mean_mono _ fun _ _ => ind_mono And.right).trans (le_of_eq ?_)
    rw [← mean_form (ne_iff.1 (sub_ne_zero.2 n)) 0]
    convert mean_hom (Pi.evalAddMonoidHom (fun t => C.used t → K) t) (surjective_eval t) fun χ => ind (∑ l, (v t a - v t (α t)) l • χ l = 0)
    rfl
end

theorem verifier : Verifier := by
  intro F K _ _ _ _ _ _ e C _ A
  let rest := mean (unif C.H) fun h => mean (Verifier.seen (A := A) h) fun s => mean (unif C.Places) fun α =>
    ind (¬ ∀ t, α t ∈ s.sets e t) * mean (A.failed s.ρ fun t => s.test e t (α t)) ind
  let mid (s : A.Seen) (α : C.Places) := if ∀ t, α t ∈ s.sets e t then mean (C.given True s.h α) fun u => mean (s.last e u) ind else mean (A.failed s.ρ fun t => s.test e t (α t)) ind
  let hyb := mean (unif C.H) fun h => mean (Verifier.seen (A := A) h) fun s => mean (unif C.Places) (mid s)
  have e1 : hyb = mean ((A.solver e).game True) ind + rest := by
    simp only [hyb, rest, Solver.game, mean_bind', Verifier.solver, mean_comm (unif C.Places), ← mean_add]
    refine mean_congr _ fun h _ => mean_congr _ fun s hs => mean_congr _ fun α _ => ?_
    by_cases a : ∀ t, α t ∈ s.sets e t <;> simp [mid, a, seen_h hs]
  have e2 : mean (A.ideal e) ind = mean ((A.solver e).game False) ind + rest := by
    simp only [rest, Verifier.ideal, Solver.game, mean_bind', Verifier.solver, mean_comm (unif C.Places), ← mean_add, ok_iff]
    refine mean_congr _ fun h _ => mean_congr _ fun s hs => mean_congr _ fun α _ => ?_
    by_cases a : ∀ t, α t ∈ s.sets e t <;> simp [a, Code.given]
  have same (s : A.Seen) (α) (n : ¬ Twin e s α) : mean (unif (C.T → Fˣ)) (ends e s α) = mid s α := by
    unfold ends
    simp only [mid, ok_iff]
    split_ifs with a
    · simp only [Code.given, if_true, mean_map, Verifier.Seen.last]
      have : (fun t => s.fit t (Classical.epsilon (· ∈ s.sets e t))) = fun t => s.fit t (α t) := funext fun t => by_contra fun d => by
        obtain ⟨V, hV, x⟩ := Classical.epsilon_spec (p := (· ∈ s.sets e t)) ⟨_, a t⟩
        obtain ⟨V', hV', x'⟩ := a t
        exact n ⟨t, mem_univ _, _, mem_univ _, d, by rw [x, x', Option.some.inj (hV.symm.trans hV')]⟩
      rw [this]
    · exact mean_const ..
  have l1 (s : A.Seen) (α) : mean (unif (C.T → Fˣ)) (ends e s α) ≤ 1 := mean_le_one _ fun β => by unfold ends; split_ifs <;> exact mean_le_one _ ind_le_one
  have l2 (s : A.Seen) (α) : mid s α ≤ 1 := by simp only [mid]; split_ifs; exacts [mean_le_one _ fun _ => mean_le_one _ ind_le_one, mean_le_one _ ind_le_one]
  have near {f g : A.Seen → C.Places → ℝ≥0∞} (one : ∀ s α, f s α ≤ 1) (eq : ∀ s α, ¬ Twin e s α → f s α = g s α) :
      (mean (unif C.H) fun h => mean (Verifier.seen h) fun s => mean (unif C.Places) (f s)) ≤
      (mean (unif C.H) fun h => mean (Verifier.seen h) fun s => mean (unif C.Places) (g s)) + (∑ t, #(C.used t) : ℕ) * (Fintype.card K : ℝ≥0∞)⁻¹ := by
    rw [← mean_add_const]
    refine mean_mono _ fun h _ => ?_
    rw [mean_comm, mean_comm (Verifier.seen h), ← mean_add_const]
    exact mean_mono _ fun α _ => (mean_le_add_bad _ (B := (Twin e · α)) (one · α) fun s _ n => (eq s α n).le).trans (add_le_add_right (twin_le e h α) _)
  have hf : hyb ≠ ⊤ := mean_ne_top _ fun _ => mean_le_one _ fun _ => mean_le_one _ (l2 _)
  have a := toReal_le_add hf (by finiteness) ((real_eq e).trans_le (near l1 same))
  have b := toReal_le_add (fin _) (by finiteness) ((near l2 fun s α n => (same s α n).symm).trans_eq (congrArg (· + _) (real_eq e).symm))
  have c := gap_eq (fin _) (fin _) e1 e2 hf
  simp only [Solver.advantage, chance_id, ← c]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_natCast, ENNReal.toReal_natCast, ← div_eq_mul_inv] at a b
  refine (abs_sub_le _ hyb.toReal _).trans ((add_comm ..).trans_le (add_le_add_right (abs_sub_le_iff.2 ⟨?_, ?_⟩) _)) <;> linarith

end Glaze.Vole.Batch
