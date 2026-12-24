import IncrementalProofs.AcceptanceAttackCut
import IncrementalProofs.FreshPointHit
/-! Chain rule for a row; forms of the cut lemmas that are linear in KL (so they average). -/
open Classical
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Law Real
variable {W R R' C D Ω α α' α'' : Type} [Fintype W] [Fintype R] [Fintype R'] [Fintype C] [Fintype D]
  [Fintype Ω] [Nonempty Ω] {O : W → D → Ω} (μ : Law W)

/-- from 'KL ≤ 2η² gives η' to a bound linear in KL -/
theorem lin_of_sq {x k η : ℝ} (hη : 0 < η) (k0 : 0 ≤ k) (h : ∀ e, 0 < e → k ≤ 2 * e ^ 2 → x ≤ e) :
    x ≤ k / (4 * η) + η / 2 := by
  refine h _ (by positivity) ?_
  have : k = 4 * η * (k / (4 * η)) := by field_simp
  generalize k / (4 * η) = y at *
  nlinarith [sq_nonneg (y - η / 2)]
theorem Push.sum {A B : Type} [Fintype A] [Fintype B] {μ : Law A} {ν : Law B} {φ} (h : Push μ ν φ)
    (F : B → ℝ) : ∑ a, μ.w a * F (φ a) = ∑ b, ν.w b * F b := by
  rw [μ.sum_push φ F, ν.sum_push (fun x => x) F]
  exact Finset.sum_congr rfl fun b _ => by rw [h fun x => x = b]

theorem Law.sum_prod {A B : Type} [Fintype A] [Fintype B] (μ : Law A) (ν : Law B) (F : A × B → ℝ) :
    ∑ z, (μ.prod ν).w z * F z = ∑ a, μ.w a * ∑ b, ν.w b * F (a, b) := by
  simp only [Law.prod, Fintype.sum_prod_type, Finset.mul_sum, mul_assoc]

namespace Rev
theorem Phi_congr (s : Rev O R) (s' : Rev O R') (h : ∀ w w', s.r w' = s.r w ↔ s'.r w' = s'.r w)
    (ht : ∀ w, s.tab (s.r w) = s'.tab (s'.r w)) : s.Phi μ = s'.Phi μ := by
  simp only [Phi_eq, h, ht]
theorem run_r (s : Rev O R) (T : R → Loc D Ω α) (w w') : (s.run T).r w' = (s.run T).r w ↔
    s.r w' = s.r w ∧ ∀ x ∈ (T (s.r w)).pts (O w), O w' x = O w x := by
  rw [← Loc.view_eq]
  exact Prod.ext_iff.trans (and_congr_right fun e => by
    have e : s.r w' = s.r w := e
    simp only [run, e])
theorem run_tab (s : Rev O R) (T : R → Loc D Ω α) (w) :
    (s.run T).tab ((s.run T).r w) = s.tab (s.r w) ∪ (T (s.r w)).pts (O w) := by
  ext x; simp [run, Loc.view]
/-- chain rule: T asks the points of T1 and of T2 -/
theorem kl_seq (s : Rev O R) (T1 : R → Loc D Ω α) (T2 : R × (D → Option Ω) → Loc D Ω α')
    (T : R → Loc D Ω α'')
    (h : ∀ w, (T (s.r w)).pts (O w) = (T1 (s.r w)).pts (O w) ∪ (T2 ((s.run T1).r w)).pts (O w)) :
    s.kl μ T = s.kl μ T1 + (s.run T1).kl μ T2 := by
  have := Phi_congr μ (s.run T) ((s.run T1).run T2)
    (fun w w' => by simp only [run_r, h, Finset.forall_mem_union, and_assoc])
    fun w => by simp only [run_tab, h, Finset.union_assoc]
  rw [Phi_run, Phi_run, Phi_run] at this; linarith
/-- hidden fresh coins -/
def lift (s : Rev O R) (C : Type) : Rev (fun z : C × W => O z.2) R :=
  ⟨fun z => s.r z.2, s.tab, s.val, fun z => s.ok z.2⟩
theorem Phi_lift (s : Rev O R) (β : Law C) : (s.lift C).Phi (β.prod μ) = s.Phi μ := by
  rw [Phi_eq, Phi_eq, ← (Push.snd β μ).sum]
  refine Finset.sum_congr rfl fun z _ => ?_
  rw [← Push.snd β μ fun w' => s.r w' = s.r z.2 ∧ O w' = O z.2, ← Push.snd β μ fun w' => s.r w' = s.r z.2]
  rfl
theorem Phi_fresh (s : Rev O R) (β : Law C) : (mix fun _ : C => s).Phi (β.prod μ) = s.Phi μ := by
  rw [Phi_mix, ← Finset.sum_mul, β.one, one_mul]

variable {M : ℕ}
noncomputable def pre (cl : Fin M → Loc D Ω α) (n : ℕ) : Loc D Ω Unit :=
  Loc.all fun a : {a : Fin M // (a:ℕ) < n} => cl a
theorem mem_pre (cl : Fin M → Loc D Ω α) (n o x) :
    x ∈ (pre cl n).pts o ↔ ∃ a : Fin M, (a:ℕ) < n ∧ x ∈ (cl a).pts o := by simp [pre, Loc.all]
/-- a row: the columns' KLs add up to at most the row's, and every prefix is below the row -/
theorem row_chain (s : Rev O R) (cl : R → Fin M → Loc D Ω α)
    (T2 : Fin M → R × (D → Option Ω) → Loc D Ω α') (h : ∀ a z o, (T2 a z).pts o = (cl z.1 a).pts o) :
    (∑ a : Fin M, (s.run fun ρ => pre (cl ρ) a).kl μ (T2 a) ≤ s.kl μ fun ρ => pre (cl ρ) M) ∧
    ∀ a : Fin M, (s.kl μ fun ρ => pre (cl ρ) a) ≤ s.kl μ fun ρ => pre (cl ρ) M := by
  have st : ∀ a : Fin M, (s.run fun ρ => pre (cl ρ) a).kl μ (T2 a)
      = (s.kl μ fun ρ => pre (cl ρ) (a+1)) - s.kl μ fun ρ => pre (cl ρ) a := fun a => by
    rw [s.kl_seq μ (fun ρ => pre (cl ρ) a) (T2 a) (fun ρ => pre (cl ρ) (a+1)) fun w => ?_]; · ring
    ext x
    simp only [h, Finset.mem_union, mem_pre]
    refine ⟨fun ⟨b, hb, q⟩ => ?_, fun q => q.elim (fun ⟨b, hb, q⟩ => ⟨b, by omega, q⟩) fun q => ⟨a, by omega, q⟩⟩
    by_cases e : b = a
    · exact Or.inr (e ▸ q)
    · exact Or.inl ⟨b, by have := Fin.val_ne_of_ne e; omega, q⟩
  constructor
  · simp only [st]
    rw [← Finset.sum_range fun n => (s.kl μ fun ρ => pre (cl ρ) (n+1)) - s.kl μ fun ρ => pre (cl ρ) n,
      Finset.sum_range_sub fun n => s.kl μ fun ρ => pre (cl ρ) n]
    linarith [s.kl_nonneg μ fun ρ => pre (cl ρ) 0]
  · intro a
    rw [s.kl_seq μ (fun ρ => pre (cl ρ) a) (fun z => pre (cl z.1) M) (fun ρ => pre (cl ρ) M) fun w => ?_]
    · linarith [(s.run fun ρ => pre (cl ρ) a).kl_nonneg μ fun z => pre (cl z.1) M]
    · refine (Finset.union_eq_right.2 fun x hx => ?_).symm
      obtain ⟨b, -, q⟩ := (mem_pre _ _ _ _).1 hx
      exact (mem_pre _ _ _ _).2 ⟨b, b.2, q⟩
theorem swap_lin (s : Rev O R) (T : R → Loc D Ω Prop) {η : ℝ} (hη : 0 < η) :
    |μ.pr (fun w => (T (s.r w)).run (O w)) - ∑ w, μ.w w * (RO D Ω).pr (fun G =>
      (T (s.r w)).run (ovr (s.tab (s.r w)) (s.val (s.r w)) G))| ≤ s.kl μ T * log 2 / (4 * η) + η / 2 :=
  lin_of_sq hη (mul_nonneg (s.kl_nonneg μ T) (log_nonneg (by norm_num))) fun e he h => by
    have := s.swap μ T he h fun _ p => p
    rwa [pr_prod] at this
end Rev

#print axioms Rev.kl_seq
#print axioms Rev.row_chain
#print axioms Rev.swap_lin
end IncrementalProofs
