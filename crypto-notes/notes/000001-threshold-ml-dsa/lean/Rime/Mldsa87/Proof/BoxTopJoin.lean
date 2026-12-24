import Rime.Mldsa87.Proof.BoxGiven
import Rime.Mldsa87.Proof.BoxLawRank
import Rime.Mldsa87.Proof.EndSpec
open Common.Hop Rime.Constants Rime.Lemmas.OneRound Rime.Mldsa87.Constants
noncomputable section
namespace Rime.Mldsa87.Box
open Classical Finset Function Shared.Games Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} {Cn : Type} [Fintype Cn] [Nonempty Cn]
theorem plus_under {v : Gains} (h : v.Plus) (c n) : (v.under c n).Plus := fun k m j μ p => h (c k) (m + k * n) j μ p
theorem through (G : Given) {I Q α I' Q' α' D : Type} {R : Q → Type} {R' : Q' → Type} {L : Layer I R α I' R' α'} {o o'}
    {data : L.σ → D} {ans} {m N : ℕ} {A} {v : Gains} {g : More} (s : Nonempty L.σ) (h₁ : L.Reads o o' data ans (max · 1))
    (h₂ : L.Steps o (onBelow o') (fun _ => True) m) (h₃ : L.Steps o (onBelow (!o' ·)) (fun _ => True) 1) (hN : Sends o A N)
    (hv : v.Bounds o A) (hg : g.Bounds o A) (hm : g.Marks o A) : let n := m * (N + 2)
    (v.under (max · 1) n).Bounds o' (L.run A) ∧ (g.under (max · 1) n).Bounds o' (L.run A) ∧
      (g.under (max · 1) n).Marks o' (L.run A) ∧ Sends o' (L.run A) (N + 2) := by
  have p := G.tools.passes _ _ _ _ _ _ _ _ L o o' _ (G.tools.solves _ _ _ _ _ _ _ _ _ L o o' data ans _ h₁).1
  have t := G.kit.through _ _ _ _ _ _ _ _ _ L o o' data ans _ _ m N A g h₁ h₂ s hN
  refine ⟨p.1 s A v _ ((G.tools.owns _ _ _ _ _ _ _ _ L o _ A N hN).1 _ _ h₂) hv, t.1 hg, t.2 ⟨1, by norm_num⟩ hm, p.2.1 A _ ?_⟩
  simpa only [one_mul] using (G.tools.owns _ _ _ _ _ _ _ _ L o _ A N hN).1 _ _ h₃
theorem passRate_nonneg (G : Setting) : 0 ≤ 1 / passRate G := by
  unfold passRate; split_ifs
  · norm_num
  · exact div_nonneg zero_le_one ENNReal.toReal_nonneg
theorem rare_le (G : Given) (h : ρ.Fine) : chance (unif Mat) (¬ Lat.Good ρ.V ·) ≤ .ofReal (1 / 2 ^ 3799) := by
  have V : (46000000 : ℝ) ≤ ρ.V := by exact_mod_cast h.2.1.1
  have := G.rare ρ.V (by linarith)
  rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_one, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat, one_div,
    ENNReal.inv_pow]
  refine le_trans (le_of_eq ?_) this
  rw [chance, PMF.toOuterMeasure_apply]
  exact tsum_congr fun A => by by_cases e : Lat.Good ρ.V A <;> simp [Lemmas.Binding.ind, Set.indicator, e]
theorem bound_mono {n} (O : Opener ρ Cn) (w r) (B : Tokens.Caller ρ n) {v : Gains} {g : More} {N} (x : 0 ≤ Tokens.xT O v g N) {y y' : ℝ}
    (h : y ≤ y') : Tokens.bound O w r B v g N y ≤ Tokens.bound O w r B v g N y' := by
  unfold Tokens.bound; gcongr
theorem bound_of (G : Given) (shape : Shape) (early : Early) (guards : Guards) (samples : Samples) (fronts : Fronts)
    (jump : Tokens.Jump) (lates : Lates) (images : Images) (rejects : Rejects) (peels : Peels) (joins : Joins) (ends : Ideal.Ends) :
    Bound := by
  intro ρ W C' Cn _ _ O w r a B v g N h hC q₁ q₂ hO ha hr hv hp hg hm hN
  obtain ⟨⟨a₁, -, a₂, a₃⟩, ⟨b₁, -, b₂, b₃⟩, -⟩ := shape ρ W C' Cn O
  obtain ⟨t₁, t₂, t₃, t₄⟩ := through G (L := toTokens C') ⟨⟨⟨0, 0, 0, 0⟩, false, none, fun _ => none, false, .empty, fun _ => ⟨0, 0, 0⟩, 0⟩⟩
    a₁ a₂ a₃ hN hv hg hm
  obtain ⟨u₁, u₂, -, u₄⟩ := through G (L := toIdeal C' O) ⟨⟨0, 0, false, false, fun _ => none, .empty, fun _ => .mute⟩⟩
    b₁ b₂ b₃ hN hv hg hm
  have e := Law.near_facts.1
  have θ : 0 ≤ 1 - 1 / a := by rw [sub_nonneg, div_le_one (by linarith)]; linarith
  have c₀ : 0 ≤ Constants.conv := (Real.exp_pos _).le
  have s₉ := (joins ρ W C' Cn O B h hC q₂ hO).trans (ends ρ W.qC Cn O _ h (q₂.trans (by norm_num)) hO.1 hO.2.1.le _ _ _ u₁
    (plus_under hp _ _) u₂ u₄)
  have s₈ := (peels ρ W C' Cn O B h hC q₂ hO).trans (mul_le_mul_of_nonneg_left s₉ (by unfold peel; positivity))
  have s₇ := (rejects ρ W C' Cn O B h hC q₂ hO a ha).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) s₈ θ) (Real.exp_pos _).le)
  have s₆ := (lates ρ W C' Cn O B h hC q₂ hO).trans ((images ρ W C' Cn O B h hC q₂ hO).trans
    (mul_le_mul_of_nonneg_left s₇ (by unfold spread; positivity)))
  have s₅ := guards ρ W C' Cn O B h hC q₂ hO true (Lat.Good ρ.V) Constants.Good (Tokens.lateHead O) O.serves Constants.deltaA
    (by unfold Constants.deltaA; positivity) G.fig.2.1
  have fr := fronts ρ W C' Cn O B h hC q₂ hO
  have s₄ : (Tokens.drawn (Tokens.lateHead O) O.serves).chance ((toTokens C').run B) ≤ typed C' O a B v g N := by
    rw [← fr]; exact s₅.trans ((add_le_add s₆ le_rfl).trans (add_comm ..).le)
  have f₀ : 0 ≤ (ρ.K : ℝ) * O.far := mul_nonneg (Nat.cast_nonneg _) ENNReal.toReal_nonneg
  have s₃ := (jump ρ W.qC Cn O w _ h.1 hO _ _ _ t₁ (plus_under hp _ _) t₂ t₃ t₄ q₁ q₂ r hr).trans (bound_mono O w r _
    (add_nonneg (plus_under hp _ _ 1 _ 0 _ f₀).1 ((t₂ 1 _).2 _ f₀).1) s₄)
  rw [← fr] at s₃
  have s₂ := (samples ρ W C' Cn O B h hC q₂ hO _).trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (chance_nonneg _ _) s₃ (by norm_num)) (Real.exp_pos _).le)
  have s₁ := guards ρ W C' Cn O B h hC q₂ hO false (fun _ => True) (Lat.Good ρ.V) (real ρ false) (fun _ => True) _
    (by positivity) (rare_le G h)
  simp only [true_and] at s₁
  exact (early ρ W C' Cn O B h hC q₂ hO).trans (mul_le_mul_of_nonneg_left (s₁.trans ((add_le_add s₂ le_rfl).trans (add_comm ..).le))
    (passRate_nonneg _))
end Rime.Mldsa87.Box
