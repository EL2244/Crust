import Sylvanite.Proof.Math.Cost.Samp
import Sylvanite.Proof.Math.Protocol.ConcreteSmall
import Sylvanite.Proof.Math.Protocol.Omu.Hybrid
/-! The laws of the small samplers of the reductions. -/
open scoped ENNReal
namespace Sylvanite.Cost
open PMF Privacy Spec.Sample Sample Consts

/-- Uniform words, cut into `n` groups of `k`. -/
theorem words_groups {α : Type} (n k : ℕ) (g : (Fin k → Word) → α) :
    ((words (n * k)).map fun ws (b : Fin n) => g fun i => ws.getD (b * k + i) 0) =
      piPMF fun _ => (uniformOfFintype (Fin k → Word)).map g := by
  rw [← piPMF_map (fun _ : Fin n => uniformOfFintype (Fin k → Word)) fun _ => g, piPMF_uniform,
    ← Sample.uniform_map_equiv ((finProdFinEquiv.symm.arrowCongr (Equiv.refl Word)).trans
      (Equiv.curry (Fin n) (Fin k) Word)), words, PMF.map_comp, PMF.map_comp]
  congr 1; funext w b
  simp only [Function.comp]
  congr 1; funext i
  have : b.val * k + i.val < n * k := by
    have := (finProdFinEquiv (b, i)).2; simp only [finProdFinEquiv_apply_val] at this; nlinarith
  rw [List.getD_eq_getElem _ _ (by simpa using this)]
  simp only [List.getElem_ofFn]
  simp [Function.curry]
  congr 1; ext; simp; ring

theorem cbdS_law (P : Params) (r : ℕ) {κ : Type} [Fintype κ] {c : ℕ} (ix : κ ≃ Fin c) :
    (cbdS P r ix).dist = iidMat (cbdElt P) (Fin r) κ := by
  let e : (Fin r × κ) × Fin P.N ≃ Fin (r * c * P.N) :=
    ((((Equiv.refl _).prodCongr ix).trans finProdFinEquiv).prodCongr (Equiv.refl _)).trans
      finProdFinEquiv
  have h1 := Sample.cbd2_law (n := r * c * P.N) (W := (r * c * P.N + 15) / 16) (by omega)
  have h2 := piPMF_map (fun _ : Fin r × κ => piPMF fun _ : Fin P.N => cbd2Law)
    fun _ => (Neg.ofCoeff : (Fin P.N → ℤ) → P.Rz)
  unfold cbdElt iidMat
  rw [cbdS, dist_bind_pure, dist_words, ← piPMF_curry, ← h2, ← piPMF_curry, ← piPMF_comp_equiv e,
    ← h1]
  simp only [PMF.map_comp]
  congr 1; funext s i k
  simp only [elt, Matrix.of_apply, Function.comp, Function.curry]
  congr 1; funext j
  congr 1
  simp [e]; ring

/-- The law of `WideP`. -/
noncomputable def wideLaw (P : Params) : PMF P.F := (uniformOfFintype _).map (wideP P)

theorem wideS_law (P : Params) (n : ℕ) : (wideS P n).dist = piPMF fun _ => wideLaw P := by
  rw [wideS, dist_bind_pure, dist_words]; exact words_groups n 12 _

theorem groups_close (q n k : ℕ) [NeZero q] :
    Close (n * (q / 2 ^ (64 * k)))
      ((words (n * k)).map fun ws (e : Fin n) => (wide ((ws.drop (e * k)).take k) : ZMod q))
      (uniformOfFintype (Fin n → ZMod q)) := by
  have h := words_groups n k fun w => (wide (List.ofFn w) : ZMod q)
  have e : ((words (n * k)).map fun ws (e : Fin n) => (wide ((ws.drop (e * k)).take k) : ZMod q)) =
      piPMF fun _ : Fin n => (words k).map fun w => (wide w : ZMod q) := by
    rw [words.eq_1 k, PMF.map_comp]
    refine Eq.trans (map_congr_support _ fun ws hs => ?_) h
    have hl : ws.length = n * k := by
      rw [words_eq] at hs; exact length_of_mem_iid hs
    funext b
    congr 2
    have hb : b.val * k + k ≤ n * k := by have := b.2; nlinarith
    refine List.ext_getElem (by simp; omega) fun i h1 h2 => ?_
    simp only [List.length_ofFn] at h2
    simp only [List.getElem_take, List.getElem_drop, List.getElem_ofFn]
    rw [List.getD_eq_getElem _ _ (by omega)]
  rw [e, ← piPMF_uniform]
  refine Close.mono (Close.piPMF fun _ => wide_mod_close k q) (le_of_eq ?_)
  rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

theorem modS_close (q n : ℕ) [NeZero q] :
    Close (n * (q / 2 ^ 320)) (modS q n).dist (uniformOfFintype (Fin n → ZMod q)) := by
  rw [modS, dist_bind_pure, dist_words]; exact groups_close q n 5

/-- A bound on the distance of `n` sampled ring elements from uniform ones. -/
noncomputable def unifErr (P : Params) (n : ℕ) : ℝ≥0∞ := (n * P.N : ℕ) * (P.q / 2 ^ 320)

theorem unifS_close (P : Params) (n : ℕ) {I : Type} [Fintype I] [DecidableEq I] (g : I → ℕ)
    (hg : Function.Injective g) (hn : ∀ i, g i < n) :
    Close (unifErr P n) ((unifS P n).dist.map (· ∘ g)) (uniformOfFintype (I → P.Rq)) := by
  let e : (Fin (n * P.N) → ZMod P.q) ≃ (Fin n → P.Rq) :=
    ((finProdFinEquiv.symm.arrowCongr (Equiv.refl _)).trans (Equiv.curry _ _ _)).trans
      ((Equiv.refl _).arrowCongr Neg.coeff.toEquiv.symm)
  have h := ((modS_close P.q (n * P.N)).map e).map (· ∘ fun i => (⟨g i, hn i⟩ : Fin n))
  rw [Sample.uniform_map_equiv, uniform_comp_inj fun a b hab => hg (Fin.mk.inj hab)] at h
  rw [unifS, dist_bind_pure, PMF.map_comp]
  rw [PMF.map_comp] at h
  refine Eq.mp (congrArg (fun f => Close _ (PMF.map f _) _) ?_) h
  funext v i
  simp only [Function.comp, dif_pos (hn i)]
  rfl

end Sylvanite.Cost
