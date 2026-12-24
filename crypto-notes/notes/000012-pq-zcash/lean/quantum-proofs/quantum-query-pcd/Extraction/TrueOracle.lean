import Extraction.Extraction13
import CompressedOracle.TrueRuns
/-! Theorem 13 without simulated proofs, under the true oracle, and classical calls as steps. -/
open Finset Classical Matrix LowDegreeOracle
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] [Fintype Y] [PartialOrder Ty] [Fintype Blk] [DecidableEq Blk] [Fintype C]
namespace Sys
variable (S : Sys F Φ Y Ty Sym Blk Ix St Wit Cl Co Pt W Dig N Cu C)
lemma phi_congr {H H' : W → Y} (h : ∀ w, S.App w → H w = H' w) {x c} (p : S.Phi H x c) : S.Phi H' x c :=
  ⟨p.1, fun g m w a e => h w a ▸ p.2 g m w a e⟩
lemma holds_congr {H H' : W → Y} (h : ∀ w, S.App w → H w = H' w) {x} (p : S.Holds H x) : S.Holds H' x := by
  induction p with
  | mk c p _ ih => exact .mk c (S.phi_congr h p) ih
lemma Dag.holds {D q0 H k} (d : S.Dag D ∅ q0 H k) : S.Holds H k.1 := by
  induction d with
  | sim s => obtain ⟨_, -, -, m, -⟩ := s; simp at m
  | node p _ _ _ f _ ih => exact .mk _ f ih
variable [Fintype W] [Fintype Cu] [Fintype Pt] [Fintype (Φ →ₗ[F] Y)] {M : Type} [Fintype M]
/-- the state over oracles after the last call -/
def called (J : M → Finset Pt) (T : M → Finset Cu) (χ : (Φ →ₗ[F] Y) × M → ℂ) :
    (Φ →ₗ[F] Y) × M × (Pt → Option Y) × (Cu → Option Y) → ℂ := fun x => ∑ m, S.call J T x.1 x.2 m * χ (x.1, m)
theorem law (log : M → Finset W) (J T) (v : QueryPcd.Ix C S.cl Y M → ℂ) (E : (W → Y) → M × (Pt → Option Y) × (Cu → Option Y) → Prop)
    (app : ∀ H H' m, (∀ w, S.App w → H w = H' w) → E H m → E H' m) :
    nn (cut (fun x => E (fun w => tab x.2.1 (S.bits w)) x.2.2) (S.final log J T v)) =
      nn (cut (fun x => E (fun w => tab x.2.1 (S.bits w)) x.2.2) (S.π.hat (S.call J T) *ᵥ v)) := by
  rw [final, cut_mulVec (E := fun x => E (fun w => tab x.2.1 (S.bits w)) x.2.2) fun x y a _ => ?_, S.π.nn_comp]
  obtain ⟨-, e2, e3⟩ := ctl_ne a
  have : ∀ w, S.App w → tab x.2.1 (S.bits w) = tab y.2.1 (S.bits w) := fun w h => by
    unfold tab
    rw [e3 _ fun m => (S.π.mem_free.1 m).1 (by rw [S.cl_app h]; exact mem_insert_self _ _)]
  rw [e2]
  exact ⟨app _ _ _ this, app _ _ _ fun w h => (this w h).symm⟩
theorem true_law (J T) (χ : (Φ →ₗ[F] Y) × M → ℂ) (E : (W → Y) → M × (Pt → Option Y) × (Cu → Option Y) → Prop)
    (app : ∀ H H' m, (∀ w, S.App w → H w = H' w) → E H m → E H' m) :
    nn (cut (fun x => E (fun w => tab x.2.1 (S.bits w)) x.2.2) (S.final (fun _ => ∅) J T (S.π.plain χ))) =
      nn (cut (fun x => E (fun w => x.1 (S.Z.Lc.e w)) x.2) (S.called J T χ)) := by
  rw [S.law _ J T _ E app, S.π.hat_plain, S.π.plain_law _ fun H m => E (fun w => H (S.bits w)) m]
  simp only [S.r_eq]; rfl
theorem soundness {j k0 n : ℕ} {t η : ℝ} {χ} (run : TrueRun S.π S.cl (S.out ∅) M j t χ)
    (J : M → Finset Pt) (T : M → Finset Cu) (claims : M × (Pt → Option Y) × (Cu → Option Y) → List (Kid St Cl W Blk Co))
    (wt : ∀ m, S.π.weight S.cl (S.out ∅) (J m) (T m) ≤ k0) (hn : j + k0 ≤ n) (room : n + S.Z.O.u ≤ S.π.n0) (room0 : n + k0 ≤ S.π.n0)
    (hB : S.Z.O.u' ≤ S.Z.Lc.B') (hη : S.Z.Eta η) (hδ0 : 0 ≤ S.Z.O.δ) (hδ : S.Z.O.δ ≤ η)
    (small : (n + (S.π.iota * S.Z.O.u + 1) : ℕ) * η ≤ 1 / 1000) :
    nn (cut (fun x => ∃ k ∈ claims x.2, S.Accepted (J x.2.1) (T x.2.1) x.2.2 k ∧ ¬ S.Holds (fun w => x.1 (S.Z.Lc.e w)) k.1)
      (S.called J T χ)) ≤ kappa (t + √k0) n 0 k0 (S.π.iota * S.Z.O.u + 1) S.Z.O.ε η
        ((n + (S.π.iota * S.Z.O.u + 1) : ℕ) * η) ((3 * n + S.Z.O.u' : ℕ) * η) := by
  have η0 := hδ0.trans hδ
  have := S.extraction (κ := 0) (Non := Y) S.Z.M.τ (run.run (out := S.out) _) J T claims wt hn room room0 hB hη hδ0 hδ
    (fun d => by simpa [P_true] using P_cond S.Z.O.kap (fun _ => True) (fun _ y => S.Z.M.τ y = d) η fun r _ => hη d r) small
  rw [Nat.cast_zero, zero_mul, zero_add, Real.sq_sqrt (by unfold kappa; positivity)] at this
  rw [← S.true_law J T χ (fun H m => ∃ k ∈ claims m, S.Accepted (J m.1) (T m.1) m.2 k ∧ ¬ S.Holds H k.1)
    fun H H' m e ⟨k, a, b, c⟩ => ⟨k, a, b, fun h => c (S.holds_congr (fun w h => (e w h).symm) h)⟩]
  exact le_trans (cut_mono fun x _ ⟨k, a, b, c⟩ => .inl ⟨k, a, b, fun d => c d.holds⟩) this
/-- a classical state: the memory is g f -/
def det (g : (Φ →ₗ[F] Y) → M) : (Φ →ₗ[F] Y) × M → ℂ :=
  fun x => if x.2 = g x.1 then ((√(Fintype.card (Φ →ₗ[F] Y)))⁻¹ : ℝ) else 0
lemma called_det (J T) (g : (Φ →ₗ[F] Y) → M) : S.called J T (det g) = det fun f => (g f, S.tbl f (J (g f)) (T (g f))) := by
  funext ⟨f, m⟩
  simp only [called, det, call, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, ite_mul, one_mul, zero_mul]
  congr
lemma nn_det (g : (Φ →ₗ[F] Y) → M) (E : (Φ →ₗ[F] Y) × M → Prop) (h : ∀ f, E (f, g f)) : nn (cut E (det g)) = 1 := by
  rw [cut_congr (E' := fun _ => True) fun x z => iff_true_intro (by
    have : x.2 = g x.1 := by_contra fun n => z (if_neg n)
    simpa [← this] using h x.1), cut_true, nn, Fintype.sum_prod_type]
  simp [det, apply_ite norm]
/-- one classical call at the cube point w m -/
lemma ask_point {j t} {g : (Φ →ₗ[F] Y) → M} (r : TrueRun S.π S.cl (S.out ∅) M j t (det g)) (w : M → W) :
    TrueRun S.π S.cl (S.out ∅) (M × Y) (j + 1) (t + 1) (det fun f => (g f, f (S.Z.Lc.e (w (g f))))) := by
  have := r.step (fun f => Matrix.of fun (m' : M × Y) m => if m' = (m, f (S.Z.Lc.e (w m))) then 1 else 0) (J := fun _ => ∅)
    (S := fun m => {S.bits (w m)}) (J' := fun _ => ∅) (S' := fun m => {S.bits (w m.1)}) 1
    ⟨fun f g m' m _ b => by
      have := b _ (mem_singleton_self _)
      rw [S.r_eq] at this
      simp [this], fun f m' m n => by
        have : m' = (m, f (S.Z.Lc.e (w m))) := by_contra fun e => n (by simp [e])
        rw [this]; exact ⟨rfl, rfl⟩⟩
    (fun f => by
      ext m m'
      rw [mul_apply, sum_eq_single (m', f (S.Z.Lc.e (w m'))) (fun x _ c => by simp [c]) (by simp), one_apply]
      by_cases c : m = m'
      · simp [c]
      · simp [c, Ne.symm c])
    fun m => by
      unfold Pic.weight
      rw [card_empty, mul_zero, zero_add]
      exact (card_le_card sdiff_subset).trans (by simp)
  rw [Nat.cast_one, Real.sqrt_one] at this
  convert this using 1
  funext ⟨f, m⟩
  simp only [det, of_apply, mul_ite, mul_zero, sum_ite_eq', mem_univ, if_true, ite_mul, one_mul, zero_mul]
  congr
lemma weight_le (T : Finset Cu) (o) : S.π.weight S.cl o ∅ T ≤ #T := by
  unfold Pic.weight
  rw [card_empty, mul_zero, zero_add]
  exact (card_le_card sdiff_subset).trans card_image_le
lemma q0_tbl {f J T w} (n : ¬ S.App w) (m : S.bits w ∈ T) : S.q0 (S.tbl f J T).2 w = some (S.Z.o w + f (S.Z.Lc.e w)) := by
  simp [q0, tbl, n, m, S.r_eq]
lemma tbl_eq {f g J T w} (e : S.tbl g J T = S.tbl f J T) (m : S.bits w ∈ T) : g (S.Z.Lc.e w) = f (S.Z.Lc.e w) := by
  simpa [tbl, m, S.r_eq] using congrFun (congrArg Prod.snd e) (S.bits w)
/-- a claim that is accepted for every f is accepted with probability 1 -/
lemma sure (J T) (g : (Φ →ₗ[F] Y) → M) (k : M × (Pt → Option Y) × (Cu → Option Y) → Kid St Cl W Blk Co)
    (h : ∀ f, S.Accepted (J (g f)) (T (g f)) (S.tbl f (J (g f)) (T (g f))) (k (g f, S.tbl f (J (g f)) (T (g f))))) :
    nn (cut (fun x => S.Accepted (J x.2.2.1) (T x.2.2.1) x.2.2.2 (k x.2.2)) (S.final (fun _ => ∅) J T (S.π.plain (det g)))) = 1 := by
  rw [S.true_law J T _ (fun _ m => S.Accepted (J m.1) (T m.1) m.2 (k m)) fun _ _ _ _ => id, called_det]
  exact nn_det _ _ h
lemma total_det (J T) (g : (Φ →ₗ[F] Y) → M) : nn (S.final (fun _ => ∅) J T (S.π.plain (det g))) = 1 := by
  rw [← cut_true (S.final _ _ _ _), S.true_law _ _ _ (fun _ _ => True) fun _ _ _ _ => id, called_det]
  exact nn_det _ _ fun _ => trivial
end Sys
end QueryPcd
