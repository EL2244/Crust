import Hiding.Good
import Hiding.RareCell
import Hiding.Start
/-! Step (5): the provers' unused calls are deleted. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
section
variable {F ι M M' : Type} [AddCommGroup F] [Fintype F] [Fintype ι] [Fintype M] [Fintype M'] {cl : Cu → ι} {π : Pic F Cu Y C Pt} {a : ι}
def Tc (π : Pic F Cu Y C Pt) (a : ι) (j : ℕ) (u : Ix C cl Y M → ℂ) : Prop :=
  ∀ x, u x ≠ 0 → π.uses j x.1 ∧ #(((π.B x.1).image cl).erase a) ≤ j
lemma Tc.hat {j k} {u : Ix C cl Y M → ℂ} (hu : Tc π a j u) {G : F → Matrix M' M ℂ} {J S J' S'} (rd : π.Reads G J S J' S')
    (hk : ∀ m, π.iota * #(J m) ≤ k) (room : j + k ≤ π.n0) :
    Tc π a (j + k) (π.hat G *ᵥ u) ∧ ∀ x, (π.hat G *ᵥ u) x ≠ 0 → #(met π cl a (J' x.2.2) x.1) ≤ j + k := by
  have key : ∀ x, (π.hat G *ᵥ u) x ≠ 0 → π.uses (j + k) x.1 ∧ #(met π cl a (J' x.2.2) x.1) ≤ j + k := fun x n => by
    obtain ⟨y, p, q⟩ := mulVec_ne n
    obtain ⟨-, nr, f, gf⟩ := π.hat_ne rd p
    have := Nat.le_mul_of_pos_left #(J y.2.2) π.iota_pos
    have hk := hk y.2.2
    have kc : #(π.K cl {a} (J y.2.2) ∅ y.1) ≤ k :=
      (Pic.K_card (hu y q).1 (by omega) fun _ _ _ => rfl).trans (by simpa [Pic.weight] using hk)
    refine ⟨π.uses_mono _ _ _ (by omega) (π.uses_step _ j _ _ (hu y q).1 nr), ?_⟩
    refine (card_le_card (t := ((π.B y.1).image cl).erase a ∪ π.K cl {a} (J y.2.2) ∅ y.1) fun i hi => ?_).trans
      ((card_union_le _ _).trans (add_le_add (hu y q).2 kc))
    simp only [met, (rd.keep f _ _ gf).1, ← π.Bp_eq _ _ _ nr, mem_erase, mem_image] at hi
    by_cases b : ∃ p ∈ π.B y.1, cl p = i
    · exact mem_union_left _ (mem_erase.2 ⟨hi.1, mem_image.2 b⟩)
    · exact mem_union_right _ (π.mem_K.2 ⟨π.mem_free.2 ⟨by simpa using hi.1, fun p x e => b ⟨p, x, e⟩⟩, hi.2⟩)
  exact ⟨fun x n => ⟨(key x n).1, (card_le_card (erase_subset_erase _ (image_subset_image
    ((π.sub _ _).trans subset_union_left)))).trans (key x n).2⟩, fun x n => (key x n).2⟩
lemma Tc.mono {j j'} {u : Ix C cl Y M → ℂ} (h : Tc π a j u) (l : j ≤ j') : Tc π a j' u :=
  fun x n => ⟨π.uses_mono _ _ _ l (h x n).1, (h x n).2.trans l⟩
lemma hat_dg_comm (G : F → Matrix M' M ℂ) (Q : F → Prop) (u : Ix C cl Y M → ℂ) :
    π.hat G *ᵥ (π.hat (Pic.dg fun _ => Q) *ᵥ u) = π.hat (Pic.dg fun _ => Q) *ᵥ (π.hat G *ᵥ u) := by
  rw [mulVec_mulVec, mulVec_mulVec, π.hat_mul, π.hat_mul]
  congr 2; funext f; ext m' m0
  simp [Pic.dg, diagonal_mul, mul_diagonal]
end
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M M' : Type} [Fintype M] [Fintype M']
lemma cten' {Z : Type} [Fintype Z] (Q) (u : St C Cu Y M) (s : Z → ℂ) : S.calls Q (ten u fun _ => s) = ten (S.calls Q u) fun _ => s := by
  funext ⟨c, E, m0, z⟩
  rw [calls, ← dg_aside (Z := Z) fun (_ : M) => Q, hat_aside]
  simp only [ten, calls, hat_row, sum_mul, mul_assoc]
lemma calls_slice {Z : Type} [Fintype Z] (Q) (z : Z) (V : St C Cu Y (M × Z)) : S.calls Q (slice z V) = slice z (S.calls Q V) := by
  have e : ∀ V : St C Cu Y (M × Z), slice z V = mm (fun m => (m, z)) (fun _ => 1) V := fun V => funext fun _ => (one_mul _).symm
  rw [e, e, calls_mm]
lemma calls_smul (Q) (α : ℂ) (u : St C Cu Y M) : S.calls Q (α • u) = α • S.calls Q u := mulVec_smul ..
lemma has_inv {w v n Q f g} (h : ∀ p, S.π.r g p = 0) (k : S.has w v n Q f) : S.has w v n Q (f + g) := fun i hi => by
  rw [map_add, Pi.add_apply, h, add_zero, k i hi]
lemma has_same {k j : Fin m} {w v n n' y f} (cj : S.L.cell j) (e : S.L.kap y = S.L.kap (v j)) :
    S.has w (Function.update v j y) n (S.vis (Function.update v j y)) f ↔ S.has w v n' (S.vis v) f := by
  have : S.vis (Function.update v j y) = S.vis v := by funext k; simp only [vis, S.rho_update e]
  rw [this, has_iff, has_iff]
  refine forall₂_congr fun i hi => ?_
  rw [Function.update_of_ne fun x => hi.1 (by rw [x]; exact cj), S.L.tree_non _ _ _ n n' hi.1,
    S.L.pnt_ch i _ _ (S.L.τ ∘ v) _ fun t ht => by
      simp only [Function.comp]; rw [Function.update_of_ne fun x => S.L.tree_ch _ _ hi.1 ht (by rw [x]; exact cj)]]
lemma has_non {w v n n' f} : S.has w v n (S.vis v) f ↔ S.has w v n' (S.vis v) f := by
  rw [has_iff, has_iff]; exact forall₂_congr fun i hi => by rw [S.L.tree_non _ _ _ n n' hi.1]
/-- calls with the history hist pass the programming of the round cells -/
lemma pass_cells (η0 : 0 ≤ η) {H A : Type} [Fintype H] [Fintype A] (w : A → (Fin m → Co) → Fin m → D) (Q : A → (Fin m → Co) → (Φ →ₗ[K] Y) → Prop)
    (hist : (Fin m → Co) → (Φ →ₗ[K] Y) → H) (J : (Fin m → Co) → H → Finset Pt)
    (inv : ∀ ρ f g, g ∈ S.π.van (J ρ (hist ρ f)) → hist ρ (f + g) = hist ρ f) (Z : (Fin m → Co) → Pt)
    (iq : ∀ y ρ f g, g ∈ S.π.van {Z ρ} → Q y ρ f → Q y ρ (f + g)) {j k b : ℕ} (hJ : ∀ ρ h, S.π.iota * #(J ρ h) ≤ k)
    (hb : j + S.π.iota + k ≤ b) (room : b ≤ S.π.n0) (u : St C Cu Y M) (hu : Tc S.π none j u) :
    ∑ n, ∑ v, ∑ y, ∑ z, ∑ h, nn (S.show' (w y (S.L.rho v)) v n z (fun f => hist (S.L.rho v) f = h ∧ Q y (S.L.rho v) f) u -
      S.calls (hist (S.L.rho v) · = h) (S.show' (w y (S.L.rho v)) v n z (Q y (S.L.rho v)) u)) ≤
    4 * (b * η * ∑ n, ∑ v, ∑ y, ∑ z, nn (S.show' (w y (S.L.rho v)) v n z (Q y (S.L.rho v)) u)) := by
  let β := fun n v y h => S.calls (hist (S.L.rho v) · = h) (S.calls (fun f => Q y (S.L.rho v) f ∧ S.has (w y (S.L.rho v)) v n (S.vis v) f) u)
  let φ := fun p y n v => S.cc v * ∑ h, nn (cut (fun x => some p ∈ met S.π some none (J (S.L.rho v) h) x.1) (β n v y h))
  have φ0 : ∀ p y n v, 0 ≤ φ p y n v := fun p y n v => mul_nonneg (S.cc_pos v).le (sum_nonneg fun _ _ => nn0 _)
  have s1 : ∀ n v y, ∑ z, ∑ h, nn (S.show' (w y (S.L.rho v)) v n z (fun f => hist (S.L.rho v) f = h ∧ Q y (S.L.rho v) f) u -
      S.calls (hist (S.L.rho v) · = h) (S.show' (w y (S.L.rho v)) v n z (Q y (S.L.rho v)) u)) ≤
      4 * ∑ p, if ∃ i, S.L.cell i ∧ S.pt (w y (S.L.rho v)) v n i = p then φ p y n v else 0 := fun n v y => by
    have c1 := calls_one (π := S.π) (a := none) (hist (S.L.rho v)) (J (S.L.rho v)) (inv _) (acts_exch (S.cells (w y (S.L.rho v)) v n S.L.cell))
      (by simp [cells]) (ten (S.calls (fun f => Q y (S.L.rho v) f ∧ S.has (w y (S.L.rho v)) v n (S.vis v) f) u)
        fun _ => S.spare (w y (S.L.rho v)) v n S.L.cell)
    simp only [inter_univ] at c1
    rw [sum_comm]
    calc _ = _ := sum_congr rfl fun h _ => by
            simp only [show', calls_smul, calls_slice, ← smul_sub, nn_smul, ← mul_sum, and_assoc, ← S.calls_calls (hist (S.L.rho v) · = h),
              prog, ← cten']
            exact congrArg _ (slice_sum (_ - _))
      _ ≤ _ := by
            rw [← mul_sum]
            simp only [S.cten' _ u]
            refine (mul_le_mul_of_nonneg_left c1 (sq_nonneg _)).trans ?_
            rw [mul_left_comm]
            refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
            have e : ∀ h, nn (cut (fun x => ∃ i ∈ S.cells (w y (S.L.rho v)) v n S.L.cell, i ∈ met S.π some none (J (S.L.rho v) h) x.1)
                (S.calls (hist (S.L.rho v) · = h) (ten (S.calls (fun f => Q y (S.L.rho v) f ∧ S.has (w y (S.L.rho v)) v n (S.vis v) f) u)
                  fun _ => S.spare (w y (S.L.rho v)) v n S.L.cell))) ≤ (∑ p, if ∃ i, S.L.cell i ∧ S.pt (w y (S.L.rho v)) v n i = p then
                  nn (cut (fun x => some p ∈ met S.π some none (J (S.L.rho v) h) x.1) (β n v y h)) else 0) *
                  (Fintype.card ({k // S.L.cell k} → Y) : ℝ)⁻¹ := fun h => by
              rw [cten', cut_ten fun c _ => ∃ i ∈ S.cells (w y (S.L.rho v)) v n S.L.cell, i ∈ met S.π some none (J (S.L.rho v) h) c, nn_ten',
                nn_spare]
              refine mul_le_mul_of_nonneg_right ((cut_mono fun x _ ⟨i, a, c⟩ => ?_).trans ((cut_exists (E := fun p x =>
                (∃ i, S.L.cell i ∧ S.pt (w y (S.L.rho v)) v n i = p) ∧ some p ∈ met S.π some none (J (S.L.rho v) h) x.1) _).trans
                (sum_le_sum fun p _ => ?_))) (by positivity)
              · split_ifs with x
                · exact cut_mono fun _ _ e => e.2
                · simp [x, cut, nn]
              · obtain ⟨t, a', rfl⟩ := mem_image.1 a
                exact ⟨_, ⟨t, (mem_filter.1 a').2, rfl⟩, c⟩
            refine (mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => e h) (sq_nonneg _)).trans (le_of_eq ?_)
            rw [← sum_mul, amp_sq, mul_left_comm, cc_eq, sum_comm, sum_mul]
            exact sum_congr rfl fun p _ => by split_ifs <;> simp [φ, mul_comm]
  have s2 : ∀ p y, ∑ n, ∑ v, (if ∃ i, S.L.cell i ∧ S.pt (w y (S.L.rho v)) v n i = p then φ p y n v else 0) ≤ η * ∑ n, ∑ v, φ p y n v := fun p y => by
    by_cases ex : ∃ i w v n, S.L.cell i ∧ S.pt w v n i = p
    · obtain ⟨i, w0, v0, n0, ci, e⟩ := ex
      refine le_trans (le_of_eq (sum_congr rfl fun n _ => sum_congr rfl fun v _ => if_congr ⟨fun ⟨t, _, x⟩ => S.pt_inj (x.trans e.symm) ▸ x, fun x => ⟨i, ci, x⟩⟩ rfl rfl))
        (S.rare_cell ci (w y) (φ p y) (φ0 p y) (fun n n' v => by simp only [φ, β, S.has_non (n := n) (n' := n')]) (fun n v t y' ct _ e => ?_) p)
      have : S.cc (Function.update v t y') = S.cc v := by
        unfold cc; rw [show S.vis (Function.update v t y') = S.vis v by funext k; simp only [vis, S.rho_update e]]
      simp only [φ, β, S.has_same (k := i) (n' := n) ct e, S.rho_update e, this]
    · rw [sum_eq_zero fun n _ => sum_eq_zero fun v _ => if_neg fun ⟨i, x⟩ => ex ⟨i, _, _, _, x⟩]
      exact mul_nonneg η0 (sum_nonneg fun _ _ => sum_nonneg fun _ _ => φ0 ..)
  have s3 : ∀ n v y, ∑ p, φ p y n v ≤ b * ∑ z, nn (S.show' (w y (S.L.rho v)) v n z (Q y (S.L.rho v)) u) := fun n v y => by
    rw [show_sum, ← calls_norm (π := S.π) (fun _ => hist (S.L.rho v)), ← mul_sum, mul_left_comm, mul_sum _ _ (b : ℝ), sum_comm]
    refine mul_le_mul_of_nonneg_left (sum_le_sum fun h _ => cut_sum fun x nx => ?_) (S.cc_pos v).le
    have t1 := (hu.hat (k := S.π.iota) (S.π.dg_reads (Q := fun _ f => Q y (S.L.rho v) f ∧ S.has (w y (S.L.rho v)) v n (S.vis v) f)
      (J := fun _ => {Z (S.L.rho v)}) (S := fun _ => univ)
      fun _ f g a c e => ⟨iq _ _ f g a e.1, S.has_inv (fun p => c p (mem_univ p)) e.2⟩) (by simp) (by omega)).1
    have t2 := (t1.hat (S.π.dg_reads (Q := fun _ f => hist (S.L.rho v) f = h) (J := fun _ => J (S.L.rho v) h) (S := fun _ => ∅)
      fun _ f g a _ e => by subst e; exact inv _ f g a) (fun _ => hJ _ h) (by omega)).2 x nx
    refine Nat.cast_le.2 (le_trans (card_le_card_of_injOn some (fun p hp => ?_) (Option.some_injective _).injOn) (t2.trans hb))
    simpa using hp
  refine (sum_le_sum fun n _ => sum_le_sum fun v _ => sum_le_sum fun y _ => s1 n v y).trans ?_
  simp only [← mul_sum]
  refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
  have r : ∀ ψ : Cu → A → Non → (Fin m → Y) → ℝ, ∑ n, ∑ v, ∑ y, ∑ p, ψ p y n v = ∑ p, ∑ y, ∑ n, ∑ v, ψ p y n v := fun ψ => by
    simp only [← Fintype.sum_prod_type']
    exact Fintype.sum_equiv ⟨fun x => (x.2.2.2, x.2.2.1, x.1, x.2.1), fun x => (x.2.2.1, x.2.2.2, x.2.1, x.1), fun _ => rfl, fun _ => rfl⟩ _ _
      fun _ => rfl
  rw [r]
  refine (sum_le_sum fun p _ => sum_le_sum fun y _ => s2 p y).trans ?_
  simp only [← mul_sum]
  rw [← r, mul_comm (b : ℝ), mul_assoc]
  simp only [mul_sum _ _ (b : ℝ)] at s3 ⊢
  exact mul_le_mul_of_nonneg_left (sum_le_sum fun n _ => sum_le_sum fun v _ => sum_le_sum fun y _ => s3 n v y) η0
end Zk
end QueryPcd
