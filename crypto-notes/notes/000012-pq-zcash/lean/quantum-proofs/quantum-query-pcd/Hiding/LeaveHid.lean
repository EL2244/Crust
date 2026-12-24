import Hiding.LeaveHidPass
/-! Step (3) of the proof of Theorem 16. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
def Rel3 (M : Type) [Fintype M] (Γ : Type) [Fintype Γ] (Γ' : Type) [Fintype Γ'] (j i : ℕ) (δ : ℝ) (x : Γ → St C Cu Y M) (y : Γ' → St C Cu Y M) : Prop :=
  ∃ (Z Kk : Type) (_ : Fintype Z) (e : Γ' × Z ≃ Γ) (α : Γ' → ℂ) (κ : Γ' → Kk) (β : Kk → St C Cu Y M) (s : Γ' → Z → ℂ)
    (Xo : Γ' → Finset (Option Cu)) (σ : Γ' → Finset (Option Cu) → Equiv.Perm (Sp Cu Y × Z)),
    (∀ γ, y γ = α γ • β (κ γ)) ∧ (∀ γ, nn (s γ) = 1) ∧ (∀ γ, Acts (Xo γ) (σ γ)) ∧ (∀ γ, Loc (Xo γ) (σ γ)) ∧
    (∀ γ, ∀ i ∈ Xo γ, ∃ w, i = some (S.bits w) ∧ ¬ S.L.cell (S.L.pos w)) ∧ Hid (fun γ => ‖α γ‖ ^ 2) κ Xo (i * η) ∧
    (∀ γ, Tm S.π none j (β (κ γ))) ∧ ∑ γ, ‖α γ‖ ^ 2 * nn (β (κ γ)) ≤ 1 ∧
    nf (fun p : Γ' × Z => x (e p) - slice p.2 (act (fun c _ => σ p.1 (apart some (S.π.B c))) (ten (y p.1) fun _ => s p.1))) ≤ δ
lemma nf_slice {Γ Z : Type} [Fintype Γ] [Fintype Z] (V : Γ → St C Cu Y (M × Z)) : nf (fun p : Γ × Z => slice p.2 (V p.1)) = nf V := by
  simp only [nf, Fintype.sum_prod_type, slice_sum]
lemma slice_hat {F M' Z : Type} [AddCommGroup F] [Fintype F] [Fintype M'] [Fintype Z] {π : Pic F Cu Y C Pt} (O : F → Matrix M' M ℂ) (z : Z) (V : St C Cu Y (M × Z)) :
    π.hat O *ᵥ slice z V = slice z (π.hat (aside Z O) *ᵥ V) := funext fun ⟨c, E, m'⟩ => by rw [hat_row]; exact (hat_aside ..).symm
lemma aH_sq (ρ) : ‖S.aH ρ‖ ^ 2 = (Fintype.card ({k // S.L.hid ρ k} → Y) : ℝ)⁻¹ := amp_sq _
lemma aH_ne (ρ) : S.aH ρ ≠ 0 := fun e => by
  have := S.aH_sq ρ
  rw [e, norm_zero, zero_pow two_ne_zero] at this
  exact (inv_pos.2 (by exact_mod_cast Fintype.card_pos)).ne this
lemma aB_sq (g : S.Rec) : ‖S.aB g‖ ^ 2 * (Fintype.card ({k // S.L.cell k} → Y) : ℝ)⁻¹ = ‖S.cg g‖ ^ 2 := by
  rw [cg_sq, aB, norm_mul, mul_pow, amp_sq, aH_sq, mul_assoc, cc_eq]
lemma wA_sum (r g) (u : St C Cu Y M) : ∑ e, nn (amp (Non × Ω1 × Ω2) • slice e (S.prog (S.dat r g) g.2.2.2.1 g.1 (S.hidP g) u)) = ‖S.aB g‖ ^ 2 * nn u := by
  simp only [nn_smul, ← mul_sum, slice_sum, nn_prog, aB, norm_mul, mul_pow, aH_sq, amp_sq]
  rw [show (Fintype.card ({k // S.hidP g k} → Y) : ℝ) = Fintype.card ({k // S.L.hid (S.L.rho g.2.2.2.1) k} → Y) from rfl]; ring
lemma core_mm {M' : Type} [Fintype M'] (r g) (e : M' → M) (α : M' → ℂ) (u : St C Cu Y M) : S.core r g (mm e α u) = mm e α (S.core r g u) := by
  funext x; simp only [core, slice, prog, act, ten, calls_mm, mm]; ring
lemma core_tm {j} {u : St C Cu Y M} (h : Tm S.π none j u) (r g) (room : j + (S.π.iota * S.q + m) ≤ S.π.n0) :
    Tm S.π none (j + (S.π.iota * S.q + m)) (S.core r g u) := fun x n =>
  (h.hat (S.Q_reads r g.1) (fun _ => S.wt_Q _ _) room).1 (x.1, (exch (S.cells (S.view r g.1) g.1.2.2.2.1 g.1.1 S.L.cell) (x.2.1, g.2)).1, x.2.2)
    (left_ne_zero_of_mul n)
lemma isoB (r) (u : St C Cu Y M) : ∑ g : S.Rec × Sp Cu Y, ‖S.aB g.1‖ ^ 2 * nn (S.core r g u) = nn u :=
  (sum_congr rfl fun g _ => (nn_smul ..).symm.trans (congrArg nn (S.wB_op r g u).symm)).trans (S.good_B.iso r u)
theorem far_hid (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) {n : ℕ} (hn : P.wsum + P.asks * S.w ≤ n) (room : n ≤ S.π.n0) (η0 : 0 ≤ η) :
    S.far (S.lev (S.l + S.height)) S.wB P m0 ≤
      4 * √(P.asks * η) * (P.tsum + P.asks * (√(S.π.iota * S.q) + √m)) + P.asks * (2 * √(n * η)) := by
  have key := simulate (W := S.wA) (W' := S.wB) (n := n) (N := P.asks) (w := S.w) (c := 4 * √(P.asks * η))
    (d := 4 * √(P.asks * η) * (√(S.π.iota * S.q) + √m) + 2 * √(n * η)) S.Rel3 ?fin ?step ?ask P (Γ := Unit) (Γ' := Unit) (j := 0) (i := 0) (δ := 0)
    (x := fun _ => S.start m0) (y := fun _ => S.start m0) ⟨Unit, Unit, inferInstance, Equiv.prodUnique _ _, fun _ => 1, id, fun _ => S.start m0,
      fun _ _ => 1, fun _ => ∅, fun _ _ => 1, fun _ => (one_smul _ _).symm, fun _ => by simp [nn], fun _ => ⟨fun _ _ _ => rfl, fun _ _ _ _ _ => rfl⟩,
      fun _ _ _ _ _ _ _ => rfl, by simp, fun φ _ i => by simp, fun _ => (S.start_sm m0).tied, by simp [start_nn], by
        refine nf_le_of_sq le_rfl (le_of_eq ?_)
        simp [nn, slice, act, ten]⟩ (by omega) (by omega)
  · simp only [Fintype.sum_unique, ← lev_wA] at key
    exact key.trans_eq (by ring)
  case fin =>
    rintro M Γ Γ' _ _ _ j i δ x y ⟨Z, Kk, _, e, α, κ, β, s, Xo, σ, hy, s1, ac, lc, ty, hid, tm, t, d⟩ E
    have := (gap_le (fun p => x (e p)) _ fun i : Ix C some Y M => E i.2.2).trans d
    have k : ∀ b : Prop, ∑ p : Γ' × Z, nn (cut (fun i : Ix C some Y M => E i.2.2 ↔ b)
        (slice p.2 (act (fun c _ => σ p.1 (apart some (S.π.B c))) (ten (y p.1) fun _ => s p.1)))) = ∑ γ, nn (cut (fun i => E i.2.2 ↔ b) (y γ)) := fun b => by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun γ _ => ?_
      have : ∀ z (V : St C Cu Y (M × Z)), cut (fun i : Ix C some Y M => E i.2.2 ↔ b) (slice z V) = slice z (cut (fun i => E i.2.2.1 ↔ b) V) := fun _ _ => rfl
      simp only [this, slice_sum]
      rw [act_cut _ fun _ m => E m ↔ b, nn_act, cut_ten fun _ m => E m ↔ b, nn_ten', s1, mul_one]
    rwa [k, k, Equiv.sum_comp e fun γ => nn (cut (fun i : Ix C some Y M => E i.2.2 ↔ True) (x γ)),
      Equiv.sum_comp e fun γ => nn (cut (fun i : Ix C some Y M => E i.2.2 ↔ False) (x γ))] at this
  case step =>
    rintro M M' Γ Γ' _ _ _ _ j i δ x y O J T J' T' k ⟨Z, Kk, _, e, α, κ, β, s, Xo, σ, hy, s1, ac, lc, ty, hid, tm, t, d⟩ rd iso wt l l'
    have xa : ∀ γ, none ∉ Xo γ := fun γ h => by obtain ⟨w, e, -⟩ := ty γ _ h; cases e
    have ε0 : 0 ≤ i * η := by positivity
    have th := fun γ => (tm γ).hat rd wt (by omega)
    refine ⟨Z, Kk, inferInstance, e, α, κ, fun k => S.π.hat O *ᵥ β k, s, Xo, σ, fun γ => by beta_reduce; rw [hy, mulVec_smul], s1, ac, lc, ty, hid,
      fun γ => (th γ).1, by simpa only [S.π.nn_hat iso] using t, ?_⟩
    have b1 := close_hid hid ε0 β s s1 ac (fun _ c _ => apart some (S.π.B c)) (fun _ c m => apart some (S.π.Bp (J m) c ∪ T m))
      (fun _ c m => S.π.K some {none} (J m) (T m) c) (fun γ c _ i hi n => K_iff (fun e => xa _ (e ▸ hi)) n) (b := k)
      (fun γ x n => (tm γ).K x n (wt _) (by omega) fun _ _ _ => rfl) t
    have b2 := close_hid hid ε0 (fun k => S.π.hat O *ᵥ β k) s s1 ac (fun _ c m => apart some (S.π.Bp (J' m) c ∪ T' m)) (fun _ c _ => apart some (S.π.B c))
      (fun _ c m => S.π.K some {none} (J' m) (T' m) c) (fun γ c _ i hi n => (K_iff (fun e => xa _ (e ▸ hi)) n).symm) (b := k)
      (fun γ => (th γ).2) (by simpa only [S.π.nn_hat iso] using t)
    have b0 := (nf_le fun p => (S.π.nn_hat iso _).le).trans d
    have b1' := (nf_slice _).trans_le ((nf_le fun p => (S.π.nn_hat (G := aside Z O) (fun f => by convert aside_iso iso f) _).le).trans b1)
    have b2' := (nf_slice _).trans_le b2
    refine le_trans (le_of_eq ?_) ((nf_add _ _).trans ((add_le_add ((nf_add _ _).trans (add_le_add b0 b1')) b2').trans ?_))
    · congr 1; funext p
      have f := far_hat (Ω := Unit) (ω := ()) (X := fun _ _ => Xo p.1) (X' := fun _ _ => Xo p.1) (σ := fun _ _ => σ p.1) (σ' := fun _ _ => σ p.1)
        rd (fun _ => ac _) (fun _ => ac _) (fun _ _ _ _ => rfl) (ten (α p.1 • β (κ p.1)) fun _ => s p.1)
      rw [hat_ten (s' := fun _ => s p.1) rd fun _ _ _ _ => rfl, mulVec_smul] at f
      rw [mulVec_sub, mulVec_sub, slice_hat O p.2 (act _ _), ← f, hy]
      beta_reduce
      rw [hy, mulVec_smul]
      funext y; simp only [slice, Pi.sub_apply, Pi.add_apply]; ring
    · have : √(k * (i * η)) ≤ √(P.asks * η) * √k := by
        rw [← Real.sqrt_mul (by positivity), mul_comm]
        exact Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (by exact_mod_cast l') η0) (by positivity))
      linarith
  case ask =>
    rintro M Γ Γ' _ _ _ j i δ x y rq ⟨Z, Kk, _, e, α, κ, β, s, Xo, σ, hy, s1, ac, lc, ty, hid, tm, t, d⟩ l l'
    have xa : ∀ γ, none ∉ Xo γ := fun γ h => by obtain ⟨w, e, -⟩ := ty γ _ h; cases e
    have ε0 : 0 ≤ i * η := by positivity
    have rm : j + (S.π.iota * S.q + m) ≤ j + S.w := by unfold w; omega
    let cr : X × Θ → St C Cu Y M → St C Cu Y M := fun r => mm id fun m => if rq m = r then 1 else 0
    let em : Pf Y D Dig Non m → St C Cu Y M → St C Cu Y (M × Pf Y D Dig Non m) := fun p => mm Prod.fst fun m => if m.2 = p then 1 else 0
    have be : ∀ r p u, branch rq r p u = em p (cr r u) := fun r p u => funext fun x => by
      simp only [branch, em, cr, mm, id]; by_cases x.2.2.2 = p <;> by_cases rq x.2.2.1 = r <;> simp [*]
    have ne : ∀ p u, nn (em p u) = nn u := fun p u => by
      have := cut_rq (fun _ : M => ()) () p u
      simp only [cut_true] at this
      rw [← this]; congr 1; funext x; simp [em, mm, branch]
    have nc : ∀ u, ∑ r, nn (cr r u) = nn u := fun u => by
      rw [← cut_fibres (fun x => rq x.2.2) u]; congr 1; funext r; congr 1; funext x; simp [cr, mm, cut]
    have hr : Hid (fun g : (X × Θ) × S.Rec × Sp Cu Y => ‖S.aB g.2.1‖ ^ 2) (fun g => (g.1, S.wB.pf g.1 g.2, fun u : St C Cu Y M => S.core g.1 g.2 u))
        (fun g => S.Xh g.1 g.2.1) η := fun φ φ0 i => by
      simp only [Fintype.sum_prod_type (α₁ := X × Θ), mul_sum]
      refine sum_le_sum fun r _ => ?_
      simpa only [mul_sum] using S.rare_hid (M := M) r η0 (fun k => φ (r, k)) (fun _ => φ0 _) i
    have hp := hid.prod hr (fun _ => by positivity) fun _ => by positivity
    simp only [← mul_pow, ← norm_mul] at hp
    have tot : ∑ γ : Γ' × (X × Θ) × S.Rec × Sp Cu Y, ‖α γ.1 * S.aB γ.2.2.1‖ ^ 2 * nn (S.core γ.2.1 γ.2.2 (cr γ.2.1 (β (κ γ.1)))) ≤ 1 := by
      refine le_trans (le_of_eq ?_) t
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun γ _ => ?_
      rw [← nc, Fintype.sum_prod_type, mul_sum]
      refine sum_congr rfl fun r _ => ?_
      rw [← S.isoB r, mul_sum]
      exact sum_congr rfl fun g _ => by rw [norm_mul]; ring
    have tc : ∀ γ r, Tm S.π none j (cr r (β (κ γ))) := fun γ r x n => tm γ x (right_ne_zero_of_mul n)
    let e' : (Γ' × (X × Θ) × S.Rec × Sp Cu Y) × Z × Sp Cu Y ≃ Γ × (X × Θ) × (S.Rec × Sp Cu Y) × Sp Cu Y :=
      ⟨fun p => (e (p.1.1, p.2.1), p.1.2.1, p.1.2.2, p.2.2), fun p => (((e.symm p.1).1, p.2.1, p.2.2.1), (e.symm p.1).2, p.2.2.2),
        fun p => by simp, fun p => by simp⟩
    let sH := fun (r : X × Θ) (g : S.Rec) => S.spare (S.dat r g) g.2.2.2.1 g.1 (S.hidP g)
    refine (?_ : S.Rel3 _ (Γ × (X × Θ) × (S.Rec × Sp Cu Y) × Sp Cu Y) (Γ' × (X × Θ) × S.Rec × Sp Cu Y) _ _ _
      (fun γ => S.wA.op γ.2.1 γ.2.2 (branch rq γ.2.1 (S.wB.pf γ.2.1 γ.2.2.1) (x γ.1)))
      fun γ => S.wB.op γ.2.1 γ.2.2 (branch rq γ.2.1 (S.wB.pf γ.2.1 γ.2.2) (y γ.1)))
    refine ⟨Z × Sp Cu Y, Kk × (X × Θ) × Pf Y D Dig Non m × (St C Cu Y M → St C Cu Y M), inferInstance, e', fun γ => α γ.1 * S.aB γ.2.2.1,
      fun γ => (κ γ.1, γ.2.1, S.wB.pf γ.2.1 γ.2.2, fun u => S.core γ.2.1 γ.2.2 u), fun k => em k.2.2.1 (k.2.2.2 (cr k.2.1 (β k.1))),
      fun γ z => s γ.1 z.1 * ((S.aH (S.L.rho γ.2.2.1.2.2.2.1))⁻¹ * sH γ.2.1 γ.2.2.1 z.2), fun γ => Xo γ.1 ∪ S.Xh γ.2.1 γ.2.2.1,
      fun γ T => comp2 (σ γ.1 T) (exch (S.Xh γ.2.1 γ.2.2.1 ∩ T)), fun γ => ?_, fun γ => ?_, fun γ => acts_comp (ac _), fun γ => loc_comp (lc _),
      fun γ i hi => (mem_union.1 hi).elim (ty _ i) fun h => ?_, by simpa only [Nat.cast_succ, add_mul, one_mul] using hp.1,
      fun γ x n => ((S.core_tm (tc _ _) _ _ (by omega)).mono rm) (x.1, x.2.1, x.2.2.1) (right_ne_zero_of_mul n), by simpa only [ne] using tot, ?_⟩
    · refine (S.wB_op _ _ _).trans ?_
      rw [be, hy]; simp only [em, core_mm]
      rw [show cr γ.2.1 (α γ.1 • β (κ γ.1)) = mm id (fun _ => α γ.1) (cr γ.2.1 (β (κ γ.1))) from funext fun x => by simp [cr, mm, mul_left_comm], core_mm]
      funext x; simp [mm]; ring
    · have := S.nn_spare (S.dat γ.2.1 γ.2.2.1) γ.2.2.1.2.2.2.1 γ.2.2.1.1 (S.hidP γ.2.2.1)
      have h1 := s1 γ.1
      have h2 := S.aH_sq (S.L.rho γ.2.2.1.2.2.2.1)
      have h3 := norm_ne_zero_iff.2 (S.aH_ne (S.L.rho γ.2.2.1.2.2.2.1))
      simp only [nn, Fintype.sum_prod_type, norm_mul, mul_pow, ← mul_sum, ← sum_mul, norm_inv, inv_pow, sH] at this h1 ⊢
      rw [h1, this, one_mul, h2]; exact inv_mul_cancel₀ (h2 ▸ pow_ne_zero 2 h3)
    · unfold Xh at h; split_ifs at h
      · obtain ⟨k, hk, rfl⟩ := mem_image.1 h
        exact ⟨_, rfl, by rw [S.L.pos_pnt, S.types]; exact S.L.hid_tree _ _ (mem_filter.1 hk).2⟩
      · simp at h
    let Z' := fun γ => act (M := M) fun c _ => σ γ (apart some (S.π.B c))
    let H := fun (r : X × Θ) (g : S.Rec) (e2 : Sp Cu Y) (w : St C Cu Y M) => amp (Non × Ω1 × Ω2) • slice e2 (S.prog (S.dat r g) g.2.2.2.1 g.1 (S.hidP g) w)
    let Wv := fun γ r (g : S.Rec × Sp Cu Y) z => slice z (Z' γ (ten (α γ • S.core r g (cr r (β (κ γ)))) fun _ => s γ))
    let V := fun γ r (g : S.Rec) => S.calls (S.Q r g) (Z' γ (ten (α γ • cr r (β (κ γ))) fun _ => s γ)) -
      Z' γ (ten (α γ • S.calls (S.Q r g) (cr r (β (κ γ)))) fun _ => s γ)
    have Hs : ∀ r g e2 u v, H r g e2 (u - v) = H r g e2 u - H r g e2 v := fun r g e2 u v => by
      funext x; simp only [H, slice, prog, act, ten, Pi.smul_apply, Pi.sub_apply, smul_eq_mul]; ring
    have es : ∀ p u v, em p (u - v) = em p u - em p v := fun p u v => funext fun x => mul_sub ..
    have t1 : nf (fun p : (Γ' × (X × Θ) × S.Rec × Sp Cu Y) × Z × Sp Cu Y => em (S.wB.pf p.1.2.1 p.1.2.2) (H p.1.2.1 p.1.2.2.1 p.2.2
        (S.core p.1.2.1 p.1.2.2 (cr p.1.2.1 (x (e (p.1.1, p.2.1)) - slice p.2.1 (Z' p.1.1 (ten (y p.1.1) fun _ => s p.1.1))))))) ≤ δ := by
      refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) d
      simp only [ne, H, Fintype.sum_prod_type (α₂ := Z × Sp Cu Y), Fintype.sum_prod_type (α₁ := Z), Fintype.sum_prod_type (α₁ := Γ'),
        Fintype.sum_prod_type (α₁ := X × Θ), wA_sum]
      refine sum_congr rfl fun γ _ => ?_
      rw [sum_congr rfl fun r _ => sum_comm, sum_comm]
      refine sum_congr rfl fun z _ => ?_
      rw [← nc]
      exact sum_congr rfl fun r _ => S.isoB r _
    have l2 : ∀ γ r (g : S.Rec × Sp Cu Y) z, S.core r g (cr r (slice z (Z' γ (ten (y γ) fun _ => s γ)))) - Wv γ r g z =
        slice z (slice g.2 (S.prog (S.view r g.1) g.1.2.2.2.1 g.1.1 S.L.cell (V γ r g.1))) := fun γ r g z => by
      have a1 : cr r (slice z (Z' γ (ten (y γ) fun _ => s γ))) = slice z (Z' γ (ten (α γ • cr r (β (κ γ))) fun _ => s γ)) := by
        funext x; simp only [cr, mm, slice, Z', act, ten, hy, Pi.smul_apply, smul_eq_mul, id]; ring
      have a2 : ∀ U : St C Cu Y (M × Z), S.calls (S.Q r g.1) (slice z U) = slice z (S.calls (S.Q r g.1) U) := fun U => by
        rw [calls, slice_hat, dg_aside]; rfl
      have dj : Disjoint (S.cells (S.view r g.1) g.1.2.2.2.1 g.1.1 S.L.cell) (Xo γ) := disjoint_left.2 fun i hi h => by
        obtain ⟨k, hk, rfl⟩ := mem_image.1 hi
        obtain ⟨w, e, n⟩ := ty γ _ h
        rw [← S.bits.injective (Option.some.inj e), S.L.pos_pnt, S.types] at n
        exact n (mem_filter.1 hk).2
      rw [a1, core, a2]
      funext ⟨c, E, m0⟩
      have a3 : ∀ T, (exch (S.cells (S.view r g.1) g.1.2.2.2.1 g.1.1 S.L.cell) ((σ γ T (E, z)).1, g.2)).2 =
          (exch (S.cells (S.view r g.1) g.1.2.2.2.1 g.1.1 S.L.cell) (E, g.2)).2 := fun T => funext fun i => by
        simp only [exch2]; split_ifs with k
        exacts [(ac γ).off _ _ _ _ (disjoint_left.1 dj k), rfl]
      simp only [Wv, V, Z', core, slice, prog, act, ten, Pi.sub_apply, Pi.smul_apply, smul_eq_mul, lc γ _ _ dj, a3]
      ring
    have t2 : nf (fun p : (Γ' × (X × Θ) × S.Rec × Sp Cu Y) × Z × Sp Cu Y => em (S.wB.pf p.1.2.1 p.1.2.2) (H p.1.2.1 p.1.2.2.1 p.2.2
        (slice p.2.1 (slice p.1.2.2.2 (S.prog (S.view p.1.2.1 p.1.2.2.1) p.1.2.2.1.2.2.2.1 p.1.2.2.1.1 S.L.cell (V p.1.1 p.1.2.1 p.1.2.2.1)))))) ≤
        4 * √(i * η) * (√(S.π.iota * S.q) + √m) := by
      refine le_trans (le_of_eq (congrArg Real.sqrt ?_)) (S.pass (β := fun k r => cr r (β k)) hid ε0 s1 ac xa tc (by simpa only [← mul_sum, nc] using t) (by omega))
      simp only [ne, H, Fintype.sum_prod_type (α₂ := Z × Sp Cu Y), Fintype.sum_prod_type (α₁ := Z), Fintype.sum_prod_type (α₁ := Γ'),
        Fintype.sum_prod_type (α₁ := X × Θ), Fintype.sum_prod_type (α₂ := Sp Cu Y), wA_sum]
      simp only [← mul_sum, slice_sum, nn_prog, nn_smul, ← aB_sq]
      exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by simp only [V, Z']; ring
    have t3 : nf (fun p : (Γ' × (X × Θ) × S.Rec × Sp Cu Y) × Z × Sp Cu Y => em (S.wB.pf p.1.2.1 p.1.2.2) (amp (Non × Ω1 × Ω2) • slice p.2.2
        (S.prog (S.dat p.1.2.1 p.1.2.2.1) p.1.2.2.1.2.2.2.1 p.1.2.2.1.1 (S.hidP p.1.2.2.1) (Wv p.1.1 p.1.2.1 p.1.2.2 p.2.1) -
          act (fun c _ => exch (S.Xh p.1.2.1 p.1.2.2.1 ∩ apart some (S.π.B c))) (ten (Wv p.1.1 p.1.2.1 p.1.2.2 p.2.1) fun _ => sH p.1.2.1 p.1.2.2.1)))) ≤
        2 * √(n * η) := by
      have k := fhits' hp.2.2 (fun _ => by positivity) η0 (fun k => k.2.2.2 (cr k.2.1 (β k.1))) (fun _ x => ((S.π.B x.1).image some).erase none) (b := n)
        fun γ x h => ((S.core_tm (tc _ _) _ _ (by omega)) x h).2.trans (by omega)
      refine (nf_le_two (b := n * η) (r := 1) (by positivity) zero_le_one (le_trans ?_ (mul_le_mul_of_nonneg_left
        (k.trans (mul_le_mul_of_nonneg_left tot (by positivity))) (by norm_num)))).trans_eq (by simp)
      rw [Fintype.sum_prod_type, mul_sum]
      refine sum_le_sum fun ⟨γ, r, g⟩ _ => ?_
      simp only [ne, nn_smul, Fintype.sum_prod_type, ← mul_sum, slice_sum]
      by_cases c : S.Con r g.1
      swap
      · have z : ∀ u : St C Cu Y M, S.core r g u = 0 := fun u => by
          have : S.calls (S.Q r g.1) u = 0 := by
            have := S.nn_calls (S.Q r g.1) u
            rw [sum_eq_zero fun x _ => if_neg fun q => c ⟨_, q.1⟩] at this
            funext x
            exact norm_eq_zero.1 (pow_eq_zero_iff two_ne_zero |>.1 ((sum_eq_zero_iff_of_nonneg fun _ _ => by positivity).1 this x (mem_univ _)))
          funext x; simp [core, slice, prog, act, ten, this]
        simp [Wv, z, Z', nn, slice, prog, act, ten, cut]
      have xh : S.Xh r g.1 = S.cells (S.dat r g.1) g.1.2.2.2.1 g.1.1 (S.hidP g.1) := if_pos c
      let E : C → M → Prop := fun c _ => ∃ i ∈ S.Xh r g.1, i ∈ ((S.π.B c).image some).erase none
      refine (mul_le_mul_of_nonneg_left (sum_le_sum fun z _ => act_close E (fun c _ n => ?_) _) (by positivity)).trans_eq ?_
      · rw [← xh]; congr 1
        refine (inter_eq_left.2 fun i hi => mem_apart.2 fun p hp e => n ⟨i, hi, mem_erase.2 ⟨?_, mem_image.2 ⟨p, hp, e⟩⟩⟩).symm
        rw [← e]; simp
      · have : ∀ z, cut (fun x => E x.1 x.2.2) (Wv γ r g z) = slice z (Z' γ (cut (fun x => E x.1 x.2.2.1) (ten (α γ • S.core r g (cr r (β (κ γ)))) fun _ => s γ))) :=
          fun _ => rfl
        simp only [cut_ten E, nn_ten', this, ← mul_sum, ← sum_mul, slice_sum, Z', nn_act, s1, sH, nn_spare, aB, norm_mul, mul_pow, aH_sq]
        rw [show cut (fun x => E x.1 x.2.2) (α γ • S.core r g (cr r (β (κ γ)))) = α γ • cut (fun x => E x.1 x.2.2) (S.core r g (cr r (β (κ γ)))) from
          funext fun x => by simp [cut], nn_smul]
        have e1 : (fun x : Ix C (some : Cu → Option Cu) Y M => ∃ i ∈ S.Xh r g.1, i ∈ ((S.π.B x.1).image some).erase none) = fun x : Ix C (some : Cu → Option Cu) Y M => E x.1 x.2.2 := rfl
        have e2 : (Fintype.card ({k // S.hidP g.1 k} → Y) : ℝ) = Fintype.card ({k // S.L.hid (S.L.rho g.1.2.2.2.1) k} → Y) := rfl
        rw [e1, e2]; ring
    refine le_trans (le_of_eq ?_) ((nf_add _ _).trans ((add_le_add ((nf_add _ _).trans (add_le_add t1 t2)) t3).trans ?_))
    · congr 1; funext ⟨⟨γ, r, g⟩, z, e2⟩
      have cs : ∀ u v : St C Cu Y M, S.core r g (cr r (u - v)) = S.core r g (cr r u) - S.core r g (cr r v) := fun u v => by
        rw [show cr r (u - v) = cr r u - cr r v from funext fun x => mul_sub ..]
        funext x; simp only [core, slice, prog, act, ten, calls_sub, Pi.sub_apply]; ring
      simp only [← l2, cs, Hs, es]
      have n0 := S.aH_ne (S.L.rho g.1.2.2.2.1)
      have hx : S.wA.op r (g, e2) (branch rq r (S.wB.pf r g) (x (e (γ, z)))) = em (S.wB.pf r g) (H r g.1 e2 (S.core r g (cr r (x (e (γ, z)))))) := by
        rw [be]; simp only [wA, em, core_mm, H]
        funext x; simp only [slice, prog, act, ten, mm, Pi.smul_apply, smul_eq_mul]; ring
      have hz : S.wB.op r g (branch rq r (S.wB.pf r g) (y γ)) = S.aB g.1 • em (S.wB.pf r g) (α γ • S.core r g (cr r (β (κ γ)))) := by
        refine (S.wB_op _ _ _).trans ?_
        rw [be, hy]; simp only [em, core_mm]
        rw [show cr r (α γ • β (κ γ)) = mm id (fun _ => α γ) (cr r (β (κ γ))) from funext fun x => by simp [cr, mm, mul_left_comm], core_mm]
        rfl
      show S.wA.op r (g, e2) (branch rq r (S.wB.pf r g) (x (e (γ, z)))) - slice (z, e2) (act _ (ten (S.wB.op r g (branch rq r (S.wB.pf r g) (y γ))) _)) = _
      rw [hx, hz]
      funext y
      simp only [H, Wv, Z', em, mm, slice, act, ten, comp2, Equiv.coe_fn_mk, aB, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      field_simp
      ring
    · have : √(i * η) ≤ √(P.asks * η) := Real.sqrt_le_sqrt (mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : i ≤ P.asks)) η0)
      have : 0 ≤ √((S.π.iota : ℝ) * S.q) + √(m : ℝ) := by positivity
      nlinarith
end Zk
end QueryPcd
#print axioms QueryPcd.Zk.far_hid
