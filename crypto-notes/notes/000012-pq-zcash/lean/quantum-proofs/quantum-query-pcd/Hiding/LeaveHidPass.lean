import Hiding.LeaveHidRare
/-! One request in step (3). -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
lemma trick {G I : Type} [Fintype G] [Fintype I] (A B : G → I → ℂ) (E : G → Prop) (h : ∀ g, ¬ E g → A g = B g) (t : ∑ g, nn (A g) = ∑ g, nn (B g))
    {x : ℝ} (k : ∑ g, nn (cut (fun _ => E g) (A g)) ≤ x) : nf (fun g => B g - A g) ≤ 2 * √x := by
  have sp : ∀ A : G → I → ℂ, ∑ g, nn (A g) = ∑ g, nn (cut (fun _ => E g) (A g)) + ∑ g, nn (cut (fun _ => ¬ E g) (A g)) := fun A => by
    rw [← sum_add_distrib]; exact sum_congr rfl fun g _ => (nn_cut_not _ _).symm
  have e : ∑ g, nn (cut (fun _ => ¬ E g) (A g)) = ∑ g, nn (cut (fun _ => ¬ E g) (B g)) := sum_congr rfl fun g _ => by
    congr 1; funext i; by_cases c : E g <;> simp [cut, c, h g]
  rw [sp A, sp B, e, add_left_inj] at t
  have := nf_sub (fun g => cut (fun _ => E g) (B g)) fun g => cut (fun _ => E g) (A g)
  rw [show (fun g => cut (fun _ => E g) (B g) - cut (fun _ => E g) (A g)) = fun g => B g - A g from funext fun g => funext fun i => by
    by_cases c : E g <;> simp [cut, c, h g]] at this
  refine this.trans ?_
  rw [nf, nf, ← t, two_mul]
  exact add_le_add (Real.sqrt_le_sqrt k) (Real.sqrt_le_sqrt k)
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
def cg (g : S.Rec) : ℂ := amp (Non × Ω1 × Ω2) * (√(S.cc g.2.2.2.1) : ℝ)
lemma cg_sq (g) : ‖S.cg g‖ ^ 2 = (Fintype.card (Non × Ω1 × Ω2) : ℝ)⁻¹ * S.cc g.2.2.2.1 := by
  rw [cg, norm_mul, mul_pow, amp_sq, Complex.norm_real, Real.norm_eq_abs, sq_abs, Real.sq_sqrt (S.cc_pos _).le]
lemma csum1 (r n a b) (E : (Fin m → Co) → St C Cu Y M) :
    ∑ v, ∑ h, S.cc v * nn (S.calls (S.Q r (n, a, b, v, h)) (E (S.L.rho v))) = mean fun v => nn (E (S.L.rho v)) := by
  let w : (Fin m → Co) → _ → Fin m → D := fun ρ (h : Fin (S.l + 1) → Pt → Option Y) k =>
    if S.L.hid ρ k then S.L.d0 else (S.prover r).dat k ρ a b (S.rep (S.J r (S.st k) ρ a) (h (S.st k)))
  have e : ∀ v h, S.cc v * nn (S.calls (S.Q r (n, a, b, v, h)) (E (S.L.rho v))) =
      ∑ z, nn (S.show' (w (S.L.rho v) h) v n z (fun f => S.hist r a (S.L.rho v) f = h) (E (S.L.rho v))) := fun v h => by
    rw [show_sum]; congr 2
    exact Lv.ccongr S (fun f => and_congr (by rw [show S.told r a v h (fun _ => True) = _ from S.told_eq ..]) Iff.rfl) _
  simp only [e]
  rw [S.resum]
  refine congrArg mean (funext fun v0 => ?_)
  rw [← calls_norm (π := S.π) (fun _ => S.hist r a (S.L.rho v0)) (E _)]
  refine Eq.trans ?_ (sum_congr rfl fun h _ => S.cls_sum (w (S.L.rho v0) h) v0 n _ _)
  rw [← sum_div, sum_comm]
  congr 1
  refine sum_congr rfl fun v _ => ?_
  split_ifs with c
  · rw [S.cls_rho c]
  · simp
lemma csum {Γ : Type} [Fintype Γ] (E : Γ → X × Θ → Ω1 → (Fin m → Co) → St C Cu Y M) :
    ∑ x : Γ × (X × Θ) × S.Rec, nn (S.cg x.2.2 • S.calls (S.Q x.2.1 x.2.2) (E x.1 x.2.1 x.2.2.2.1 (S.L.rho x.2.2.2.2.2.1))) =
      mean fun a => mean fun v => ∑ γ, ∑ r, nn (E γ r a (S.L.rho v)) := by
  simp only [mean_sum]
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun γ _ => ?_
  rw [Fintype.sum_prod_type]
  refine sum_congr rfl fun r _ => ?_
  simp only [nn_smul, cg_sq, mul_assoc]
  rw [← mul_sum]
  simp only [Fintype.sum_prod_type (α₁ := Non), Fintype.sum_prod_type (α₁ := Ω1), Fintype.sum_prod_type (α₁ := Ω2),
    Fintype.sum_prod_type (α₁ := Fin m → Y), fun n a b => csum1 S r n a b (E γ r a), sum_const, card_univ, nsmul_eq_mul,
    Fintype.card_prod, Nat.cast_mul]
  simp only [← mul_sum]
  have : (Fintype.card Non : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have : (Fintype.card Ω2 : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  rw [mean]; field_simp
def Jg (r : X × Θ) (a : Ω1) (ρ : Fin m → Co) : Finset Pt := S.J r (Fin.last _) ρ a
def Sg (r : X × Θ) (g : S.Rec) : Finset Cu := (univ.filter (S.vis g.2.2.2.1)).image (S.pt (S.view r g) g.2.2.2.1 g.1)
lemma Q_reads (r g) : S.π.Reads (Pic.dg fun _ : M => S.Q r g) (fun _ => S.Jg r g.2.1 (S.L.rho g.2.2.2.1)) (fun _ => S.Sg r g)
    (fun _ => S.Jg r g.2.1 (S.L.rho g.2.2.2.1)) (fun _ => S.Sg r g) := S.π.dg_reads fun _ f e a b ⟨c, d⟩ =>
  ⟨fun t x => by
    rw [← c t x]; funext z; unfold tb; split_ifs with k
    · rw [LinearMap.add_apply, (S.van_iff _ _).1 a z (S.J_mono r t _ _ _ (Fin.le_last t) k), add_zero]
    · rfl, fun k x => by rw [map_add, Pi.add_apply, b _ (mem_image_of_mem _ (mem_filter.2 ⟨mem_univ _, x⟩)), add_zero, d k x]⟩
lemma Sg_card (r g) : #((S.Sg r g).image some) + #(S.cells (S.view r g) g.2.2.2.1 g.1 S.L.cell) ≤ m ∧ #((S.Sg r g).image some) ≤ m := by
  have a : #((S.Sg r g).image some) ≤ m := card_image_le.trans (card_image_le.trans ((card_filter_le _ _).trans (by simp)))
  refine ⟨(add_le_add (card_image_le.trans card_image_le) card_image_le).trans ?_, a⟩
  rw [← card_union_of_disjoint (disjoint_filter.2 fun k _ h => h.1)]
  exact (card_le_univ _).trans (by simp)
lemma wt_Q (r g) : S.π.weight some {none} (S.Jg r g.2.1 (S.L.rho g.2.2.2.1)) (S.Sg r g) ≤ S.π.iota * S.q + m :=
  add_le_add (Nat.mul_le_mul_left _ (S.J_card ..)) ((card_le_card sdiff_subset).trans (S.Sg_card r g).2)
variable {Γ Kk Z : Type} [Fintype Γ] [Fintype Z] {α : Γ → ℂ} {κ : Γ → Kk} {Xo : Γ → Finset (Option Cu)} {ε : ℝ}
  {β : Kk → X × Θ → St C Cu Y M} {s : Γ → Z → ℂ} {σ : Γ → Finset (Option Cu) → Equiv.Perm (Sp Cu Y × Z)} {j : ℕ}
/-- the calls of a request pass the hidden programming -/
lemma pass (h : Hid (fun γ => ‖α γ‖ ^ 2) κ Xo ε) (ε0 : 0 ≤ ε) (s1 : ∀ γ, nn (s γ) = 1) (ac : ∀ γ, Acts (Xo γ) (σ γ)) (xa : ∀ γ, none ∉ Xo γ)
    (tm : ∀ γ r, Tm S.π none j (β (κ γ) r)) (t : ∑ γ, ∑ r, ‖α γ‖ ^ 2 * nn (β (κ γ) r) ≤ 1) (room : j + (S.π.iota * S.q + m) ≤ S.π.n0) :
    nf (fun x : Γ × (X × Θ) × S.Rec => S.cg x.2.2 • (S.calls (S.Q x.2.1 x.2.2)
      (act (fun c _ => σ x.1 (apart some (S.π.B c))) (ten (α x.1 • β (κ x.1) x.2.1) fun _ => s x.1)) -
      act (fun c _ => σ x.1 (apart some (S.π.B c))) (ten (α x.1 • S.calls (S.Q x.2.1 x.2.2) (β (κ x.1) x.2.1)) fun _ => s x.1))) ≤
      4 * √ε * (√(S.π.iota * S.q) + √m) := by
  have one : ∀ {G : Type} [Fintype G] (w : G → ℝ), Hid w id (fun _ => (∅ : Finset (Option Cu))) 0 := fun w φ _ i => by simp
  let v := fun γ r => ten (α γ • β (κ γ) r) fun _ => s γ
  let ZJ := fun γ r a ρ => act (fun c (_ : M) => σ γ (apart some (S.π.Bp (S.Jg r a ρ) c ∪ ∅))) (v γ r)
  let Zg := fun (x : Γ × (X × Θ) × S.Rec) => act (fun c (_ : M) => σ x.1 (apart some (S.π.Bp (S.Jg x.2.1 x.2.2.2.1 (S.L.rho x.2.2.2.2.2.1)) c ∪ S.Sg x.2.1 x.2.2)))
  let Z' := fun γ => act (fun c (_ : M) => σ γ (apart some (S.π.B c)))
  have ha : nf (fun x : Γ × (X × Θ) × S.Rec => S.cg x.2.2 • S.calls (S.Q x.2.1 x.2.2)
      (Z' x.1 (v x.1 x.2.1) - ZJ x.1 x.2.1 x.2.2.2.1 (S.L.rho x.2.2.2.2.2.1))) ≤ 2 * √((S.π.iota * S.q : ℕ) * ε) := by
    refine nf_le_of_sq (by positivity) ((S.csum fun γ r a ρ => Z' γ (v γ r) - ZJ γ r a ρ).trans_le ((mean_le fun a => (mean_le fun u => ?_).trans_eq
      (mean_const _)).trans_eq (mean_const _)))
    have hp := (h.prod (one fun _ : X × Θ => 1) (fun _ => by positivity) fun _ => zero_le_one).2.1
    simp only [mul_one] at hp
    have := sq_le_of_nf (close_hid (α := fun x : Γ × X × Θ => α x.1) hp ε0 (fun k => β k.1 k.2) (fun x => s x.1) (fun x => s1 x.1) (fun x => ac x.1)
      (fun _ c _ => apart some (S.π.B c)) (fun k c _ => apart some (S.π.Bp (S.Jg k.2 a (S.L.rho u)) c ∪ ∅))
      (fun k c _ => S.π.K some {none} (S.Jg k.2 a (S.L.rho u)) ∅ c) (fun x c _ i hi n => K_iff (fun e => xa _ (e ▸ hi)) n) (b := S.π.iota * S.q)
      (fun x y n => (tm _ _).K y n (by simpa [Pic.weight, Jg] using Nat.mul_le_mul_left _ (S.J_card ..)) (by omega) fun _ _ _ => rfl)
      (by rwa [Fintype.sum_prod_type]))
    rwa [Fintype.sum_prod_type] at this
  have hp := (h.prod (one fun g : (X × Θ) × S.Rec => ‖S.cg g.2‖ ^ 2) (fun _ => by positivity) fun _ => by positivity).2.1
  simp only [← mul_pow, ← norm_mul] at hp
  have tot : ∑ x : Γ × (X × Θ) × S.Rec, ‖α x.1 * S.cg x.2.2‖ ^ 2 * nn (S.calls (S.Q x.2.1 x.2.2) (β (κ x.1) x.2.1)) ≤ 1 := by
    have := S.csum fun γ r _ _ => α γ • β (κ γ) r
    simp only [mean_const, nn_smul, calls, mulVec_smul] at this
    simpa only [norm_mul, mul_pow, mul_assoc, mul_left_comm (‖α _‖ ^ 2), calls] using this.trans_le t
  have cz : ∀ x : Γ × (X × Θ) × S.Rec, S.cg x.2.2 • S.calls (S.Q x.2.1 x.2.2) (Zg x (v x.1 x.2.1)) =
      Zg x (ten ((α x.1 * S.cg x.2.2) • S.calls (S.Q x.2.1 x.2.2) (β (κ x.1) x.2.1)) fun _ => s x.1) := fun x => by
    have := far_hat (Ω := Unit) (ω := ()) (X := fun _ _ => Xo x.1) (X' := fun _ _ => Xo x.1) (σ := fun _ _ => σ x.1) (σ' := fun _ _ => σ x.1)
      (S.Q_reads (M := M) x.2.1 x.2.2) (fun _ => ac _) (fun _ => ac _) (fun _ _ _ _ => rfl) (v x.1 x.2.1)
    rw [dg_aside] at this
    rw [calls, ← this, ← calls, Lv.cten]
    funext y; simp [Zg, act, ten, calls, mulVec_smul]; ring
  have hc := close_hid (α := fun x : Γ × (X × Θ) × S.Rec => α x.1 * S.cg x.2.2) hp ε0 (fun k => S.calls (S.Q k.2.1 k.2.2) (β k.1 k.2.1))
    (fun x => s x.1) (fun x => s1 x.1) (fun x => ac x.1)
    (fun k c _ => apart some (S.π.Bp (S.Jg k.2.1 k.2.2.2.1 (S.L.rho k.2.2.2.2.2.1)) c ∪ S.Sg k.2.1 k.2.2)) (fun _ c _ => apart some (S.π.B c))
    (fun k c _ => S.π.K some {none} (S.Jg k.2.1 k.2.2.2.1 (S.L.rho k.2.2.2.2.2.1)) (S.Sg k.2.1 k.2.2) c)
    (fun x c _ i hi n => (K_iff (fun e => xa _ (e ▸ hi)) n).symm) (b := S.π.iota * S.q + m)
    (fun x => ((tm _ _).hat (S.Q_reads _ _) (fun _ => S.wt_Q _ _) room).2) tot
  have hb := trick (fun x : Γ × (X × Θ) × S.Rec => S.cg x.2.2 • S.calls (S.Q x.2.1 x.2.2) (Zg x (v x.1 x.2.1)))
    (fun x => S.cg x.2.2 • S.calls (S.Q x.2.1 x.2.2) (ZJ x.1 x.2.1 x.2.2.2.1 (S.L.rho x.2.2.2.2.2.1)))
    (fun x => ∃ i ∈ Xo x.1, i ∈ (S.Sg x.2.1 x.2.2).image some) (fun x n => by
      simp only [Zg, ZJ]; congr 3; funext c _
      refine (ac _).same _ _ fun i hi => ?_
      simp only [mem_apart, mem_union, notMem_empty, or_false]
      exact ⟨fun f p hp => f p (.inl hp), fun f p hp e => hp.elim (f p · e) fun k => n ⟨i, hi, mem_image.2 ⟨p, k, e⟩⟩⟩)
    (by
      rw [S.csum ZJ]
      have := S.csum fun γ r _ _ => v γ r
      simp only [ZJ, nn_act]
      rw [← this]
      refine sum_congr rfl fun x _ => ?_
      rw [cz, nn_act, Lv.cten, nn_smul, nn_ten', nn_ten', calls, calls, mulVec_smul, nn_smul, nn_smul, norm_mul]; ring)
    (x := m * ε) (by
      refine le_trans (le_of_eq (sum_congr rfl fun x _ => ?_)) ((fhits' hp (fun _ => by positivity) ε0
        (fun k => S.calls (S.Q k.2.1 k.2.2) (β k.1 k.2.1)) (fun k _ => (S.Sg k.2.1 k.2.2).image some) fun x _ _ => (S.Sg_card _ _).2).trans
        (mul_le_of_le_one_right (by positivity) tot))
      by_cases e : ∃ i ∈ Xo x.1, i ∈ (S.Sg x.2.1 x.2.2).image some
      · simp only [e, cut_true, cz, Zg, nn_act, nn_ten', s1, mul_one, nn_smul]
      · simp only [e]; simp [nn, cut])
  refine le_trans (le_of_eq ?_) ((nf_add _ _).trans ((add_le_add ((nf_add _ _).trans (add_le_add ha hb)) hc).trans ?_))
  · congr 1; funext x
    have := cz x
    simp only [Zg] at this ⊢
    rw [← this, calls_sub]
    funext y; simp [Z', v, act, ten]; ring
  · have q : √((S.π.iota * S.q + m : ℕ) : ℝ) ≤ √(S.π.iota * S.q) + √m := by
      push_cast
      refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
      rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
      have : 0 ≤ 2 * √((S.π.iota : ℝ) * S.q) * √(m : ℝ) := by positivity
      linarith
    rw [Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _), Real.sqrt_mul (Nat.cast_nonneg _)]
    push_cast at q ⊢
    nlinarith [Real.sqrt_nonneg ε]
end Zk
end QueryPcd
