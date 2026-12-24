import Hiding.Good
import Hiding.Start
import LowDegreePcd.HidingInstance
/-! The honest world is the prover under the true oracle, and a prover that shows its secret is told apart. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M : Type} [Fintype M]
/-- the probability of the verdict b under the oracle f, when requests are answered by the prover's proof piR -/
def Zk.under (f : Φ →ₗ[K] Y) (b : Prop) : {M : Type} → [Fintype M] → Att S.π some none (X × Θ) (Pf Y D Dig Non m) M → (M → ℂ) → ℝ
  | _, _, .done E, ψ => nn (cut (fun x => E x ↔ b) ψ)
  | _, _, .step O _ _ _ _ _ _ _ _ P, ψ => under f b P (O f *ᵥ ψ)
  | _, _, .ask rq P, ψ => ∑ r, mean fun c : Non × Ω1 × Ω2 =>
    under f b P fun x => (if x.2 = piR S.L (S.prover r) c.1 c.2.1 c.2.2 f ∧ rq x.1 = r then 1 else 0) * ψ x.1
lemma Zk.under_smul (f b) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (α : ℂ) (ψ) :
    S.under f b P (fun x => α * ψ x) = ‖α‖ ^ 2 * S.under f b P ψ := by
  induction P with
  | done E => rw [under, under, ← nn_smul]; congr 1; funext x; simp [cut]
  | step O J T J' T' k rd iso wt P ih => rw [under, under, ← ih]; congr 1; exact mulVec_smul _ α ψ
  | ask rq P ih => simp only [under, mul_left_comm _ α, ih, mean_cmul, mul_sum]
def bit (p : Prop) : ℂ := if p then 1 else 0
theorem Zk.real_law (b) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (χ : (Φ →ₗ[K] Y) × M → ℂ) :
    P.acc S.real b (S.π.plain χ) = ∑ f, S.under f b P fun x => χ (f, x) := by
  induction P with
  | done E => exact (S.π.plain_law χ fun _ x => E x ↔ b).trans (by simp only [under, nn, Fintype.sum_prod_type]; rfl)
  | step O J T J' T' k rd iso wt P ih => rw [Att.acc, S.π.hat_plain, ih]; rfl
  | @ask M _ rq P ih =>
    have e : ∀ r g (p : Pf Y D Dig Non m), S.real.op r g (branch rq r p (S.π.plain χ)) = S.π.plain fun x =>
        (amp (Non × Ω1 × Ω2) * bit (S.told r g.2.1 g.2.2.2.1 g.2.2.2.2 (fun _ => True) x.1 ∧ S.has (S.dat r g) g.2.2.2.1 g.1 (fun _ => True) x.1)) *
          ((if x.2.2 = p ∧ rq x.2.1 = r then 1 else 0) * χ (x.1, x.2.1)) := fun r g p => by
      rw [S.good_real.br]
      simp only [Zk.real, Zk.calls, S.π.hat_plain]
      funext x
      simp only [branch, bit, Pic.plain, Pi.smul_apply, smul_eq_mul, Pic.dg, diagonal_apply, ite_mul, zero_mul, sum_ite_eq, mem_univ, if_true, one_mul]
      split_ifs <;> simp [mul_sum, mul_left_comm, mul_assoc]
    simp only [Att.acc, e, ih, under]
    rw [sum_comm (s := univ) (t := (univ : Finset (X × Θ)))]
    refine sum_congr rfl fun r _ => ?_
    rw [sum_comm]
    refine sum_congr rfl fun f _ => ?_
    rw [S.sum_real, mean, div_eq_inv_mul, mul_sum]
    simp only [Fintype.sum_prod_type (α₁ := Non), Fintype.sum_prod_type (α₁ := Ω1)]
    refine sum_congr rfl fun n _ => sum_congr rfl fun a _ => sum_congr rfl fun c _ => ?_
    rw [sum_eq_single (yR S.L (S.prover r) n a c f, S.hist r a (S.L.rho (yR S.L (S.prover r) n a c f)) f) (fun ⟨v, h⟩ _ x => by
      refine (S.under_smul f b P _ _).trans ?_
      rw [bit, if_neg fun y => x (by obtain ⟨p, q⟩ := (S.real_iff r n a c v h f).1 y; rw [p, q])]; simp) (by simp)]
    have y := (S.real_iff r n a c _ _ f).2 ⟨rfl, rfl⟩
    refine (S.under_smul f b P _ _).trans ?_
    rw [bit, if_pos y, mul_one, amp_sq]
    have z : S.real.pf r (n, a, c, yR S.L (S.prover r) n a c f, S.hist r a (S.L.rho (yR S.L (S.prover r) n a c f)) f) = piR S.L (S.prover r) n a c f :=
      congrArg (S.L.pf · n _) (funext fun k => if_congr Iff.rfl rfl (S.dat_hist r n a c _ f k))
    exact congrArg (fun p => _ * S.under f b P fun x => (if x.2 = p ∧ rq x.1 = r then 1 else 0) * χ (f, x.1)) z
/-- An attacker that asks once and tests the proof wins if the test tells the proofs of the two worlds apart. -/
theorem Zk.test_wins (r0 : X × Θ) (E : Pf Y D Dig Non m → Prop) (h1 : ∀ g, E (S.real.pf r0 g)) (h2 : ∀ g, ¬ E (S.sim.pf r0 g)) :
    let P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) Unit := .ask (fun _ => r0) (.done fun x => E x.2)
    P.acc S.real True (S.start ()) - P.acc S.sim True (S.start ()) = 1 := by
  have : Nonempty (Pf Y D Dig Non m) := ⟨S.L.pf (fun _ => S.L.d0) S.L.n0 0⟩
  intro P
  have k : ∀ {Wd : World C (some : Cu → Option Cu) Y (X × Θ) (Pf Y D Dig Non m)} (b : Prop), Wd.Good → (∀ g, ¬ (E (Wd.pf r0 g) ↔ b)) →
      P.acc Wd b (S.start ()) = 0 := fun {Wd} b G h => sum_eq_zero fun r _ => sum_eq_zero fun g _ => by
    rw [G.br, Att.acc]
    refine sum_eq_zero fun x _ => ?_
    simp only [cut, branch]
    split_ifs with a c
    · obtain ⟨c, rfl⟩ := c; exact absurd (c ▸ a) (h g)
    all_goals simp
  have := P.acc_total S.good_real (S.start ())
  rw [k False S.good_real fun g => by simp [h1 g], S.start_nn] at this
  rw [k True S.good_sim fun g => by simp [h2 g]]; linarith
/-- The prover that publishes its secret meets the hypotheses if no request counts as good. -/
def leakZk (π : Pic (Φ →ₗ[K] Y) Cu Y C Pt) (bits : D × Dig ↪ Cu) (ev : Pt → Φ) (e : D × Dig → Φ) (τ : Y → Dig) (kap : Y → Co) (s : D)
    (r_eq : ∀ f w, π.r f (bits w) = f (e w)) (van : ∀ J g, g ∈ π.van J ↔ ∀ z ∈ J, g (ev z) = 0) [Nonempty Pt] [Nonempty Dig]
    (dg : ∀ σ r, P (fun y => kap y = r ∧ τ y = σ) ≤ η * P (fun y => kap y = r)) (nc : ∀ σ : Dig, P (fun n => n = σ) ≤ η) :
    Zk K Φ Y (D × Dig) D Dig Dig Co Pt Pt Unit Unit Unit D Cu C Pt 1 0 0 η where
  L := layOne e τ kap s
  π := π
  bits := bits
  ev := ev
  r_eq := r_eq
  van_iff := van
  types _ := rfl
  prover r := provLeak ev r.2 s
  zp := id
  S0 _ _ _ _ _ _ := s
  same _ := ⟨rfl, rfl⟩
  good _ _ := False
  h4 r f := by rw [if_neg id]; exact ⟨fun G h => le_add_of_nonneg_of_le (mean_nonneg fun _ => mean_nonneg fun _ => mean_nonneg fun _ => (h ..).1)
      ((mean_le fun _ => (mean_le fun _ => (mean_le fun _ => (h ..).2).trans_eq (mean_const _)).trans_eq (mean_const _)).trans_eq (mean_const _)),
    fun _ _ => (add_zero _).ge, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
  digest := dg
  nonce := nc
  chain _ _ := .inl fun _ _ _ => rfl
  l := 1
  st _ := 0
  st_cell _ _ := one_pos
  st_ch _ _ h := h.elim
  height := 0
  ht _ := 0
  ht_ch _ _ _ h := h.elim
  ht_lt _ _ h := h.elim
  q := 1
  J _ _ _ a := {a}
  J_card _ _ _ _ := (card_singleton _).le
  J_mono _ _ _ _ _ _ := subset_rfl
  J_early _ _ _ _ _ _ := rfl
  dat_early _ _ _ _ _ _ _ _ _ _ := rfl
  Z_mem _ _ _ := mem_singleton_self _
theorem leak_wins (π : Pic (Φ →ₗ[K] Y) Cu Y C Pt) (bits : D × Dig ↪ Cu) (ev e) (τ : Y → Dig) (kap : Y → Co) {s sec : D} (ne : s ≠ sec) (r_eq van)
    [Nonempty Pt] [Nonempty Dig] (dg nc) :
    let S := leakZk (η := η) π bits ev e τ kap s r_eq van dg nc
    let P : Att S.π some none (Unit × D) (Pf Y D Dig Dig 1) Unit := .ask (fun _ => ((), sec)) (.done fun x => x.2.1 0 = sec)
    P.acc S.real True (S.start ()) - P.acc S.sim True (S.start ()) = 1 :=
  (leakZk π bits ev e τ kap s r_eq van dg nc).test_wins ((), sec) (fun p => p.1 0 = sec) (fun _ => if_neg id) fun _ => ne
end QueryPcd
