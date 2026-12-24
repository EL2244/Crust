import Hiding.Good
/-! Steps (4) and the end of (5): changes in the law of the view and of Z. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M M' : Type} [Fintype M] [Fintype M']
variable (Ψ : Pf Y D Dig Non m → St C Cu Y M → ℝ) (u : St C Cu Y M)
def psi (w : Fin m → D) (n : Non) (v0 : Fin m → Y) (Q : (Φ →ₗ[K] Y) → Prop) : ℝ :=
  (∑ v, if S.cls v0 v then ∑ z, Ψ (S.L.pf w n v) (S.show' w v n z Q u) else 0) / S.cc v0 / nn (S.calls Q u)
variable {Ψ} (b : ∀ p v, 0 ≤ Ψ p v ∧ Ψ p v ≤ nn v) (hm : ∀ p (α : ℂ) v, Ψ p (α • v) = ‖α‖ ^ 2 * Ψ p v)
include b
lemma psi_num (w n v0 Q) : 0 ≤ (∑ v, if S.cls v0 v then ∑ z, Ψ (S.L.pf w n v) (S.show' w v n z Q u) else 0) / S.cc v0 ∧
    (∑ v, if S.cls v0 v then ∑ z, Ψ (S.L.pf w n v) (S.show' w v n z Q u) else 0) / S.cc v0 ≤ nn (S.calls Q u) := by
  refine ⟨div_nonneg (sum_nonneg fun v _ => ?_) (S.cc_pos _).le, ?_⟩
  · split_ifs
    exacts [sum_nonneg fun _ _ => (b _ _).1, le_rfl]
  · rw [← S.cls_sum w v0 n Q u]
    refine div_le_div_of_nonneg_right (sum_le_sum fun v _ => ?_) (S.cc_pos _).le
    split_ifs
    exacts [sum_le_sum fun _ _ => (b _ _).2, le_rfl]
lemma psi_unit (w n v0 Q) : 0 ≤ S.psi Ψ u w n v0 Q ∧ S.psi Ψ u w n v0 Q ≤ 1 :=
  ⟨div_nonneg (S.psi_num u b w n v0 Q).1 (nn0 _), div_le_one_of_le₀ (S.psi_num u b w n v0 Q).2 (nn0 _)⟩
lemma form1 {H : Type} [Fintype H] (hist : (Fin m → Co) → (Φ →ₗ[K] Y) → H) (w : (Fin m → Co) → H → Fin m → D) (n) :
    ∑ v, ∑ h, ∑ z, Ψ (S.L.pf (w (S.L.rho v) h) n v) (S.show' (w (S.L.rho v) h) v n z (fun f => hist (S.L.rho v) f = h) u) =
      ∑ x, ‖S.π.un u x‖ ^ 2 * mean fun v0 => S.psi Ψ u (w (S.L.rho v0) (hist (S.L.rho v0) x.2.1)) n v0
        fun f => hist (S.L.rho v0) f = hist (S.L.rho v0) x.2.1 := by
  simp only [← mean_cmul]
  rw [S.resum, ← mean_sum]
  refine congrArg mean (funext fun v0 => ?_)
  calc _ = ∑ h, nn (S.calls (fun f => hist (S.L.rho v0) f = h) u) * S.psi Ψ u (w (S.L.rho v0) h) n v0 fun f => hist (S.L.rho v0) f = h := by
        have : ∀ h, nn (S.calls (fun f => hist (S.L.rho v0) f = h) u) * (S.psi Ψ u (w (S.L.rho v0) h) n v0 fun f => hist (S.L.rho v0) f = h) =
            (∑ v, if S.cls v0 v then ∑ z, Ψ (S.L.pf (w (S.L.rho v0) h) n v)
              (S.show' (w (S.L.rho v0) h) v n z (fun f => hist (S.L.rho v0) f = h) u) else 0) / S.cc v0 := fun h => by
          have k := S.psi_num u b (w (S.L.rho v0) h) n v0 fun f => hist (S.L.rho v0) f = h
          by_cases z : nn (S.calls (fun f => hist (S.L.rho v0) f = h) u) = 0
          · rw [z, zero_mul]; rw [z] at k; exact le_antisymm k.1 k.2
          · exact mul_div_cancel₀ _ z
        simp only [this]
        rw [← sum_div, sum_comm]
        congr 1
        refine sum_congr rfl fun v _ => ?_
        split_ifs with c
        · rw [S.cls_rho c]
        · simp
    _ = _ := by
        simp only [nn_calls, sum_mul]
        rw [sum_comm]
        exact sum_congr rfl fun x _ => by rw [sum_eq_single (hist (S.L.rho v0) x.2.1) (fun h _ n => by simp [n.symm]) (by simp), if_pos rfl]
include hm
lemma form {α β H : Type} [Fintype α] [Fintype β] [Fintype H] (hist : α → (Fin m → Co) → (Φ →ₗ[K] Y) → H)
    (w : α → β → (Fin m → Co) → H → Fin m → D) :
    ∑ n, ∑ a, ∑ s, ∑ v, ∑ h, ∑ z, Ψ (S.L.pf (w a s (S.L.rho v) h) n v)
      (amp (Non × α × β) • S.show' (w a s (S.L.rho v) h) v n z (fun f => hist a (S.L.rho v) f = h) u) =
      ∑ x, ‖S.π.un u x‖ ^ 2 * mean fun n => mean fun v0 => mean fun a => mean fun s =>
        S.psi Ψ u (w a s (S.L.rho v0) (hist a (S.L.rho v0) x.2.1)) n v0 fun f => hist a (S.L.rho v0) f = hist a (S.L.rho v0) x.2.1 := by
  have m3 : ∀ φ : Non → α → β → ℝ, (Fintype.card (Non × α × β) : ℝ)⁻¹ * ∑ n, ∑ a, ∑ s, φ n a s = mean fun n => mean fun a => mean (φ n a) :=
    fun φ => by simp only [mean, ← sum_div, Fintype.card_prod]; push_cast; ring
  simp only [hm, amp_sq, ← mul_sum]
  rw [m3]
  simp only [fun a s n => S.form1 u b (hist a) (w a s) n, mean_sum, mean_cmul]
  refine sum_congr rfl fun x _ => congrArg _ (congrArg mean (funext fun n => ?_))
  rw [mean_comm (α := Fin m → Y)]
  exact congrArg mean (funext fun a => mean_comm _)
omit b hm
lemma weigh {A B : Sp Cu Y × (Φ →ₗ[K] Y) × M → ℝ} {ζ : ℝ} (h : ∀ f, S.π.un u f ≠ 0 → A f ≤ B f + ζ) :
    ∑ x, ‖S.π.un u x‖ ^ 2 * A x ≤ ∑ x, ‖S.π.un u x‖ ^ 2 * B x + ζ * nn u := by
  rw [← S.nn_un' u, mul_sum, ← sum_add_distrib]
  exact sum_le_sum fun x _ => by
    by_cases z : S.π.un u x = 0
    · simp [z]
    · nlinarith [h x z, sq_nonneg ‖S.π.un u x‖]
omit u
lemma mean_le_add {α : Type} [Fintype α] [Nonempty α] {A B : α → ℝ} {ζ : ℝ} (h : ∀ a, A a ≤ B a + ζ) : mean A ≤ mean B + ζ :=
  (mean_le h).trans_eq (by rw [mean_add, mean_const])
theorem tv_view (z0 : 0 ≤ ζ0) (e) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (u) [Nonempty (Pf Y D Dig Non m)]
    (tst : P.Tested S.good fun _ _ => True) :
    P.acc S.wB e u ≤ P.acc S.wB' e u + P.asks * ζ0 * nn u := by
  refine Att.tv S.good_B S.good_B' z0 S.good (fun r u Ψ gd b hm => ?_) e P u tst fun _ _ => trivial
  rw [sum_B, sum_B']
  simp only [wB, wB', told_eq]
  refine (S.form u b hm (S.hist r) fun a s ρ h k => if S.L.hid ρ k then S.L.d0 else
    (S.prover r).dat k ρ a s (S.rep (S.J r (S.st k) ρ a) (h (S.st k)))).trans_le (le_trans ?_ (add_le_add (S.form u b hm (S.hist r)
      fun a s ρ h => S.S0 r.1 ρ ((S.prover r).Z ρ a) ((h (Fin.last _) (S.zp ((S.prover r).Z ρ a))).getD 0) s).ge le_rfl))
  refine S.weigh u fun ⟨_, f, _⟩ z => mean_le_add fun n => ?_
  dsimp only
  have := (S.h4 r f).view (fun v0 a w => S.psi Ψ u w n v0 fun g => S.hist r a (S.L.rho v0) g = S.hist r a (S.L.rho v0) f)
    fun _ _ _ => S.psi_unit u b ..
  rw [if_pos (gd _ z)] at this
  convert this using 8 with v a s v a s
  · funext k
    exact if_congr Iff.rfl rfl (S.dat_hist r n a s v f k)
  · simp [(S.same r).1, (S.same r).2, hist, tb, S.Z_mem]
theorem tv_point (z0 : 0 ≤ ζ1) (e) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (u) [Nonempty (Pf Y D Dig Non m)] :
    P.acc S.wC e u ≤ P.acc S.sim e u + P.asks * ζ1 * nn u := by
  refine Att.tv S.good_C S.good_sim z0 (fun _ _ => True) (fun r u Ψ _ b hm => ?_) e P u (P.tested_true fun _ _ => True) fun _ _ => trivial
  rw [sum_C, sum_sim]
  simp only [wC, sim]
  refine (S.form u b hm (fun a ρ f => f (S.ev (S.zp ((S.prover r).Z ρ a)))) fun a s ρ y => S.S0 r.1 ρ ((S.prover r).Z ρ a) y s).trans_le
    (le_trans ?_ (add_le_add (S.form u b hm (fun z _ f => f (S.ev (S.zp z))) fun z s ρ y => S.S0 r.1 ρ z y s).ge le_rfl))
  refine S.weigh u fun ⟨_, f, _⟩ _ => mean_le_add fun n => ?_
  dsimp only
  exact (S.h4 r f).point (fun v0 z => mean fun s => S.psi Ψ u (S.S0 r.1 (S.L.rho v0) z (f (S.ev (S.zp z))) s) n v0
    fun g => g (S.ev (S.zp z)) = f (S.ev (S.zp z))) fun _ _ => ⟨mean_nonneg fun _ => (S.psi_unit u b ..).1,
      (mean_le fun _ => (S.psi_unit u b ..).2).trans_eq (mean_const 1)⟩
end Zk
end QueryPcd
