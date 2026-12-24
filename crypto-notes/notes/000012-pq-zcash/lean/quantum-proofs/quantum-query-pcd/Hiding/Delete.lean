import Hiding.Pass
/-! Step (5) along a run. -/
open Finset Classical Matrix LowDegreeOracle LowDegreeOracle.SimDistance
set_option linter.unusedSectionVars false
noncomputable section
namespace QueryPcd
variable {K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt : Type} {m : ℕ} [Field K] [AddCommGroup Φ] [Module K Φ] [AddCommGroup Y] [Module K Y]
  [Fintype Y] [Fintype (Φ →ₗ[K] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0] [Fintype C] [Fintype Cu] [Fintype Pt]
  [Fintype D] [Fintype Dig] [Fintype X] [Fintype Θ] [Nonempty Non] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
namespace Zk
variable {ζ0 ζ1 η : ℝ} (S : Zk K Φ Y W D Dig Non Co Zt Ω1 Ω2 Ω0 X Θ Cu C Pt m ζ0 ζ1 η) {M M' : Type} [Fintype M] [Fintype M']
def Rel5 (M : Type) [Fintype M] (Γ : Type) [Fintype Γ] (Γ' : Type) [Fintype Γ'] (j i : ℕ) (δ : ℝ) (x : Γ → St C Cu Y M) (y : Γ' → St C Cu Y M) : Prop :=
  ∃ (H : Type) (_ : Fintype H) (hist : Γ' → (Φ →ₗ[K] Y) → H) (J : Γ' → H → Finset Pt) (x' : Γ' × H → St C Cu Y M) (j0 : ℕ),
    (∀ γ f g, g ∈ S.π.van (J γ (hist γ f)) → hist γ (f + g) = hist γ f) ∧ (∀ γ h, #(J γ h) ≤ i * S.q) ∧ (∀ γ, Tc S.π none j0 (y γ)) ∧
    j0 + S.π.iota * (i * S.q) ≤ j ∧ ∑ γ, nn (y γ) ≤ 1 ∧ (∀ Ψ : St C Cu Y M → ℝ, Ψ 0 = 0 → ∑ γ, Ψ (x γ) = ∑ p, Ψ (x' p)) ∧
    nf (fun p => x' p - S.calls (hist p.1 · = p.2) (y p.1)) ≤ δ
lemma tc_show {j} {u : St C Cu Y M} (hu : Tc S.π none j u) (w v n z) {Q} (Z : Pt) (iq : ∀ f g, g ∈ S.π.van {Z} → Q f → Q (f + g))
    (room : j + S.π.iota ≤ S.π.n0) : Tc S.π none (j + S.π.iota) (S.show' w v n z Q u) := fun x nx => by
  have t := (hu.hat (k := S.π.iota) (S.π.dg_reads (Q := fun _ f => Q f ∧ S.has w v n (S.vis v) f) (J := fun _ => {Z}) (S := fun _ => univ)
    fun _ f g a c e => ⟨iq f g a e.1, S.has_inv (fun p => c p (mem_univ p)) e.2⟩) (by simp) room).1
  simp only [show', slice, prog, act, ten, Pi.smul_apply, smul_eq_mul, mul_ne_zero_iff] at nx
  have := t _ nx.2.1
  exact this
lemma tc_branch {R Pf : Type} [Fintype Pf] {j} {u : St C Cu Y M} (hu : Tc S.π none j u) (rq : M → R) (r) (p : Pf) :
    Tc S.π none j (branch rq r p u) := fun x nx => hu (x.1, x.2.1, x.2.2.1) (right_ne_zero_of_mul nx)
lemma tc_smul {j} {u : St C Cu Y M} (hu : Tc S.π none j u) (α : ℂ) : Tc S.π none j (α • u) := fun x nx => hu x (right_ne_zero_of_mul nx)
lemma show_branch {R Pf : Type} [Fintype Pf] (w v n z Q) (rq : M → R) (r) (p : Pf) (u : St C Cu Y M) :
    S.show' w v n z Q (branch rq r p u) = branch rq r p (S.show' w v n z Q u) :=
  S.show_mm w v n z Q Prod.fst (fun m => if m.2 = p ∧ rq m.1 = r then 1 else 0) u
lemma calls_branch {R Pf : Type} [Fintype Pf] (Q) (rq : M → R) (r) (p : Pf) (u : St C Cu Y M) :
    S.calls Q (branch rq r p u) = branch rq r p (S.calls Q u) :=
  S.calls_mm Q Prod.fst (fun m => if m.2 = p ∧ rq m.1 = r then 1 else 0) u
lemma at_inv {Z : Pt} {y : Y} (f g) (a : g ∈ S.π.van {Z}) (e : f (S.ev Z) = y) : (f + g) (S.ev Z) = y := by
  rw [LinearMap.add_apply, (S.van_iff _ _).1 a Z (mem_singleton_self Z), add_zero, e]
lemma hist_inv (r a ρ f g) (h : ∀ z ∈ S.J r (Fin.last _) ρ a, g (S.ev z) = 0) : S.hist r a ρ (f + g) = S.hist r a ρ f := by
  funext t z; simp only [hist, tb]; split_ifs with c
  · rw [LinearMap.add_apply, h z (S.J_mono r t _ ρ a (Fin.le_last t) c), add_zero]
  · rfl
lemma show_calls (w v n z Q Q') (u : St C Cu Y M) : S.show' w v n z Q (S.calls Q' u) = S.show' w v n z (fun f => Q' f ∧ Q f) u := by
  simp only [show', calls_calls]; congr 4; funext f; exact propext (by tauto)
lemma show_false (w v n z) (u : St C Cu Y M) {Q} (h : ∀ f, ¬ Q f) : S.show' w v n z Q u = 0 := by
  have : S.calls (fun f => Q f ∧ S.has w v n (S.vis v) f) u = 0 := by
    funext x; simp [calls, Pic.hat_mulVec, Pic.dg, h]
  funext x; simp [show', this, slice, prog, act, ten]
theorem far_calls [Nonempty (Pf Y D Dig Non m)] (η0 : 0 ≤ η) (P : Att S.π some none (X × Θ) (Pf Y D Dig Non m) M) (m0 : M) {n : ℕ}
    (hn : P.wsum + P.asks * S.w ≤ n) (room : n ≤ S.π.n0) : S.far S.wB' S.wC P m0 ≤ P.asks * (2 * √(n * η)) := by
  have := simulate (π := S.π) (a := none) (W := S.wB') (W' := S.wC) (n := n) (N := P.asks) (w := S.w) (c := 0) (d := 2 * √(n * η)) S.Rel5
    ?fin ?step ?ask P (Γ := Unit) (Γ' := Unit) (j := 0) (i := 0) (δ := 0) (x := fun _ => S.start m0) (y := fun _ => S.start m0)
    ⟨Unit, inferInstance, fun _ _ => (), fun _ _ => ∅, fun _ => S.start m0, 0, fun _ _ _ _ => rfl, by simp,
      fun _ => (S.start_sm m0).tied, by simp, by simp [start_nn], fun _ _ => by simp, by
        have : S.calls (fun _ => True) (S.start m0) = S.start m0 := by
          rw [calls, show (Pic.dg fun (_ : M) (_ : Φ →ₗ[K] Y) => True) = fun _ => 1 by funext f; simp [Pic.dg], S.π.hat_one]
          convert one_mulVec _
        simp [nf, nn, this]⟩ (by simpa using hn) (by simp)
  · simpa [far] using this
  case fin =>
    rintro M Γ Γ' _ _ _ j i δ x y ⟨H, _, hist, J, x', j0, -, -, -, -, -, e, d⟩ E
    have k : ∀ b : Prop, ∑ γ, nn (cut (fun i => E i.2.2 ↔ b) (y γ)) =
        ∑ p : Γ' × H, nn (cut (fun i => E i.2.2 ↔ b) (S.calls (hist p.1 · = p.2) (y p.1))) := fun b => by
      rw [Fintype.sum_prod_type]
      refine sum_congr rfl fun γ _ => ?_
      have c : ∀ v : St C Cu Y M, cut (fun i => E i.2.2 ↔ b) v = mm id (fun m => if E m ↔ b then 1 else 0) v := fun v =>
        funext fun x => by simp only [cut, mm]; split_ifs <;> simp
      simp only [c, ← calls_mm]
      exact (calls_norm (π := S.π) (fun _ => hist γ) _).symm
    have z : ∀ b : Prop, nn (cut (fun i => E i.2.2 ↔ b) (0 : St C Cu Y M)) = 0 := fun b => by simp [nn, cut]
    rw [k, k, e (fun v => nn (cut (fun i => E i.2.2 ↔ True) v)) (z True), e (fun v => nn (cut (fun i => E i.2.2 ↔ False) v)) (z False)]
    exact (gap_le x' _ fun i => E i.2.2).trans d
  case step =>
    rintro M M' Γ Γ' _ _ _ _ j i δ x y O J1 S1 J' S' k ⟨H, _, hist, J, x', j0, a1, a2, a3, a4, a5, e, d⟩ rd iso wt l _
    refine ⟨H, inferInstance, hist, J, fun p => S.π.hat O *ᵥ x' p, j0 + k, a1, a2, fun γ => ((a3 γ).hat rd (fun m =>
      (Nat.le_add_right _ _).trans (wt m)) (by omega)).1, by omega, by simpa only [S.π.nn_hat iso] using a5,
      fun Ψ z => e (fun v => Ψ (S.π.hat O *ᵥ v)) (by rwa [mulVec_zero]), ?_⟩
    simp only [calls, ← hat_dg_comm O, ← mulVec_sub, zero_mul, add_zero]
    exact (nf_le fun p => (S.π.nn_hat iso _).le).trans d
  case ask =>
    rintro M Γ Γ' _ _ _ j i δ x y rq ⟨H, _, hist, J, x', j0, a1, a2, a3, a4, a5, e, d⟩ l _
    have lw : S.π.iota * ((i + 1) * S.q) = S.π.iota * (i * S.q) + S.π.iota * S.q := by ring
    have q1 : ∀ r : X × Θ, S.π.iota ≤ S.π.iota * S.q := fun r => Nat.le_mul_of_pos_right _
      ((card_pos.2 ⟨_, S.Z_mem r (S.L.rho 0) (Classical.arbitrary _)⟩).trans_le (S.J_card ..))
    unfold w at l
    let o := fun (r : X × Θ) (g : S.wB'.G) (v : St C Cu Y M) => S.wB'.op r g (branch rq r (S.wB'.pf r g) v)
    have o0 : ∀ r g, o r g 0 = 0 := fun r g => by
      have : branch rq r (S.wB'.pf r g) (0 : St C Cu Y M) = (0 : ℂ) • 0 := by funext x; simp [branch]
      simp only [o]
      rw [this, S.good_B'.smul, zero_smul]
    let up := fun (g : S.wC.G) (h : Fin (S.l + 1) → Pt → Option Y) => ((g.1, g.2.1, g.2.2.1, g.2.2.2.1, h, g.2.2.2.2.2) : S.wB'.G)
    let L := fun (p : (Γ' × (X × Θ) × S.wC.G) × H × (Fin (S.l + 1) → Pt → Option Y)) (v : St C Cu Y M) =>
      if S.ans p.1.2.1 p.1.2.2.2.1 p.1.2.2.2.2.2.1 p.2.2 = p.1.2.2.2.2.2.2.1 then o p.1.2.1 (up p.1.2.2 p.2.2) v else 0
    have sL : ∀ (Ψ : St C Cu Y (M × Pf Y D Dig Non m) → ℝ) (t : Γ' × H → St C Cu Y M), Ψ 0 = 0 →
        ∑ p, Ψ (L p (t (p.1.1, p.2.1))) = ∑ p, ∑ r, ∑ g, Ψ (o r g (t p)) := fun Ψ t z => by
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, Fintype.sum_prod_type (α₁ := Γ') (α₂ := H)]
      refine sum_congr rfl fun γ _ => ?_
      rw [Fintype.sum_prod_type, sum_comm (s := (univ : Finset H))]
      refine sum_congr rfl fun r _ => ?_
      simp only [Fintype.sum_prod_type (α₁ := H)]
      rw [sum_comm]
      refine sum_congr rfl fun h _ => ?_
      rw [sum_C, sum_B']
      refine sum_congr rfl fun n _ => sum_congr rfl fun a _ => sum_congr rfl fun s _ => sum_congr rfl fun v _ => ?_
      rw [sum_congr rfl fun y _ => sum_comm, sum_comm]
      refine sum_congr rfl fun h' _ => ?_
      rw [sum_eq_single (S.ans r a v h') (fun y _ ne => sum_eq_zero fun _ _ => by simp only [L, if_neg ne.symm, z]) (by simp)]
      simp only [L, if_true]; rfl
    refine ⟨H × (Fin (S.l + 1) → Pt → Option Y), inferInstance, fun γ f => (hist γ.1 f, S.hist γ.2.1 γ.2.2.2.1 (S.L.rho γ.2.2.2.2.2.1) f),
      fun γ h => J γ.1 h.1 ∪ S.J γ.2.1 (Fin.last _) (S.L.rho γ.2.2.2.2.2.1) γ.2.2.2.1, fun p => L p (x' (p.1.1, p.2.1)), j0 + S.π.iota * S.q,
      fun γ f g c => ?_, fun γ h => ?_, fun ⟨γ, r, n, a, s, v, y', z⟩ => ?_, by unfold w; omega, ?_, fun Ψ z => ?_, ?_⟩
    · rw [S.van_iff] at c
      exact Prod.ext (a1 _ f g ((S.van_iff _ _).2 fun z hz => c z (mem_union_left _ hz))) (S.hist_inv _ _ _ f g fun z hz => c z (mem_union_right _ hz))
    · exact (card_union_le _ _).trans (by rw [add_one_mul]; exact add_le_add (a2 ..) (S.J_card ..))
    · have := q1 r
      exact S.tc_smul ((S.tc_show (S.tc_branch (a3 γ) rq r _) _ v n z _ S.at_inv (by omega)).mono (by omega)) _
    · simp only [Fintype.sum_prod_type (α₁ := Γ'), Fintype.sum_prod_type (α₁ := X × Θ), S.good_C.ask]; exact a5
    · rw [sL Ψ x' z, ← e (fun v => ∑ r, ∑ g, Ψ (o r g v)) (by simp only [o0, z, sum_const_zero])]
      simp only [Fintype.sum_prod_type (α₁ := Γ), Fintype.sum_prod_type (α₁ := X × Θ)]; rfl
    · have t1 : nf (fun p => L p (x' (p.1.1, p.2.1)) - L p (S.calls (hist p.1.1 · = p.2.1) (y p.1.1))) ≤ δ := by
        have := sL nn (fun p => x' p - S.calls (hist p.1 · = p.2) (y p.1)) (by simp [nn])
        simp only [o, S.good_B'.ask] at this
        refine le_trans (le_of_eq (congrArg Real.sqrt (Eq.trans (sum_congr rfl fun p _ => ?_) this))) d
        simp only [L, o]; split_ifs
        · rw [branch_sub]; exact congrArg nn (S.good_B'.sub _ _ _ _).symm
        · rw [sub_zero]
      refine le_trans (le_of_eq ?_) ((nf_add _ fun p => L p (S.calls (hist p.1.1 · = p.2.1) (y p.1.1)) -
        S.calls (fun f => (hist p.1.1 f, S.hist p.1.2.1 p.1.2.2.2.1 (S.L.rho p.1.2.2.2.2.2.1) f) = p.2)
          (S.wC.op p.1.2.1 p.1.2.2 (branch rq p.1.2.1 (S.wC.pf p.1.2.1 p.1.2.2) (y p.1.1)))).trans (add_le_add t1 ?_))
      · simp only [sub_add_sub_cancel]
      refine nf_le_of_sq (by positivity) ?_
      rw [mul_pow, Real.sq_sqrt (by positivity), show (2:ℝ) ^ 2 = 4 by norm_num]
      obtain ⟨p0⟩ : Nonempty (Pf Y D Dig Non m) := inferInstance
      refine le_trans ?_ (mul_le_mul_of_nonneg_left (mul_le_of_le_one_right (by positivity) a5) (by norm_num))
      rw [Fintype.sum_prod_type, Fintype.sum_prod_type, mul_sum, mul_sum]
      refine sum_le_sum fun γ _ => ?_
      rw [Fintype.sum_prod_type, ← nn_branch rq (fun _ => p0) (y γ), mul_sum, mul_sum]
      refine sum_le_sum fun r _ => ?_
      rw [← S.good_C.iso r, sum_C, sum_C, sum_comm, sum_comm (s := (univ : Finset Non)), mul_sum, mul_sum]
      refine sum_le_sum fun a _ => ?_
      rw [sum_comm, sum_comm (s := (univ : Finset Non)), mul_sum, mul_sum]
      refine sum_le_sum fun s _ => ?_
      have k := S.pass_cells η0 (fun y ρ => S.S0 r.1 ρ ((S.prover r).Z ρ a) y s) (fun y ρ f => f (S.ev (S.zp ((S.prover r).Z ρ a))) = y)
        (fun ρ f => (hist γ f, S.hist r a ρ f)) (fun ρ h => J γ h.1 ∪ S.J r (Fin.last _) ρ a) (fun ρ f g c => by
          rw [S.van_iff] at c
          rw [a1 _ f g ((S.van_iff _ _).2 fun z hz => c z (mem_union_left _ hz)), S.hist_inv _ _ _ f g fun z hz => c z (mem_union_right _ hz)])
        (fun ρ => S.zp ((S.prover r).Z ρ a)) (fun _ _ => S.at_inv) (j := j0) (k := S.π.iota * ((i + 1) * S.q)) (b := n)
        (fun ρ h => Nat.mul_le_mul_left _ ((card_union_le _ _).trans (by rw [add_one_mul]; exact add_le_add (a2 ..) (S.J_card ..))))
        (by have := q1 r; omega) room (branch rq r p0 (y γ)) (S.tc_branch (a3 γ) rq r p0)
      simp only [wC, nn_smul, ← mul_sum]
      rw [mul_left_comm (n * η), mul_left_comm 4]
      refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left k (sq_nonneg _))
      simp only [mul_sum]
      refine sum_congr rfl fun n _ => sum_congr rfl fun v _ => sum_congr rfl fun y' _ => sum_congr rfl fun z _ => sum_congr rfl fun h _ => ?_
      have hl : L ((γ, r, n, a, s, v, y', z), h) (S.calls (hist γ · = h.1) (y γ)) = amp (Non × Ω1 × Ω0) • branch rq r (S.L.pf (S.sv r a v y' s) n v)
          (S.show' (S.sv r a v y' s) v n z (fun f => (hist γ f, S.hist r a (S.L.rho v) f) = h ∧
            f (S.ev (S.zp ((S.prover r).Z (S.L.rho v) a))) = y') (y γ)) := by
        have an : ∀ f, S.ans r a v (S.hist r a (S.L.rho v) f) = f (S.ev (S.zp ((S.prover r).Z (S.L.rho v) a))) := fun f => by
          simp [ans, Zk.hist, tb, S.Z_mem]
        simp only [L, o, up, wB']
        split_ifs with c
        · rw [c, show_branch, show_calls, told_eq]
          congr 3; funext f
          exact propext ⟨fun ⟨a, b⟩ => ⟨Prod.ext a b, by rw [← an, b, c]⟩, fun ⟨a, _⟩ => Prod.ext_iff.1 a⟩
        · rw [S.show_false _ _ _ _ _ fun f ⟨a, b⟩ => c (by rw [← a, an, b])]
          funext x; simp [branch]
      rw [hl, calls_smul, ← smul_sub, nn_smul]
      simp only [show_branch, calls_branch, ← branch_sub]
      rw [nn_branch' rq r _ p0]; rfl
end Zk
end QueryPcd
