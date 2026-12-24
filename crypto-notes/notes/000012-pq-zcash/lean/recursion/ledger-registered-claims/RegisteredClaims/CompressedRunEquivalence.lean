import RegisteredClaims.CompressedOracleInstability
/-! The compressed run is the random-oracle run: same adversary view; the instability bound for programs,
real and complex scalars. -/
namespace HashProofs.CompressedOracleModel
open Finset Function
variable {X Y H : Type*} [Fintype Y] [DecidableEq X] [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- C on the fixed cell z -/
noncomputable def Cz (z : X) (f : (X → Option Y) → H) : (X → Option Y) → H :=
  fun D => Cop (fun c => f (update D z c)) (D z)
/-- U controlled on cell x -/
def Uz (x : X) (U : Option Y → H →ₗ[ℝ] H) (f : (X → Option Y) → H) : (X → Option Y) → H :=
  fun D => U (D x) (f D)
/-- C on all cells of a list -/
noncomputable def Call (l : List X) (f : (X → Option Y) → H) : (X → Option Y) → H := l.foldr Cz f

theorem Cz_Cz [Nonempty Y] (z : X) (f : (X → Option Y) → H) : Cz z (Cz z f) = f := by
  funext D
  have := congrFun (Cop_Cop (fun c => f (update D z c))) (D z)
  simpa [Cz] using this

theorem Cz_comm {z x : X} (h : z ≠ x) (f : (X → Option Y) → H) : Cz z (Cz x f) = Cz x (Cz z f) := by
  funext D
  simp only [Cz, Cop, m, update_eq_self, update_of_ne h, update_of_ne h.symm, smul_sub,
    sum_sub_distrib, smul_sum, smul_smul]
  have e1 : ∀ c, update (update D z c) x (D x) = update D z c := fun c => by
    rw [update_comm h, update_eq_self]
  have e2 : ∀ c, update (update D x c) z (D z) = update D x c := fun c => by
    rw [update_comm h.symm, update_eq_self]
  simp only [e1, e2]
  have : ∑ c, ∑ c', (v Y (D z) * (v Y c * (v Y (D x) * v Y c'))) • f (update (update D z c) x c')
      = ∑ c', ∑ c, (v Y (D x) * (v Y c' * (v Y (D z) * v Y c))) • f (update (update D x c') z c) := by
    rw [sum_comm]
    refine sum_congr rfl fun c' _ => sum_congr rfl fun c _ => ?_
    rw [update_comm h]; congr 1; ring
  rw [this]; abel

theorem Cz_Uz {z x : X} (h : z ≠ x) (U : Option Y → H →ₗ[ℝ] H) (f : (X → Option Y) → H) :
    Cz z (Uz x U f) = Uz x U (Cz z f) := by
  funext D
  simp [Cz, Uz, Cop, m, update_of_ne h.symm]

theorem Call_notMem (l : List X) (x : X) (hx : x ∉ l) (U : Option Y → H →ₗ[ℝ] H)
    (f : (X → Option Y) → H) :
    Call l (Cz x f) = Cz x (Call l f) ∧ Call l (Uz x U f) = Uz x U (Call l f) := by
  induction l with
  | nil => exact ⟨rfl, rfl⟩
  | cons z l ih =>
    have h : z ≠ x := fun e => hx (by simp [e])
    obtain ⟨a, b⟩ := ih (fun e => hx (by simp [e]))
    constructor
    · change Cz z (Call l _) = Cz x (Cz z (Call l f)); rw [a, Cz_comm h]
    · change Cz z (Call l _) = Uz x U (Cz z (Call l f)); rw [b, Cz_Uz h]

theorem Call_query [Nonempty Y] (l : List X) (hl : l.Nodup) (x : X) (hx : x ∈ l)
    (U : Option Y → H →ₗ[ℝ] H) (f : (X → Option Y) → H) :
    Call l (Cz x (Uz x U (Cz x f))) = Uz x U (Call l f) := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    change Cz z (Call l _) = Uz x U (Cz z (Call l f))
    by_cases h : z = x
    · subst h
      rw [(Call_notMem l z h1 U _).1, Cz_Cz, (Call_notMem l z h1 U _).2, (Call_notMem l z h1 U _).1]
    · rw [ih h2 (by simpa [Ne.symm h] using hx), Cz_Uz h]

theorem Call_adv (l : List X) (A : (X → H) →ₗ[ℝ] (X → H)) (Ψ : St X Y H) (x : X) :
    Call l (fun D => A (Ψ D) x) = fun D => A (fun x' => Call l (fun D => Ψ D x') D) x := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    change Cz z (Call l _) = fun D => A (fun x' => Cz z (Call l fun D => Ψ D x') D) x
    rw [ih]
    funext D
    have : (fun x' => Cz z (Call l fun D => Ψ D x') D)
        = (fun x' => Call l (fun D => Ψ D x') D) - v Y (D z) •
          ∑ c, v Y c • fun x' => Call l (fun D => Ψ D x') (update D z c) := by
      funext x'; simp [Cz, Cop, m]
    rw [this]
    simp [Cz, Cop, m]

open Classical in
theorem Call_empty (l : List X) (hl : l.Nodup) (h : H) :
    Call (Y := Y) l (fun D => if D = fun _ => none then h else 0)
      = fun D => if ∀ z, (D z).isSome ↔ z ∈ l
          then ((√(Fintype.card Y : ℝ))⁻¹ ^ l.length) • h else 0 := by
  induction l with
  | nil => funext D; simp [Call, funext_iff]
  | cons z l ih =>
    obtain ⟨h1, h2⟩ := List.nodup_cons.mp hl
    change Cz z (Call l _) = _
    rw [ih h2]
    funext D
    set r := (√(Fintype.card Y : ℝ))⁻¹
    have e : (fun c : Option Y => if ∀ w, (update D z c w).isSome ↔ w ∈ l then r ^ l.length • h else 0)
        = fun c => c.elim (if ∀ w, w ≠ z → ((D w).isSome ↔ w ∈ l) then r ^ l.length • h else 0)
            fun _ => 0 := by
      funext c
      cases c with
      | none =>
        refine if_congr ⟨fun a w hw => by simpa [hw] using a w, fun a w => ?_⟩ rfl rfl
        by_cases hw : w = z
        · simp [hw, h1]
        · simpa [hw] using a w hw
      | some y =>
        have : ¬ ∀ w, (update D z (some y) w).isSome ↔ w ∈ l := fun a => by
          simpa [h1] using a z
        simp [this]
    simp only [Cz]
    rw [e, Cop_bot]
    cases hz : D z with
    | none =>
      have : ¬ ∀ w, (D w).isSome ↔ w ∈ z :: l := fun a => by simpa [hz] using a z
      simp only [this, ite_false, Option.elim]
    | some y =>
      have : (∀ w, (D w).isSome ↔ w ∈ z :: l) ↔ ∀ w, w ≠ z → ((D w).isSome ↔ w ∈ l) := by
        refine ⟨fun a w hw => by simpa [hw] using a w, fun a w => ?_⟩
        by_cases hw : w = z
        · simp [hw, hz]
        · simpa [hw] using a w hw
      simp only [this, Option.elim]
      split_ifs
      · rw [smul_smul, List.length_cons, pow_succ']
      · simp

variable [Fintype X]

theorem Call_norm [Nonempty Y] (l : List X) (f : (X → Option Y) → H) :
    ∑ D, ‖Call l f D‖ ^ 2 = ∑ D, ‖f D‖ ^ 2 := by
  induction l with
  | nil => rfl
  | cons z l ih =>
    rw [← ih, sum_blocks z, sum_blocks z (fun D => ‖Call l f D‖ ^ 2)]
    refine sum_congr rfl fun D _ => ?_
    have := nsq_Cop (fun c => Call l f (update D z c))
    change ∑ c, ‖Cz z (Call l f) (update D z c)‖ ^ 2 = _
    simpa [Cz, nsq] using this

/-- one program step: a linear map on the adversary's registers, then a query whose action on H is
controlled on the query point and on the oracle's value there -/
structure Step (X Y H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] where
  A : (X → H) →ₗ[ℝ] (X → H)
  U : X → Option Y → H →ₗ[ℝ] H

/-- run against the fixed table D (the last step is the head of the list) -/
def runT (D : X → Option Y) (φ0 : X → H) : List (Step X Y H) → X → H
  | [] => φ0
  | s :: p => fun x => s.U x (D x) (s.A (runT D φ0 p) x)

open Classical in
/-- run against the compressed oracle -/
noncomputable def runC (φ0 : X → H) : List (Step X Y H) → St X Y H
  | [] => fun D => if D = fun _ => none then φ0 else 0
  | s :: p => lift (fun _ x => query fun c => (s.U x c).toAddMonoidHom) fun D => s.A (runC φ0 p D)

open Classical in
theorem Call_runC [Nonempty Y] (φ0 : X → H) (p : List (Step X Y H)) (x : X) (D : X → Option Y) :
    Call univ.toList (fun D => runC φ0 p D x) D
      = (if ∀ z, (D z).isSome then (√(Fintype.card Y : ℝ))⁻¹ ^ Fintype.card X else 0)
        • runT D φ0 p x := by
  induction p generalizing x with
  | nil =>
    have := congrFun (Call_empty (Y := Y) (univ : Finset X).toList (nodup_toList _) (φ0 x)) D
    simp only [runC, runT, ite_apply, Pi.zero_apply]
    refine Eq.trans (by congr; funext D; congr) (this.trans ?_)
    simp
  | cons s p ih =>
    have e : (fun D => runC φ0 (s :: p) D x)
        = Cz x (Uz x (s.U x) (Cz x fun D => s.A (runC φ0 p D) x)) := by
      funext D
      simp only [runC, lift, query, Cz, Uz, update_self, update_idem]
      rfl
    rw [e, Call_query _ (nodup_toList _) x (by simp), Call_adv]
    simp only [Uz, ih, runT]
    rw [← map_smul]
    congr 1
    exact congrFun (map_smul s.A _ (runT D φ0 p)) x

/-- Faithfulness: every measurement M on the adversary's registers has the same probability in the
compressed run as against a uniformly random function h : X → Y. -/
theorem view_eq [Nonempty Y] (φ0 : X → H) (p : List (Step X Y H))
    (M : (X → H) →ₗ[ℝ] (X → H)) (x : X) :
    ∑ D, ‖M (runC φ0 p D) x‖ ^ 2
      = (∑ h : X → Y, ‖M (runT (fun z => some (h z)) φ0 p) x‖ ^ 2) / Fintype.card (X → Y) := by
  classical
  rw [← Call_norm univ.toList (fun D => M (runC φ0 p D) x), Call_adv]
  simp only [Call_runC]
  have e : ∀ (a : ℝ) (D : X → Option Y), M (fun x' => a • runT D φ0 p x') x
      = a • M (runT D φ0 p) x := fun a D => congrFun (map_smul M a (runT D φ0 p)) x
  simp only [e]
  rw [sum_div]
  symm
  refine sum_of_injOn (fun (h : X → Y) z => some (h z)) ?_ (by simp) ?_ ?_
  · intro a _ b _ h; funext z; simpa using congrFun h z
  · intro D _ hD
    have : ¬ ∀ z, (D z).isSome := fun a => hD ⟨fun z => (D z).get (a z), by simp, by simp⟩
    simp [this]
  · intro h _
    simp only [Option.isSome_some, implies_true, ite_true, norm_smul, mul_pow, Real.norm_eq_abs,
      sq_abs]
    rw [← pow_mul, mul_comm (Fintype.card X), pow_mul, inv_pow, Real.sq_sqrt (Nat.cast_nonneg _)]
    simp [div_eq_inv_mul]

theorem reach_runC (φ0 : X → H) (h0 : ∑ x, ‖φ0 x‖ ^ 2 ≤ 1) (p : List (Step X Y H))
    (hA : ∀ s ∈ p, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2)
    (hU : ∀ s ∈ p, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖) : Reach p.length 0 (runC φ0 p) := by
  induction p with
  | nil => exact Reach.init _ (fun D hD => by simp [runC, hD]) (by simpa [runC] using h0)
  | cons s p ih =>
    exact Reach.query (fun _ x c => (s.U x c).toAddMonoidHom)
      (fun _ x c h => hU s (by simp) x c h)
      (Reach.adv (fun _ φ => s.A φ) (fun _ φ => hA s (by simp) φ)
        (ih (fun t ht => hA t (by simp [ht])) (fun t ht => hU t (by simp [ht]))))

/-- the instability bound for programs -/
theorem instability_bound_prog [Nonempty Y] (P : (X → Option Y) → Prop) (hP : ¬ P fun _ => none) {I : ℝ}
    (hI0 : 0 ≤ I) (φ0 : X → H) (h0 : ∑ x, ‖φ0 x‖ ^ 2 ≤ 1) (p : List (Step X Y H))
    (hI : Instab P p.length I)
    (hA : ∀ s ∈ p, ∀ φ, ∑ x, ‖s.A φ x‖ ^ 2 ≤ ∑ x, ‖φ x‖ ^ 2)
    (hU : ∀ s ∈ p, ∀ x c h, ‖s.U x c h‖ ≤ ‖h‖) :
    mass P (runC φ0 p) ≤ 8 * p.length ^ 2 * I :=
  instability_bound P hP hI0 hI (reach_runC φ0 h0 p hA hU) (by simp)

/-- complex Hilbert spaces are covered (same norm, real scalars acting through ℂ) -/
theorem instability_bound_complex {K : Type*} [NormedAddCommGroup K] [InnerProductSpace ℂ K] [Nonempty Y]
    (P : (X → Option Y) → Prop) (hP : ¬ P fun _ => none) {Q : ℕ} {I : ℝ} (hI0 : 0 ≤ I)
    (hI : Instab P Q I) {q s : ℕ} {Ψ : St X Y K}
    (h : letI := InnerProductSpace.complexToReal (G := K); Reach q s Ψ) (hQ : q + s ≤ Q) :
    mass P Ψ ≤ 8 * Q ^ 2 * I :=
  letI := InnerProductSpace.complexToReal (G := K)
  instability_bound P hP hI0 hI h hQ

open Classical in
/-- non-vacuity: "some cell holds a value in the bad set B x" has instability max |B x| / N -/
theorem instab_hit (B : X → Finset Y) {I : ℝ}
    (hB : ∀ x, ((B x).card : ℝ) / Fintype.card Y ≤ I) (Q : ℕ) :
    Instab (fun D : X → Option Y => ∃ x y, D x = some y ∧ y ∈ B x) Q I := by
  intro D x _ _
  refine le_trans (div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)) (hB x)
  rw [Nat.cast_le, flips]
  refine card_le_card fun y hy => ?_
  by_contra hn
  simp only [mem_filter, mem_univ, true_and] at hy
  refine hy ⟨?_, ?_⟩
  · rintro ⟨z, w, h1, h2⟩
    by_cases hz : z = x
    · subst hz
      obtain rfl : y = w := by simpa using h1
      exact absurd h2 hn
    · exact ⟨z, w, by simpa [hz] using h1, h2⟩
  · rintro ⟨z, w, h1, h2⟩
    by_cases hz : z = x
    · subst hz; simp at h1
    · exact ⟨z, w, by simpa [hz] using h1, h2⟩

/-- instabilities add under "or" (for example a collision event or a bad-challenge event) -/
theorem instab_or {P P' : (X → Option Y) → Prop} {Q : ℕ} {I I' : ℝ}
    (h : Instab P Q I) (h' : Instab P' Q I') : Instab (fun D => P D ∨ P' D) Q (I + I') := by
  classical
  intro D x hx hs
  refine le_trans ?_ (add_le_add (h D x hx hs) (h' D x hx hs))
  rw [← add_div, ← Nat.cast_add]
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg _)
  rw [Nat.cast_le]
  unfold flips
  refine le_trans (card_le_card fun y hy => ?_) (card_union_le _ _)
  simp only [mem_union, mem_filter, mem_univ, true_and] at hy ⊢
  tauto

end HashProofs.CompressedOracleModel
#print axioms HashProofs.CompressedOracleModel.view_eq
#print axioms HashProofs.CompressedOracleModel.instability_bound_prog
#print axioms HashProofs.CompressedOracleModel.instability_bound_complex
#print axioms HashProofs.CompressedOracleModel.instab_hit
#print axioms HashProofs.CompressedOracleModel.instab_or
