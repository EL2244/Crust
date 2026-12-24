import Quantum.Proof.WalkRun
open Common Common.Walk Compressed
noncomputable section
open Classical Finset
namespace MoulinMajority.Mix
open Common.Walk
variable {C V B B' B'' : Type} [Fintype C] [Fintype V] [Nonempty V] [Fintype B] [Fintype B'] [Fintype B'']
variable {op : C → Prop} {r r' k : ℕ}

structure PlanW (op : C → Prop) (pt : C → Bool) (F : DB C V → Prop) (c n m : ℕ) (om : DB C V → DB C V → ℝ)
    (G lam : ℝ) (cost yield : DB C V → C → St B C V → ℝ) : Prop where
  signs : 0 ≤ G ∧ 0 ≤ lam ∧ (∀ Rc j Ψ, 0 ≤ cost Rc j Ψ ∧ 0 ≤ yield Rc j Ψ) ∧ ∀ Rc j, yield Rc j 0 = 0
  nonneg : ∀ Rc D, 0 ≤ om Rc D
  start : om (fun _ => none) (fun _ => none) = 0
  last : ∀ Rc D, F Rc → Rc.Within D → 1 ≤ om Rc D
  rate : ∀ Rc, Walk.Small pt n m Rc → Rate (om Rc) (block op Rc) (c + n) G 0
  call : ∀ Rc j Ψ, Rc j = none → (∀ v, Walk.Small pt n m (Rc.put j v)) → Agrees Rc Ψ → Thin Rc c Ψ → Flat op Rc Ψ →
    √(∑ v, pot (om (Rc.put j v)) (Rc.put j v) (cut j v Ψ) + yield Rc j Ψ) ≤
      √(pot (om Rc) Rc Ψ + cost Rc j Ψ) + lam * √(nrm Ψ)
theorem walkW_from {pt F c n m om G lam cost yield}
    (P : PlanW (B := B) (C := C) (V := V) op pt F c n m om G lam cost yield) (t : Run B C V) (hs : t.Sound op) :
    ∀ (Ψ : St B C V) (Rc : DB C V) (c' d' n' m' : ℕ), t.Fit pt Ψ c' d' n' m' → c' ≤ c → n' ≤ n → m' ≤ m →
      Walk.Small pt (n - n') (m - m') Rc → Agrees Rc Ψ → Thin Rc (c - c') Ψ → Flat op Rc Ψ →
      √(t.win F Ψ Rc + t.total yield Ψ Rc) ≤ √(pot (om Rc) Rc Ψ + t.total cost Ψ Rc) +
        (2 * G * √(d' * c') + n' * lam) * √(nrm Ψ) := by
  obtain ⟨hG, hl, hcy, hy0⟩ := P.signs
  have hc0 := fun Rc j Ψ => (hcy Rc j Ψ).1
  have hyy := fun Rc j Ψ => (hcy Rc j Ψ).2
  have hp := fun Rc (Ψ : St B C V) => pot_nonneg (P.nonneg Rc) Rc Ψ
  have z : ∀ (t : Run B C V), t.Sound op → ∀ Rc (x : ℝ), 0 ≤ x → √(t.win F 0 Rc + t.total yield 0 Rc) ≤ x :=
    fun t hs Rc x hx => by rw [win_zero F t hs, total_zero hy0 t hs]; simpa using hx
  induction t with
  | stop =>
    intro Ψ Rc c' d' n' m' _ _ _ _ _ hA _ _
    refine le_trans (Real.sqrt_le_sqrt ?_) (le_add_of_nonneg_right (by positivity))
    simp only [Run.win, Run.total, add_zero, pot]
    rw [← sum_rho (angle Rc), mul_sum]
    refine sum_le_sum fun D _ => ?_
    by_cases hD : rho (angle Rc) Ψ D = 0
    · simp [hD]
    · refine mul_le_mul_of_nonneg_right ?_ (rho_nonneg _ _ _)
      by_cases hF : F Rc
      · simpa [ind, hF] using P.last Rc D hF (within_of_rho hA D hD)
      · simpa [ind, hF] using P.nonneg Rc D
  | call j next ih =>
    intro Ψ Rc c' d' n' m' hf h1 h2 h3 hS hA hT hF
    rcases hf with rfl | ⟨hn, hm, hf⟩
    · exact z _ hs _ _ (by positivity)
    have hN := Real.sqrt_nonneg (nrm Ψ)
    have en : ((n' - 1 : ℕ) : ℝ) = n' - 1 := by rw [Nat.cast_sub hn]; simp
    have hg : 0 ≤ 2 * G * √(d' * c') + ((n' - 1 : ℕ) : ℝ) * lam := by positivity
    cases hj : Rc j with
    | none =>
      obtain ⟨s1, -, s3⟩ := call_sums Rc j hj (c - c') Ψ hA hT
      have hSv : ∀ v, Walk.Small pt (n - (n' - 1)) (m - (m' - (pt j).toNat)) (Rc.put j v) := fun v =>
        (hS.put j v).mono (by omega) (by omega)
      have a1 := roots_sum _ _ _ _ (fun v => add_nonneg (win_nonneg F _ _ _) (total_nonneg hyy _ _ _))
        (fun v => add_nonneg (hp _ _) (total_nonneg hc0 _ _ _)) (fun v => nrm_nonneg _) hg fun v =>
        ih v (hs v) _ _ _ _ _ _ (hf v) h1 (by omega) (by omega) (hSv v) (s3 v).2 (s3 v).1 (hF.cut j v)
      have a2 := P.call Rc j Ψ hj (fun v => (hSv v).mono (by omega) (by omega)) hA (hT.mono (by omega)) hF
      rw [s1, sum_add_distrib, sum_add_distrib] at a1
      have w0 := sum_nonneg fun v (_ : v ∈ univ) => win_nonneg F (next v) (cut j v Ψ) (Rc.put j v)
      have y0 := sum_nonneg fun v (_ : v ∈ univ) => total_nonneg hyy (next v) (cut j v Ψ) (Rc.put j v)
      have c0 := sum_nonneg fun v (_ : v ∈ univ) => total_nonneg hc0 (next v) (cut j v Ψ) (Rc.put j v)
      have p0 := sum_nonneg fun v (_ : v ∈ univ) => hp (Rc.put j v) (cut j v Ψ)
      have b1 := sqrt_shift _ _ _ _ (add_nonneg p0 c0) (add_nonneg w0 y0) (mul_nonneg hg hN) (hyy Rc j Ψ) a1
      have b2 := sqrt_shift _ _ _ _ (add_nonneg (hp Rc Ψ) (hc0 Rc j Ψ)) (add_nonneg p0 (hyy Rc j Ψ))
        (mul_nonneg hl hN) c0 a2
      simp only [Run.win, Run.total, hj, if_true]
      rw [add_right_comm] at b2
      rw [add_assoc, add_comm _ (yield Rc j Ψ), en] at b1
      rw [add_assoc (pot _ Rc Ψ)] at b2
      linarith
    | some u =>
      have e1 : Rc.put j u = Rc := by unfold DB.put; rw [← hj]; exact Function.update_eq_self j Rc
      have e2 : cut j u Ψ = Ψ := by
        funext b g
        by_cases hb : Ψ b g = 0
        · simp [cut, hb]
        · simp [cut, hA b g hb j u hj]
      have e3 : ∀ v, v ≠ u → cut j v Ψ = 0 := fun v hv => by
        funext b g
        by_cases hb : Ψ b g = 0
        · simp [cut, hb]
        · simp [cut, hA b g hb j u hj, hv.symm]
      have a1 := ih u (hs u) Ψ Rc _ _ _ _ (e2 ▸ hf u) h1 (by omega) (by omega) (hS.mono (by omega) (by omega)) hA hT hF
      have a2 := single_le_sum (f := fun v => (next v).total cost (cut j v Ψ) (Rc.put j v))
        (fun v _ => total_nonneg hc0 _ _ _) (mem_univ u)
      simp only [e1, e2] at a2
      simp only [Run.win, Run.total, hj, reduceCtorEq, if_false, zero_add]
      rw [sum_eq_single u (fun v _ hv => by rw [e3 v hv, win_zero F _ (hs v)]) (by simp),
        sum_eq_single u (fun v _ hv => by rw [e3 v hv, total_zero hy0 _ (hs v)]) (by simp), e1, e2]
      have a3 := Real.sqrt_le_sqrt (add_le_add_left a2 (pot (om Rc) Rc Ψ))
      have a4 := mul_nonneg hl hN
      rw [en] at a1
      simp only [add_comm _ (pot (om Rc) Rc Ψ)] at a3
      linarith
  | step r k mm f next ih =>
    intro Ψ Rc c' d' n' m' hf h1 h2 h3 hS hA hT hF
    rcases hf with rfl | ⟨hk, hd, hf⟩
    · exact z _ hs _ _ (by positivity)
    obtain ⟨hM, hs⟩ := hs
    have hN := Real.sqrt_nonneg (nrm Ψ)
    have hT' : ∀ o, Thin Rc (c - (c' - r * k)) (f o Ψ) := fun o D hD =>
      (hM.thin Rc _ Ψ hT).mono (by omega) D fun h0 => hD (by
        rw [rho_stack] at h0
        exact (sum_eq_zero_iff_of_nonneg fun _ _ => rho_nonneg _ _ _).mp h0 o (mem_univ o))
    have hF' : ∀ o, Flat op Rc (f o Ψ) := fun o j hj hn => by
      have h0 := (hM.closed j Ψ hj).trans (hF j hj hn)
      rw [rough_stack] at h0
      exact (sum_eq_zero_iff_of_nonneg fun _ _ => sum_nonneg fun _ _ => rough_nonneg _ _).mp h0 o (mem_univ o)
    have a1 := roots_sum _ _ _ _ (fun o => add_nonneg (win_nonneg F _ _ _) (total_nonneg hyy _ _ _))
      (fun o => add_nonneg (hp _ _) (total_nonneg hc0 _ _ _)) (fun o => nrm_nonneg _) (by positivity) fun o =>
      ih o (hs o) _ _ _ _ _ _ (hf o) (by omega) h2 h3 hS (fun b g hb => hM.agrees Rc Ψ hA (b, o) g hb) (hT' o) (hF' o)
    rw [← nrm_stack, hM.norm, sum_add_distrib, sum_add_distrib, ← pot_stack] at a1
    have a2 := hM.gain _ Rc (n - n') (c - c') (c + n) G Ψ (P.nonneg Rc) hG
      (P.rate Rc (hS.mono (by omega) (by omega))) hS.1 (by omega) hT
    have b2 := sqrt_shift _ _ _ _ (hp Rc Ψ) (pot_nonneg (P.nonneg _) _ _) (by positivity)
      (sum_nonneg fun o (_ : o ∈ univ) => total_nonneg hc0 (next o) (f o Ψ) Rc) a2
    have b3 := mul_le_mul_of_nonneg_left (layers_le hk hd) (mul_nonneg hG hN)
    simp only [Run.win, Run.total]
    linarith
theorem walkW {pt F c d n m om G lam cost yield} (P : PlanW (B := B) (C := C) (V := V) op pt F c n m om G lam cost yield)
    (t : Run B C V) (ψ : B → ℂ) (hs : t.Sound op) (hf : t.Fit pt (start ψ) c d n m) :
    √(t.win F (start ψ) (fun _ => none) + t.total yield (start ψ) fun _ => none) ≤
      (2 * G * √(d * c) + n * lam) * √(nrm (start ψ : St B C V)) + √(t.total cost (start ψ) fun _ => none) := by
  have h := walkW_from P t hs (start ψ) (fun _ => none) c d n m hf le_rfl le_rfl le_rfl (by simp [Walk.Small, DB.AtMost])
    (fun _ _ _ _ _ hc => by simp at hc) (fun D hD => by rw [start_rho ψ D hD]; simp [Loose])
    (fun j _ _ => by simp [start, rough, avg])
  have e : pot (om fun _ => none) (fun _ => none) (start ψ : St B C V) = 0 := sum_eq_zero fun D _ => by
    by_cases hD : rho (angle (fun _ => none : DB C V)) (start ψ : St B C V) D = 0
    · simp [hD]
    · rw [start_rho ψ D hD]; simp [P.start]
  rw [e, zero_add] at h
  linarith
end MoulinMajority.Mix
