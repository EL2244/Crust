import LowDegreePcd.CurveInstance
import LowDegreePcd.LazySamplerDistance
/-! Theorem 5: the form in which the simulator cannot depend on the trace, a prover that leaks, and the masked curve
at the prototype's oracle. -/
namespace LowDegreeOracle.SimDistance
open Finset Classical
noncomputable section
section general
variable {F Φ Y W D Dig C Non Zt Ω1 Ω2 Ω0 : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] {m : ℕ} [Fintype Y] [Fintype (Φ →ₗ[F] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0]
/-- **Traces are indistinguishable.** Two games that differ only in the provers' traces, with one S0 for both, are
within twice the bound of zk_distance_abs in the real world. -/
theorem zk_same (L : Lay Φ Y W D Dig Non C m) [Nonempty Zt] [Nonempty Ω0] [Module.Finite F Φ] [Fintype W] [Nonempty Ω1]
    [Nonempty Ω2] (he : LinearIndependent F L.e) {q t N : ℕ} (hq : 1 ≤ q) {ζ0 ζ1 η η' : ℝ} (z0 : 0 ≤ ζ0 + ζ1) (h0 : 0 ≤ η)
    (hle : η ≤ η') (hη : ∀ σ r, P (fun y => L.kap y = r ∧ L.τ y = σ) ≤ η * P (fun y => L.kap y = r))
    (hN : ∀ σ, P (fun n => L.nn n = σ) ≤ η) {G G' : Game Φ Y (Prov F Φ Y D C Zt Ω1 Ω2 Ω0 m) (Pf Y D Dig Non m) N}
    (s : Same G G') (w : WF L q ζ0 ζ1 η' G t fun _ => True) (w' : WF L q ζ0 ζ1 η' G' t fun _ => True) :
    |(mean fun f => mean (realD L f G)) - mean fun f => mean (realD L f G')| ≤
      2 * (N * (ζ0 + ζ1 + (t + N * (q + m) : ℕ) * (η + L.gam * η'))) := by
  have e : ∀ h, simPr L G' h = simPr L G h := fun h => by unfold simPr; rw [simP_same L s]
  have ms := sim_mass L G
  have a := zk_distance_abs L he hq z0 h0 hle hη hN G w _ le_rfl (by linarith)
  have b := zk_distance_abs L he hq z0 h0 hle hη hN G' w' (simPr L G id) (e id).le (by rw [e]; linarith)
  rw [abs_le] at *; constructor <;> linarith [a.1, a.2, b.1, b.2]

/-- one cell, nothing hidden -/
def layOne (e : D × Dig → Φ) (τ : Y → Dig) (kap : Y → C) (d0 : D) : Lay Φ Y (D × Dig) D Dig Dig C 1 where
  e := e
  o := 0
  τ := τ
  kap := kap
  pnt _ d _ n := (d, n)
  ch _ _ := False
  ch_lt _ _ h := h.elim
  pnt_ch _ _ _ _ _ _ := rfl
  pos _ := 0
  rep := id
  pos_pnt _ _ _ _ := Subsingleton.elim _ _
  Γ := 1
  rep_card := by decide
  cell_rep _ _ := rfl
  sl w _ := w.2
  sl_pnt _ _ _ _ _ _ h := h.elim
  cell _ := True
  tree_non _ _ _ _ _ h := absurd trivial h
  tree_ch _ _ _ h := h.elim
  nn := id
  nv w := w.2
  cell_fresh _ _ := .inl fun _ _ _ => rfl
  hid _ _ := False
  hid_tree _ _ h := h.elim
  hid_ch _ _ _ h := h.elim
  d0 := d0
  n0 := τ 0
/-- the prover publishes its secret, and S0 outputs s -/
def provLeak (ev : Zt → Φ) (sec s : D) : Prov F Φ Y D C Zt Zt Unit Unit 1 where
  dat _ _ _ _ _ := sec
  causal _ _ _ _ _ _ _ := rfl
  Ψ _ a := F ∙ ev a
  dat_meas _ _ _ _ _ _ _ := rfl
  Z _ a := a
  ev := ev
  Z_mem _ _ := Submodule.mem_span_singleton_self _
  S0 _ _ _ _ _ := s
def leakGame (ev : Zt → Φ) (sec s d : D) : Game Φ Y (Prov F Φ Y D C Zt Zt Unit Unit 1) (Pf Y D Dig Dig 1) 1 :=
  .call (provLeak ev sec s) fun π => .done (decide (π.1 0 = d))
/-- the hypotheses of zk_distance_abs let S0 know the secret: they hold with ζ = 0 for the prover that publishes it -/
theorem leak_wf [Fintype Dig] (e) (τ : Y → Dig) (kap : Y → C) (d0 : D) (ev : Zt → Φ) (sec d : D) (η' : ℝ) :
    WF (F := F) (layOne e τ kap d0) 1 0 0 η' (leakGame ev sec sec d) 0 fun _ => True :=
  ⟨fun _ _ => ⟨fun G _ => le_of_eq (by
      have : ∀ ρ a b f, view (layOne e τ kap d0) (provLeak (F := F) ev sec sec) ρ a b f = fun _ => sec :=
        fun _ _ _ _ => funext fun _ => if_neg id
      simp only [this, add_zero]; rfl), fun _ _ => (add_zero _).ge,
      fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩,
    fun _ a => (finrank_span_le_card ({ev a} : Set Φ)).trans (by simp), fun _ => trivial⟩
/-- with one S0 for two secrets the real games are at distance 1, so the hypotheses of zk_same fail -/
theorem leak_far [Fintype Dig] [Nonempty Zt] (e) (τ : Y → Dig) (kap : Y → C) (d0 : D) (ev : Zt → Φ) {sec sec' : D} (s : D)
    (h : sec' ≠ sec) : Same (leakGame (F := F) (Y := Y) (C := C) (Dig := Dig) ev sec s sec) (leakGame ev sec' s sec) ∧
    (mean fun f : Φ →ₗ[F] Y => mean (realD (layOne e τ kap d0) f (leakGame ev sec s sec))) -
      (mean fun f : Φ →ₗ[F] Y => mean (realD (layOne e τ kap d0) f (leakGame ev sec' s sec))) = 1 := by
  have : Nonempty Dig := ⟨τ 0⟩
  refine ⟨.call rfl rfl fun _ => .done _, ?_⟩
  have a : ∀ (f : Φ →ₗ[F] Y) x, realD (layOne e τ kap d0) f (leakGame ev x s sec) = fun _ => if x = sec then 1 else 0 :=
    fun f x => by funext t; simp [leakGame, realD, piR, Lay.pf, view, layOne, provLeak]
  simp [a, h, mean_const]
/-- one hidden leaf under one cell -/
def layLeaf (e : Fin 2 × D × Dig × Dig → Φ) (τ : Y → Dig) (kap : Y → C) (d0 : D) :
    Lay Φ Y (Fin 2 × D × Dig × Dig) D Dig Dig C 2 where
  e := e
  o := 0
  τ := τ
  kap := kap
  pnt k d σ n := (k, d, if k = 1 then σ 0 else τ 0, if k = 1 then n else τ 0)
  ch k j := k = 1 ∧ j = 0
  ch_lt := by decide
  pnt_ch k d σ σ' n h := by
    split_ifs with c
    · rw [h 0 ⟨c, rfl⟩]
    · rfl
  pos w := w.1
  rep := id
  pos_pnt _ _ _ _ := rfl
  Γ := 1
  rep_card := by decide
  cell_rep _ _ := rfl
  sl w _ := w.2.2.1
  sl_pnt _ _ _ _ _ h c := absurd c.1 h
  cell k := k = 1
  tree_non k d σ n n' h := by simp [h]
  tree_ch _ _ h c := absurd c.1 h
  nn := id
  nv w := w.2.2.2
  cell_fresh _ h := .inl fun _ _ _ => if_pos h
  hid _ k := k = 0
  hid_tree _ k h := by rw [h]; decide
  hid_ch _ k j h c := absurd (h.symm.trans c.1) (by decide)
  d0 := d0
  n0 := τ 0
/-- the leaf holds the secret with no salt -/
def provBare (ev : Zt → Φ) (sec d0 : D) : Prov F Φ Y D C Zt Zt Unit Unit 2 where
  dat k _ _ _ _ := if k = 0 then sec else d0
  causal _ _ _ _ _ _ _ := rfl
  Ψ _ a := F ∙ ev a
  dat_meas _ _ _ _ _ _ _ := rfl
  Z _ a := a
  ev := ev
  Z_mem _ _ := Submodule.mem_span_singleton_self _
  S0 _ _ _ _ _ := d0
/-- hash the guess and compare with the co-path digest -/
def bareGame (e : Fin 2 × D × Dig × Dig → Φ) (τ : Y → Dig) (ev : Zt → Φ) (sec d0 g : D) :
    Game Φ Y (Prov F Φ Y D C Zt Zt Unit Unit 2) (Pf Y D Dig Dig 2) 1 :=
  .call (provBare ev sec d0) fun π => .query (e (0, g, τ 0, τ 0)) fun y => .done (decide (τ y = π.2.2.2 0))
/-- **Salts are needed.** The opened data are simulated exactly, and one query tells two secrets apart. -/
theorem bare_far [Fintype Dig] [Nonempty Zt] (e) (he : LinearIndependent F e) (τ : Y → Dig) (kap : Y → C) (d0 : D)
    (ev : Zt → Φ) {sec sec' : D} (h : sec' ≠ sec) {η : ℝ} (hη : ∀ σ, P (fun y => τ y = σ) ≤ η) :
    Same (bareGame (F := F) (C := C) e τ ev sec d0 sec) (bareGame e τ ev sec' d0 sec) ∧
    1 - η ≤ (mean fun f : Φ →ₗ[F] Y => mean (realD (layLeaf e τ kap d0) f (bareGame e τ ev sec d0 sec))) -
      (mean fun f : Φ →ₗ[F] Y => mean (realD (layLeaf e τ kap d0) f (bareGame e τ ev sec' d0 sec))) := by
  have : Nonempty Dig := ⟨τ 0⟩
  refine ⟨.call rfl rfl fun _ => .query _ fun _ => .done _, ?_⟩
  have a : ∀ (f : Φ →ₗ[F] Y) x, realD (layLeaf e τ kap d0) f (bareGame e τ ev x d0 sec) =
      fun _ => if τ (f (e (0, sec, τ 0, τ 0))) = τ (f (e (0, x, τ 0, τ 0))) then 1 else 0 := fun f x => by
    funext t
    have y : ∀ n a b, yR (layLeaf e τ kap d0) (provBare (C := C) ev x d0) n a b f 0 = f (e (0, x, τ 0, τ 0)) :=
      fun _ _ _ => zero_add _
    have c : ∀ ρ, (layLeaf e τ kap d0).cop ρ 0 := fun _ => ⟨rfl, 1, (by decide : ¬ (1 : Fin 2) = 0), rfl, rfl⟩
    simp only [bareGame, realD, piR, Lay.pf, c, if_true, y, decide_eq_true_eq]; rfl
  simp only [a, if_true, mean_const]
  have := master1 (fun _ : Φ →ₗ[F] Y => True) (fun _ => F ∙ e (0, sec', τ 0, τ 0)) (fun _ => e (0, sec, τ 0, τ 0))
    (fun f y => τ y = τ (f (e (0, sec', τ 0, τ 0)))) η (fun f g _ b => ⟨trivial, rfl, rfl, fun y hy => by
      rw [← b _ (Submodule.mem_span_singleton_self _)]; exact hy⟩)
    (fun _ _ m => he.notMem_span_image (s := {(0, sec', τ 0, τ 0)}) (x := (0, sec, τ 0, τ 0)) (by simp [h.symm]) (by simpa using m))
    fun _ _ => hη _
  rw [P_true, mul_one, P_eq_sum] at this
  simp only [true_and] at this
  unfold mean; linarith
/-- grinding with a cap: g + 1 tries of one round, and a last cell that names one of them by its data -/
def layGrind (g : ℕ) (e : Fin (g+2) × Fin (g+1) × Dig → Φ) (τ : Y → Dig) (kap : Y → Bool) :
    Lay Φ Y (Fin (g+2) × Fin (g+1) × Dig) (Fin (g+1)) Dig Dig Bool (g+2) where
  e := e
  o := 0
  τ := τ
  kap := kap
  pnt k d σ n := (k, d, if k = Fin.last _ then σ d.castSucc else n)
  ch k j := k = Fin.last _ ∧ j ≠ Fin.last _
  ch_lt k j h := h.1 ▸ Fin.lt_last_iff_ne_last.2 h.2
  pnt_ch k d σ σ' n h := by
    split_ifs with c
    · rw [h _ ⟨c, (Fin.castSucc_lt_last d).ne⟩]
    · rfl
  pos w := w.1
  rep := id
  pos_pnt _ _ _ _ := rfl
  Γ := 1
  rep_card t := card_le_one.2 fun x hx y hy => (of_filter hx).trans (of_filter hy).symm
  cell_rep _ _ := rfl
  sl w _ := w.2.2
  sl_pnt _ _ _ _ _ h := absurd trivial h
  cell _ := True
  tree_non _ _ _ _ _ h := absurd trivial h
  tree_ch _ _ h := absurd trivial h
  nn := id
  nv w := w.2.2
  cell_fresh k _ := by
    by_cases c : k = Fin.last _
    · exact .inr ⟨Fin.castSucc, fun _ => ⟨trivial, fun _ _ => if_pos c⟩⟩
    · exact .inl fun _ _ _ => if_neg c
  hid _ _ := False
  hid_tree _ _ h := h.elim
  hid_ch _ _ _ h := h.elim
  d0 := 0
  n0 := τ 0
/-- the least try whose challenge passes -/
def least (g : ℕ) (ρ : Fin (g+2) → Bool) (k : Fin (g+2)) : Fin (g+1) :=
  if k = Fin.last _ then ((List.finRange (g+1)).find? fun i => ρ i.castSucc).getD 0 else 0
def provGrind (g : ℕ) (ev : Zt → Φ) : Prov F Φ Y (Fin (g+1)) Bool Zt Zt Unit Unit (g+2) where
  dat k ρ _ _ _ := least g ρ k
  causal k ρ ρ' _ _ _ h := by
    unfold least; split_ifs with c
    · congr 2; funext i; exact h _ (c ▸ Fin.castSucc_lt_last i)
    · rfl
  Ψ _ a := F ∙ ev a
  dat_meas _ _ _ _ _ _ _ := rfl
  Z _ a := a
  ev := ev
  Z_mem _ _ := Submodule.mem_span_singleton_self _
  S0 ρ _ _ _ := least g ρ
/-- so zk_distance_abs covers a prover that grinds, if every proof is charged its cap -/
theorem grind_hyp (g e) (τ : Y → Dig) (kap) (ev : Zt → Φ) (f : Φ →ₗ[F] Y) (η' : ℝ) :
    OracleHyp (layGrind g e τ kap) (provGrind g ev) f 0 0 η' :=
  ⟨fun G _ => le_of_eq (by
      have : ∀ ρ a b f, view (layGrind g e τ kap) (provGrind (F := F) g ev) ρ a b f = least g ρ :=
        fun _ _ _ _ => funext fun _ => if_neg id
      simp only [this, add_zero]; rfl), fun _ _ => (add_zero _).ge, fun _ _ _ _ _ _ h => h.elim, fun _ _ _ _ _ _ h => h.elim⟩
/-- the prover publishes f φ, and S0 outputs y0 -/
def provTest (ev : Zt → Φ) (φ : Φ) (y0 : Y) : Prov F Φ Y Y C Zt Zt Unit Unit 1 where
  dat _ _ _ _ f := f φ
  causal _ _ _ _ _ _ _ := rfl
  Ψ _ a := F ∙ ev a ⊔ F ∙ φ
  dat_meas _ _ _ _ _ _ h := (h _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))).symm
  Z _ a := a
  ev := ev
  Z_mem _ _ := Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)
  S0 _ _ _ _ _ := y0
/-- a request may rest on a test of the oracle: (H4) is asked only for the f that pass it -/
theorem test_wf [Fintype Dig] [Module.Finite F Φ] (e) (τ : Y → Dig) (kap : Y → C) (ev : Zt → Φ) (φ : Φ) (y0 : Y) (η' : ℝ)
    (out : Pf Y Y Dig Dig 1 → Bool) : WF (F := F) (layOne e τ kap 0) 2 0 0 η' (Game.query (n := 1) φ fun y =>
      if y = y0 then .call (provTest ev φ y0) fun π => .done (out π) else .done false) 1 fun _ => True := by
  refine ⟨one_pos, fun y => ?_⟩
  by_cases c : y = y0
  · simp only [c, if_true]
    refine ⟨fun f h => ⟨fun G _ => le_of_eq ?_, fun _ _ => (add_zero _).ge, fun _ _ _ _ _ _ h => h.elim,
      fun _ _ _ _ _ _ h => h.elim⟩, fun _ a => (Submodule.finrank_add_le_finrank_add_finrank _ _).trans
        (add_le_add (one_dim _) (one_dim _)), fun _ => trivial⟩
    have : ∀ ρ a b, view (layOne e τ kap 0) (provTest (F := F) ev φ y0) ρ a b f = fun _ => y0 :=
      fun _ _ _ => funext fun _ => (if_neg id).trans h.2
    simp only [this, add_zero]; rfl
  · simp only [c, if_false]; trivial
/-- a proof shows enough to recompute its cell -/
theorem recompute (e) (τ : Y → Dig) (kap : Y → C) (d0 : D) (ev : Zt → Φ) (sec s : D) (f : Φ →ₗ[F] Y) (t) :
    realD (layOne e τ kap d0) f (Game.call (n := 0) (provLeak ev sec s) fun π =>
      .query (e (π.1 0, π.2.1)) fun y => .done (decide (y = π.2.2.1 0))) t = 1 := by
  have y : ∀ n a b, yR (layOne e τ kap d0) (provLeak (C := C) ev sec s) n a b f 0 = f (e (sec, n)) :=
    fun _ _ _ => zero_add _
  have h : ∀ ρ k, ¬ (layOne e τ kap d0).hid ρ k := fun _ _ => id
  simp only [realD, piR, Lay.pf, view, h, if_false, y]
  simp [provLeak]
end general

/-! ### an opened place that depends on the challenge -/
section shares
variable {F Φ Y Dig Sa Zt : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
/-- an instance of Lay: two salted shares of a secret, one cell, a coin bit opens one share -/
def layShares (e : Fin 3 × (Y × Sa) × (Fin 3 → Dig) × Dig → Φ) (τ : Y → Dig) (kap : Y → Bool) (s0 : Sa) :
    Lay Φ Y (Fin 3 × (Y × Sa) × (Fin 3 → Dig) × Dig) (Y × Sa) Dig Dig Bool 3 where
  e := e
  o := 0
  τ := τ
  kap := kap
  pnt k d σ n := (k, d, fun j => if k = 2 ∧ j ≠ 2 then σ j else τ 0, if k = 2 then n else τ 0)
  ch k j := k = 2 ∧ j ≠ 2
  ch_lt := by decide
  pnt_ch k d σ σ' n h := by
    congr 3; funext j; exact if_ctx_congr Iff.rfl (h j) fun _ => rfl
  pos w := w.1
  rep := id
  pos_pnt _ _ _ _ := rfl
  Γ := 1
  rep_card := by decide
  cell_rep _ _ := rfl
  sl w := w.2.2.1
  sl_pnt k j d σ n _ h := if_pos h
  cell k := k = 2
  tree_non k d σ n n' h := by simp [h]
  tree_ch k j h c := absurd c.1 h
  nn := id
  nv w := w.2.2.2
  cell_fresh k h := .inl fun _ _ _ => if_pos h
  hid ρ k := k = if ρ 2 then 0 else 1
  hid_tree ρ k h := by subst h; split_ifs <;> decide
  hid_ch ρ k j h c := by rw [c.1] at h; split_ifs at h <;> exact absurd h (by decide)
  d0 := (0, s0)
  n0 := τ 0
def provShares (ev : Zt → Φ) (s0 : Sa) (sec : Y) : Prov F Φ Y (Y × Sa) Bool Zt Zt (Y × Sa × Sa) (Y × Sa × Sa) 3 where
  dat k _ a b f := ![(b.1, b.2.1), (b.1 + sec, b.2.2), (f (ev a), s0)] k
  causal _ _ _ _ _ _ _ := rfl
  Ψ _ a := F ∙ ev a
  dat_meas k ρ a b f g h := by rw [h _ (Submodule.mem_span_singleton_self _)]
  Z _ a := a
  ev := ev
  Z_mem _ _ := Submodule.mem_span_singleton_self _
  S0 ρ _ y b := if ρ 2 then ![(0, s0), (b.1, b.2.2), (y, s0)] else ![(b.1, b.2.1), (0, s0), (y, s0)]
theorem oracleHyp_lay2 [Fintype Y] [Fintype Sa] [Fintype Zt] (e) (τ : Y → Dig) (kap) (s0 : Sa) (ev : Zt → Φ) (sec : Y)
    (f : Φ →ₗ[F] Y) : OracleHyp (layShares e τ kap s0) (provShares ev s0 sec) f 0 0 (1 / Fintype.card Sa) := by
  have vw : ∀ ρ a b, view (layShares e τ kap s0) (provShares ev s0 sec) ρ a b f = (provShares (F := F) ev s0 sec).S0 ρ a (f (ev a))
      (if ρ 2 then (b.1 + sec, b.2) else b) := fun ρ a b => by
    funext k
    cases h : ρ 2 <;> fin_cases k <;> simp [view, layShares, provShares, h]
  refine ⟨fun G _ => ?_, fun G _ => (add_zero _).ge, fun ρ k a σ x w hk _ => ?_,
    fun _ _ _ _ _ _ _ _ ne e => absurd e ne⟩
  · rw [add_zero]
    refine mean_le fun v => mean_le fun a => le_of_eq ?_
    simp only [vw]
    split_ifs
    · unfold mean; congr 1
      exact Fintype.sum_equiv ((Equiv.addRight sec).prodCongr (Equiv.refl _)) _ _ fun _ => rfl
    · rfl
  · have key : ∀ (A : Y × Sa → Prop) (c : Sa), P (fun b : Y × Sa × Sa => A (b.1, b.2.2) ∧ b.2.1 = c) =
        1 / Fintype.card Sa * P (fun b : Y × Sa × Sa => A (b.1, b.2.2)) := fun A c => by
      have : Nonempty Sa := ⟨s0⟩
      have n : (Fintype.card Sa : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
      simp only [P_eq_sum, Fintype.sum_prod_type]
      rw [← mul_div_assoc, mul_sum]
      congr 2; funext y
      rw [sum_eq_single c (fun s _ h => by simp [h]) (by simp)]; simp [n]
    simp only [vw]
    cases h : ρ 2
    · obtain rfl : k = 1 := by simpa [layShares, h] using hk
      rw [← P_equiv ((Equiv.refl Y).prodCongr (Equiv.prodComm Sa Sa)),
        ← P_equiv ((Equiv.refl Y).prodCongr (Equiv.prodComm Sa Sa)) (fun b => _ = w)]
      refine le_trans (P_mono fun b y => ⟨?_, congrArg (·.2.1.2) y.2⟩)
        ((key (fun z => ![z, (0, s0), (f (ev a), s0)] = w) x.2.1.2).le.trans (le_of_eq ?_))
      · simp [provShares, h]
      · simpa [provShares, h] using y.1
    · obtain rfl : k = 0 := by simpa [layShares, h] using hk
      refine le_trans (P_mono fun b y => ⟨?_, congrArg (·.2.1.2) y.2⟩)
        ((key (fun z => ![(0, s0), (z.1 + sec, z.2), (f (ev a), s0)] = w) x.2.1.2).le.trans (le_of_eq ?_))
      · simp [provShares, h]
      · simpa [provShares, h] using y.1
/-- a one-call game on layShares is well formed, so zk_distance_abs applies -/
theorem wf2 {F Φ Y Dig Sa Zt : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
    [Fintype Y] [Fintype (Φ →ₗ[F] Y)] [Fintype Sa] [Fintype Zt] [Fintype Dig] (e) (τ : Y → Dig) (kap) (s0 : Sa) (ev : Zt → Φ) (sec : Y)
    (φ : Pf Y (Y × Sa) Dig Dig 3 → Φ) (out : Pf Y (Y × Sa) Dig Dig 3 → Y → Bool) :
    WF (F := F) (layShares e τ kap s0) 1 0 0 (1 / Fintype.card Sa)
      (Game.call (n := 0) (provShares ev s0 sec) fun π => .query (φ π) fun y => .done (out π y)) 1 fun _ => True :=
  ⟨fun f _ => oracleHyp_lay2 e τ kap s0 ev sec f, fun _ a => (finrank_span_le_card ({ev a} : Set Φ)).trans (by simp),
    fun _ => ⟨one_pos, fun _ => trivial⟩⟩
end shares

/-! ### the masked curve -/
namespace Curve
open CurveInstance (Y Dig Co Pt V τ kap)
variable (K : Type) [Field K] [Fintype K] (a b : ℕ)
/-- positions: a chain of a + 1 points, a cell, a chain of b + 1 points, a cell, 330 points for (Z, v), a cell -/
abbrev M := a + b + 335
/-- four words and a salt -/
abbrev Dat := (Fin 4 → K) × Dig K
/-- type, six data words, two slots -/
abbrev Wz := Fin (M a b) × Dat K × Dig K × Dig K
variable {K a b}
def c0 : Fin (M a b) := ⟨a + 1, by unfold M; omega⟩
def c1 : Fin (M a b) := ⟨a + b + 3, by unfold M; omega⟩
def c2 : Fin (M a b) := ⟨a + b + 334, by unfold M; omega⟩
def bot (k : Fin (M a b)) : Prop := k.1 = 0 ∨ k.1 = a + 2 ∨ k.1 = a + b + 4
def prv (k : Fin (M a b)) : Fin (M a b) := ⟨k.1 - 1, by have := k.2; omega⟩
def hid (k : Fin (M a b)) : Prop := k.1 ≤ a ∨ (a + 2 ≤ k.1 ∧ k.1 ≤ a + b + 2)
/-- both committed chains stay unopened -/
def lay (bits : Wz K a b → Fin 1312 → Bool) :
    Lay (Module.Dual K (V K)) (Y K) (Wz K a b) (Dat K) (Dig K) (Dig K) (Co K) (M a b) where
  e w := pev (V K) (pt K (bits w))
  o := 0
  τ := τ
  kap := kap
  pnt k d σ n := (k, d, if bot k then 0 else σ (prv k), if k = c0 then n else if k = c1 then σ c0 else if k = c2 then σ c1 else 0)
  ch k j := (¬ bot k ∧ j = prv k) ∨ (k = c1 ∧ j = c0) ∨ (k = c2 ∧ j = c1)
  ch_lt k j h := by
    simp only [bot, prv, c0, c1, c2, Fin.ext_iff, Fin.lt_def] at h ⊢; omega
  pnt_ch k d σ σ' n h := by
    congr 3
    · split_ifs with c
      · rfl
      · exact h _ (.inl ⟨c, rfl⟩)
    · split_ifs with c c' c''
      · rfl
      · exact h _ (.inr (.inl ⟨c', rfl⟩))
      · exact h _ (.inr (.inr ⟨c'', rfl⟩))
      · rfl
  pos w := w.1
  rep := id
  pos_pnt _ _ _ _ := rfl
  Γ := 1
  rep_card t := card_le_one.2 fun x hx y hy => (of_filter hx).trans (of_filter hy).symm
  cell_rep _ _ := rfl
  sl w _ := w.2.2.1
  cell k := k = c0 ∨ k = c1 ∨ k = c2
  sl_pnt k j d σ n h c := by
    rcases c with ⟨c, rfl⟩ | c | c
    · exact if_neg c
    · exact absurd (.inr (.inl c.1)) h
    · exact absurd (.inr (.inr c.1)) h
  tree_non k d σ n n' h := by rw [if_neg fun c => h (.inl c), if_neg fun c => h (.inl c)]
  tree_ch k j h c := by
    have := k.2
    simp only [bot, prv, c0, c1, c2, Fin.ext_iff, M] at h c this ⊢; omega
  nn := id
  nv w := w.2.2.2
  cell_fresh k h := by
    have n1 : (c1 : Fin (M a b)) ≠ c0 := by simp only [c0, c1, ne_eq, Fin.ext_iff]; omega
    have n2 : (c2 : Fin (M a b)) ≠ c0 := by simp only [c0, c2, ne_eq, Fin.ext_iff]; omega
    have n3 : (c2 : Fin (M a b)) ≠ c1 := by simp only [c1, c2, ne_eq, Fin.ext_iff]; omega
    rcases h with rfl | rfl | rfl
    · exact .inl fun _ _ _ => if_pos rfl
    · exact .inr ⟨fun _ => c0, fun _ => ⟨.inl rfl, fun _ _ => by simp [n1]⟩⟩
    · exact .inr ⟨fun _ => c1, fun _ => ⟨.inr (.inl rfl), fun _ _ => by simp [n2, n3]⟩⟩
  hid _ := hid
  hid_tree _ k h := by simp only [hid, c0, c1, c2, Fin.ext_iff] at h ⊢; omega
  hid_ch _ k j h c := by
    refine ⟨?_, fun k' c' => ?_⟩
    · simp only [hid, bot, prv, c0, c1, c2, Fin.ext_iff] at h c ⊢; omega
    · simp only [hid, bot, prv, c0, c1, c2, Fin.ext_iff] at h c c' ⊢; omega
  d0 := 0
  n0 := 0

variable {N : Type} [Fintype N] (nd : N ⊕ Unit → K) (hn : Function.Injective nd)
  (al : Co K → (univ : Finset K)) (be : Co K → K)
  (eW : (N → Pt K × Y K) × Pt K → ℕ → Fin 4 → K) (eP : Polynomial K → ℕ → Fin 4 → K) (eZ : Pt K × Y K → ℕ → Fin 4 → K)
def rows (θ : N → Pt K × Y K) (z0 : Pt K) := Rows1.std 8 nd hn univ (fun r => (θ r).1) (fun r => (θ r).2) fun _ => z0
def Zp (θ : N → Pt K × Y K) (ρ : Fin (M a b) → Co K) (z0 : Pt K) : Pt K := fun i => ((rows nd hn θ z0).γ i).eval (be (ρ c1))
theorem zmem (θ : N → Pt K × Y K) (ρ : Fin (M a b) → Co K) (z0) :
    pev (V K) (Zp nd hn be θ ρ z0) ∈ qry (V K) (rows nd hn θ z0).γ :=
  ⟨Polynomial.leval (be (ρ c1)), by ext p; exact (curve_eval ..).trans (by simp [val]; rfl)⟩
theorem zbij (hβ : ∀ c r, nd (.inl r) ≠ be c) (θ : N → Pt K × Y K) (ρ : Fin (M a b) → Co K) :
    Function.Bijective (Zp nd hn be θ ρ) := by
  have := mask_bij nd hn (fun r => (θ r).1) _ (hβ (ρ c1))
  convert this using 1
  funext z0 i
  simp only [Zp, rows, Rows1.std]
  congr!
/-- what is shown: the statement, and (Z, v) -/
def shown (x : Fin 4 → K) (z : Pt K × Y K) (k : Fin (M a b)) : Dat K :=
  if hid k then 0 else if k = c0 then (x, 0) else if a + b + 4 ≤ k.1 then (eZ z k, 0) else 0
/-- the prover of Proposition 3 on the rows θ: commit θ and the mask, then p, then send Z and f(Z) -/
def prov (x : Fin 4 → K) (θ : N → Pt K × Y K) :
    Prov K (Module.Dual K (V K)) (Y K) (Dat K) (Co K) (Pt K) (Pt K) (Dig K × Dig K) Unit (M a b) where
  dat k ρ z0 s f := if k.1 ≤ a then (eW (θ, z0) k, s.1) else if hid k then
      (eP ((rows nd hn θ z0).P1 (pol (V K) 0 f) (al (ρ c0))) k, s.2)
    else shown eZ x (Zp nd hn be θ ρ z0, f (pev (V K) (Zp nd hn be θ ρ z0))) k
  causal k ρ ρ' z0 s f h := by
    split_ifs with c c'
    · rfl
    · rw [h c0 (by simp only [hid, c0, Fin.lt_def] at c' ⊢; omega)]
    · unfold shown; split_ifs with _ c3
      · rfl
      · unfold Zp; rw [h c1 (by simp only [c1, Fin.lt_def]; omega)]
      · rfl
  Ψ _ z0 := qry (V K) (rows nd hn θ z0).γ
  dat_meas k ρ z0 s f g h := by
    have m : pev (V K) (Zp nd hn be θ ρ z0) ∈ qry (V K) (rows nd hn θ z0).γ := zmem nd hn be θ _ _
    have : (rows nd hn θ z0).P1 (pol (V K) 0 g) = (rows nd hn θ z0).P1 (pol (V K) 0 f) := by
      have k := (qry_agree_iff (V K) _ _ _).1 (agr_of (V K) h)
      funext c; simp only [Rows1.P1, pol, pm, map_add, k]
    rw [this, h _ m]
  Z := Zp nd hn be θ
  ev := pev (V K)
  Z_mem _ _ := zmem nd hn be θ _ _
  S0 _ z y _ := shown eZ x (z, y)
theorem mean_bij {α : Type} [Fintype α] (e : α → α) (h : Function.Bijective e) (ψ : α → ℝ) :
    (mean fun a => ψ (e a)) = mean ψ := by unfold mean; rw [h.sum_comp]
theorem half {α β : Type} [Fintype α] [Fintype β] [Nonempty β] (d : α) :
    P (fun p : α × β => p.1 = d) ≤ 1 / Fintype.card α := by
  have : Nonempty α := ⟨d⟩
  have n : (Fintype.card α : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  have n' : (Fintype.card β : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_ne_zero
  simp only [P_eq_sum, Fintype.sum_prod_type]
  rw [sum_eq_single d (fun s _ h => by simp [h]) (by simp)]
  simp only [if_true, sum_const, card_univ, nsmul_eq_mul, mul_one, Fintype.card_prod, Nat.cast_mul]
  exact le_of_eq (by field_simp)
/-- **(H4) with ζ = 0 and 256-bit salts**, for every f and all rows, when β avoids the rows' nodes -/
theorem h4 (hβ : ∀ c r, nd (.inl r) ≠ be c) (bits x θ f) : OracleHyp (lay (a := a) (b := b) bits)
    (prov nd hn al be eW eP eZ x θ) f 0 0 (1 / Fintype.card (Dig K)) := by
  have vw : ∀ ρ z0 s, view (lay (a := a) (b := b) bits) (prov nd hn al be eW eP eZ x θ) ρ z0 s f =
      shown eZ x (Zp nd hn be θ ρ z0, f (pev (V K) (Zp nd hn be θ ρ z0))) := fun ρ z0 s => by
    funext k
    by_cases c : hid k
    · simp [view, lay, shown, c]
    · have : ¬ k.1 ≤ a := fun e => c (.inl e)
      simp [view, lay, prov, c, this]
  refine ⟨fun G _ => ?_, fun G _ => ?_, fun ρ k z0 σ w v hk _ => ?_, fun _ _ _ _ _ _ _ _ ne e => absurd e ne⟩
  · simp only [vw, mean_const, add_zero]
    refine mean_le fun v => mean_le fun z => le_of_eq ?_
    exact (mean_const (α := Unit) _).symm
  · rw [add_zero]
    refine mean_le fun v => le_of_eq ?_
    exact mean_bij _ (zbij nd hn be hβ θ _) (G v)
  · simp only [vw]
    by_cases c : shown eZ x (Zp nd hn be θ ρ z0, f (pev (V K) (Zp nd hn be θ ρ z0))) = v
    swap
    · simp [c, P]
    simp only [c, true_and, P_true, mul_one]
    have hk' : hid k := hk
    by_cases c' : k.1 ≤ a
    · refine le_trans (P_mono (B := fun s => s.1 = w.2.1.2) fun s e => ?_) ?_
      · rw [← e]; simp [lay, prov, c']
      · exact half _
    · refine le_trans (P_mono (B := fun s => s.2 = w.2.1.2) fun s e => ?_) ?_
      · rw [← e]; simp [lay, prov, c', hk']
      · rw [← P_equiv (Equiv.prodComm _ _)]; exact half _
omit [Field K] in
theorem bits_exist (hK : Fintype.card K = 2 ^ 128) (h : M a b ≤ 2 ^ 32) : Nonempty (Wz K a b ↪ (Fin 1312 → Bool)) :=
  Function.Embedding.nonempty_of_card_le (by
    simp only [Fintype.card_prod, Fintype.card_fun, Fintype.card_fin, hK, Fintype.card_bool, ← pow_mul, ← pow_add]
    rw [show 1312 = 32 + (128 * 4 + 128 * 2 + (128 * 2 + 128 * 2)) by norm_num, pow_add 2 32]
    exact Nat.mul_le_mul_right _ h)
/-- one request on the rows θ, then one query -/
def game (x : Fin 4 → K) (θ : N → Pt K × Y K) (φ : Pf (Y K) (Dat K) (Dig K) (Dig K) (M a b) → Module.Dual K (V K))
    (out : Pf (Y K) (Dat K) (Dig K) (Dig K) (M a b) → Y K → Bool) :=
  Game.call (n := 0) (prov (a := a) (b := b) nd hn al be eW eP eZ x θ) fun π => .query (φ π) fun y => .done (out π y)
theorem wf (hβ : ∀ c r, nd (.inl r) ≠ be c) (bits x θ φ out) : WF (lay (a := a) (b := b) bits) (2048 * Fintype.card N + 1) 0 0
    (1 / Fintype.card (Dig K)) (game nd hn al be eW eP eZ x θ φ out) 1 fun _ => True :=
  ⟨fun f _ => h4 nd hn al be eW eP eZ hβ bits x θ f, fun _ z0 => by
    show Module.finrank K (qry (V K) (rows nd hn θ z0).γ) ≤ _
    simpa [Gate1.std] using (rows nd hn θ z0).rank (D := 2048) (V K) fun p h => (MvPolynomial.mem_restrictTotalDegree _ _ _).1 h,
    fun _ => ⟨one_pos, fun _ => trivial⟩⟩
theorem same (x θ θ') (φ out) : Same (game (a := a) (b := b) nd hn al be eW eP eZ x θ φ out)
    (game nd hn al be eW eP eZ x θ' φ out) := .call rfl rfl fun _ => .query _ fun _ => .done _
/-- **The page's figure.** In this format, with 2^40 requests, the distance is at most T*/2^215. -/
theorem page_level (hK : Fintype.card K = 2 ^ 128) (bits : Wz K a b ↪ (Fin 1312 → Bool)) {q t n : ℕ} (hq : 1 ≤ q)
    (hn : n ≤ 2 ^ 40) (G : Game _ _ (Prov K _ (Y K) (Dat K) (Co K) (Pt K) (Pt K) (Dig K × Dig K) Unit (M a b)) _ n)
    (w : WF (lay bits) q 0 0 (1 / Fintype.card (Dig K)) G t fun _ => True)
    (p : ℝ) (p1 : simPr (lay bits) G id ≤ p) (p2 : p ≤ 1 - simPr (lay bits) G not) :
    |(mean fun f => mean (realD (lay bits) f G)) - p| ≤ (t + n * (q + M a b) : ℕ) / 2 ^ 215 := by
  have he : LinearIndependent K (lay (K := K) bits).e := linearIndependent_iff.2 fun l h =>
    ((sys_total_full (F := K) (σ := Fin 1312) (D := 2048) (by simp) _).comp bits bits.injective) l le_rfl h
  refine (zk_distance_abs (lay bits) he hq (by simp) (by positivity) le_rfl (fun d r => CurveInstance.eta d r)
    (fun d => CurveInstance.nonce d) G w p p1 p2).trans ?_
  have a' : (n : ℝ) ≤ 2 ^ 40 := by exact_mod_cast hn
  rw [show (lay bits).gam = 1 from rfl, CurveInstance.cardDig hK]
  generalize (t + n * (q + M a b) : ℕ) = T
  calc _ ≤ (2 ^ 40 : ℝ) * (0 + 0 + T * (1 / 2 ^ 256 + (1:ℕ) * (1 / 2 ^ 256))) := by gcongr
    _ = _ := by push_cast; ring
end Curve
end
end LowDegreeOracle.SimDistance
#print axioms LowDegreeOracle.SimDistance.zk_same
#print axioms LowDegreeOracle.SimDistance.leak_wf
#print axioms LowDegreeOracle.SimDistance.leak_far
#print axioms LowDegreeOracle.SimDistance.bare_far
#print axioms LowDegreeOracle.SimDistance.test_wf
#print axioms LowDegreeOracle.SimDistance.recompute
#print axioms LowDegreeOracle.SimDistance.grind_hyp
#print axioms LowDegreeOracle.SimDistance.wf2
#print axioms LowDegreeOracle.SimDistance.Curve.h4
#print axioms LowDegreeOracle.SimDistance.Curve.wf
#print axioms LowDegreeOracle.SimDistance.Curve.page_level
