import LowDegreePcd.ZeroKnowledgeOneSwitch
/-! Zero knowledge: real prover against simulator, one call, then queries only. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle.SimDistance
variable {F Φ Y : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y] [Module F Y]
  {W D Dig C : Type*} {Non Zt Ω1 Ω2 Ω0 : Type} {m : ℕ}

/-- the IOP prover on a fixed trace, and the IOP simulator -/
structure Prov (F Φ Y D C Zt Ω1 Ω2 Ω0 : Type*) [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
    [Module F Y] (m : ℕ) where
  /-- data hashed at position k: reads earlier coins only, and f on the prover's queries Ψ -/
  dat : Fin m → (Fin m → C) → Ω1 → Ω2 → (Φ →ₗ[F] Y) → D
  causal : ∀ k ρ ρ' a b f, (∀ j < k, ρ j = ρ' j) → dat k ρ a b f = dat k ρ' a b f
  Ψ : (Fin m → C) → Ω1 → Submodule F Φ
  dat_meas : ∀ k ρ a b f g, Agree (Ψ ρ a) f g → dat k ρ a b g = dat k ρ a b f
  Z : (Fin m → C) → Ω1 → Zt
  ev : Zt → Φ
  Z_mem : ∀ ρ a, ev (Z ρ a) ∈ Ψ ρ a
  S0 : (Fin m → C) → Zt → Y → Ω0 → Fin m → D

variable (L : Lay Φ Y W D Dig Non C m) (Q : Prov F Φ Y D C Zt Ω1 Ω2 Ω0 m)
def view (ρ : Fin m → C) (a : Ω1) (b : Ω2) (f : Φ →ₗ[F] Y) : Fin m → D :=
  fun k => if L.hid ρ k then L.d0 else Q.dat k ρ a b f
/-- the real prover's hash values, in its own order -/
def yR (non : Non) (a : Ω1) (b : Ω2) (f : Φ →ₗ[F] Y) : Fin m → Y :=
  fix fun y k => L.val f (L.pnt k (Q.dat k (L.rho y) a b f) (L.τ ∘ y) non)
def piR (non : Non) (a : Ω1) (b : Ω2) (f : Φ →ₗ[F] Y) : Pf Y D Dig Non m :=
  L.pf (view L Q (L.rho (yR L Q non a b f)) a b f) non (yR L Q non a b f)
def xH (v : Fin m → Y) (a : Ω1) (b : Ω2) (f : Φ →ₗ[F] Y) (k : Fin m) : W :=
  L.pnt k (Q.dat k (L.rho v) a b f) (L.τ ∘ v) L.n0

variable [Fintype Y] [Fintype (Φ →ₗ[F] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0]
/-- acceptance probability with the real prover; f is uniform on the coset of the table g|S -/
def Real (S : Submodule F Φ) (g : Φ →ₗ[F] Y) (A : Pf Y D Dig Non m → (Φ →ₗ[F] Y) → ℝ) : ℝ :=
  mean fun non => mean fun a => mean fun b => mean fun f => den S g f * A (piR L Q non a b f) f
/-- unrefused acceptance probability with the simulator (rank rule): draw v, the nonce, Z; query Z;
run S0; query the visible trees; program the cells -/
def Sim (S : Submodule F Φ) (g : Φ →ₗ[F] Y) (A : Pf Y D Dig Non m → (Φ →ₗ[F] Y) → ℝ) : ℝ :=
  E5 fun v non z s f => den S g f * (L.wC (S ⊔ F ∙ Q.ev z) (Q.S0 (L.rho v) z (f (Q.ev z)) s) v non f *
    A (L.pf (Q.S0 (L.rho v) z (f (Q.ev z)) s) non (L.yS (Q.S0 (L.rho v) z (f (Q.ev z)) s) v f)) f)
/-- the hypotheses on view, point and salts for the oracle f -/
structure OracleHyp (f : Φ →ₗ[F] Y) (ζ0 ζ1 η' : ℝ) : Prop where
  view : ∀ G : (Fin m → Y) → Ω1 → (Fin m → D) → ℝ, (∀ v a w, 0 ≤ G v a w ∧ G v a w ≤ 1) →
    (mean fun v => mean fun a => mean fun b => G v a (view L Q (L.rho v) a b f)) ≤
    (mean fun v => mean fun a => mean fun s =>
      G v a (Q.S0 (L.rho v) (Q.Z (L.rho v) a) (f (Q.ev (Q.Z (L.rho v) a))) s)) + ζ0
  point : ∀ G : (Fin m → Y) → Zt → ℝ, (∀ v z, 0 ≤ G v z ∧ G v z ≤ 1) →
    (mean fun v => mean fun a => G v (Q.Z (L.rho v) a)) ≤ (mean fun v => mean fun z => G v z) + ζ1
  salt : ∀ ρ k a σ x w, L.hid ρ k → (∀ j, ¬ L.ch k j) →
    P (fun b => SimDistance.view L Q ρ a b f = w ∧ L.pnt k (Q.dat k ρ a b f) σ L.n0 = x) ≤
      η' * P (fun b => SimDistance.view L Q ρ a b f = w)
  salt2 : ∀ ρ k k' a σ (r : (Fin m → D) × W), L.hid ρ k → L.hid ρ k' → k ≠ k' → L.rep k = L.rep k' → (∀ j, ¬ L.ch k j) →
    P (fun b => (SimDistance.view L Q ρ a b f, L.pnt k' (Q.dat k' ρ a b f) σ L.n0) = r ∧
      L.pnt k (Q.dat k ρ a b f) σ L.n0 = r.2) ≤
      η' * P (fun b => (SimDistance.view L Q ρ a b f, L.pnt k' (Q.dat k' ρ a b f) σ L.n0) = r)

lemma view_meas {ρ a b f g} (h : Agree (Q.Ψ ρ a) f g) : view L Q ρ a b g = view L Q ρ a b f := by
  funext k; unfold view; rw [Q.dat_meas k ρ a b f g h]
/-- a consistent run of the middle world IS the real run -/
lemma is_real {v non a b} {f : Φ →ₗ[F] Y}
    (hc : ∀ k, L.cell k → L.val f (L.xS (view L Q (L.rho v) a b f) v non f k) = v k)
    (hh : ∀ k, L.hid (L.rho v) k → L.val f (xH L Q v a b f k) = v k) :
    L.yS (view L Q (L.rho v) a b f) v f = yR L Q non a b f := by
  have c : Causal fun y k => L.val f (L.pnt k (Q.dat k (L.rho y) a b f) (L.τ ∘ y) non) := fun y y' k h => by
    beta_reduce
    rw [L.pnt_ch k _ (L.τ ∘ y) (L.τ ∘ y') _ fun j hj => congrArg L.τ (h j (L.ch_lt _ _ hj)),
      Q.causal k _ (L.rho y') _ _ _ fun j hj => by unfold Lay.rho; rw [h j hj]]
  refine c.uniq ?_ c.fix
  funext k
  rw [L.rho_yS, L.yS_eq]
  by_cases c1 : L.cell k
  · rw [if_pos (.inl c1), ← hc k c1]
    unfold Lay.xS; congr 2; unfold view; rw [if_neg fun x => L.hid_tree _ _ x c1]
  by_cases c2 : L.hid (L.rho v) k
  · rw [if_pos (.inr c2), ← hh k c2, L.tree_non _ _ _ _ L.n0 c1]
    congr 1
    exact L.pnt_ch _ _ _ _ _ fun j hj => by
      simp only [Function.comp]; rw [L.yS_eq, if_pos (.inr (L.hid_ch _ _ _ c2 hj).1)]
  · rw [if_neg (by simp [c1, c2]), L.tree_non _ _ _ _ L.n0 c1]
    unfold Lay.xS; congr 2; unfold view; rw [if_neg c2]

lemma span_dim [Module.Finite F Φ] (x : Fin m → Φ) {V : Submodule F Φ} (h : V ≤ Submodule.span F (Set.range x)) :
    Module.finrank F V ≤ m := (Submodule.finrank_mono h).trans ((finrank_range_le_card _).trans (by simp))

set_option maxHeartbeats 800000 in
/-- **Zero knowledge, one call.** After the call the adversary only queries: A(π, f) ∈ [0,1] reads f on the
adaptive span UK. T bounds all operations. -/
theorem switch [Module.Finite F Φ] [Fintype W] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
    (he : LinearIndependent F L.e) (S : Submodule F Φ) (g : Φ →ₗ[F] Y)
    (A : Pf Y D Dig Non m → (Φ →ₗ[F] Y) → ℝ) (hA : ∀ π f, 0 ≤ A π f ∧ A π f ≤ 1)
    (UK : Pf Y D Dig Non m → (Φ →ₗ[F] Y) → Submodule F Φ)
    (mK : ∀ π f f', Agree (S ⊔ UK π f) f f' → UK π f' = UK π f ∧ A π f' = A π f) (T : ℕ)
    (hT : ∀ ρ a π f, Module.finrank F (S ⊔ Q.Ψ ρ a : Submodule F Φ) + m + Module.finrank F (UK π f) ≤ T)
    {ζ0 ζ1 η η' : ℝ} (h0 : 0 ≤ η) (hle : η ≤ η')
    (hη : ∀ σ r, P (fun y => L.kap y = r ∧ L.τ y = σ) ≤ η * P (fun y => L.kap y = r))
    (hN : ∀ σ, P (fun n => L.nn n = σ) ≤ η) (h1 : ∀ f, Agree S g f → OracleHyp L Q f ζ0 ζ1 η') :
    Real L Q S g A ≤ Sim L Q S g A + ζ0 + ζ1 + T * (η + L.gam * η') := by
  have : Nonempty Non := ⟨L.n0⟩
  choose B B1 B2 using info (m := m) L.e he
  let w := fun v a b f => view L Q (L.rho v) a b f
  let SP := fun (v : Fin m → Y) a => S ⊔ Q.Ψ (L.rho v) a
  let π := fun v non a b f => L.pf (w v a b f) non (L.yS (w v a b f) v f)
  let c := fun v non a b f => den S g f * L.wC (SP v a) (w v a b f) v non f
  let S2 := fun v non a b f => SP v a ⊔ (L.visS (w v a b f) v f ⊔ L.cellS (w v a b f) v non f) ⊔ UK (π v non a b f) f
  let wH := fun v non a b f => pw (univ.filter (L.hid (L.rho v))) (S2 v non a b f)
    (fun k => L.e (xH L Q v a b f k)) (fun k => v k - L.o (xH L Q v a b f k)) f
  have c0 : ∀ v non a b f, 0 ≤ c v non a b f := fun _ _ _ _ _ => mul_nonneg (den_nonneg _ _ _) (pw_nonneg _ _ _ _ _)
  have d1 : (E5 fun (_ : Fin m → Y) (_ : Non) (_ : Ω1) (_ : Ω2) f => den S g f) = 1 := by
    simp only [E5, mean_const]; exact den_mean S g
  have dimV : ∀ v non a b f, Module.finrank F (L.visS (w v a b f) v f ⊔ L.cellS (w v a b f) v non f :
      Submodule F Φ) ≤ m := fun v non a b f =>
    span_dim (fun k => if L.cell k then L.e (L.xS (w v a b f) v non f k) else L.e (L.xS (w v a b f) v L.n0 f k))
      (sup_le (Submodule.span_mono fun _ ⟨k, x, _, y⟩ => ⟨k, by simp [x, y]⟩)
        (Submodule.span_mono fun _ ⟨k, x, y⟩ => ⟨k, by simp [x, y]⟩))
  -- (1) real ≤ middle world + refusal
  have s1 : Real L Q S g A ≤ E5 (fun v non a b f => c v non a b f * A (π v non a b f) f * wH v non a b f) +
      (1 - E5 fun v non a b f => c v non a b f * wH v non a b f) := by
    rw [← d1, ← E5_sub, ← E5_add, ← mean_const (α := Fin m → Y) (Real L Q S g A)]
    refine E5_first fun non a b f => ?_
    have k : ∀ v, L.wC (SP v a) (w v a b f) v non f * wH v non a b f = 0 ∨ (π v non a b f = piR L Q non a b f ∧
        L.wC (SP v a) (w v a b f) v non f * wH v non a b f = if ∀ k ∈ univ.filter L.cell ∪
          univ.filter (L.hid (L.rho (yR L Q non a b f))), v k = yR L Q non a b f k then (Fintype.card Y : ℝ) ^
          (univ.filter L.cell ∪ univ.filter (L.hid (L.rho (yR L Q non a b f)))).card else 0) := by
      intro v
      by_cases x1 : IndepMod (SP v a ⊔ L.visS (w v a b f) v f)
          (fun k : univ.filter L.cell => L.e (L.xS (w v a b f) v non f k)) ∧ ∀ k ∈ univ.filter L.cell,
          f (L.e (L.xS (w v a b f) v non f k)) = v k - L.o (L.xS (w v a b f) v non f k)
      swap
      · left; unfold Lay.wC pw; rw [if_neg x1, zero_mul]
      by_cases x2 : IndepMod (S2 v non a b f) (fun k : univ.filter (L.hid (L.rho v)) => L.e (xH L Q v a b f k)) ∧
          ∀ k ∈ univ.filter (L.hid (L.rho v)), f (L.e (xH L Q v a b f k)) = v k - L.o (xH L Q v a b f k)
      swap
      · left; simp only [wH]; unfold pw; rw [if_neg x2, mul_zero]
      have e : L.yS (w v a b f) v f = yR L Q non a b f := is_real L Q
        (fun k h => by unfold Lay.val; rw [x1.2 k (mem_filter.2 ⟨mem_univ _, h⟩)]; simp [w])
        (fun k h => by unfold Lay.val; rw [x2.2 k (mem_filter.2 ⟨mem_univ _, h⟩)]; simp)
      have r : L.rho (yR L Q non a b f) = L.rho v := by rw [← e, L.rho_yS]
      refine .inr ⟨by simp only [π, piR, r, e, w], ?_⟩
      simp only [wH]; unfold Lay.wC pw
      rw [if_pos x1, if_pos x2, r, if_pos, card_union_of_disjoint, pow_add]
      · exact disjoint_left.2 fun k p q => L.hid_tree _ _ (mem_filter.1 q).2 (mem_filter.1 p).2
      · intro k hk
        rw [← e, L.yS_eq, if_pos (by simpa using hk)]
    have u1 : (mean fun v => L.wC (SP v a) (w v a b f) v non f * wH v non a b f) ≤ 1 := by
      rw [← cyl (univ.filter L.cell ∪ univ.filter (L.hid (L.rho (yR L Q non a b f)))) (yR L Q non a b f)]
      refine mean_le fun v => (k v).elim (fun x => ?_) fun x => x.2.le
      rw [x]; split_ifs <;> positivity
    have e : (fun v => c v non a b f * A (π v non a b f) f * wH v non a b f + (den S g f - c v non a b f * wH v non a b f))
        = fun v => den S g f - den S g f * (1 - A (piR L Q non a b f) f) *
          (L.wC (SP v a) (w v a b f) v non f * wH v non a b f) := by
      funext v
      rcases k v with x | x
      · simp only [c]; linear_combination (den S g f * (A (π v non a b f) f - A (piR L Q non a b f) f)) * x
      · simp only [c, x.1]; ring
    rw [e, mean_sub, mean_cmul, mean_cmul, mean_const, mean_const]
    have := mul_le_mul_of_nonneg_left u1 (mul_nonneg (den_nonneg S g f) (sub_nonneg.2 (hA (piR L Q non a b f) f).2))
    linarith
  -- (2) programming Hid last
  have s2 : ∀ v non a b (A' : Pf Y D Dig Non m → (Φ →ₗ[F] Y) → ℝ),
      (∀ π f f', Agree (S ⊔ UK π f) f f' → A' π f' = A' π f) →
      (mean fun f => c v non a b f * A' (π v non a b f) f * wH v non a b f) = mean fun f =>
        if IndepMod (S2 v non a b f) (fun k : univ.filter (L.hid (L.rho v)) => L.e (xH L Q v a b f k))
        then c v non a b f * A' (π v non a b f) f else 0 := by
    intro v non a b A' hA'
    refine pw_mean _ (S2 v non a b) _ _ _ fun f f' x => ?_
    have x0 : Agree (SP v a) f f' := x.mono (le_sup_of_le_left le_sup_left)
    have x1 := x.mono (le_sup_of_le_left le_sup_right)
    have x2 : Agree (S ⊔ UK (π v non a b f) f) f f' := x.mono (sup_le_sup_right (le_sup_of_le_left le_sup_left) _)
    have ew : w v a b f' = w v a b f := view_meas L Q (x0.mono le_sup_right)
    obtain ⟨_, e1, _, e2, e3⟩ := L.same non (fun _ _ => rfl) (fun _ _ => rfl) (x1.mono le_sup_left)
    have ep : π v non a b f' = π v non a b f := by simp only [π, ew, e3]
    have ex : xH L Q v a b f' = xH L Q v a b f := by
      funext k; unfold xH; rw [Q.dat_meas _ _ _ _ f f' (x0.mono le_sup_right)]
    simp only [S2, c, ep, ew, e1, e2, ex, (mK _ f f' x2).1, hA' _ f f' x2, den_meas g (x0.mono le_sup_left),
      L.wC_eq _ non (fun _ _ => rfl) (fun _ _ => rfl) x1, and_self, implies_true]
  have s2a : E5 (fun v non a b f => c v non a b f * A (π v non a b f) f * wH v non a b f) ≤
      E5 fun v non a b f => c v non a b f * A (π v non a b f) f := E5_last fun v non a b => by
    refine (s2 v non a b A fun π f f' x => (mK π f f' x).2).le.trans (mean_le fun f => ?_)
    split_ifs
    · exact le_rfl
    · exact mul_nonneg (c0 _ _ _ _ _) (hA _ _).1
  have cm := fun v non a b => L.wC_mean (SP v a) (w v a b) (den S g) (fun f f' x =>
    ⟨view_meas L Q (x.mono le_sup_right), den_meas g (x.mono le_sup_left)⟩) v non
  have c1 : E5 c ≤ 1 := by
    rw [← d1]
    refine E5_last fun v non a b => (cm v non a b).le.trans (mean_le fun f => ?_)
    split_ifs
    · exact le_rfl
    · exact den_nonneg _ _ _
  -- (3) refusal at the cells
  have r1 := E5_union (fun (_ : Fin m → Y) (_ : Non) (_ : Ω1) (_ : Ω2) f => den S g f)
    (fun _ _ _ _ f => den_nonneg S g f) (fun v _ a b f => B (SP v a ⊔ L.visS (w v a b f) v f)) T
    (fun v non a b f => (B1 _).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by
      have := (Submodule.finrank_mono le_sup_left).trans (dimV v non a b f)
      have := hT (L.rho v) a (π v non a b f) f
      simp only [SP]; omega)))
    (fun x v non a b f => L.cell (L.pos x) ∧ L.xS (w v a b f) v non f (L.pos x) = x) η h0 (fun x => by
      have nn : ∀ (s : Finset W) f, 0 ≤ if x ∈ s then den S g f else 0 := fun s f => by
        split_ifs <;> simp [den_nonneg]
      by_cases k : L.cell (L.pos x)
      swap
      · exact E5_le fun _ _ _ _ _ => by simp only [k, false_and, if_false]; exact mul_nonneg h0 (nn _ _)
      rcases L.cell_fresh _ k with t | ⟨sel, hs⟩
      · refine E5_second fun v a b f => ?_
        rw [mean_cmul]
        refine le_trans (mean_le fun non => ?_) (cond_le (fun _ => ()) _ (fun _ => nn _ f) (fun _ _ _ => rfl)
          (fun n => L.nn n = L.nv x) η fun _ => by simpa [P_true] using hN _)
        by_cases y : L.cell (L.pos x) ∧ L.xS (w v a b f) v non f (L.pos x) = x
        · rw [if_pos y, if_pos (show L.nn non = L.nv x by rw [← y.2]; exact (t _ _ _).symm)]
        · rw [if_neg y]; split_ifs <;> simp [den_nonneg]
      · refine E5_first fun non a b f => ?_
        let γ := fun j v => if sel (w v a b f (L.pos x)) = j then
          (if x ∈ B (SP v a ⊔ L.visS (w v a b f) v f) then den S g f else 0) else 0
        have γ0 : ∀ j v, 0 ≤ γ j v := fun j v => by simp only [γ]; split_ifs <;> simp [den_nonneg]
        have each : ∀ j ∈ univ.filter L.cell, (mean fun v => if L.τ (v j) = L.nv x then γ j v else 0) ≤
            η * mean (γ j) := fun j hj => resample j L.kap (γ j) (γ0 j) (fun v y e => by
          have r : L.rho (Function.update v j y) = L.rho v := by
            funext i; unfold Lay.rho
            by_cases ij : i = j
            · subst ij; rw [Function.update_self, e]
            · rw [Function.update_of_ne ij]
          simp only [γ, SP, w, r]
          rw [L.visS_eq r (fun i x => by
            rw [Function.update_of_ne fun e : i = j => L.hid_tree _ _ x.1 (e ▸ (mem_filter.1 hj).2)])
            (fun _ _ => rfl)]) (fun y => L.τ y = L.nv x) η (hη _)
        refine le_trans (mean_le fun v => ?_) ((mean_sum _ _).le.trans ((sum_le_sum each).trans (le_of_eq ?_)))
        · have n0 : ∀ j ∈ univ.filter L.cell, 0 ≤ if L.τ (v j) = L.nv x then γ j v else 0 := fun j _ => by
            split_ifs <;> simp [γ0]
          by_cases y : L.cell (L.pos x) ∧ L.xS (w v a b f) v non f (L.pos x) = x
          · have e : L.τ (v (sel (w v a b f (L.pos x)))) = L.nv x := by
              refine Eq.trans ?_ (congrArg L.nv y.2)
              unfold Lay.xS; rw [(hs _).2, Function.comp, L.yS_eq, if_pos (.inl (hs _).1)]
            refine le_trans (le_of_eq ?_) (single_le_sum n0 (mem_filter.2 ⟨mem_univ _, (hs (w v a b f (L.pos x))).1⟩))
            rw [if_pos y, if_pos e]; simp only [γ, if_true]
          · rw [if_neg y]; exact sum_nonneg n0
        · rw [← mul_sum, ← mean_sum, mean_cmul]
          congr 2; funext v
          simp only [γ, sum_ite_eq, mem_filter, mem_univ, (hs _).1, and_self, if_true])
  have r1' : 1 - E5 c ≤ T * η := by
    rw [d1, mul_one] at r1
    rw [← d1, ← E5_sub]
    refine le_trans (E5_last fun v non a b => ?_) r1
    rw [mean_sub, cm v non a b, ← mean_sub]
    refine mean_le fun f => ?_
    by_cases y : ∃ x ∈ B (SP v a ⊔ L.visS (w v a b f) v f), L.cell (L.pos x) ∧ L.xS (w v a b f) v non f (L.pos x) = x
    · rw [if_pos y]; split_ifs <;> simp [den_nonneg]
    · rw [if_neg y, if_pos, sub_self]
      have ps : ∀ k ∈ univ.filter L.cell, L.pos (L.xS (w v a b f) v non f k) = k := fun k hk =>
        (L.pos_pnt _ _ _ _).trans (L.cell_rep k (mem_filter.1 hk).2)
      refine B2 _ _ _ (fun k hk k' hk' e => by rw [← ps k hk, e, ps k' hk']) fun k hk mm => y ⟨_, mm, ?_⟩
      rw [ps k hk]; exact ⟨(mem_filter.1 hk).2, rfl⟩
  -- (4) refusal at Hid
  have h0' := h0.trans hle
  have upd : ∀ v non a b f k j y, L.ch k j → ¬ L.cell j → L.rho (Function.update v j y) = L.rho v ∧
      (L.hid (L.rho v) k → S2 (Function.update v j y) non a b f = S2 v non a b f ∧
        c (Function.update v j y) non a b f = c v non a b f) := by
    intro v non a b f k j y j2 j1
    have h0' : ∀ i, L.cell i → Function.update v j y i = v i := fun i x =>
      Function.update_of_ne (fun e : i = j => j1 (e ▸ x)) _ _
    have r : L.rho (Function.update v j y) = L.rho v := by
      funext i; unfold Lay.rho; split_ifs with x
      · rw [h0' i x]
      · rfl
    refine ⟨r, fun hk => ?_⟩
    have h2 : ∀ i, L.cop (L.rho v) i → L.τ (Function.update v j y i) = L.τ (v i) := fun i ⟨_, k', p, q⟩ => by
      rw [Function.update_of_ne fun e : i = j => p ((L.hid_ch _ _ _ hk j2).2 k' (e ▸ q) ▸ hk)]
    obtain ⟨_, e1, _, e2, e3⟩ := L.same (w := w v a b f) (f := f) (f' := f) non h0' h2 (fun _ _ => rfl)
    have e4 := L.wC_eq (SP v a) (w := w v a b f) (f := f) (f' := f) non h0' h2 (fun _ _ => rfl)
    simp only [w, SP] at e1 e2 e3 e4
    simp only [S2, c, π, SP, w, r, e1, e2, e3, e4, and_self]
  -- a hidden point with a slot equals a target X that does not read the digest in that slot
  have slot : ∀ k j (I : Submodule F Φ → Prop) (Hp : (Fin m → C) → Prop)
      (X : (Fin m → Y) → Ω1 → Ω2 → (Φ →ₗ[F] Y) → W), L.ch k j → (∀ ρ, Hp ρ → L.hid ρ k) →
      (∀ v y a b f, Hp (L.rho v) → L.rho (Function.update v j y) = L.rho v → X (Function.update v j y) a b f = X v a b f) →
      (E5 fun v non a b f => if Hp (L.rho v) ∧ xH L Q v a b f k = X v a b f then
        (if I (S2 v non a b f) then c v non a b f else 0) else 0) ≤
      E5 fun v non a b f => η' * if I (S2 v non a b f) then c v non a b f else 0 := by
    intro k j I Hp X j2 hp hX
    by_cases j1 : L.cell j
    · refine E5_le fun v _ _ _ _ => ?_
      rw [if_neg fun y => L.hid_tree _ _ (L.hid_ch _ _ _ (hp _ y.1) j2).1 j1]
      refine mul_nonneg h0' ?_; split_ifs <;> simp [c0]
    refine E5_first fun non a b f => ?_
    rw [mean_cmul]
    refine le_trans (mean_le fun v => ?_) ((resample' j L.kap (fun v => if Hp (L.rho v) then
      (if I (S2 v non a b f) then c v non a b f else 0) else 0) (fun v => ?_) (fun v y => ?_)
      (fun v y => Hp (L.rho v) ∧ L.τ y = L.sl (X v a b f) j) (fun v y => ?_) η fun v r =>
        (P_mono fun y x => ⟨x.1, x.2.2⟩).trans (hη _ r)).trans (mul_le_mul hle (mean_le fun v => ?_)
        (mean_nonneg fun v => ?_) h0'))
    · by_cases y : Hp (L.rho v) ∧ xH L Q v a b f k = X v a b f
      · rw [if_pos y, if_pos y.1, if_pos (show Hp (L.rho v) ∧ L.τ (v j) = L.sl (X v a b f) j from ⟨y.1, by
          rw [← y.2]; unfold xH; rw [L.sl_pnt _ _ _ _ _ (L.hid_tree _ _ (hp _ y.1)) j2]; rfl⟩)]
      · rw [if_neg y]; split_ifs <;> simp [c0]
    · split_ifs <;> simp [c0]
    · obtain ⟨r, u⟩ := upd v non a b f k j y j2 j1
      simp only [r]
      exact if_ctx_congr Iff.rfl (fun hk => by rw [(u (hp _ hk)).1, (u (hp _ hk)).2]) fun _ => rfl
    · have r := (upd v non a b f k j y j2 j1).1
      funext z; rw [r]
      exact propext (and_congr_right fun hk => by rw [hX v y a b f hk r])
    · split_ifs <;> simp [c0]
    · split_ifs <;> simp [c0]
  have leaf : ∀ (I : Submodule F Φ → Prop) (Hp : (Fin m → C) → Prop)
      (E : (Fin m → Y) → Ω1 → Ω2 → (Φ →ₗ[F] Y) → Prop),
      (∀ v a f (γ : (Fin m → D) → ℝ), (∀ x, 0 ≤ γ x) → Hp (L.rho v) → Agree S g f →
        (mean fun b => if E v a b f then γ (w v a b f) else 0) ≤ η' * mean fun b => γ (w v a b f)) →
      (E5 fun v non a b f => if Hp (L.rho v) ∧ E v a b f then
        (if I (S2 v non a b f) then c v non a b f else 0) else 0) ≤
      E5 fun v non a b f => η' * if I (S2 v non a b f) then c v non a b f else 0 := by
    intro I Hp E h
    refine E5_fourth fun v non a f => ?_
    by_cases y : Hp (L.rho v) ∧ Agree S g f
    · rw [mean_cmul]
      simp only [y.1, true_and]
      exact h v a f (fun ww => if I (SP v a ⊔ (L.visS ww v f ⊔ L.cellS ww v non f) ⊔ UK (L.pf ww non (L.yS ww v f)) f)
        then den S g f * L.wC (SP v a) ww v non f else 0) (fun _ => by
          split_ifs
          · exact mul_nonneg (den_nonneg _ _ _) (pw_nonneg _ _ _ _ _)
          · exact le_rfl) y.1 y.2
    · refine mean_le fun b => le_trans (le_of_eq ?_) (mul_nonneg h0' (by split_ifs <;> simp [c0]))
      by_cases y1 : Hp (L.rho v)
      · have : den S g f = 0 := if_neg fun z => y ⟨y1, z⟩
        simp [c, this]
      · simp [y1]
  let B3 : Submodule F Φ → Finset (W × Fin m) := fun U =>
    (B U).biUnion fun x => (univ.filter fun k => L.rep k = L.pos x).image fun k => (x, k)
  have r2 := E5_union c c0 (fun v non a b f => B3 (S2 v non a b f)) (T * L.Γ)
    (fun v non a b f => card_biUnion_le.trans ((sum_le_card_nsmul _ _ L.Γ fun x _ =>
      card_image_le.trans (L.rep_card _)).trans (Nat.mul_le_mul_right _
      ((B1 _).trans ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (by
      have := Submodule.finrank_add_le_finrank_add_finrank (SP v a)
        (L.visS (w v a b f) v f ⊔ L.cellS (w v a b f) v non f)
      have := dimV v non a b f
      have := hT (L.rho v) a (π v non a b f) f
      simp only [SP] at *; omega))))))
    (fun x v non a b f => L.hid (L.rho v) x.2 ∧ xH L Q v a b f x.2 = x.1) η' h0' (fun x => by
      by_cases k : ∃ j, L.ch x.2 j
      · obtain ⟨j, j2⟩ := k
        convert slot x.2 j (fun U => x ∈ B3 U) (fun ρ => L.hid ρ x.2) (fun _ _ _ _ => x.1) j2 (fun _ h => h)
          fun _ _ _ _ _ _ _ => rfl
      · convert leaf (fun U => x ∈ B3 U) (fun ρ => L.hid ρ x.2) (fun v a b f => xH L Q v a b f x.2 = x.1)
          fun v a f γ g0 y1 y2 => cond_le (fun b => w v a b f) (fun b => γ (w v a b f)) (fun _ => g0 _)
            (fun b b' e => congrArg γ e) (fun b => xH L Q v a b f x.2 = x.1) η'
            fun r => (h1 f y2).salt (L.rho v) x.2 a (L.τ ∘ v) x.1 r y1 fun j hj => k ⟨j, hj⟩)
  let B4 : Finset (Fin m × Fin m) :=
    univ.biUnion fun k => ((univ.filter fun k' => L.rep k' = L.rep k).erase k).image fun k' => (k, k')
  have r3 := E5_union c c0 (fun _ _ _ _ _ => B4) (T * (L.Γ - 1))
    (fun v non a b f => card_biUnion_le.trans ((sum_le_card_nsmul _ _ (L.Γ - 1) fun k _ => card_image_le.trans (by
      rw [card_erase_of_mem (by simp)]; exact Nat.sub_le_sub_right (L.rep_card _) 1)).trans (Nat.mul_le_mul_right _ (by
        have := hT (L.rho v) a (π v non a b f) f
        simp; omega))))
    (fun x v non a b f => ((L.hid (L.rho v) x.1 ∧ L.hid (L.rho v) x.2) ∧ x.1 ≠ x.2 ∧ L.rep x.1 = L.rep x.2) ∧
      xH L Q v a b f x.1 = xH L Q v a b f x.2) η' h0' (fun x => by
      by_cases k : ∃ j, L.ch x.1 j
      · obtain ⟨j, j2⟩ := k
        convert slot x.1 j (fun _ => x ∈ B4) (fun ρ => (L.hid ρ x.1 ∧ L.hid ρ x.2) ∧ x.1 ≠ x.2 ∧ L.rep x.1 = L.rep x.2)
          (fun v a b f => xH L Q v a b f x.2) j2 (fun _ h => h.1.1) fun v y a b f h r => by
            unfold xH; rw [r]
            exact L.pnt_ch _ _ _ _ _ fun i hi => congrArg L.τ (Function.update_of_ne
              (fun e : i = j => h.2.1 ((L.hid_ch _ _ _ h.1.1 j2).2 _ (e ▸ hi)).symm) _ _)
      · convert leaf (fun _ => x ∈ B4) (fun ρ => (L.hid ρ x.1 ∧ L.hid ρ x.2) ∧ x.1 ≠ x.2 ∧ L.rep x.1 = L.rep x.2)
          (fun v a b f => xH L Q v a b f x.1 = xH L Q v a b f x.2)
          fun v a f γ g0 y1 y2 => cond_le (fun b => (w v a b f, xH L Q v a b f x.2)) (fun b => γ (w v a b f))
            (fun _ => g0 _) (fun b b' e => congrArg γ (Prod.mk.inj e).1)
            (fun b => xH L Q v a b f x.1 = xH L Q v a b f x.2) η' fun r => le_trans (P_mono fun b z =>
              ⟨z.1, z.2.trans (congrArg Prod.snd z.1)⟩) ((h1 f y2).salt2 (L.rho v) x.1 x.2 a (L.τ ∘ v) r y1.1.1 y1.1.2 y1.2.1 y1.2.2
                fun j hj => k ⟨j, hj⟩))
  have r2' : E5 c - (E5 fun v non a b f => c v non a b f * wH v non a b f) ≤ T * (L.gam * η') := by
    have gm : ((T * L.Γ : ℕ) : ℝ) + (T * (L.Γ - 1) : ℕ) ≤ T * L.gam := by
      norm_cast; rw [← mul_add]; refine Nat.mul_le_mul_left _ ?_
      unfold Lay.gam; split_ifs <;> omega
    refine le_trans ?_ ((add_le_add (r2.trans (mul_le_of_le_one_right (by positivity) c1))
      (r3.trans (mul_le_of_le_one_right (by positivity) c1))).trans (by
        rw [← add_mul, ← mul_assoc]; exact mul_le_mul_of_nonneg_right gm h0'))
    rw [← E5_sub, ← E5_add]
    refine E5_last fun v non a b => ?_
    have := s2 v non a b (fun _ _ => 1) fun _ _ _ _ => rfl
    simp only [mul_one] at this
    rw [mean_sub, this, ← mean_sub]
    refine mean_le fun f => ?_
    have cc := c0 v non a b f
    split_ifs with y0 y1 y2 y2 y1 y2 y2 <;> try linarith
    refine absurd (B2 _ (univ.filter (L.hid (L.rho v))) (xH L Q v a b f) (fun k hk k' hk' e => by_contra fun ne => ?_) fun k hk mm => y1 ⟨(_, k),
      mem_biUnion.2 ⟨_, mm, mem_image.2 ⟨k, mem_filter.2 ⟨mem_univ _, (L.pos_pnt _ _ _ _).symm⟩, rfl⟩⟩,
      (mem_filter.1 hk).2, rfl⟩) y0
    have er : L.rep k = L.rep k' := (L.pos_pnt _ _ _ _).symm.trans ((congrArg L.pos e).trans (L.pos_pnt _ _ _ _))
    exact y2 ⟨(k, k'), mem_biUnion.2 ⟨k, mem_univ _, mem_image.2 ⟨k', mem_erase.2 ⟨Ne.symm ne,
      mem_filter.2 ⟨mem_univ _, er.symm⟩⟩, rfl⟩⟩, ⟨⟨(mem_filter.1 hk).2, (mem_filter.1 hk').2⟩, ne, er⟩, e⟩
  -- (5) swap the view, delete the prover's queries, make Z uniform
  let tl := fun (S' : Submodule F Φ) (ww : Fin m → D) v non f => L.wC S' ww v non f * A (L.pf ww non (L.yS ww v f)) f
  have tl0 : ∀ S' ww v non f, 0 ≤ tl S' ww v non f := fun _ _ _ _ _ => mul_nonneg (pw_nonneg _ _ _ _ _) (hA _ _).1
  have tl1 : ∀ (S0 S' : Submodule F Φ) g0 (ww : (Φ →ₗ[F] Y) → Fin m → D) v non, S0 ≤ S' →
      (∀ f f', Agree S' f f' → ww f' = ww f) → 0 ≤ (mean fun f => den S0 g0 f * tl S' (ww f) v non f) ∧
      (mean fun f => den S0 g0 f * tl S' (ww f) v non f) ≤ 1 := by
    intro S0 S' g0 ww v non le hw
    refine ⟨mean_nonneg fun f => mul_nonneg (den_nonneg _ _ _) (tl0 _ _ _ _ _), ?_⟩
    rw [← den_mean S0 g0]
    refine le_trans (mean_le fun f => mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_right (pw_nonneg _ _ _ _ _) (hA _ _).2) (den_nonneg _ _ _))
      ((L.wC_mean S' ww (den S0 g0) (fun f f' x => ⟨hw f f' x, den_meas g0 (x.mono le)⟩) v non).le.trans
        (mean_le fun f => ?_))
    split_ifs <;> simp [den_nonneg]
  have m01 : ∀ {α : Type} [Fintype α] [Nonempty α] (ψ : α → ℝ), (∀ x, 0 ≤ ψ x ∧ ψ x ≤ 1) → 0 ≤ mean ψ ∧ mean ψ ≤ 1 :=
    fun ψ h => ⟨mean_nonneg fun x => (h x).1, (mean_le fun x => (h x).2).trans (mean_const 1).le⟩
  let G := fun f0 v a ww => mean fun non => mean fun f' => den (SP v a) f0 f' * tl (SP v a) ww v non f'
  have shape : ∀ {β : Type} [Fintype β] (ww : (Fin m → Y) → Ω1 → β → (Φ →ₗ[F] Y) → Fin m → D),
      (∀ v a b f f', Agree (SP v a) f f' → ww v a b f' = ww v a b f) →
      (E5 fun v non a b f => den S g f * tl (SP v a) (ww v a b f) v non f) =
      mean fun f => den S g f * mean fun v => mean fun a => mean fun b => G f v a (ww v a b f) := by
    intro β _ ww hw
    simp only [← mean_cmul]
    rw [rot4]; unfold E5; congr 1; funext v
    simp only [G, ← mean_cmul]
    refine Eq.trans ?_ (rot4 _)
    congr 1; funext non; congr 1; funext a; congr 1; funext b
    rw [tower (SP v a) (fun f0 f => den S g f0 * tl (SP v a) (ww v a b f0) v non f) fun f f' x => by
      simp only [hw v a b f f' x, den_meas g (x.mono le_sup_left)]]
    simp only [mul_left_comm]
  let sv := fun v z s (f : Φ →ₗ[F] Y) => Q.S0 (L.rho v) z (f (Q.ev z)) s
  have s5 : (E5 fun v non a b f => c v non a b f * A (π v non a b f) f) ≤
      (E5 fun v non a s f => den S g f * tl (SP v a) (sv v (Q.Z (L.rho v) a) s f) v non f) + ζ0 := by
    simp only [c, mul_assoc]
    rw [shape w fun v a b f f' x => view_meas L Q (x.mono le_sup_right),
      shape (fun v a s f => sv v (Q.Z (L.rho v) a) s f) fun v a s f f' x => by
        simp only [sv, x _ (Submodule.mem_sup_right (Q.Z_mem _ _))],
      ← mul_one ζ0, ← den_mean S g, ← mean_cmul, ← mean_add]
    refine mean_le fun f => ?_
    by_cases y : Agree S g f
    · rw [mul_comm ζ0, ← mul_add]
      exact mul_le_mul_of_nonneg_left ((h1 f y).view (G f) fun v a ww => m01 _ fun non =>
        tl1 _ _ f (fun _ => ww) v non le_rfl fun _ _ _ => rfl) (den_nonneg _ _ _)
    · simp [den, y]
  have s6 : (E5 fun v non a s f => den S g f * tl (SP v a) (sv v (Q.Z (L.rho v) a) s f) v non f) ≤
      Sim L Q S g A + ζ1 := by
    have := (h1 g fun _ _ => rfl).point (fun v z => mean fun non => mean fun s => mean fun f =>
      den S g f * tl (S ⊔ F ∙ Q.ev z) (sv v z s f) v non f) fun v z => m01 _ fun non => m01 _ fun s =>
        tl1 _ _ g _ v non le_sup_left fun f f' x => by
          simp only [sv, x _ (Submodule.mem_sup_right (Submodule.mem_span_singleton_self _))]
    refine le_trans (mean_le fun v => ?_) (this.trans (le_of_eq ?_))
    · rw [mean_comm]
      refine mean_le fun a => mean_le fun non => mean_le fun s => mean_le fun f =>
        mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (pw_anti _ (sup_le_sup_right (sup_le_sup_left
          ((Submodule.span_singleton_le_iff_mem _ _).2 (Q.Z_mem _ _)) _) _) _ _ _) (hA _ _).1) (den_nonneg _ _ _)
    · unfold Sim E5; congr 2; funext v; rw [mean_comm]
  linarith
end LowDegreeOracle.SimDistance
#print axioms LowDegreeOracle.SimDistance.switch
