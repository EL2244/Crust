import LowDegreePcd.RealVersusSimulator
/-! Zero knowledge: N adaptive calls, simulated first to last. -/
open Finset Classical
noncomputable section
namespace LowDegreeOracle.SimDistance
variable {F Φ Y W D Dig C Non Zt Ω1 Ω2 Ω0 : Type} [Field F] [AddCommGroup Φ] [Module F Φ] [AddCommGroup Y]
  [Module F Y] {m : ℕ}

/-- a distinguisher with at most n calls; a call names the IOP prover on its (C, x, θ) -/
inductive Game (Φ Y Pr Pf : Type) : ℕ → Type
  | done {n} (b : Bool) : Game Φ Y Pr Pf n
  | query {n} (φ : Φ) (k : Y → Game Φ Y Pr Pf n) : Game Φ Y Pr Pf n
  | call {n} (Q : Pr) (k : Pf → Game Φ Y Pr Pf n) : Game Φ Y Pr Pf (n+1)

variable (L : Lay Φ Y W D Dig Non C m)
local notation "Gm" => Game Φ Y (Prov F Φ Y D C Zt Ω1 Ω2 Ω0 m) (Pf Y D Dig Non m)

/-- real world with the provers' coins on a tape -/
def realD (f : Φ →ₗ[F] Y) : {n : ℕ} → Gm n → (Fin n → Non × Ω1 × Ω2) → ℝ
  | _, .done b, _ => if b then 1 else 0
  | _, .query φ k, t => realD f (k (f φ)) t
  | _, .call Q k, t => realD f (k (piR L Q (t 0).1 (t 0).2.1 (t 0).2.2 f)) (Fin.tail t)
def provS (Q : Prov F Φ Y D C Zt Ω1 Ω2 Ω0 m) (non : Non) (a : Ω1) (b : Ω2) (f : Φ →ₗ[F] Y) : Submodule F Φ :=
  Q.Ψ (L.rho (yR L Q non a b f)) a ⊔ Submodule.span F (Set.range fun k =>
    L.e (L.pnt k (Q.dat k (L.rho (yR L Q non a b f)) a b f) (L.τ ∘ yR L Q non a b f) non))
def spanD (f : Φ →ₗ[F] Y) : {n : ℕ} → Gm n → (Fin n → Non × Ω1 × Ω2) → Submodule F Φ
  | _, .done _, _ => ⊥
  | _, .query φ k, t => F ∙ φ ⊔ spanD f (k (f φ)) t
  | _, .call Q k, t => provS L Q (t 0).1 (t 0).2.1 (t 0).2.2 f ⊔
      spanD f (k (piR L Q (t 0).1 (t 0).2.1 (t 0).2.2 f)) (Fin.tail t)

variable [Fintype Y] [Fintype (Φ →ₗ[F] Y)] [Fintype Non] [Fintype Zt] [Fintype Ω1] [Fintype Ω2] [Fintype Ω0]
/-- simulated world: rank-rule weight of the unrefused run that answers from f, over the span S -/
def simV (f : Φ →ₗ[F] Y) : {n : ℕ} → Gm n → Submodule F Φ → ℝ
  | _, .done b, _ => if b then 1 else 0
  | _, .query φ k, S => simV f (k (f φ)) (S ⊔ F ∙ φ)
  | _, .call Q k, S => mean fun v => mean fun non => mean fun z => mean fun s =>
      L.wC (S ⊔ F ∙ Q.ev z) (Q.S0 (L.rho v) z (f (Q.ev z)) s) v non f *
      simV f (k (L.pf (Q.S0 (L.rho v) z (f (Q.ev z)) s) non (L.yS (Q.S0 (L.rho v) z (f (Q.ev z)) s) v f)))
        (S ⊔ F ∙ Q.ev z ⊔ (L.visS (Q.S0 (L.rho v) z (f (Q.ev z)) s) v f ⊔
          L.cellS (Q.S0 (L.rho v) z (f (Q.ev z)) s) v non f))
/-- at most t queries; each call meets OracleHyp for every oracle that fits the answers so far (θ was tested)
and a prover with at most q queries off its hash calls -/
def WF (q : ℕ) (ζ0 ζ1 η' : ℝ) : {n : ℕ} → Gm n → ℕ → ((Φ →ₗ[F] Y) → Prop) → Prop
  | _, .done _, _, _ => True
  | _, .query φ k, t, X => 0 < t ∧ ∀ y, WF q ζ0 ζ1 η' (k y) (t-1) fun f => X f ∧ f φ = y
  | _, .call Q k, t, X => (∀ f, X f → OracleHyp L Q f ζ0 ζ1 η') ∧ (∀ ρ a, Module.finrank F (Q.Ψ ρ a) ≤ q) ∧
      ∀ π, WF q ζ0 ζ1 η' (k π) t X

lemma prov_meas (Q : Prov F Φ Y D C Zt Ω1 Ω2 Ω0 m) {non a b} {f g : Φ →ₗ[F] Y} (h : Agree (provS L Q non a b f) f g) :
    piR L Q non a b g = piR L Q non a b f ∧ provS L Q non a b g = provS L Q non a b f := by
  have c : ∀ f : Φ →ₗ[F] Y, Causal fun y k => L.val f (L.pnt k (Q.dat k (L.rho y) a b f) (L.τ ∘ y) non) :=
    fun f y y' k h => by
      beta_reduce
      rw [L.pnt_ch k _ (L.τ ∘ y) (L.τ ∘ y') _ fun j hj => congrArg L.τ (h j (L.ch_lt _ _ hj)),
        Q.causal k _ (L.rho y') _ _ _ fun j hj => by unfold Lay.rho; rw [h j hj]]
  have d := fun k => Q.dat_meas k _ a b f g (h.mono le_sup_left)
  have e : yR L Q non a b g = yR L Q non a b f := (c g).uniq (c g).fix (funext fun k => by
    refine Eq.trans ?_ (congrFun (c f).fix k)
    simp only [d, Lay.val]
    rw [← h _ (Submodule.mem_sup_right (Submodule.subset_span ⟨k, rfl⟩))]; rfl)
  exact ⟨by unfold piR; rw [e, view_meas L Q (h.mono le_sup_left)], by unfold provS; simp only [e, d]⟩
lemma D_meas {n} (G : Gm n) : ∀ t (f g : Φ →ₗ[F] Y), Agree (spanD L f G t) f g →
    spanD L g G t = spanD L f G t ∧ realD L g G t = realD L f G t := by
  induction G with
  | done => exact fun _ _ _ _ => ⟨rfl, rfl⟩
  | query φ k ih =>
    intro t f g h
    simp only [spanD, realD, ← h _ (Submodule.mem_sup_left (Submodule.mem_span_singleton_self _)),
      ih _ t f g (h.mono le_sup_right), and_self]
  | call Q k ih =>
    intro t f g h
    simp only [spanD, realD, prov_meas L Q (h.mono le_sup_left), ih _ _ f g (h.mono le_sup_right), and_self]
lemma D01 {n} (G : Gm n) (f : Φ →ₗ[F] Y) : ∀ t, 0 ≤ realD L f G t ∧ realD L f G t ≤ 1 := by
  induction G with
  | done b => intro t; cases b <;> simp [realD]
  | query φ k ih => exact fun t => ih _ t
  | call Q k ih => exact fun t => ih _ _
lemma one_dim (φ : Φ) : Module.finrank F (F ∙ φ) ≤ 1 := (finrank_span_le_card _).trans (by simp)
lemma D_dim [Module.Finite F Φ] {q ζ0 ζ1 η'} {n} (G : Gm n) (f : Φ →ₗ[F] Y) : ∀ t X tp, WF L q ζ0 ζ1 η' G t X →
    Module.finrank F (spanD L f G tp) ≤ t + n * (q + m) := by
  induction G with
  | done => exact fun _ _ _ _ => (finrank_bot F Φ).le.trans (Nat.zero_le _)
  | query φ k ih =>
    intro t X tp h
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ?_
    have := ih _ _ _ tp (h.2 (f φ)); have := one_dim (F := F) φ; have := h.1
    omega
  | call Q k ih =>
    intro t X tp h
    refine (Submodule.finrank_add_le_finrank_add_finrank _ _).trans ((add_le_add
      ((Submodule.finrank_add_le_finrank_add_finrank _ _).trans (add_le_add (h.2.1 _ _) (span_dim _ le_rfl)))
      (ih _ _ _ _ (h.2.2 _))).trans (le_of_eq (by ring)))

/-- compare two continuations coset by coset, under an adaptive span U and a weight ψ -/
lemma cosetwise (U : (Φ →ₗ[F] Y) → Submodule F Φ) (ψ : (Φ →ₗ[F] Y) → ℝ) (a b : (Φ →ₗ[F] Y) → (Φ →ₗ[F] Y) → ℝ)
    (h : ∀ f g, Agree (U f) f g → U g = U f ∧ ψ g = ψ f ∧ a g = a f ∧ b g = b f) (p0 : ∀ f, 0 ≤ ψ f) (ε : ℝ)
    (le : ∀ f, ψ f ≠ 0 → (mean fun f' => den (U f) f f' * a f f') ≤ (mean fun f' => den (U f) f f' * b f f') + ε) :
    (mean fun f => ψ f * a f f) ≤ (mean fun f => ψ f * b f f) + ε * mean ψ := by
  have tw : ∀ a : (Φ →ₗ[F] Y) → (Φ →ₗ[F] Y) → ℝ, (∀ f g, Agree (U f) f g → a g = a f) →
      (mean fun f => ψ f * a f f) = mean fun f => ψ f * mean fun f' => den (U f) f f' * a f f' := by
    intro a ha
    simp only [← mean_cmul]
    rw [mean_comm]
    congr 1; funext f'
    have : (fun f => ψ f * (den (U f) f f' * a f f')) = fun f => ψ f' * a f' f' * den (U f') f' f := by
      funext f
      by_cases c : Agree (U f) f f'
      · rw [(h f f' c).1, (h f f' c).2.1, ha f f' c, den_symm]; ring
      · have : ¬ Agree (U f') f' f := fun x => c (by rw [(h f' f x).1]; exact x.symm)
        simp [den, c, this]
    rw [this, mean_cmul, den_mean, mul_one]
  rw [tw a fun f g x => (h f g x).2.2.1, tw b fun f g x => (h f g x).2.2.2, ← mean_cmul, ← mean_add]
  refine mean_le fun f => ?_
  by_cases c : ψ f = 0
  · simp [c]
  · rw [mul_comm ε, ← mul_add]; exact mul_le_mul_of_nonneg_left (le f c) (p0 f)

lemma mean_tape {α : Type} [Fintype α] {n} (ψ : α → (Fin n → α) → ℝ) :
    (mean fun t : Fin (n+1) → α => ψ (t 0) (Fin.tail t)) = mean fun t => mean fun a => ψ a t := by
  rw [mean_comm]; unfold mean
  rw [← sum_div, div_div, ← Fintype.sum_prod_type', ← Equiv.sum_comp (Fin.consEquiv fun _ => α)]
  simp [Fin.consEquiv, pow_succ]
lemma mean_prod {α β : Type} [Fintype α] [Fintype β] (ψ : α → β → ℝ) :
    (mean fun x : α × β => ψ x.1 x.2) = mean fun a => mean fun b => ψ a b := by
  unfold mean; rw [← sum_div, div_div, Fintype.sum_prod_type]; simp [mul_comm]

theorem hybrid [Module.Finite F Φ] [Fintype W] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
    (he : LinearIndependent F L.e) {q T : ℕ} (hq : 1 ≤ q) {ζ0 ζ1 η η' : ℝ} (z0 : 0 ≤ ζ0 + ζ1) (h0 : 0 ≤ η)
    (hle : η ≤ η') (hη : ∀ σ r, P (fun y => L.kap y = r ∧ L.τ y = σ) ≤ η * P (fun y => L.kap y = r))
    (hN : ∀ σ, P (fun n => L.nn n = σ) ≤ η) {n} (G : Gm n) : ∀ t X (S : Submodule F Φ) g, WF L q ζ0 ζ1 η' G t X →
    (∀ f, Agree S g f → X f) → Module.finrank F S + t + n * (q + m) ≤ T →
    (mean fun f => den S g f * mean (realD L f G)) ≤
      (mean fun f => den S g f * simV L f G S) + n * (ζ0 + ζ1 + T * (η + L.gam * η')) := by
  have : Nonempty Non := ⟨L.n0⟩
  have e0 : 0 ≤ ζ0 + ζ1 + T * (η + L.gam * η') := by have := h0.trans hle; positivity
  have dn : ∀ {S : Submodule F Φ} {g f : Φ →ₗ[F] Y}, den S g f ≠ 0 → Agree S g f := fun h => by
    by_contra c; exact h (if_neg c)
  induction G with
  | done b =>
    intro t X S g _ _ _
    refine le_add_of_le_of_nonneg (mean_le fun f => le_of_eq ?_) (by positivity)
    exact congrArg _ (mean_const _)
  | query φ k ih =>
    intro t X S g w x d
    have mem : φ ∈ S ⊔ F ∙ φ := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
    have := cosetwise (fun _ => S ⊔ F ∙ φ) (den S g) (fun f0 f => mean (realD L f (k (f0 φ))))
      (fun f0 f => simV L f (k (f0 φ)) (S ⊔ F ∙ φ)) (fun f f' y => by
        simp only [y _ mem, den_meas g (y.mono le_sup_left), and_self]) (den_nonneg S g) _
      fun f c => ih (f φ) _ _ _ f (w.2 _) (fun f' y => ⟨x f' fun u hu =>
        (dn c u hu).trans (y u (Submodule.mem_sup_left hu)), (y _ mem).symm⟩) (by
          have := Submodule.finrank_add_le_finrank_add_finrank S (F ∙ φ)
          have := one_dim (F := F) φ; have := w.1; omega)
    rw [den_mean, mul_one] at this
    exact this
  | @call n Q k ih =>
    intro t X S g w x d
    have a1 : (mean fun f => den S g f * mean (realD L f (.call Q k))) =
        mean fun tp => Real L Q S g fun π f => realD L f (k π) tp := by
      have : ∀ f, mean (realD L f (.call Q k)) = mean fun tp => mean fun non => mean fun a => mean fun b =>
          realD L f (k (piR L Q non a b f)) tp := fun f => by
        refine (mean_tape fun (c : Non × Ω1 × Ω2) tp => realD L f (k (piR L Q c.1 c.2.1 c.2.2 f)) tp).trans ?_
        congr 1; funext tp
        rw [mean_prod fun non (c : Ω1 × Ω2) => realD L f (k (piR L Q non c.1 c.2 f)) tp]
        congr 1; funext non
        exact mean_prod fun a b => realD L f (k (piR L Q non a b f)) tp
      simp only [this, ← mean_cmul]
      exact E5_rot _
    have a2 : (mean fun tp => Real L Q S g fun π f => realD L f (k π) tp) ≤
        (mean fun tp => Sim L Q S g fun π f => realD L f (k π) tp) + (ζ0 + ζ1 + T * (η + L.gam * η')) := by
      rw [← mean_const (α := Fin n → Non × Ω1 × Ω2) (ζ0 + ζ1 + T * (η + L.gam * η')), ← mean_add]
      refine mean_le fun tp => (switch L Q he S g _ (fun π f => D01 L _ f tp) (fun π f => spanD L f (k π) tp)
        (fun π f f' y => D_meas L _ tp f f' (y.mono le_sup_right)) T (fun ρ a π f => ?_) h0 hle hη hN
        fun f y => w.1 f (x f y)).trans (le_of_eq (by ring))
      have := Submodule.finrank_add_le_finrank_add_finrank S (Q.Ψ ρ a)
      have := w.2.1 ρ a
      have := D_dim L (k π) f _ _ tp (w.2.2 π)
      rw [add_mul, one_mul] at d
      omega
    have a3 : (mean fun tp => Sim L Q S g fun π f => realD L f (k π) tp) =
        Sim L Q S g fun π f => mean (realD L f (k π)) := by
      unfold Sim E5
      simp only [← mean_cmul]
      rw [mean_comm]; congr 1; funext v
      exact E5_rot _
    have a4 : Sim L Q S g (fun π f => mean (realD L f (k π))) ≤
        (mean fun f => den S g f * simV L f (.call Q k) S) + n * (ζ0 + ζ1 + T * (η + L.gam * η')) := by
      simp only [simV, ← mean_cmul]
      refine le_trans ?_ (add_le_add (E5_rot _).ge le_rfl)
      unfold Sim E5
      rw [← mean_const (α := Fin m → Y) (n * _), ← mean_add]; refine mean_le fun v => ?_
      rw [← mean_const (α := Non) (n * _), ← mean_add]; refine mean_le fun non => ?_
      rw [← mean_const (α := Zt) (n * _), ← mean_add]; refine mean_le fun z => ?_
      rw [← mean_const (α := Ω0) (n * _), ← mean_add]; refine mean_le fun s => ?_
      simp only [← mul_assoc]
      have mem : Q.ev z ∈ S ⊔ F ∙ Q.ev z := Submodule.mem_sup_right (Submodule.mem_span_singleton_self _)
      let ww := fun f : Φ →ₗ[F] Y => Q.S0 (L.rho v) z (f (Q.ev z)) s
      let U := fun f => S ⊔ F ∙ Q.ev z ⊔ (L.visS (ww f) v f ⊔ L.cellS (ww f) v non f)
      refine (cosetwise U (fun f => den S g f * L.wC (S ⊔ F ∙ Q.ev z) (ww f) v non f)
        (fun f0 f => mean (realD L f (k (L.pf (ww f0) non (L.yS (ww f0) v f0)))))
        (fun f0 f => simV L f (k (L.pf (ww f0) non (L.yS (ww f0) v f0))) (U f0)) (fun f f' y => ?_)
        (fun f => mul_nonneg (den_nonneg _ _ _) (pw_nonneg _ _ _ _ _)) _ fun f c =>
          ih _ t X _ f (w.2.2 _) (fun f' y => x f' fun u hu => (dn (left_ne_zero_of_mul c) u hu).trans
            (y u (Submodule.mem_sup_left (Submodule.mem_sup_left hu)))) ?_).trans
        (add_le_add le_rfl (mul_le_of_le_one_right (by positivity) ?_))
      · have ew : ww f' = ww f := by simp only [ww, y _ (Submodule.mem_sup_left mem)]
        have x1 := y.mono le_sup_right
        obtain ⟨_, e1, _, e2, e3⟩ := L.same non (fun _ _ => rfl) (fun _ _ => rfl) (x1.mono le_sup_left)
        simp only [U, ew, e1, e2, e3, den_meas g (y.mono (le_sup_of_le_left le_sup_left)),
          L.wC_eq _ non (fun _ _ => rfl) (fun _ _ => rfl) x1, and_self]
      · have := Submodule.finrank_add_le_finrank_add_finrank (S ⊔ F ∙ Q.ev z)
          (L.visS (ww f) v f ⊔ L.cellS (ww f) v non f)
        have := Submodule.finrank_add_le_finrank_add_finrank S (F ∙ Q.ev z)
        have := one_dim (F := F) (Q.ev z)
        have : Module.finrank F (L.visS (ww f) v f ⊔ L.cellS (ww f) v non f : Submodule F Φ) ≤ m :=
          span_dim (fun k => if L.cell k then L.e (L.xS (ww f) v non f k) else L.e (L.xS (ww f) v L.n0 f k))
            (sup_le (Submodule.span_mono fun _ ⟨k, x, _, y⟩ => ⟨k, by simp [x, y]⟩)
              (Submodule.span_mono fun _ ⟨k, x, y⟩ => ⟨k, by simp [x, y]⟩))
        rw [add_mul, one_mul] at d
        simp only [U]; omega
      · rw [← den_mean S g]
        refine (L.wC_mean _ ww (den S g) (fun f f' y => ⟨by simp only [ww, y _ mem],
          den_meas g (y.mono le_sup_left)⟩) v non).le.trans (mean_le fun f => ?_)
        split_ifs <;> simp [den_nonneg]
    push_cast
    linarith

/-- **Zero knowledge.** Pr[real = 1] ≤ Pr[simulated = 1, unrefused] + N (ζ0 + ζ1 + T* (η + γ η')), T* = t + N (q + m).
Applied to the flipped output too, this is the statistical distance. -/
theorem zk_distance [Module.Finite F Φ] [Fintype W] [Nonempty Zt] [Nonempty Ω1] [Nonempty Ω2] [Nonempty Ω0]
    (he : LinearIndependent F L.e) {q t N : ℕ} (hq : 1 ≤ q) {ζ0 ζ1 η η' : ℝ} (z0 : 0 ≤ ζ0 + ζ1) (h0 : 0 ≤ η)
    (hle : η ≤ η') (hη : ∀ σ r, P (fun y => L.kap y = r ∧ L.τ y = σ) ≤ η * P (fun y => L.kap y = r))
    (hN : ∀ σ, P (fun n => L.nn n = σ) ≤ η) (G : Gm N) (w : WF L q ζ0 ζ1 η' G t fun _ => True) :
    (mean fun f => mean (realD L f G)) ≤
      (mean fun f => simV L f G ⊥) + N * (ζ0 + ζ1 + (t + N * (q + m) : ℕ) * (η + L.gam * η')) := by
  have := hybrid L he hq z0 h0 hle hη hN G t _ ⊥ 0 w (fun _ _ => trivial) (T := t + N * (q + m))
    (by rw [finrank_bot]; omega)
  have c : RankRule.cos (⊥ : Submodule F Φ) (0 : Φ →ₗ[F] Y) = univ := by ext f; simp [RankRule.mem_cos, Agree]
  have d : ∀ f, den (⊥ : Submodule F Φ) (0 : Φ →ₗ[F] Y) f = 1 := fun f => by
    unfold den; rw [if_pos (by simp [Agree]), c, card_univ, div_self]; exact_mod_cast Fintype.card_ne_zero
  simpa only [d, one_mul] using this
end LowDegreeOracle.SimDistance
#print axioms LowDegreeOracle.SimDistance.zk_distance
