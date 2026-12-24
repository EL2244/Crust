import IncrementalProofs.BatchTight
/-! Tightness of Batch: the general step in its three cases, and the induction. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]
namespace Sys
variable {S : Sys K Cf Cq}

section
variable {V : Type} [AddCommGroup V] [Module K V] {Pre Z Z' : Type} [Fintype Pre] [Fintype Z] [Fintype Z']
/-- the fold of M over the prefix -/
def fld {Y : Type} (σ : Pre × Y ≃ Z) (wt : Pre → K) (M : Z → V) : Y → V :=
  fun y => ∑ J, wt J • M (σ (J, y))

theorem fold_fld {k : ℕ} (σ : Pre × S.R (k+1) ≃ Z) (wt : Pre → K) (M : Z → V) (κ : S.KC k) (c) :
    S.foldT κ c (fld σ wt M) =
      fld (S.shift σ) (fun J => wt J.1 * eqw c J.2) (fun z => M (S.phK σ κ z)) := by
  funext y
  have : ∀ J : Pre × Blk S.lam, S.phK σ κ (S.shift σ (J, y)) = σ (J.1, (S.kap k κ).symm (J.2, y)) :=
    fun J => by
      show σ (Prod.map id (S.kap k κ).symm (σ.symm (σ (J.1, (J.2, y))))) = _
      rw [σ.symm_apply_apply]; rfl
  simp only [foldT, slices, fld, ext, this, Fintype.sum_prod_type_right, smul_sum, smul_smul, mul_comm]

theorem phH_apply (σ : Pre × S.R (S.A+1) ≃ Z) (τ : Pre × S.R S.A ≃ Z') (h : S.HC) (p) :
    S.phH σ τ h (τ p) = σ (p.1, (S.hh h p.2, p.2)) := by
  show σ ((τ.symm (τ p)).1, (S.hh h (τ.symm (τ p)).2, (τ.symm (τ p)).2)) = _
  rw [τ.symm_apply_apply]

theorem ip_phH (σ : Pre × S.R (S.A+1) ≃ Z) (τ : Pre × S.R S.A ≃ Z') (h : S.HC) (wt : Pre → K)
    (W : S.R S.A → K) (M : Z → V) :
    ip (fun z => wt (τ.symm z).1 * W (τ.symm z).2) (fun z => M (S.phH σ τ h z)) =
      ip W (fun y => fld σ wt M (S.hh h y, y)) := by
  rw [ip_equiv τ (fun p => wt p.1 * W p.2)]
  simp only [ip, fld, phH_apply, Fintype.sum_prod_type_right, smul_sum, smul_smul, mul_comm]

theorem ip_back (σ : Pre × S.R (S.A+1) ≃ Z) (τ : Pre × S.R S.A ≃ Z') (h : S.HC)
    (W : Z' → K) (x : Z → V) :
    ip (fun z => if (σ.symm z).2.1 = S.hh h (σ.symm z).2.2
        then W (τ ((σ.symm z).1, (σ.symm z).2.2)) else 0) x = ip W (fun z => x (S.phH σ τ h z)) := by
  rw [ip_equiv σ (fun p => if p.2.1 = S.hh h p.2.2 then W (τ (p.1, p.2.2)) else 0)]
  unfold ip
  rw [← τ.sum_comp, Fintype.sum_prod_type, Fintype.sum_prod_type]
  refine sum_congr rfl fun J _ => ?_
  refine (Fintype.sum_prod_type_right (fun p : Blk S.lam × S.R S.A =>
    (if p.1 = S.hh h p.2 then W (τ (J, p.2)) else 0) • x (σ (J, p)))).trans ?_
  refine sum_congr rfl fun y _ => ?_
  simp [phH_apply]

theorem eqw_xor {a : ℕ} (u v : Fin a → Bool) :
    eqw (0 : Fin a → K) (fun i => xor (u i) (v i)) = if u = v then 1 else 0 := by
  have : (0 : Fin a → K) = bv fun _ => false := by funext i; simp [bv]
  rw [this, eqw_bv]; simp [funext_iff]

/-- the last LIN, i = r+1: eq(rho with 0^lam inserted, (id x kap_(r+1))(.)) -/
theorem ip_back' (σ : Pre × S.R (S.A+1) ≃ Z) (τ : Pre × S.R S.A ≃ Z') (h : S.HC)
    (W : Z' → K) (x : Z → V) :
    ip (fun z => (fun z => eqw 0 (σ.symm z).2.1 * W (τ ((σ.symm z).1, (σ.symm z).2.2)))
      (σ ((σ.symm z).1, (fun i => xor ((σ.symm z).2.1 i) (S.hh h (σ.symm z).2.2 i), (σ.symm z).2.2)))) x
      = ip W (fun z => x (S.phH σ τ h z)) := by
  rw [← ip_back]; congr 1; funext z
  have e := σ.symm_apply_apply
    ((σ.symm z).1, (fun i => xor ((σ.symm z).2.1 i) (S.hh h (σ.symm z).2.2 i), (σ.symm z).2.2))
  simp only []
  rw [e]
  simp only [eqw_xor]
  split_ifs <;> simp
end

theorem inner_far (H : S.Hyp) {j n t : ℕ} {sub : S.BatchT (j+1) n} (hs : BT sub)
    (ht : t + (j+1) ≤ S.l) : ∀ (s : ℕ) (Pre : Type) [Fintype Pre] σ τ Λ Λ' wt (c : Ch K S.dx S.lam t (n+1)) χ' c0 c1
    (x : S.R (n+1) → Cf × Cf) (ec : ℕ), S.A + s ≤ n → S.e0 + S.δ * s ≤ ec → ec ≤ S.e →
    Far (S.α _) χ' c0 c1 ec (fld σ wt fun z => S.Mrow j (x z)) →
    Dm S.ε (fun cl => ¬ PC.Holds cl x) (S.inner sub s Pre σ τ Λ Λ' wt c χ' c0 c1)
  | 0, Pre, _, σ, τ, Λ, Λ', wt, c, χ', c0, c1, x, ec, h1, h2, h3, hf => by
      have := c.le
      refine Dm.bind (fun o ho => ?_) (lastStep_far H (by omega) h2 hf)
      exact Dm.bind (fun o' ho' => dm_ret.2 fun e => ho' ((ip_back' σ τ o.1 (eqn n o'.1) x).symm.trans e))
        ((hs _ _ _ _ (fun z => x (S.phH σ τ o.1 z)) ht).2 fun g => ho
        ((ip_phH σ τ o.1 wt _ fun z => S.Mrow j (x z)).symm.trans g.2.2))
  | s+1, Pre, _, σ, τ, Λ, Λ', wt, c, χ', c0, c1, x, ec, h1, h2, h3, hf => by
      have := c.le
      rw [mul_add, mul_one] at h2
      refine Dm.bind (fun o ho => ?_)
        (stage_far H (e' := ec - S.δ) (by omega) (by omega) h3 (by omega) hf)
      unfold StQ at ho; rw [fold_fld] at ho
      refine Dm.bind (fun cl hcl => ?_) (inner_far H hs ht s _ _ _ _ _ _ _ _ _ _
        (fun z => x (S.phK σ o.1 z)) (ec - S.δ) (by omega) (by omega) (by omega) ho)
      exact Dm.bind (fun o' ho' e => ho' ((ip_equiv (S.phK σ o.1) _ x).symm.trans e))
        ((H.lin_t (H.adm_c (by omega) cl.φ cl.W) cl.z _).2 hcl)

theorem inner_ok (H : S.Hyp) {j n t : ℕ} {sub : S.BatchT (j+1) n} (hs : BT sub)
    (ht : t + (j+1) ≤ S.l) : ∀ (s : ℕ) (Pre : Type) [Fintype Pre] σ τ Λ Λ' wt (c : Ch K S.dx S.lam t (n+1)) χ' c0 c1
    (x : S.R (n+1) → Cf × Cf), S.A + s ≤ n → S.Valid (j+1) x →
    Meets (S.α _) χ' c0 c1 (fld σ wt fun z => S.Mrow j (x z)) →
    Ok S.ε (fun cl => PC.Holds cl x) (fun cl => ¬ PC.Holds cl x) (S.inner sub s Pre σ τ Λ Λ' wt c χ' c0 c1)
  | 0, Pre, _, σ, τ, Λ, Λ', wt, c, χ', c0, c1, x, h1, hv, hf => by
      have := c.le
      refine Ok.bind (fun o ho => ?_) (fun o ho => ?_) (lastStep_ok H (by omega) hf)
      · exact Ok.bind (fun o' ho' => ok_ret.2 ((ip_back' σ τ o.1 (eqn n o'.1) x).trans ho'))
          (fun o' ho' => dm_ret.2 fun e => ho' ((ip_back' σ τ o.1 (eqn n o'.1) x).symm.trans e))
          ((hs _ _ _ _ (fun z => x (S.phH σ τ o.1 z)) ht).1 ⟨fun z => hv _, (fun _ e => nomatch e),
            (ip_phH σ τ o.1 wt _ fun z => S.Mrow j (x z)).trans ho⟩)
      · exact Dm.bind (fun o' ho' => dm_ret.2 fun e => ho' ((ip_back' σ τ o.1 (eqn n o'.1) x).symm.trans e))
          ((hs _ _ _ _ (fun z => x (S.phH σ τ o.1 z)) ht).2 fun g => ho
          ((ip_phH σ τ o.1 wt _ fun z => S.Mrow j (x z)).symm.trans g.2.2))
  | s+1, Pre, _, σ, τ, Λ, Λ', wt, c, χ', c0, c1, x, h1, hv, hf => by
      have := c.le
      have tail : ∀ (κ : S.KC (S.A+s+1)) (cl : S.PC (n+1)), TightAt S.ε
          ((linR S.D (n+1) (fun p => mle cl.W (cl.φ.fx p)) cl.z).bind fun o' =>
            ret (⟨_, Λ _ (S.kapx _ κ), eqn (n+1) o'.1, o'.2⟩ : S.PC (n+1)))
          (PC.Holds cl fun z => x (S.phK σ κ z)) (fun cl => PC.Holds cl x) := fun κ cl =>
        (H.lin_t (H.adm_c (by omega) cl.φ cl.W) cl.z _).bind fun o' =>
          ⟨fun e => (ip_equiv (S.phK σ κ) _ x).trans e,
           fun ho' e => ho' ((ip_equiv (S.phK σ κ) _ x).symm.trans e)⟩
      refine Ok.bind (fun o ho => ?_) (fun o ho => ?_) (stage_ok H (by omega) (by omega) le_rfl hf)
      · unfold StP at ho; rw [fold_fld] at ho
        exact Ok.bind (fun cl => (tail o.1 cl).1) (fun cl => (tail o.1 cl).2)
          (inner_ok H hs ht s _ _ _ _ _ _ _ _ _ _ (fun z => x (S.phK σ o.1 z)) (by omega)
            (fun z => hv _) ho)
      · unfold StQ at ho; rw [fold_fld] at ho
        exact Dm.bind (fun cl => (tail o.1 cl).2) (inner_far H hs ht s _ _ _ _ _ _ _ _ _ _
          (fun z => x (S.phK σ o.1 z)) S.e (by omega)
          (le_trans (by gcongr; omega) H.he) le_rfl ho)

theorem lowerStep_tight {j n t : ℕ} {prev : S.BatchT j (n+1)} (hp : BT prev) (ht : t + (j+1) ≤ S.l)
    (c : Ch K S.dx S.lam t n) (Γ) (N : S.R n → S.Mv) :
    TightAt S.ε (S.lowerStep prev c Γ) (S.Good j (n+1) 0 Γ (S.plusT N)) (fun cl => Holds cl N) := by
  refine (hp _ _ _ _ (S.plusT N) (by omega)).bind fun o => ?_
  have := last_tight (ε := S.ε) (ip (eqn n o.1.2) N) (fun Z => ext (S.blk Z) o.1.1 = o.2)
    (fun Z => ((eqn n o.1.2, Z) : S.Cl n S.Mv)) (fun cl => Holds cl N) (fun _ => eq_comm)
  convert this using 2
  unfold Tr; rw [ip_succ]; congr! 1
  simp only [ip, ext, plusT, blk, smul_sum, Finset.sum_apply, Pi.smul_apply, Prod.ext_iff,
    Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, smul_smul]
  constructor <;> (rw [sum_comm]; simp only [mul_comm])

theorem last_tight' (H : S.Hyp) {n : ℕ} (hA : S.A < n) (hn : n ≤ S.l) (χ) (cl : S.PC n)
    (x : S.R n → Cf × Cf) : TightAt S.ε (S.last n χ cl)
      (cl.Holds x ∧ syn (S.α n) S.Del _ x = fun b => S.dd (χ b)) (S.Tr x) := by
  have lt := fun (μ : K) z => H.lin_t (H.adm_last hA hn cl.φ cl.W μ) z x
  exact ⟨fun h μ => (lt μ _).1 (by rw [ip_add, ip_smul, ip_syn, h.2, h.1]),
   fun h => dm_coin_of_bad _ (mix1 h (Nat.le_succ _) H.hε) fun μ hμ =>
    (lt μ _).2 (by rwa [ip_add, ip_smul, ip_syn])⟩

theorem syn_dd {n : ℕ} (N : S.R n → S.Mv) :
    syn (S.α n) S.Del _ (fun y => S.dd (N y)) = fun b => S.dd (syn (S.α n) S.Del _ N b) := by
  funext b
  simp [syn_apply, dd, Prod.ext_iff, Prod.fst_sum, Prod.snd_sum, Finset.sum_apply]

/-- third case and honest branch: after the step that runs the lower batch, if its claim fails on an M' within e of M, Far(e) -/
theorem lowerStep_far (H : S.Hyp) {n : ℕ} (hn : n ≤ S.l) {M M' : S.R n → S.Mv} (h : hd M' M ≤ S.e)
    (Φ c0 : S.Cl n S.Mv) (h0 : ¬ Holds c0 M') :
    Far (S.α n) (syn (S.α n) S.Del _ M') c0 Φ S.e M := by
  rintro ⟨g, ⟨g1, g2, -⟩, g3⟩
  have a := hd_tri g M M'
  rw [hd_comm M] at a
  have := H.e3 le_rfl
  have : g = M' := syn_Dist (H.hα n hn) S.Del _ _ g1 (a.trans ((add_le_add g3 h).trans (by omega)))
  exact h0 (this ▸ g2)

theorem general_tight (H : S.Hyp) {j r : ℕ} {prev : S.BatchT j (S.A+r+1+1)}
    {sub : S.BatchT (j+1) (S.A+r)} (hp : BT prev) (hs : BT sub) : BT (S.general r prev sub) := by
  intro t c Φ Γ x ht
  have hc := c.le
  have hn : S.A + r + 1 ≤ S.l := by omega
  have hf : ∀ M : S.R (S.A+r+1) → S.Mv,
      fld (Pre := Unit) (Equiv.punitProd _) (fun _ => (1:K)) M = M := fun M => by
    funext y; simp [fld]
  have hx : (fun y => S.dd (S.Mrow j (x y))) = x := funext fun y => dd_M H j _
  have far : ∀ χ c0, Far (S.α _) χ c0 Φ S.e (fun y => S.Mrow j (x y)) → Dm S.ε (fun o => ¬ S.Tr x o)
      ((S.inner sub r Unit _ _ (Lift.unit S _ _) (Lift.unit S _ _) (fun _ => 1) c χ c0 Φ).bind
        (S.last _ χ)) := fun χ c0 h =>
    Dm.bind (fun cl hcl => (last_tight' H (by omega) hn χ cl x).2 fun e => hcl e.1)
      (inner_far H hs ht r _ _ _ _ _ _ _ _ _ _ x S.e le_rfl (le_trans (by gcongr; omega) H.he) le_rfl
        (by rw [hf]; exact h))
  have dm : ∀ χ, ¬ (S.Good (j+1) _ Φ Γ x ∧ χ = syn (S.α _) S.Del _ fun y => S.Mrow j (x y)) →
      Dm S.ε (fun o => ¬ S.Tr x o) ((S.lowerStep prev c Γ).bind fun c0 =>
      (S.inner sub r Unit _ _ (Lift.unit S _ _) (Lift.unit S _ _) (fun _ => 1) c χ c0 Φ).bind
        (S.last _ χ)) := fun χ h => by
    by_cases ha : syn (S.α _) S.Del _ x = fun b => S.dd (χ b)
    swap
    · -- first case
      exact dm_bind_irrel H.ε0 _ fun c0 => dm_bind_irrel H.ε0 _ fun cl =>
        (last_tight' H (by omega) hn χ cl x).2 fun e => ha e.2
    by_cases hb : ∃ M', syn (S.α _) S.Del _ M' = χ ∧ Holds Φ M' ∧
      hd M' (fun y => S.Mrow j (x y)) ≤ S.e
    swap
    · -- second case
      exact dm_bind_irrel H.ε0 _ fun c0 => far χ c0 fun ⟨g, m, d⟩ => hb ⟨g, m.1, m.2.2, d⟩
    -- third case
    obtain ⟨M', rfl, h2, h3⟩ := hb
    have hM : (fun y => S.dd (M' y)) = x := by
      refine syn_Dist (H.hα _ hn) S.Del _ _ (by rw [syn_dd, ha]) (le_trans (hd_mono fun y hy => ?_)
        (h3.trans (by have := H.e3 le_rfl; omega)))
      rw [hy, dd_M H]
    refine Dm.bind (fun c0 h0 => far _ c0 (lowerStep_far H hn h3 Φ c0 h0))
      ((lowerStep_tight hp ht c Γ M').2 fun g => h ?_)
    obtain ⟨a, b, rfl⟩ := (star hM Γ).1 g
    exact ⟨⟨a, b, h2⟩, rfl⟩
  refine ⟨fun g => ⟨_, ?_, fun χ hχ => dm χ fun e => hχ e.2⟩, fun g χ => dm χ fun e => g e.1⟩
  refine Ok.bind (fun c0 h0 => ?_)
    (fun c0 h0 => far _ c0 (lowerStep_far H hn (by rw [hd_self]; omega) Φ c0 h0))
    ((lowerStep_tight hp ht c Γ _).1 ((star hx Γ).2 ⟨g.1, g.2.1, rfl⟩))
  exact Ok.bind (fun cl hcl => (last_tight' H (by omega) hn _ cl x).1 ⟨hcl, by rw [← syn_dd, hx]⟩)
    (fun cl hcl => (last_tight' H (by omega) hn _ cl x).2 fun e => hcl e.1)
    (inner_ok H hs ht r _ _ _ _ _ _ _ _ _ _ x le_rfl g.1 (by rw [hf]; exact ⟨rfl, h0, g.2.2⟩))

theorem upper_tight (H : S.Hyp) {j : ℕ} {prev : ∀ n, S.BatchT j n} (hp : ∀ n, BT (prev n)) :
    ∀ r, BT (S.upper prev r)
  | 0 => small_tight H (hp _)
  | r+1 => general_tight H (hp _) (upper_tight H hp r)

theorem BT_cast {j n n' : ℕ} (h : n = n') {b : S.BatchT j n} (hb : BT b) : BT (h ▸ b : S.BatchT j n') := by
  subst h; exact hb

/-- Batch is tight. -/
theorem batch_tight (H : S.Hyp) : ∀ j n, BT (S.batch j n)
  | 0, n => base_tight H n
  | j+1, n => by
      unfold batch; split_ifs with h
      · exact small_tight H (batch_tight H j _)
      · exact BT_cast _ (upper_tight H (batch_tight H j) _)

/-- the root Batch, its claim checked on (c,c') -/
noncomputable def root (S : Sys K Cf Cq) (j : ℕ) (Γ : Option (Th K S.lam j 0 × (Cf × Cf))) (x : Cf × Cf) :
    Frag Unit := (S.batch j 0 0 .nil 0 Γ).bind fun o => check (x = o.2) (ret ())

theorem root_tight (H : S.Hyp) {j : ℕ} (hj : j ≤ S.l) (Γ) (x : Cf × Cf) :
    TightAt S.ε (S.root j Γ x) (x.2 = S.F^[S.L ^ j] x.1 ∧ S.GamOk j 0 Γ fun _ => x) (fun _ => True) := by
  have := batch_tight H j 0 0 .nil 0 Γ (fun _ => x) (by omega)
  rw [good_zero] at this
  have e : S.Valid j (fun _ : S.R 0 => x) ↔ x.2 = S.F^[S.L ^ j] x.1 := ⟨fun h => h (), fun h _ => h⟩
  rw [e] at this
  refine this.bind fun o => ?_
  have : S.Tr (fun _ => x) o ↔ x = o.2 := by
    show ∑ _y : Unit, (1:K) • x = o.2 ↔ _
    simp
  rw [this]
  exact ⟨fun h => ok_check.2 ⟨h, trivial⟩, fun h => dm_check.2 fun a => absurd a h⟩

#print axioms general_tight
#print axioms batch_tight
#print axioms root_tight
end Sys
end IncrementalProofs
