import IncrementalProofs.BatchFragment
/-! For tightness: one fold stage and the step after the stages. -/
open Classical Finset
set_option linter.unusedSectionVars false
namespace IncrementalProofs
open Frag
variable {K : Type} [Field K] [Fintype K] [CharP K 2]
section
variable {Y : Type} [Fintype Y] {V : Type} [AddCommGroup V] [Module K V]
theorem ip_add (W W' : Y → K) (u : Y → V) : ip (W + W') u = ip W u + ip W' u := by
  simp [ip, add_smul, sum_add_distrib]
theorem ip_smul (c : K) (W : Y → K) (u : Y → V) : ip (c • W) u = c • ip W u := by
  simp [ip, mul_smul, smul_sum]
theorem ip_syn (α : Y → K) (Del : ℕ) (μ : K) (u : Y → V) :
    ip (synW α Del μ) u = ev (syn α Del V u) μ := by
  simp only [ip, synW, ev, syn_apply, sum_smul, smul_sum, mul_smul]; exact sum_comm
theorem ip_equiv {Y' : Type} [Fintype Y'] (e : Y ≃ Y') (W : Y → K) (u : Y' → V) :
    ip (fun p => W (e.symm p)) u = ip W (fun y => u (e y)) := by
  unfold ip; rw [← e.sum_comp]; simp
theorem holds_zero (u : Y → V) : Holds (0 : (Y → K) × V) u := by simp [Holds, ip]
theorem ev_cons {n : ℕ} (a : V) (p : Fin n → V) (μ : K) :
    ev (Fin.cons a p : Fin (n+1) → V) μ = a + μ • ev p μ := by
  simp [ev, Fin.sum_univ_succ, smul_sum, pow_succ, mul_smul, smul_comm μ]
theorem mix0 {n : ℕ} {p q : Fin n → V} (h : p ≠ q) {N : ℕ} (hn : n ≤ N + 1) {ε : ℝ}
    (hε : (N : ℝ) / Fintype.card K ≤ ε) : dens (fun μ : K => ev p μ = ev q μ) ≤ ε := by
  cases n with
  | zero => exact absurd (Subsingleton.elim _ _) h
  | succ n => exact (dens_ev_eq h).trans (le_trans (by gcongr; omega) hε)
theorem mix1 {n : ℕ} {a a' : V} {p q : Fin n → V} (h : ¬ (a = a' ∧ p = q)) {N : ℕ} (hn : n ≤ N)
    {ε : ℝ} (hε : (N : ℝ) / Fintype.card K ≤ ε) :
    dens (fun μ : K => a + μ • ev p μ = a' + μ • ev q μ) ≤ ε := by
  simp only [← ev_cons]
  exact mix0 (fun e => h (Fin.cons_injective2.eq_iff.1 e)) (by omega) hε
theorem mix2 {n : ℕ} {a a' b b' : V} {p q : Fin n → V} (h : ¬ (p = q ∧ a = a' ∧ b = b'))
    {ε : ℝ} (hε : ((n + 1 : ℕ) : ℝ) / Fintype.card K ≤ ε) :
    dens (fun μ : K => a + μ • (b + μ • ev p μ) = a' + μ • (b' + μ • ev q μ)) ≤ ε := by
  simp only [← ev_cons b, ← ev_cons b']
  refine mix1 (fun e => h ?_) le_rfl hε
  have := Fin.cons_injective2.eq_iff.1 e.2
  exact ⟨this.2, e.1, this.1⟩
theorem syn_ext (α : Y → K) (Del : ℕ) {k : ℕ} (g : Y → (Fin k → Bool) → V) (c : Fin k → K) :
    syn α Del V (fun y => ext (g y) c) = ext (cols (syn α Del V) _ g) c := by
  have : (fun y => ext (g y) c) = ∑ j, eqw c j • fun y => g y j := by
    funext y; simp [ext, Finset.sum_apply]
  rw [this, map_sum]; simp [ext, cols]
theorem exists_diff {u v : Y → V} {N : ℕ} (h : N ≤ hd u v) :
    ∃ E : Finset Y, E.card = N ∧ ∀ y ∈ E, u y ≠ v y := by
  obtain ⟨E, h1, h2⟩ := exists_subset_card_eq h
  exact ⟨E, h2, fun y hy => (mem_filter.1 (h1 hy)).2⟩
theorem card_le_hd {V : Type} {u v : Y → V} {E : Finset Y} (h : ∀ y ∈ E, u y ≠ v y) :
    E.card ≤ hd u v := card_le_card fun y hy => mem_filter.2 ⟨mem_univ _, h y hy⟩
end

theorem Deg.mono {lam n D E : ℕ} (h : D ≤ E) {W : Pt K lam n → K} (hW : Deg D W) : Deg E W :=
  TDeg.mono h hW
theorem ip_succ {lam n : ℕ} {V : Type} [AddCommGroup V] [Module K V] (r : Pt K lam (n+1))
    (u : Row lam (n+1) → V) :
    ip (eqn (n+1) r) u = ip (eqn n r.2) (fun y => ext (fun j => u (j, y)) r.1) := by
  unfold ip ext
  refine (Fintype.sum_prod_type_right (fun p : Blk lam × Row lam n => eqn (n+1) r p • u p)).trans ?_
  refine sum_congr rfl fun y _ => ?_
  rw [smul_sum]
  refine sum_congr rfl fun j _ => ?_
  simp only [eqn, smul_smul, mul_comm]

variable {Cf Cq : Type} [AddCommGroup Cf] [Module K Cf] [AddCommGroup Cq] [Module K Cq]
namespace Sys
variable {S : Sys K Cf Cq} {V : Type} [AddCommGroup V] [Module K V]

theorem Hyp.hε (H : S.Hyp) : ((S.Del + 1 : ℕ) : ℝ) / Fintype.card K ≤ S.ε :=
  le_trans (by gcongr <;> omega) H.hε'
theorem Hyp.sz (H : S.Hyp) (n : ℕ) (hn : n ≤ S.l) (V : Type) [AddCommGroup V] [Module K V]
    (u v : S.R n → V) (h : u ≠ v) :
    dens (fun r : S.P n => ip (eqn n r) u = ip (eqn n r) v) ≤ S.ε :=
  sz_blk (le_trans (by
    gcongr
    have := H.hD; rw [Nat.mul_succ] at this; have := Nat.mul_le_mul_right S.lam hn; omega) H.hε') h
/-- W has degree ≤ D and restricts to W' on the cube -/
def Adm (S : Sys K Cf Cq) {n : ℕ} (W : S.P n → K) (W' : S.R n → K) : Prop :=
  Deg S.D W ∧ ∀ y, W (bvn n y) = W' y
theorem Hyp.lin_t (H : S.Hyp) {n : ℕ} {W : S.P n → K} {W' : S.R n → K} (h : S.Adm W W')
    (z : V) (u : S.R n → V) : TightAt S.ε (linR S.D n W z) (ip W' u = z) (S.Tr u) := by
  rw [← funext h.2]
  exact linR_tight (le_trans (by gcongr; norm_cast; omega) H.hε') h.1 z u
theorem synx_bvn (n : ℕ) (μ : K) (y) : S.synx n μ (bvn n y) = synW (S.α n) S.Del μ y := by
  rw [synx, toB_bvn, synW_bv, Finset.sum_range]; rfl
theorem deg_synx (n : ℕ) (μ : K) : Deg S.lgD (S.synx n μ) := by
  unfold Deg synx; simp only [to_of]; exact tdeg_synW _ _ _
theorem Hyp.dle (H : S.Hyp) {n : ℕ} (hn : n ≤ S.l) : n * S.lam * (S.dx + 1) ≤ S.D :=
  le_trans (by gcongr) H.hD
/-! all W have degree ≤ D: the four forms -/
theorem Hyp.adm_c (H : S.Hyp) {n' n : ℕ} (hn : n ≤ S.l) {f : S.R n' → S.R n} (φ : PM K S.dx f)
    (W : S.R n → K) : S.Adm (fun p => mle W (φ.fx p)) (fun y => W (f y)) :=
  ⟨Deg.mono (H.dle hn) ((deg_mle W).comp φ), fun y => by simp only [φ.agree, mle_bvn]⟩
theorem Hyp.adm_st (H : S.Hyp) {n : ℕ} (hA : S.A < n) (hn : n < S.l) (κ : S.KC n)
    (W0 W1 : S.R (n+1) → K) (μ : K) : S.Adm (fun p => S.mixx W0 W1 μ ((S.kinvx n κ).fx p))
      (fun p => (W0 + μ • (W1 + μ • synW (S.α (n+1)) S.Del μ) : S.R (n+1) → K)
        ((S.kap n κ).symm p)) := by
  have d : Deg ((n+1) * S.lam) (S.mixx W0 W1 μ) :=
    TDeg.add (deg_mle W0) (TDeg.cmul μ (TDeg.add (deg_mle W1) (TDeg.cmul μ
      (TDeg.mono (H.hlg.trans (by gcongr)) (deg_synx _ μ)))))
  exact ⟨Deg.mono (H.dle hn) (d.comp _), fun y => by
    simp only [PM.agree, mixx, mle_bvn, synx_bvn, Pi.add_apply, Pi.smul_apply, smul_eq_mul]⟩
theorem Hyp.adm_gam (H : S.Hyp) {n : ℕ} (hn : n ≤ S.l) (W0 W1 : S.R n → K) (μ : K) :
    S.Adm (fun p => mle W0 p + μ * mle W1 p) (W0 + μ • W1) :=
  ⟨TDeg.mono (le_trans (Nat.le_mul_of_pos_right _ (Nat.succ_pos _)) (H.dle hn))
    (TDeg.add (deg_mle _) (TDeg.cmul μ (deg_mle _))), fun y => by simp [mle_bvn]⟩
theorem Hyp.adm_last (H : S.Hyp) {n : ℕ} (hA : S.A < n) (hn : n ≤ S.l) {f : S.R n → S.R n}
    (φ : PM K S.dx f) (W : S.R n → K) (μ : K) :
    S.Adm (fun p => mle W (φ.fx p) + μ * S.synx n μ p)
      ((fun y => W (f y)) + μ • synW (S.α n) S.Del μ) :=
  ⟨Deg.mono (H.dle hn) (TDeg.add ((deg_mle _).comp _) (TDeg.cmul μ (TDeg.mono
      (H.hlg.trans (le_trans (Nat.mul_le_mul_right _ hA) (Nat.le_mul_of_pos_right _ (Nat.succ_pos _))))
      (deg_synx n μ)))), fun y => by simp [mle_bvn, synx_bvn, PM.agree]⟩
theorem Hyp.ε0 (H : S.Hyp) : 0 ≤ S.ε := le_trans (by positivity) H.hε
theorem Hyp.e3 (H : S.Hyp) {e : ℕ} (h : e ≤ S.e) : 3 * e ≤ S.Del := by
  have := H.hL; have := H.hDel; nlinarith
theorem Hyp.εle (H : S.Hyp) {N : ℕ} (h : N ≤ S.Del + 1) : (N : ℝ) / Fintype.card K ≤ S.ε :=
  le_trans (by gcongr) H.hε

/-- g o kap -/
def unsl {n : ℕ} (κ : S.KC n) (g : S.R n → Blk S.lam → V) : S.R (n+1) → V :=
  fun p => g (S.kap n κ p).2 (S.kap n κ p).1
theorem slices_unsl {n : ℕ} (κ : S.KC n) (g : S.R n → Blk S.lam → V) :
    S.slices κ (unsl κ g) = g := by
  funext y j
  exact congrArg (fun p : S.R (n+1) => g p.2 p.1) ((S.kap n κ).apply_symm_apply (j, y))
theorem unsl_slices {n : ℕ} (κ : S.KC n) (f : S.R (n+1) → V) : unsl κ (S.slices κ f) = f := by
  funext p; exact congrArg f ((S.kap n κ).symm_apply_apply p)
theorem hd_unsl {n : ℕ} (κ : S.KC n) (g g' : S.R n → Blk S.lam → V) :
    hd (unsl κ g) (unsl κ g') ≤ S.L * hd g g' := by
  obtain ⟨E, h1, h2⟩ := exists_diff (le_refl (hd (unsl κ g) (unsl κ g')))
  have hL : (univ : Finset (Blk S.lam)).card = S.L := by
    rw [card_univ, Fintype.card_congr S.num, Fintype.card_fin]
  rw [← h1, ← hL]
  unfold hd
  rw [← card_product]
  refine card_le_card_of_injOn (fun p => ((S.kap n κ p).1, (S.kap n κ p).2)) ?_ ?_
  · intro p hp
    simp only [coe_product, Set.mem_prod, mem_coe, mem_univ, true_and, mem_filter]
    intro e; exact h2 p hp (congrFun e _)
  · intro p _ q _ e; exact (S.kap n κ).injective e

def StP {n : ℕ} (f : S.R (n+1) → V) (o : S.StO n V) : Prop :=
  Meets (S.α n) o.2.2.1 o.2.2.2 0 (S.foldT o.1 o.2.1 f)
def StQ {n : ℕ} (e : ℕ) (f : S.R (n+1) → V) (o : S.StO n V) : Prop :=
  Far (S.α n) o.2.2.1 o.2.2.2 0 e (S.foldT o.1 o.2.1 f)

theorem post_bad (H : S.Hyp) {n : ℕ} (hn : n < S.l) {e' : ℕ} (he : e' ≤ S.e) (κ : S.KC n)
    (f : S.R (n+1) → V) {g : S.R n → Blk S.lam → V} (hg : hd g (S.slices κ f) ≤ e')
    (o : S.P (n+1) × V) (ho : ¬ ip (eqn (n+1) o.1) (fun p => g p.2 p.1) = o.2) :
    StQ e' f (κ, o.1.1, ext (cols (syn (S.α n) S.Del V) _ g) o.1.1, (eqn n o.1.2, o.2)) := by
  rintro ⟨w, ⟨h1, h2, -⟩, h3⟩
  have a : hd (S.foldT κ o.1.1 f) (fun y => ext (g y) o.1.1) ≤ hd g (S.slices κ f) :=
    hd_mono fun y hy => by simp [foldT, hy]
  have b := hd_tri w (S.foldT κ o.1.1 f) (fun y => ext (g y) o.1.1)
  have c := H.e3 he
  have : w = fun y => ext (g y) o.1.1 :=
    syn_Dist (H.hα n hn.le) S.Del _ _ (by rw [syn_ext]; exact h1) (b.trans ((add_le_add h3 (a.trans hg)).trans (by omega)))
  subst this
  exact ho ((ip_succ _ _).trans h2)

theorem ip_mix {n : ℕ} (κ : S.KC n) (c0 c1 : S.Cl (n+1) V) (μ : K) (g : S.R n → Blk S.lam → V) :
    ip (fun p => (c0.1 + μ • (c1.1 + μ • synW (S.α (n+1)) S.Del μ) : S.R (n+1) → K)
      ((S.kap n κ).symm p)) (fun p : S.R (n+1) => g p.2 p.1) =
    ip c0.1 (unsl κ g) + μ • (ip c1.1 (unsl κ g) + μ • ev (syn (S.α (n+1)) S.Del V (unsl κ g)) μ) := by
  rw [ip_equiv, ip_add, ip_smul, ip_add, ip_smul, ip_syn]; rfl

theorem rest_dm (H : S.Hyp) {n : ℕ} (hA : S.A < n) (hn : n < S.l) {e' : ℕ} (he : e' ≤ S.e) (κ : S.KC n)
    (f : S.R (n+1) → V) (χ') (c0 c1 : S.Cl (n+1) V) (χ)
    (h : ∀ g, cols (syn (S.α n) S.Del V) _ g = χ → hd g (S.slices κ f) ≤ e' →
      ¬ Meets (S.α (n+1)) χ' c0 c1 (unsl κ g)) :
    Dm S.ε (StQ e' f) (S.stageRest n χ' c0 c1 κ χ) := by
  by_cases hg : ∃ g, cols (syn (S.α n) S.Del V) _ g = χ ∧ hd g (S.slices κ f) ≤ e'
  · obtain ⟨g, rfl, h2⟩ := hg
    refine dm_coin_of_bad _ (mix2 (h g rfl h2) H.hε) fun μ hμ => ?_
    refine Dm.bind (fun o ho => dm_ret.2 (post_bad H hn he κ f h2 o ho))
      ((H.lin_t (H.adm_st hA hn κ _ _ μ) _ (fun p => g p.2 p.1)).2 ?_)
    rw [ip_mix]; exact hμ
  · refine dm_coin_all H.ε0 fun μ => ?_
    have := fold_lemma (syn_Dist (H.hα n hn.le) S.Del) (H.e3 he)
      (H.εle (by have := H.e3 he; omega)) _ _ _ hg
    refine Dm.bind (fun o ho => ?_) (linR_fresh H.ε0 _ n _ _ _ this)
    rintro ⟨w, ⟨h1, -⟩, h3⟩
    exact ho ⟨w, h1, h3⟩

/-- stage from ok: prescribed chi_j keep ok, any deviation gives Far(e') -/
theorem stage_ok (H : S.Hyp) {n : ℕ} (hA : S.A < n) (hn : n < S.l) {e' : ℕ} (he : e' ≤ S.e)
    {f : S.R (n+1) → V} {χ'} {c0 c1 : S.Cl (n+1) V} (hf : Meets (S.α (n+1)) χ' c0 c1 f) :
    Ok S.ε (StP f) (StQ e' f) (S.stage n χ' c0 c1) := by
  intro κ
  refine ⟨cols (syn (S.α n) S.Del V) _ (S.slices κ f), fun μ => ?_, fun χ hχ => ?_⟩
  · refine Ok.bind (fun o ho => ?_)
      (fun o ho => dm_ret.2 (post_bad H hn he κ f (g := S.slices κ f) (by rw [hd_self]; omega) o ho))
      ((H.lin_t (H.adm_st hA hn κ _ _ μ) _ (fun p => S.slices κ f p.2 p.1)).1 ?_)
    · exact ⟨syn_ext _ _ _ _, (ip_succ _ _).symm.trans ho, holds_zero _⟩
    · rw [ip_mix, unsl_slices, hf.1, hf.2.1, hf.2.2]
  · refine rest_dm H hA hn he κ f _ _ _ _ fun g h1 h2 h3 => hχ ?_
    have a := hd_unsl κ g (S.slices κ f)
    rw [unsl_slices] at a
    have : unsl κ g = f := syn_Dist (H.hα (n+1) hn) S.Del _ _ (h3.1.trans hf.1.symm)
      (by have := H.hDel; have := Nat.mul_le_mul_left S.L (h2.trans he); nlinarith)
    rw [← h1, ← this, slices_unsl]

/-- stage from Far(e_i): doomed to Far(e_(i+1)) -/
theorem stage_far (H : S.Hyp) {n : ℕ} (hA : S.A < n) (hn : n < S.l) {ec e' : ℕ} (he : ec ≤ S.e)
    (he' : e' + S.δ ≤ ec) {f : S.R (n+1) → V} {χ'} {c0 c1 : S.Cl (n+1) V}
    (hf : Far (S.α (n+1)) χ' c0 c1 ec f) : Dm S.ε (StQ e' f) (S.stage n χ' c0 c1) := by
  have near : ∀ κ g, hd g (S.slices κ f) ≤ e' → hd (unsl κ g) f ≤ S.L * ec := fun κ g h2 => by
    have a := hd_unsl κ g (S.slices κ f)
    rw [unsl_slices] at a
    exact a.trans (Nat.mul_le_mul_left _ (by omega))
  by_cases hg : ∃ g0, Meets (S.α (n+1)) χ' c0 c1 g0 ∧ hd g0 f ≤ S.L * ec
  · obtain ⟨g0, m0, d0⟩ := hg
    have : ec + 1 ≤ hd g0 f := by by_contra hh; exact hf ⟨g0, m0, by omega⟩
    obtain ⟨E, hE, hE'⟩ := exists_diff this
    refine dm_coin_of_bad _ (H.shear1 n hA hn E (by omega)) fun κ hκ χ => ?_
    refine rest_dm H hA hn (by omega) κ f _ _ _ _ fun g _ h2 h3 => hκ ?_
    have a := near κ g h2
    have b := hd_tri (unsl κ g) f g0
    rw [hd_comm f] at b
    have : unsl κ g = g0 := syn_Dist (H.hα (n+1) hn) S.Del _ _ (h3.1.trans m0.1.symm)
      (by have := H.hDel; have := Nat.mul_le_mul_left S.L he; nlinarith)
    subst this
    have : (E.image fun p => (S.kap n κ p).2).card ≤ hd g (S.slices κ f) := card_le_hd fun y hy => by
      obtain ⟨p, hp, rfl⟩ := mem_image.1 hy
      intro e
      apply hE' p hp
      rw [← unsl_slices κ f]
      exact congrFun e _
    omega
  · exact dm_coin_all H.ε0 fun κ χ =>
      rest_dm H hA hn (by omega) κ f _ _ _ _ fun g _ h2 h3 => hg ⟨_, h3, near κ g h2⟩

def LastEq (f : S.R (S.A+1) → V) (o : S.HC × S.P S.A × V) : Prop :=
  ip (eqn _ o.2.1) (fun y => f (S.hh o.1 y, y)) = o.2.2

theorem lastStep_core (H : S.Hyp) (hl : S.A < S.l) (f f' : S.R (S.A+1) → V) (χ' : Fin S.Del → V)
    (c0 c1 : S.Cl (S.A+1) V)
    (h : Meets (S.α _) χ' c0 c1 f' → S.e0 ≤ hd f' f) :
    Dm S.ε (fun o => ¬ LastEq f o) (check (Holds c0 f' ∧ Holds c1 f') <|
    coin K fun μ => check (ip (fun y => S.synx _ μ (bvn _ y)) f' = ev χ' μ) <|
      coin S.HC fun h => coin (S.P S.A) fun ρ =>
        ret (h, ρ, ip (eqn _ ρ) fun y => f' (S.hh h y, y))) := by
  refine dm_check.2 fun hc => ?_
  by_cases hs : syn (S.α _) S.Del V f' = χ'
  · refine dm_coin_all H.ε0 fun μ => dm_check.2 fun _ => ?_
    obtain ⟨E, hE, hE'⟩ := exists_diff (h ⟨hs, hc⟩)
    refine dm_coin_of_bad _ (H.shear2 hl E hE.ge) fun hh hb => ?_
    push Not at hb
    obtain ⟨y, hy⟩ := hb
    exact dm_coin_of_bad _ (H.sz S.A hl.le V (fun y => f (S.hh hh y, y)) (fun y => f' (S.hh hh y, y))
      fun e => hE' _ hy (congrFun e y).symm) fun ρ hρ => hρ
  · refine dm_coin_of_bad _ (mix0 hs (by omega) H.hε) fun μ hμ => dm_check.2 fun hc' => ?_
    rw [funext (synx_bvn _ μ), ip_syn] at hc'; exact absurd hc' hμ

theorem lastStep_ok (H : S.Hyp) (hl : S.A < S.l) {f : S.R (S.A+1) → V} {χ'} {c0 c1 : S.Cl (S.A+1) V}
    (hf : Meets (S.α _) χ' c0 c1 f) : Ok S.ε (LastEq f) (fun o => ¬ LastEq f o) (S.lastStep χ' c0 c1) := by
  refine ⟨f, ok_check.2 ⟨hf.2, fun μ => ok_check.2 ⟨by rw [funext (synx_bvn _ μ), ip_syn, hf.1], fun _ _ => rfl⟩⟩,
    fun f' hf' => lastStep_core H hl f f' _ _ _ fun m => ?_⟩
  by_contra hh
  have := H.he; have := H.e3 le_rfl
  exact hf' (syn_Dist (H.hα _ hl) S.Del _ _ (m.1.trans hf.1.symm) (by omega))

theorem lastStep_far (H : S.Hyp) (hl : S.A < S.l) {ec : ℕ} (he : S.e0 ≤ ec) {f : S.R (S.A+1) → V} {χ'}
    {c0 c1 : S.Cl (S.A+1) V} (hf : Far (S.α _) χ' c0 c1 ec f) :
    Dm S.ε (fun o => ¬ LastEq f o) (S.lastStep χ' c0 c1) := fun f' =>
  lastStep_core H hl f f' _ _ _ fun m => by
    by_contra hh; exact hf ⟨f', m, by omega⟩

#print axioms stage_ok
#print axioms stage_far
#print axioms lastStep_ok
#print axioms lastStep_far
end Sys
end IncrementalProofs
