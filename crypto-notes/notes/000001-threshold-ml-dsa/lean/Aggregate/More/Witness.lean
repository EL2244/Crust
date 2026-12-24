import Aggregate.Flat3.Witness.Opening
import Aggregate.More.Proof.Scalar
import Aggregate.Outer.Proof.Verifier.Wit
open Aggregate.Iop Aggregate.Iop.Fields Aggregate.Iop.Inner.Open

/-! # The two proofs with scalar folds: an honest prover passes, and the premises can be met -/

noncomputable section
namespace Aggregate.More
open Classical Finset Aggregate.Circuit.Rounds Aggregate.Circuit.Rounds.Prot Aggregate.Iop Aggregate.Iop.Front Aggregate.Iop.Inner Aggregate.Iop.Inner.Open Aggregate.Iop.Inner.Open.Live Aggregate.Iop.Complete
open Aggregate.Flat3 (bind rounds_of_bind row_flat)

/-- The word commits a table of the system's columns that is a witness. -/
def Pinned.Honest (y : Pinned) (ty : ℕ) (Ms : ℕ → Fin 4 → ℕ → ℕ → Fields.E4) (stmt : List Fields.K) (f : Tab Fields.K) : Prop :=
  ty < 2 ^ y.lty ∧ stmt.length ≤ 2 ^ y.ly.sl ∧ ∃ a, On y.plan.group (range y.cols) a ∧
    Commits Fields.cm y.plan.group (range y.cols) a f ∧ (y.system ty Ms stmt).sys.Witness (y.plan.words a)
/-- A control, since a check that refuses all proofs is sound. On an honest word some prover passes each round with a
chance above 2^-26. At some matrices each system has an honest word, and at some a statement with no witness. -/
def Live : Prop :=
  (∀ y ∈ middles, ∀ ty Ms stmt f, y.Honest ty Ms stmt f → ¬ Doomed (ENNReal.ofReal ((1 / 2 ^ 26 : ℚ) : ℝ)) (fun _ => True)
    (middle Fields.cm (y.system ty Ms stmt) y.plan y.cols f)) ∧
  (∀ (F : Type) [Field F] [Fintype F] [Algebra Fields.K F] (ζ : Module.Basis (Fin 3) Fields.K F), ∀ y ∈ highs,
    ∀ ty Ms stmt f, y.Honest ty Ms stmt f → ¬ Doomed (ENNReal.ofReal ((1 / 2 ^ 26 : ℚ) : ℝ)) (fun _ => True)
      (high Fields.cm (y.system ty Ms stmt) y.plan y.cols f ζ)) ∧
  ∀ y ∈ middles ++ highs, (∃ Ms stmt f, y.Honest 0 Ms stmt f) ∧ ∃ Ms stmt, ∀ f, y.Lost 0 Ms stmt f

variable {K E F : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Algebra K E] [CharP E 2] [Fintype E] {κ δ : ℚ}
  [Field F] [Algebra K F] [CharP F 2] {S : Type} {R : S → Prop} {cm : ℕ → K}
attribute [local irreducible] Compressed.chance
set_option linter.unusedSectionVars false

theorem bind_live (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (low m : ℕ) {w : (ℕ → E) → E}
    (hw : AffOn (Set.Iio (low + m)) w) {T : ℕ → E} (hT : Sized (low + m) T) {k : E × (ℕ → E) → Prot S}
    (hk : ∀ pt, ¬ Doomed (ENNReal.ofReal δ) R (k (Open.val low (fun r => w (Open.mix low r pt)) (foldAll low m pt T), pt))) :
    ¬ Doomed (ENNReal.ofReal δ) R ((Flat3.bind low m (Open.val (low + m) w T) 0).bind k) := by
  rw [← val_mix hw 0]
  exact mt (rounds_of_bind hδ low m _ 0 0) (rounds_live hδ hQ low hw _ m 0 0 T hT fun pt _ _ _ _ => hk pt)

theorem last_live (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) {n : ℕ} {T : ℕ → E} (hT : Sized n T)
    {c : Linear E} (hw : AffOn (Set.Iio n) c.2) (hc : c.1 = Open.val n c.2 T) :
    ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (last n T c) := by
  have := bind_live (R := fun _ : Unit => True) hδ hQ 0 n (w := c.2) (by rwa [zero_add]) (T := T) (by rwa [zero_add])
    (k := fun o => check (c.2 o.2 * Open.ext n T o.2 = o.1) (ret ())) fun pt =>
      nd_check ((congrArg _ (ext_foldAll _ _ _).symm).trans (val_zero _ _ _).symm) nd_ret_true
  rwa [zero_add, ← hc] at this

theorem queried_true (hcm : Cantor cm) {n t s : ℕ} {xs : Fin t → ℕ} (hx : ∀ i, xs i < 2 ^ 32) {y T : ℕ → E} (γ : E)
    (h : ∀ i, y (xs i) = enc n T (Open.pts E cm (xs i))) :
    (queried cm n t s xs y γ).1 = Open.val n (queried cm n t s xs y γ).2 T := by
  have := val_queried hcm n t s hx y γ T
  rw [sum_eq_zero fun i _ => by rw [h i, CharTwo.add_self_eq_zero, mul_zero]] at this
  exact (CharTwo.add_eq_zero.1 this).symm

theorem opening_live (hcm : Cantor cm) (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) {P : Plan}
    (hP : P.Ok (Fintype.card E) κ) (g0 : δ < Iop.pass P.g₀) (g1 : δ < Iop.pass P.g₁) {A₀ : Ask P.c₀} {A₁ : Ask P.c₁}
    (h₀ : A₀.Misses) (h₁ : A₁.Misses) {W : ℕ → ℕ → E} {c : Linear E} (hw : AffOn (Set.Iio (P.c₀.n + P.k₀)) c.2)
    {T : ℕ → E} (hT : Sized (P.c₀.n + P.k₀) T) (hc : c.1 = Open.val (P.c₀.n + P.k₀) c.2 T)
    (hW : ∀ pt, ∀ x < P.c₀.N, Open.ext P.k₀ (W x) (drop P.c₀.n pt) = enc P.c₀.n (foldAll P.c₀.n P.k₀ pt T) (Open.pts E cm x)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (opening cm P A₀ A₁ W c) := by
  obtain ⟨c0, c1, hn, -, -, b0, b1, -⟩ := hP
  have x0 : ∀ d i, A₀.row d i < 2 ^ 32 := fun d i => (h₀.1 d i).trans_le (Nat.pow_le_pow_right (by norm_num) c0.2.2.2.2.2.1)
  have x1 : ∀ d i, A₁.row d i < 2 ^ 32 := fun d i => (h₁.1 d i).trans_le (Nat.pow_le_pow_right (by norm_num) c1.2.2.2.2.2.1)
  unfold opening
  rw [hc]
  refine bind_live hδ hQ _ _ hw hT fun pt => ?_
  set T₁ := foldAll P.c₀.n P.k₀ pt T
  refine nd_send (fun x j => enc P.c₁.n (fun k => T₁ (k + 2 ^ P.c₁.n * j)) (Open.pts E cm x)) (draw_live hδ hQ _ fun z =>
    nd_send (Open.val P.c₀.n (eqPt P.c₀.n fun b => z ^ 2 ^ (P.c₀.n - 1 - b)) T₁)
      (nd_ground b0 Set.univ hδ (by rwa [chance_univ, mul_one]) fun d _ => ?_))
  have haff := ((aff_mix hw P.c₀.n pt).add (aff_queried (cm := cm) P.c₀.n _ 1 (A₀.row d.1)
    (fun x => Open.ext P.k₀ (W x) (drop P.c₀.n pt)) d.2)).add
    ((AffOn.eqPt_right P.c₀.n fun b => z ^ 2 ^ (P.c₀.n - 1 - b)).const_mul d.2)
  dsimp only
  rw [queried_true hcm (x0 d.1) d.2 (T := T₁) fun i => hW pt _ (h₀.1 d.1 i), add_right_comm, ← val_smul, ← Open.val_add,
    ← Open.val_add]
  have s1 : Sized (P.c₁.n + P.k₁) T₁ := hn ▸ sized_foldAll _ _ _ _
  have key := fun k hk => bind_live (R := fun _ : Unit => True) hδ hQ P.c₁.n P.k₁ (hn ▸ haff) s1 (k := k) hk
  rw [hn] at key
  refine key _ fun pt' => ?_
  set T₂ := foldAll P.c₁.n P.k₁ pt' T₁
  have eT : pt0 (fun j : Fin (2 ^ P.c₁.n) => T₂ j) = T₂ := funext fun u => by
    unfold pt0; split
    · rfl
    · exact (sized_foldAll _ _ _ _ u (by omega)).symm
  have haff' := aff_mix haff P.c₁.n pt'
  refine nd_send (fun j => T₂ j) ?_
  dsimp only
  rw [eT]
  split_ifs
  · exact nd_ground b1 Set.univ hδ (by rwa [chance_univ, mul_one]) fun d' _ =>
      nd_check (fun i => (enc_foldAll _ _ _ _ _).symm) (last_live hδ hQ (sized_foldAll _ _ _ _) haff' rfl)
  · refine nd_ground b1 Set.univ hδ (by rwa [chance_univ, mul_one]) fun d' _ =>
      last_live hδ hQ (sized_foldAll _ _ _ _) (haff'.add (aff_queried _ _ _ _ _ _)) ?_
    dsimp only
    rw [queried_true hcm (x1 d'.1) d'.2 (T := T₂) fun i => (enc_foldAll _ _ _ _ _).symm]
    exact (Open.val_add _ _ _ _).symm

variable (X : System K E)
theorem rows_live (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (W : ℕ → K) (τ : ℕ → E) :
    ∀ (k : ℕ) (st : E × (ℕ → E)), st.1 = X.sys.rowSum W τ 0 k st.2 →
      ¬ Doomed (ENNReal.ofReal δ) (fun st' => st'.1 = X.sys.rowSum W τ 0 0 st'.2) (rows τ k st)
  | 0, st, h => by simpa [rows] using h
  | k + 1, st, h => by
    have h2 : (2 : E) = 0 := CharTwo.two_eq_zero
    have hT := isPoly_rowSum X.sys W τ 0 k st.2
    have hs := rowSum_succ X.sys W τ 0 k st.2
    unfold rows
    split_ifs at hT hs ⊢ with hk
    · obtain ⟨a, ha⟩ := hT.coeffs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha
      refine nd_send (a 1 + a 2, a 2) (draw_live hδ hQ _ fun r => rows_live hδ hQ W τ k _ ?_)
      simp only [h, hs, ha]
      linear_combination (τ k * a 0 + τ k * (a 1 + a 2) + r * a 2) * h2
    · obtain ⟨a, ha⟩ := hT.coeffs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero] at ha
      refine nd_send (a 0, a 2, a 3) (draw_live hδ hQ _ fun r => rows_live hδ hQ W τ k _ ?_)
      simp only [h, hs, ha]
      linear_combination (r * (a 0 + a 2 + a 3)) * h2

theorem rest_live (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (hS : Lay X.sys) (h3 : 3 ≤ X.ly.sl) {W : ℕ → K}
    (hW : X.sys.Items1to4 W) {bits sample : Linear E} (hb : ¬ Off X W bits) (hs : ¬ Off X W sample)
    (ab : AffOn (Set.Iio X.ly.mu) bits.2) (as : AffOn (Set.Iio X.ly.mu) sample.2) (τ : ℕ → E) :
    ¬ Doomed (ENNReal.ofReal δ) (fun c => AffOn (Set.Iio X.ly.mu) c.2 ∧ ¬ Off X W c) (rest X bits sample τ) := by
  refine nd_bind (fun st hst => ?_) (rows_live X hδ hQ W τ _ _
    ((rowSum_top X.sys W τ 0 τ).trans (rowTotal_zero X.sys hW.1 _ _)).symm)
  refine nd_send (X.sys.ext W 0 st.2, X.sys.ext W 1 st.2, X.sys.ext W 2 st.2)
    (nd_check (by rw [hst, rowSum_zero, lam_eq]) (draw_live hδ hQ _ fun d hd => doomed_ret.1 hd ⟨?_, not_not.2 ?_⟩))
  · exact ((ab.add (((aff_tabLam X.sys hS _ _ _).logical hS.2.2.2.2.2.1).const_mul _)).add
      (((aff_stWeight' X hS h3 _).logical hS.2.2.2.2.2.1).const_mul _)).add (as.const_mul _)
  have e3 : X.sys.ext W 3 st.2 = 0 := sum_eq_zero fun x hx => by rw [hW.2.1 x (mem_range.1 hx), zero_mul]
  have r := row_gap X.sys hS W st.2 (pt0 d.1) 0 (X.sys.ext W 0 st.2, X.sys.ext W 1 st.2, X.sys.ext W 2 st.2)
  rw [sum_eq_zero fun j _ => by
    rw [lam_eq, show X.sys.gaps W st.2 (X.sys.ext W 0 st.2, X.sys.ext W 1 st.2, X.sys.ext W 2 st.2) j = 0 by
      fin_cases j
      exacts [CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _, CharTwo.add_self_eq_zero _,
        by simpa [Sys.gaps] using e3], mul_zero]] at r
  have t := st_gap' X hS h3 W d.2.1
  rw [stPoly, sum_eq_zero fun j hj => by
    rw [sum_eq_zero fun i hi => by
      rw [(stGap_eq_zero X.sys).2 (hW.2.2 _ (lt_block X h3 (mem_range.1 hj) (mem_range.1 hi))), mul_zero], mul_zero]] at t
  have hb' : X.sys.valueOf W bits.2 = bits.1 := not_not.1 hb
  have hs' : X.sys.valueOf W sample.2 = sample.1 := not_not.1 hs
  dsimp only
  rw [CharTwo.add_eq_zero.1 r, CharTwo.add_eq_zero.1 t, ← hb', ← hs']
  simp only [Sys.valueOf, add_mul, sum_add_distrib, mul_assoc, ← mul_sum, show X.sys.ly = X.ly from rfl]

theorem Bares.live (hδ : 0 ≤ δ) {p p' : Prot S} (h : Bares p p') (hd : ¬ Doomed (ENNReal.ofReal δ) R p) :
    ¬ Doomed (ENNReal.ofReal δ) R p' := by
  induction h with
  | done o => exact hd
  | send _ ih => exact fun h' => hd fun m => not_not.1 fun hn => ih m hn (h' m)
  | @ground g C _ _ k k' hg _ ih =>
    refine fun h' => hd (doomed_ground_of (by omega) {c | ¬ Doomed (ENNReal.ofReal δ) R (k' c)} (x := δ) ?_ ?_
      fun c hc => not_not.1 fun hn => ih c hn (not_not.1 hc))
    · have h1 : Pr (PMF.uniformOfFintype C) _ ≤ _ := h'
      rwa [Pr_uniform_eq_chance, ENNReal.ofReal_le_ofReal_iff (by exact_mod_cast hδ), Rat.cast_le] at h1
    · rw [pass_small (by omega)]
      exact mul_le_of_le_one_right hδ (by rw [div_le_one (by positivity)]; exact one_le_pow₀ (by norm_num))

open Aggregate.Iop.Keccak Aggregate.Iop.Keccak.Top in
theorem bare_live (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (β : Module.Basis (Fin 64) (ZMod 2) K)
    {ly : Layout} (h : Fits ly) (hp : δ < Iop.pass (powG (13 + ly.fv))) {W : ℕ → K} (hW : Item5 β ly W) :
    ¬ Doomed (ENNReal.ofReal δ) (fun o => Slices β ly.mu W o.1 o.2) (Bare.layers (E := E) ly) := by
  have hv := fv_le h
  have hB : Bounds E (13 + ly.fv) (Iop.pass (powG 1) / Fintype.card E) δ := ⟨le_rfl, hδ, hp, by omega, by omega⟩
  unfold Bare.layers Bare.top
  rw [foldl_bind]
  refine draw_live hδ hQ _ fun d => (bares_after d).live hδ ((tracks_after hB h β W d).2 ?_)
  refine (sum_eq_zero fun j hj => ?_).symm
  have hj' := mem_range.1 hj
  have ht : j / 512 < 2 ^ ly.fv := by rw [pow_add] at hj'; omega
  rw [G_bitsOf h _ _ hj']
  simp [(item5_iff (E := E) h β W).1 hW _ ht _ (Nat.mod_lt _ (by norm_num : 0 < 8))]

variable {X} {P : Plan} {cols : ℕ} {a f : Tab K}
theorem closing_live (hcm : Cantor cm) (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (hX : Fit X P cols)
    (hP : P.Ok (Fintype.card E) κ) (g0 : δ < Iop.pass P.g₀) (g1 : δ < Iop.pass P.g₁) {A₀ : Ask P.c₀} {A₁ : Ask P.c₁}
    (h₀ : A₀.Misses) (h₁ : A₁.Misses) (ha : On P.group (range cols) a) (hf : Commits cm P.group (range cols) a f)
    (hW : X.sys.Items1to4 (P.words a)) {bits sample : Linear E} (hb : ¬ Off X (P.words a) bits)
    (hs : ¬ Off X (P.words a) sample) (ab : AffOn (Set.Iio X.ly.mu) bits.2) (as : AffOn (Set.Iio X.ly.mu) sample.2) (τ) :
    ¬ Doomed (ENNReal.ofReal δ) (fun _ => True)
      ((rest X bits sample τ).bind (opening cm P A₀ A₁ (wordE E (range cols) f))) :=
  nd_bind (fun c hc => opening_live hcm hδ hQ hP g0 g1 h₀ h₁ (hX.size ▸ hc.1) (T := Open.flat E P.c₀.n P.k₀ a)
    (fun u hu => by simp [Open.flat, not_lt.2 hu]) ((not_not.1 hc.2).symm.trans (value_words hX a _)) fun pt x hx =>
      (ext_wordE (range_subset_range.2 hX.top.2.2) f x _).trans
        (row_flat (g := P.group) (range_subset_range.2 hX.top.2.2) ha hf pt hx))
    (rest_live X hδ hQ (lay_of_ok hX.ok) hX.three hW hb hs ab as τ)

theorem witness_of {K E E' E4 : Type} [Field K] [Algebra (ZMod 2) K] [Field E] [Field E'] [Field E4] [Algebra E E4]
    [Algebra E' E4] [Algebra K E4] {S : Sys K E E4} {S' : Sys K E' E4} (h1 : S'.ly = S.ly) (h2 : S'.Ms = S.Ms)
    (h3 : S'.ty = S.ty) (h4 : S'.β = S.β) (h5 : S'.stmt = S.stmt) {W : ℕ → K} (h : S.Witness W) : S'.Witness W := by
  unfold Sys.Witness Sys.Items1to4 Sys.Items12 Sys.MW at h ⊢
  rwa [h1, h2, h3, h4, h5]

theorem room : ∀ y ∈ middles ++ highs, y.Laid ∧ (1 / 2 ^ 26 : ℚ) < Iop.pass y.plan.g₀ ∧ (1 / 2 ^ 26 : ℚ) < Iop.pass y.plan.g₁ ∧
    (1 / 2 ^ 26 : ℚ) < Iop.pass (powG (13 + y.ly.fv)) ∧
    CoreWit.Room ⟨0, y.ly, y.MU, y.M, y.lty, y.cols⟩ ⟨y.ly.mu, y.ly.sl, 0, []⟩ := by decide +kernel

theorem middle_live (hcm : Cantor cm) (hδ : 0 ≤ δ) (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (hX : Fit X P cols)
    (hP : P.Ok (Fintype.card E) κ) (c0 : P.c₀.Ok) (c1 : P.c₁.Ok) (g0 : δ < Iop.pass P.g₀) (g1 : δ < Iop.pass P.g₁)
    (gt : δ < Iop.pass (powG (13 + X.ly.fv))) (ha : On P.group (range cols) a) (hf : Commits cm P.group (range cols) a f)
    (hW : X.sys.Witness (P.words a)) : ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (middle cm X P cols f) :=
  nd_bind (fun _ ho => draw_live hδ hQ _ fun _ => closing_live hcm hδ hQ hX hP g0 g1
    (families_misses c0) (families_misses c1) ha hf hW.2.1 (not_not.2 (ring_true _ ho _)) (not_not.2 (by simp [Sys.valueOf]))
    (aff_ringWeight _ _ _) (AffOn.const _ (0 : E)) _) (bare_live hδ hQ _ hX.fits gt hW.2.2)

theorem high_live [Fintype F] (ζ : Module.Basis (Fin 3) K F) (hcm : Cantor cm) (hδ : 0 ≤ δ)
    (hQ : δ < 1 - 3 / (Fintype.card E : ℚ)) (hX : Fit X P cols) (hP : P.Ok (Fintype.card E) κ) (g0 : δ < Iop.pass P.g₀)
    (g1 : δ < Iop.pass P.g₁) (gt : δ < Iop.pass (powG (13 + X.ly.fv))) (ha : On P.group (range cols) a)
    (hf : Commits cm P.group (range cols) a f) (hW : X.sys.Witness (P.words a)) :
    ¬ Doomed (ENNReal.ofReal δ) (fun _ => True) (high cm X P cols f ζ) :=
  draw_live hδ hQ _ fun z => nd_send (X.sys.valueOf (P.words a) (eqPt X.ly.mu (powers z)))
    (nd_bind (fun _ ho => draw_live hδ hQ _ fun _ => closing_live hcm hδ hQ hX hP g0 g1 (uniform_misses _)
      (uniform_misses _) ha hf hW.2.1 (not_not.2 (limbs_true _ ζ ho _)) (not_not.2 rfl) (aff_limbs _ ζ _ _ _)
      (AffOn.eqPt_right _ _) _) (Keccak.layers_complete _ F _ _ _ _ hX.fits hδ gt hW.2.2))

theorem lost_of (X : System K E) (h : X.ly.top - 2 ^ X.ly.sl < 2 ^ X.ly.mu) :
    ∃ Ms stmt, stmt.length = 1 ∧ ∀ W, ¬ { X with Ms := Ms, stmt := stmt }.sys.Witness W := by
  refine ⟨fun _ j _ u => if j = 3 ∧ u = X.ly.top - 2 ^ X.ly.sl then 1 else 0, [1], rfl, fun W hW => ?_⟩
  have h3 := hW.2.1.2.1 0 (Nat.two_pow_pos _)
  have h4 := hW.2.1.2.2 0 (Nat.two_pow_pos _)
  simp only [Sys.MW, System.sys, true_and, ite_mul, one_mul, zero_mul, sum_ite_eq', mem_range, h,
    if_true, map_eq_zero, add_zero, List.getD_cons_zero] at h3 h4
  exact one_ne_zero (h4.symm.trans h3)

/-- A table of words as columns. -/
def columns (n : ℕ) (W : ℕ → K) : Tab K := fun c k => if k < 2 ^ n then W (2 ^ n * c + k) else 0
theorem columns_on (P : Plan) {cols : ℕ} {W : ℕ → K} (h : ∀ u, cols * 2 ^ P.c₀.n ≤ u → W u = 0) :
    On P.group (range cols) (columns P.c₀.n W) := fun c k hc => by
  unfold columns
  split_ifs with hk
  · have := not_lt.1 (mt mem_range.2 (hc.resolve_right (not_le.2 hk)))
    exact h _ (by rw [mul_comm]; exact (Nat.mul_le_mul_left _ this).trans (Nat.le_add_right _ _))
  · rfl
theorem words_columns (P : Plan) {W : ℕ → K} (h : ∀ u, 2 ^ (P.c₀.n + P.k₀) ≤ u → W u = 0) :
    P.words (columns P.c₀.n W) = W := funext fun u => by
  unfold Plan.words columns
  split_ifs with h1 h2
  · rw [Nat.div_add_mod]
  · exact absurd (Nat.mod_lt _ (Nat.two_pow_pos _)) h2
  · exact (h u (not_lt.1 h1)).symm

theorem honest_of (y : Pinned) (l : y.Laid) {Ms stmt} {W : ℕ → Fields.K} (hs : stmt.length ≤ 2 ^ y.ly.sl)
    (hW : (y.system 0 Ms stmt).sys.Witness W) (z : ∀ u, y.ly.top ≤ u → W u = 0) : ∃ f, y.Honest 0 Ms stmt f := by
  have t : y.ly.top ≤ 2 ^ y.ly.mu := Nat.sub_le _ _
  refine ⟨fun x c => enc y.plan.group.logMsg (columns y.plan.c₀.n W c) (Fields.cm x), Nat.two_pow_pos _, hs,
    columns y.plan.c₀.n W, columns_on _ fun u hu => z u (by rwa [← l.2.2.2.1]), fun _ _ _ _ => rfl, ?_⟩
  rwa [words_columns y.plan fun u hu => z u (t.trans (by rwa [← l.2.2.1]))]

theorem honest (y : Pinned) (hy : y ∈ middles ++ highs) : ∃ Ms stmt f, y.Honest 0 Ms stmt f := by
  obtain ⟨l, -, -, -, hR⟩ := room y hy
  exact ⟨CoreWit.stack y.ly, [1], honest_of y l Nat.one_le_two_pow
    (witness_of (S := Pin.sys _ 0 _ _) (Eq.refl y.ly) (Eq.refl (CoreWit.stack y.ly)) (Eq.refl 0) (Eq.refl β)
      (Eq.refl [1]) (CoreWit.table_witness hR 0))
    fun u hu => CoreWit.table_zero hR hu⟩

theorem lost (y : Pinned) (hy : y ∈ middles ++ highs) : ∃ Ms stmt, ∀ f, y.Lost 0 Ms stmt f := by
  obtain ⟨-, -, -, -, hR⟩ := room y hy
  obtain ⟨Ms, stmt, h1, h2⟩ := lost_of (y.system 0 (fun _ _ _ _ => 0) []) (hR.2.1.trans_le (Nat.sub_le _ _))
  exact ⟨Ms, stmt, fun f => ⟨Nat.two_pow_pos _, h1.le.trans Nat.one_le_two_pow, fun a _ => h2 _⟩⟩

theorem live : Live := by
  have hQ : (1 / 2 ^ 26 : ℚ) < 1 - 3 / (Fintype.card Fields.E4 : ℚ) := by rw [Top.card_E4]; norm_num
  refine ⟨fun y hy ty Ms stmt f ⟨h1, h2, a, ha, hf, hW⟩ => ?_, fun F _ _ _ ζ y hy ty Ms stmt f ⟨h1, h2, a, ha, hf, hW⟩ => ?_,
    fun y hy => ⟨honest y hy, lost y hy⟩⟩
  · obtain ⟨l, b, c, d, -⟩ := middles_ok y hy
    obtain ⟨-, g0, g1, gt, -⟩ := room y (List.mem_append_left _ hy)
    rw [← Top.card_E4] at b
    exact middle_live cantor_ok (by positivity) hQ (fit l h1 h2) b c d g0 g1 gt ha hf hW
  · obtain ⟨l, b, -⟩ := highs_ok y hy
    obtain ⟨-, g0, g1, gt, -⟩ := room y (List.mem_append_right _ hy)
    have : CharP F 2 := charP_of_injective_algebraMap (algebraMap Fields.K F).injective 2
    rw [← Top.card_E4] at b
    exact high_live ζ cantor_ok (by positivity) hQ (fit l h1 h2) b g0 g1 gt ha hf hW

end Aggregate.More
