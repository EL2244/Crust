import InstanceStatements
import WiderStatements
import KeyedStatements
/-! The forwarding chain on toy data: |K| = 2^128, 128 columns, t = 127, depth d ≤ 64 and δ = 1/8.
Column p is right for x if it holds a root v of v² + v = x p.  All hypotheses of the main results hold for a prover
that is accepted with probability 1. -/
open Finset LoggedPcdResults
noncomputable section
namespace QuantumRewinding.SquareChain
open Classical Fwd
set_option synthInstance.maxSize 2048

abbrev K := GaloisField 2 128
instance : Fintype K := Fintype.ofFinite _
instance : Inhabited K := ⟨0⟩
theorem card_K : Fintype.card K = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
/-- The map v ↦ v² + v sends 0 and 1 to 0, so it misses a value. -/
theorem rootless : ∃ y : K, ∀ v, v * v + v ≠ y := by
  by_contra c
  push Not at c
  have := (Finite.injective_iff_surjective (f := fun v : K => v * v + v)).2 c (a₁ := 0) (a₂ := 1)
    (by simp [CharTwo.add_self_eq_zero])
  exact zero_ne_one this

variable (d : Fin 65)
abbrev shape : Shape := flatShape K (Fin 128 → K) 127 127 d
def ok (x : Fin 128 → K) (p : Fin 128) (v : K) : Prop := v * v + v = x p
/-- The rules with injective hashes, and the variant whose nodes skip the leaf's Check. -/
abbrev rules : Rules (shape d) (shape d).Code := flat 127 d ok True
abbrev broken : Rules (shape d) (shape d).Code := flat 127 d ok False
/-- The statement p ↦ (w p)² + w p with its witness w. -/
def input (w : Fin 128 → K) : Input (shape d) := flatInput 127 d (fun p => w p * w p + w p) w
variable (w : Fin 128 → K)
abbrev model : Data := (rules d).honest (input d w) fun _ => True
abbrev tree : Tree (model d w) := (rules d).tree ((rules d).path (input d w)) fun _ => True
abbrev prover : (model d w).Adv := (rules d).prover (input d w) _
theorem opens : (rules d).Opens (input d w) := flat_opens 127 d ok True fun _ => rfl
theorem accepted : (model d w).accept (prover d w) = 1 := (chain_complete _ _ (opens d w)).2.1
theorem four_le : 4 ≤ Fintype.card (shape d).K := by rw [show Fintype.card (shape d).K = _ from card_K]; norm_num
theorem noColl : (model d w).NoColl (tree d w) := (flat_instance 127 d ok _ _ True).1

theorem error_le {L T c : ℝ} (L0 : 0 ≤ L) (hL : L ≤ 144) (hT : T ≤ 66 ^ 2) (hc : 2 ^ 127 ≤ c) :
    1.07 * L ^ 2 * chainEps (shape d) + 1 / 8 + T / c ≤ 0.13 := by
  have e : chainEps (shape d) = 1 / 2 ^ 127 := by
    rw [chainEps, show Fintype.card (shape d).K = _ from card_K]; norm_num
  have l := pow_le_pow_left₀ L0 hL 2
  have t : T / c ≤ 66 ^ 2 / 2 ^ 127 := div_le_div₀ (by norm_num) hT (by norm_num) hc
  rw [e]; norm_num at l t ⊢; linarith
theorem error_le' {L T : ℝ} (L0 : 0 ≤ L) (hL : L ≤ 144) (hT : T ≤ 66 ^ 2) :
    1.03 * L ^ 2 * chainEps (shape d) + 1 / 8 + T / (Fintype.card (shape d).K - 2) ≤ 0.13 := by
  refine le_trans ?_ (error_le d L0 hL hT (c := Fintype.card (shape d).K - 2)
    (by rw [show Fintype.card (shape d).K = _ from card_K]; norm_num))
  have : 0 ≤ L ^ 2 * chainEps (shape d) := mul_nonneg (sq_nonneg _) (le_max_of_le_left (by positivity))
  nlinarith
theorem most {a p : ℝ} (e : a = 1) (k : a - p ≤ 0.13) : 0.87 ≤ p := by linarith
theorem d_le : (((shape d).d : ℕ) : ℝ) ≤ 64 := by exact_mod_cast Nat.le_of_lt_succ d.2
theorem lam_le {q qc : ℕ} (hq : q ≤ 65) (hc : qc ≤ 65) : 0 ≤ chainLam (shape d) q qc ∧ chainLam (shape d) q qc ≤ 144 := by
  have a : (q : ℝ) ≤ 65 := by exact_mod_cast hq
  have b : (qc : ℝ) ≤ 65 := by exact_mod_cast hc
  have : √(qc + 2 * ((shape d).d + 1)) ≤ 14 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith [d_le d]⟩
  exact ⟨by rw [chainLam]; positivity, by rw [chainLam]; linarith⟩
theorem q_le (I : Input (shape d)) (ev) : ((rules d).prover I ev).q ≤ 65 := d.2

theorem hyp : (model d w).Hyp := (chain_hypotheses (rules d) _ _ (four_le d) trivial).data
theorem tree_hyp : (tree d w).Hyp := (chain_hypotheses (rules d) _ _ (four_le d) trivial).tree
theorem rb_pos : 0 < (model d w).rb := (hyp d w).rb_pos (default : Rec (shape d) _).1
/-- The bound of main_extraction_bound without its hash term. -/
def bound {M : Data} (Λ : ℝ) (P : Par M) (Φ : FP M) : ℝ :=
  1.03 * Λ ^ 2 * (P.εh + 2 * P.τ0) + Φ.ζ + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
/-- Parameters for Λ ≤ 144. -/
theorem pars : ∃ (P : Par (model d w)) (Φ : FP (model d w)), (P.on (prover d w) (rb_pos d w)).Hyp ∧
    (P.on (prover d w) (rb_pos d w)).Sites ∧ Φ.Hyp P.ν ∧ P.τ0 = 1 / 8 / (7 * 144 ^ 2) ∧ P.εh = chainEps (shape d) ∧
    Φ.Jmax = ⌈Real.logb (5 / 4) (4 * (2 : ℕ) * ((128 : ℕ) + 1) / (1 / 8 / (3 * max ((d : ℕ) : ℝ) 1)))⌉₊ ∧
    ∀ Λ, 0 ≤ Λ → Λ ≤ 144 → bound Λ P Φ ≤ 0.13 := by
  obtain ⟨P, Φ, hP, s, hΦ, e1, e2, e3, k⟩ := par_rounded (hyp d w) (prover d w) (rb_pos d w) (B := 144 ^ 2) (δ := 1 / 8)
    (εh := chainEps (shape d)) (by norm_num) (by norm_num) (by norm_num) (le_max_of_le_left (by positivity))
    (fun _ => by exact_mod_cast Fintype.card_pos) (fun _ => by exact_mod_cast Fintype.card_pos)
    ((rules d).eps_le _ _) (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1)
    (fun z => card_at _ z fun _ a => (mem_filter.1 a).2.1) (np := 128) (fun _ => (card_le_univ _).trans (Fintype.card_fin _).le)
    (Fintype.card_fin _).ge
  refine ⟨P, Φ, hP, s, hΦ, e1, e2, e3, fun Λ l0 l => le_trans ?_
    (k.trans (error_le' d (by norm_num) le_rfl (by linarith [d_le d, show (((model d w).d : ℕ) : ℝ) = (shape d).d from rfl])))⟩
  have : 0 ≤ P.εh + 2 * P.τ0 := add_nonneg hP.εh0 (mul_nonneg zero_le_two hP.τ0.le)
  rw [bound]; gcongr
theorem lam_model {q qc : ℕ} (hq : q ≤ 65) (hc : qc ≤ 65) :
    0 ≤ 2 * q + √(qc + (model d w).rb) ∧ 2 * q + √(qc + (model d w).rb) ≤ 144 := by
  have := lam_le d hq hc
  rwa [← lam_eq (rules d) ((rules d).path (input d w)) fun _ => True] at this
theorem lam_plain : 0 ≤ 2 * (prover d w).q + √(model d w).rb ∧ 2 * (prover d w).q + √(model d w).rb ≤ 144 := by
  simpa using lam_model d w (q_le d (input d w) fun _ => True) (Nat.zero_le 65)

/-- All hypotheses of main_extraction_bound, name_bound and name_bound_read, and at d = 0 of depth_zero_bound_form.
The bound is at most 0.13, so the extractor returns a witness with probability at least 0.87. -/
theorem main_instance : (model d w).accept (prover d w) = 1 ∧
    ∃ (h : (model d w).Hyp) (hr : 0 < (model d w).rb) (P : Par (model d w)) (hP : (P.on (prover d w) hr).Hyp)
      (Φ : FP (model d w)), (P.on (prover d w) hr).Sites ∧ Φ.Hyp P.ν ∧ (tree d w).Hyp ∧
      Par.AdvFinal hP h Φ (tree d w) (prover d w).φ 0 0 0 0 0 ∧ bound (2 * (prover d w).q + √(model d w).rb) P Φ ≤ 0.13 ∧
      0.87 ≤ (Par.extractor hP h Φ).pr (fun o => Par.wit o.1 o.2.1 o.2.2) (prover d w).φ := by
  obtain ⟨P, Φ, hP, s, hΦ, -, -, -, k⟩ := pars d w
  have a := Par.advFinal_seen (hyp d w) (tree_hyp d w) (noColl d w).dg (noColl d w).tr (noColl d w).nm (prover d w).φ hP hΦ
  have k := k _ (lam_plain d w).1 (lam_plain d w).2
  have m := main_extraction_bound (hyp d w) _ _ hP s hΦ (tree_hyp d w) a
  simp only [Hash, mul_zero, add_zero] at m
  exact ⟨accepted d w, hyp d w, _, P, hP, Φ, s, hΦ, tree_hyp d w, a, k, most (accepted d w) (m.trans k)⟩
/-- chain_numbers applies to the prover at depth 64. -/
theorem numbers_instance : ∃ (h : (model 64 w).Hyp) (hr : _) (P : Par _) (hP : (P.on (prover 64 w) hr).Hyp) (Φ : FP _),
    Φ.Hyp P.ν ∧ failure hP h Φ (prover 64 w).φ ≤ 0.16 :=
  chain_numbers ok _ _ (prover 64 w) (show 65 ≤ 2 ^ 60 by norm_num)
/-- All hypotheses of classical_main_extraction, for the d + 1 classical queries of the prover.  The bound is at most 0.13. -/
theorem classical_instance : ∃ (L : Flags (prover d w) 0 (d + 1)) (h : (model d w).Hyp) (hr : 0 < (model d w).rb)
      (P : Par (model d w)) (hP : (P.onF L hr).Hyp) (Φ : FP (model d w)), (P.onF L hr).Sites ∧ Φ.Hyp P.ν ∧ (tree d w).Hyp ∧
      Par.AdvFinal hP h Φ (tree d w) (prover d w).φ 0 0 0 0 0 ∧
      bound (2 * (0 : ℕ) + √((d + 1 : ℕ) + (model d w).rb)) P Φ ≤ 0.13 := by
  obtain ⟨P, Φ, hP, s, hΦ, -, -, -, k⟩ := pars d w
  let L := (rules d).proverFlags (input d w) fun _ => True
  have hP' : (P.onF L (rb_pos d w)).Hyp := hP.onF L _
  have l := lam_model d w (Nat.zero_le 65) (show (d : ℕ) + 1 ≤ 65 from d.2)
  exact ⟨L, hyp d w, _, P, hP', Φ, ⟨s.1, s.2⟩, hΦ, tree_hyp d w, Par.advFinal_seen (hyp d w) (tree_hyp d w) (noColl d w).dg
    (noColl d w).tr (noColl d w).nm _ hP' hΦ, k _ l.1 l.2⟩
/-- The hypotheses of main_extraction_keyed for a key w that fixes the statement.  Every game and the finder have
advantage 0 at each key, so for every distribution of w the mean failure is at most 0.13. -/
theorem keyed_instance : ∃ (h : ∀ w, (model d w).Hyp) (hr : ∀ w, 0 < (model d w).rb) (P : ∀ w, Par (model d w))
    (hP : ∀ w, ((P w).on (prover d w) (hr w)).Hyp) (Φ : ∀ w, FP (model d w)) (J : ℕ) (α : ℝ),
    (∀ w, ((P w).on (prover d w) (hr w)).Sites) ∧ (∀ w, (Φ w).Hyp (P w).ν) ∧ (∀ w, (tree d w).Hyp) ∧ 0 ≤ α ∧
    (∀ w, (model d w).r = 2 ∧ (model d w).d = d ∧ (Φ w).Jmax = J ∧ (tree d w).lb = 2 ∧ 1 + (P w).εh / (P w).τ0 = α) ∧
    (∀ w, Par.AdvFinal (hP w) (h w) (Φ w) (tree d w) (prover d w).φ 0 0 0 0 0) ∧
    ∀ π : (Fin 128 → K) → ℝ, (∀ w, 0 ≤ π w) → ∑ w, π w = 1 → ∑ w, π w * failure (hP w) (h w) (Φ w) (prover d w).φ ≤ 0.13 := by
  have e0 : 0 ≤ chainEps (shape d) := le_max_of_le_left (by positivity)
  choose P Φ hP s hΦ e1 e2 e3 k using pars d
  have a := fun w => Par.advFinal_seen (hyp d w) (tree_hyp d w) (noColl d w).dg (noColl d w).tr (noColl d w).nm
    (prover d w).φ (hP w) (hΦ w)
  have same : ∀ w, (model d w).r = 2 ∧ (model d w).d = d ∧ (Φ w).Jmax = (Φ 0).Jmax ∧ (tree d w).lb = 2 ∧
      1 + (P w).εh / (P w).τ0 = 1 + chainEps (shape d) / (1 / 8 / (7 * 144 ^ 2)) :=
    fun w => ⟨rfl, rfl, (e3 w).trans (e3 0).symm, rfl, by rw [e1, e2]⟩
  refine ⟨hyp d, rb_pos d, P, hP, Φ, _, _, s, hΦ, tree_hyp d, by positivity, same, a, fun π π0 π1 => ?_⟩
  have z : ∀ g : (Fin 128 → K) → ℝ, (∀ w, |g w| ≤ 0) → |∑ w, π w * g w| ≤ 0 := fun g e => by
    simp [fun w => abs_nonpos_iff.1 (e w)]
  have n : ∀ g : (Fin 128 → K) → ℝ, (∀ w, g w ≤ 0) → ∑ w, π w * g w ≤ 0 := fun g e =>
    sum_nonpos fun w _ => mul_nonpos_of_nonneg_of_nonpos (π0 w) (e w)
  refine (main_extraction_keyed π π0 (model d) (hyp d) (prover d) (rb_pos d) P hP s Φ hΦ (tree d) (tree_hyp d) (by positivity) same
    le_rfl (fun i hi j hj => z _ fun w => (a w).dg i hi j ((same w).2.2.1 ▸ hj))
    (fun j hj l hl => z _ fun w => (a w).tr j ((same w).2.2.1 ▸ hj) l hl) (z _ fun w => (a w).nm) (z _ fun w => (a w).nm1)
    (z _ fun w => (a w).nm2) (n _ fun w => (a w).cdg) (n _ fun w => (a w).ctr)).trans ?_
  simp only [Hash, mul_zero, add_zero]
  refine (sum_le_sum fun w _ => mul_le_mul_of_nonneg_left (k w _ (lam_plain d w).1 (lam_plain d w).2) (π0 w)).trans ?_
  rw [← sum_mul, π1, one_mul]

section wider
open WideBottomModel
/-- The extractor of nodes reads the word from the first message. -/
def nodeExt : NExt (wide (model d w)) := (rules d).nodeExt _ _
/-- All hypotheses of forks_plain, forks_flags and main_extraction_later.  The extractor succeeds with probability at
least 0.87. -/
theorem later_instance : let M := wide (model d w); let 𝒜 := prover d w
    ∃ (h : M.Hyp) (hr : 0 < M.rb) (P₀ : WideBottomModel.Par M) (L : Flags 𝒜 0 (d + 1)), let P := P₀.on 𝒜 hr
    ∃ (hP : P.Hyp) (Φ : WideBottomModel.FP M), 0 < P₀.τ0 ∧ P.Sites ∧ (P₀.onF L hr).Sites ∧ Φ.Hyp ∧
      3 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧ (wideT (tree d w)).Hyp ∧ P.Forks 𝒜.φ ((2 * 𝒜.q + √M.rb) ^ 2) ∧
      (P₀.onF L hr).Forks 𝒜.φ ((2 * (0 : ℕ) + √((d + 1 : ℕ) + M.rb)) ^ 2) ∧
      Par.AdvF hP h Φ (wideT (tree d w)) (Par.md1 M) (WideBottomModel.Par.exper M) 𝒜.φ 0 0 0 0 ∧
      (P.nameG.adv 𝒜.φ ≤ 0 ∧ P.nameG1.adv 𝒜.φ ≤ 0 ∧ P.nameG2.adv 𝒜.φ ≤ 0) ∧ ¬ M.bot ∧ ‖𝒜.φ‖ ^ 2 = 1 ∧ ‖pj M.acc 𝒜.φ‖ ^ 2 = 1 ∧
      0.87 ≤ (WideBottomModel.Par.extractor hP h Φ).pr (fun o => WideBottomModel.Par.wit o.1 o.2.1 o.2.2) 𝒜.φ := by
  intro M 𝒜
  have H := Rules.hyp (F := rules d) (out := (rules d).path (input d w)) (four_le d) trivial fun _ => True
  have h : M.Hyp := wide_hyp H.data
  have ht : (wideT (tree d w)).Hyp := wideT_hyp H.tree
  have hr : 0 < M.rb := h.rb_pos (default : Rec (shape d) _).1
  obtain ⟨P, hP, s, e1, e2, e3⟩ := par_all h 𝒜 hr (τ0 := 1 / 2 ^ 24) (εh := chainEps (shape d)) (by norm_num)
    (le_max_of_le_left (by positivity)) ((rules d).eps_le _ _) (C := 64) (by norm_num)
  obtain ⟨Φ, hΦ, f1, f2, f3, -⟩ := WideBottomModel.fp_ex h (ν := (P.on 𝒜 hr).ν)
    (by have := hP.α_pos; rw [WideBottomModel.Par.ν]; positivity) (ζ := 1 / 2 ^ 10) (by norm_num) le_rfl (by norm_num)
    fun _ _ _ => card_le_univ _
  let L := (rules d).proverFlags (input d w) fun _ => True
  have s' : (P.onF L hr).Sites := ⟨s.1, s.2⟩
  have a := Par.advF_inj hP h hΦ ht (Par.md1_ok hP h f3.ge) (Par.exper_prior h) (noColl d w).dg (noColl d w).tr 𝒜.φ
  have n := Par.names_seen hP h (noColl d w).nm 𝒜.φ
  have f := (forks_plain h 𝒜 hr hP.τ0 s).1
  refine ⟨h, hr, P, L, hP, Φ, hP.τ0, s, s', hΦ, f3.ge, ht, f, forks_flags h L hr hP.τ0 s', a, n, id, 𝒜.φ_norm, accepted d w,
    most (accepted d w) ((main_extraction_later hP h hΦ f3.ge ht 𝒜.φ_norm f a n.1 n.2.1 n.2.2 id).trans ?_)⟩
  have c : Fintype.card M.K = 2 ^ 128 := card_K
  have e : chainEps (shape d) = 1 / 2 ^ 127 := by
    rw [chainEps, show Fintype.card (shape d).K = _ from card_K]; norm_num
  have l : (2 * 𝒜.q + √M.rb) ^ 2 ≤ 144 ^ 2 := pow_le_pow_left₀ (lam_plain d w).1 (lam_plain d w).2 2
  have g : (M.d : ℝ) ≤ 64 := d_le d
  simp only [WideBottomModel.Par.on, e1, e2, e3, f1, f2, c, e, mul_zero, add_zero]
  norm_num at l ⊢
  linarith
/-- All hypotheses of programs_chain and whole_chain_bound.  The chain extractor succeeds with probability at least 0.87. -/
theorem whole_instance : let M := wide (model d w); let e := nodeExt d w; let nx := fun _ : M.Item => (some 0, ())
    let 𝒜 := prover d w
    ∃ h : M.Hyp, ¬ M.bot ∧ M.Chain nx ∧ e.Hyp ∧ (wideT (tree d w)).Hyp ∧
    ∃ (P : WideBottomModel.Par M.ext) (hP : P.Hyp) (Φ : WideBottomModel.FP M.ext),
      Φ.Hyp ∧ 2 + (M.d + 1) * (M.r * (1 + P.εh / P.τ0) + 1) ≤ Φ.ν ∧ Φ.ζ = Φ.ζ' ∧ ‖𝒜.φ‖ ^ 2 = 1 ∧
      P.Forks 𝒜.φ (chainLam (shape d) 𝒜.q 0 ^ 2) ∧ Par.AdvLevels hP h.ext Φ e.ext (wideT (tree d w)).ext 𝒜.φ 0 0 0 0 ∧
      (∀ k, (P.keyT nx k).adv 𝒜.φ ≤ 0 ∧ (P.keyR nx k).adv 𝒜.φ ≤ 0) ∧
      0.87 ≤ (Par.chainX hP h.ext Φ e.ext).pr (Par.okSuccess e.ext) 𝒜.φ := by
  intro M e nx 𝒜
  obtain ⟨h, c, he, ht, hr, P, hP, Φ, hΦ, hν, hζ, f, a, n, k⟩ := chain_whole (rules d) _ _ (four_le d) trivial (noColl d w) 𝒜
    (δ := 1 / 8) (by norm_num) (by norm_num)
  have l := lam_le d (q_le d (input d w) fun _ => True) (Nat.zero_le 65)
  have k := k.trans (error_le' d l.1 l.2 (pow_le_pow_left₀ (by positivity) (by linarith [d_le d]) 2))
  exact ⟨h, id, c, he, ht, _, hP, Φ, hΦ, hν, hζ, 𝒜.φ_norm, f, a, n, most (accepted d w) k⟩
/-- All hypotheses of node_bottom_read_bound_form, at depth 64.  The read gives a valid word with probability at least 0.87. -/
theorem one_read_instance : let M := above (model 64 w) none; let t := aboveT (tree 64 w) none; let 𝒜 := prover 64 w
    ∃ h : M.Hyp, M.bot ∧ t.Hyp ∧ ∃ (P : WideBottomModel.Par M) (hP : P.Hyp) (Φ : WideBottomModel.FP M),
      Φ.Hyp ∧ 3 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧ ‖𝒜.φ‖ ^ 2 = 1 ∧ P.Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) ∧
      Par.AdvF hP h Φ t (Par.md1 M) (WideBottomModel.Par.exper M) 𝒜.φ 0 0 0 0 ∧
      (P.nameG.adv 𝒜.φ ≤ 0 ∧ P.nameG1.adv 𝒜.φ ≤ 0 ∧ P.nameG2.adv 𝒜.φ ≤ 0) ∧
      0.87 ≤ P.reader.pr (fun o => o.2 ∈ M.valid o.1.1.1 o.1.1.2.1 o.1.2.1) 𝒜.φ := by
  intro M t 𝒜
  obtain ⟨h, b, ht, hr, P, hP, Φ, hΦ, hν, f, a, n, k⟩ := chain_one_read (rules 64) _ _ (four_le 64) trivial (noColl 64 w) 𝒜
    (δ := 1 / 8) (by norm_num) (by norm_num)
  have r : M.rb = 2 * (63 + 1) := by
    show ((2 : ℕ) : ℝ) * ((63 : ℕ) + 1) = _; norm_num
  have l : Lam 𝒜.q M.rb ≤ 144 := by
    have : √M.rb ≤ 14 := Real.sqrt_le_iff.2 (by rw [r]; norm_num)
    rw [Lam, show 𝒜.q = 65 from rfl]; push_cast; linarith
  have k := k.trans (error_le' 64 (Lam_pos _ hr).le l (show 2 * (((63 : ℕ) : ℝ) + 1) ≤ _ by norm_num))
  have e : pj M.acc = pj (model 64 w).acc := pj_congr fun _ => and_iff_left (show 1 ≤ 64 by norm_num)
  have e : ‖pj M.acc 𝒜.φ‖ ^ 2 = 1 := by rw [e]; exact accepted 64 w
  exact ⟨h, b, ht, _, hP, Φ, hΦ, hν, 𝒜.φ_norm, f, a, n, most e k⟩
end wider

/-- The hypotheses of chain_clock hold at depth 64, and its extractor succeeds with probability at least 0.87. -/
theorem clock_instance : ∃ (h : (model 64 w).Hyp) (P : CPar (model 64 w) (prover 64 w)) (b : P.Hyp) (Φ : FP (model 64 w)),
    0.87 ≤ (APar.extractor (b.apar h) h Φ).pr (fun o => APar.wit o.1 o.2.1 o.2.2) (prover 64 w).φ := by
  obtain ⟨h, P, b, Φ, -, -, -, -, k⟩ := chain_clock (rules 64) _ _ (four_le 64) trivial (noColl 64 w) (prover 64 w)
    (δ := 1 / 8) (by norm_num) (by norm_num) (show 1 ≤ 64 by norm_num) (show 1 ≤ 65 by norm_num)
  have l := lam_le 64 (q_le 64 (input 64 w) fun _ => True) (Nat.zero_le 65)
  have k := k.trans (error_le 64 l.1 l.2 (by linarith [d_le 64])
    (by rw [show Fintype.card (shape 64).K = _ from card_K]; norm_num))
  exact ⟨h, P, b, Φ, most (accepted 64 w) k⟩

/-- A statement in which only the first 63 columns can be right. -/
def cheat : Input (shape d) := flatInput 127 d (fun p => if p < 63 then 0 else rootless.choose) 0
theorem cheat_cols : (∀ w, ¬ (rules d).Rel (cheat d).x w) ∧
    ((63 : ℝ) / 128) ^ 127 ≤ ((rules d).honest (cheat d) fun _ => True).accept ((rules d).prover _ _) := by
  have c : (Iio (63 : Fin 128)).card = 63 := Fin.card_Iio _
  have k := flat_cheat 127 d ok (cheat d).x 0 (Iio 63) (by rw [c]; norm_num)
    (fun p v e => mem_Iio.2 (by_contra fun n => rootless.choose_spec v (e.trans (if_neg n))))
    fun p hp => (by simp : (0 : K) * 0 + 0 = 0).trans (if_pos (mem_Iio.1 hp)).symm
  rw [c] at k
  exact ⟨k.1, le_trans (by norm_num) k.2⟩
/-- The statement has no witness.  Its prover is accepted with positive probability below the error of chain_sound, and with
probability 1 if nodes skip the leaf's Check. -/
theorem cheat_instance : (∀ w, ¬ (rules 64).Rel (cheat 64).x w) ∧
    ((63 : ℝ) / 128) ^ 127 ≤ ((rules 64).honest (cheat 64) fun _ => True).accept ((rules 64).prover _ _) ∧
    ((rules 64).honest (cheat 64) fun _ => True).accept ((rules 64).prover _ _) ≤ 0.13 ∧
    ((broken 64).honest (cheat 64) fun a => ∀ x w, ((broken 64).path (cheat 64) a).ct 0 = .inl x → ¬ (broken 64).Rel x w).accept
      ((broken 64).prover _ _) = 1 := by
  have l := lam_le 64 (q_le 64 (cheat 64) fun _ => True) (Nat.zero_le 65)
  exact ⟨(cheat_cols 64).1, (cheat_cols 64).2, (chain_sound (rules 64) ((rules 64).path (cheat 64)) _ (four_le 64) trivial (flat_instance 127 _ ok _ _ True).1 _
    (δ := 1 / 8) (by norm_num) (by norm_num) fun _ x w _ (e : Sum.inl (cheat 64).x = Sum.inl x) => Sum.inl.inj e ▸ (cheat_cols 64).1 w).trans
      (error_le' 64 l.1 l.2 (by linarith [d_le 64])), chain_broken _ _ id (show 64 ≠ 0 by norm_num) (cheat_cols 64).1⟩

/-- A root and 127 openings in a binary tree over 128 columns, with digests in K, fit into 3559 symbols. -/
theorem short_fits : Nonempty (Short K K 127 7 ↪ (Fin 3559 → K)) := by
  refine Function.Embedding.nonempty_of_card_le ?_
  simp only [Fintype.card_prod, Fintype.card_sum, Fintype.card_fun, Fintype.card_fin, Fintype.card_bool]
  have c : 2 ^ 7 ≤ Fintype.card K := by rw [card_K]; norm_num
  generalize Fintype.card K = n at c
  have a : n + n * n ≤ n ^ 3 := by nlinarith [Nat.mul_le_mul c c, Nat.mul_le_mul_left (n * n) c]
  calc (n + n * n) * (2 ^ 7 * (n + n * n) ^ (7 + 2)) ^ 127 ≤ n ^ 3 * (n * (n ^ 3) ^ (7 + 2)) ^ 127 := by gcongr
    _ = n ^ 3559 := by rw [← pow_mul, ← pow_succ', ← pow_mul, ← pow_add]
abbrev treeShape : Shape := merkleShape K ((Fin 7 → Bool) → K) K K 3559 127 7 64
variable {Nm : Type} [Fintype Nm] (hdg htr : treeShape.Str → K) (hnm : (treeShape.sig Nm Unit).Cont → Nm)
  (f : (Fin 7 → Bool) → K)
abbrev treeRules : Rules treeShape Nm := merkle short_fits.some (fun x p v => v * v + v = x p) hdg htr hnm
def treeInput : Input treeShape := merkleInput short_fits.some htr f fun p => f p * f p + f p
/-- With a binary Merkle tree and any hashes, the hypotheses of chain_complete and chain_numbers_hash hold. -/
theorem tree_instance : let F := treeRules hdg htr hnm; let I := treeInput htr f
    let M := F.honest I fun _ => True; let 𝒜 := F.prover I fun _ => True
    F.Opens I ∧ M.accept 𝒜 = 1 ∧ ∃ (h : M.Hyp) (hr : _) (P : Par _) (hP : (P.on 𝒜 hr).Hyp) (Φ : FP _), Φ.Hyp P.ν ∧
      ∀ ε, Par.AdvFinal hP h Φ (F.tree _ _) 𝒜.φ ε ε ε ε ε → failure hP h Φ 𝒜.φ ≤ 0.16 + 65 * (75 + 32 * (8 : ℕ)) * ε := by
  intro F I M 𝒜
  have o : F.Opens I := merkle_opens _ _ hdg htr hnm f fun _ => rfl
  exact ⟨o, (chain_complete F I o).2.1, chain_numbers_hash F _ _ trivial card_K rfl rfl (by simp) 𝒜
    (show 65 ≤ 2 ^ 60 by norm_num)⟩

end QuantumRewinding.SquareChain
