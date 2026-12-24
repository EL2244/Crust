import InstanceStatements
import WiderStatements
import DefinitionStatements
/-! Closed toy systems that meet all hypotheses of the theorems in the wider model.  In each the prover is accepted with
probability 1, the bound of the theorem is at most 0.13, and so the extractor succeeds with probability at least 0.87. -/
open Finset QuantumRewinding
noncomputable section
namespace LoggedPcdResults.WideInstances
open Classical WideBottomModel.Par
set_option synthInstance.maxSize 2048

section bounds
variable {M : WideBottomModel.Data} (P : WideBottomModel.Par M) (Φ : WideBottomModel.FP M) (B : ℝ)
/-- The bounds of main_extraction_later, depth_zero_later, node_bottom_read_bound_form and whole_chain_bound at Hash = 0. -/
def mainErr : ℝ := 1.03 * B * (P.εh + 2 * P.τ0) + Φ.ζ + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
def zeroErr : ℝ := 1.03 * B * (P.εh + P.τ0) + Φ.ζ
def readErr : ℝ := 1.03 * B * (P.εh + 2 * P.τ0) + Φ.ζ' + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
  + ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2))
def wholeErr (P : WideBottomModel.Par M.ext) (Φ : WideBottomModel.FP M.ext) (B : ℝ) : ℝ :=
  1.03 * B * (P.εh + 2 * P.τ0) + (M.d + 2) ^ 2 / 2 * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ)
end bounds

section rounded
open WideBottomModel
variable {M : WideBottomModel.Data} [Fintype M.Msg] [Nonempty M.Slot] [Nonempty M.Idx] (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val)
  (hr : 0 < M.rb) {εh δ : ℝ} (h0 : 0 ≤ εh) (he : ∀ z, Fintype.card M.Slot * dens M.ok z * M.eps z ≤ εh) (δ0 : 0 < δ)
  (δ1 : δ ≤ 1) {t : WideBottomModel.Tree M} (ht : t.Hyp) (i1 : Function.Injective M.hdg) (i2 : Function.Injective t.htr)
  (i3 : Set.InjOn M.hnm M.seen)
include h hr h0 he δ0 δ1 ht i1 i2 i3
/-- node_bottom_read_bound_form with one slack δ, for hashes without collisions. -/
theorem read_slack (bt : M.bot) : ∃ (P : WideBottomModel.Par M) (hP : P.Hyp) (Φ : WideBottomModel.FP M), Φ.Hyp ∧
    3 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧ P.Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) ∧ AdvF hP h Φ t (md1 M) (exper M) 𝒜.φ 0 0 0 0 ∧
    ‖pj M.acc 𝒜.φ‖ ^ 2 - P.reader.pr (fun o => o.2 ∈ M.valid o.1.1.1 o.1.1.2.1 o.1.2.1) 𝒜.φ
      ≤ readErr P Φ (Lam 𝒜.q M.rb ^ 2) ∧
    readErr P Φ (Lam 𝒜.q M.rb ^ 2) ≤ 1.03 * Lam 𝒜.q M.rb ^ 2 * εh + δ + 2 * (M.d + 1) / (Fintype.card M.K - 2) := by
  have B0 : 0 < Lam 𝒜.q M.rb ^ 2 := pow_pos (Lam_pos _ hr) 2
  have d0 : (1 : ℝ) ≤ M.d + 1 := by simp
  obtain ⟨C, c1, c2⟩ := turns (e := δ / (3 * (M.d + 1))) (by positivity)
  obtain ⟨P, hP, s, e1, e2, e3⟩ := par_all h 𝒜 hr (τ0 := δ / (7 * Lam 𝒜.q M.rb ^ 2)) (by positivity) h0 he c1
  obtain ⟨Φ, hΦ, -, f2, f3, -⟩ := WideBottomModel.fp_ex h (ν := (P.on 𝒜 hr).ν)
    (by have := hP.α_pos; rw [WideBottomModel.Par.ν]; positivity) (ζ := δ / (3 * (M.d + 1))) (by positivity) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) fun _ _ _ => card_le_univ _
  obtain ⟨n0, n1, n2⟩ := names_seen hP h i3 𝒜.φ
  have a := advF_inj hP h hΦ ht (md1_ok hP h f3.ge) (exper_prior h) i1 i2 𝒜.φ
  have f := forks_on h 𝒜 hr hP.τ0 s
  refine ⟨_, hP, Φ, hΦ, f3.ge, f, a, (node_bottom_read_bound_form hP h hΦ f3.ge ht 𝒜.φ_norm f a n0 n1 n2 bt).trans_eq
    (by simp only [readErr, mul_zero, add_zero]), ?_⟩
  simp only [readErr, WideBottomModel.Par.on, e1, e2, e3, f2]
  have a : Lam 𝒜.q M.rb ^ 2 * (δ / (7 * Lam 𝒜.q M.rb ^ 2)) = δ / 7 := by
    have := (Lam_pos 𝒜.q hr).ne'; field_simp
  have b : (M.d + 1) * (δ / (3 * (M.d + 1))) = δ / 3 := by field_simp
  have c := mul_le_mul_of_nonneg_left c2 (zero_le_one.trans d0)
  have e : 2 * (M.d + 1) / (Fintype.card M.K - 2 : ℝ) = (M.d + 1) * (2 / (Fintype.card M.K - 2)) := by ring
  nlinarith
variable (lf : ¬ M.bot)
include lf
/-- whole_chain_bound with one slack δ, for hashes without collisions. -/
theorem whole_slack {nx : M.Item → M.Idx × M.Slot} (ch : M.Chain nx) {e : NExt M} (ne : e.Hyp) :
    ∃ (P : WideBottomModel.Par M.ext) (hP : P.Hyp) (Φ : WideBottomModel.FP M.ext), Φ.Hyp ∧
    2 + (M.d + 1) * (M.r * (1 + P.εh / P.τ0) + 1) ≤ Φ.ν ∧ Φ.ζ = Φ.ζ' ∧ P.Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) ∧
    AdvLevels hP h.ext Φ e.ext t.ext 𝒜.φ 0 0 0 0 ∧ (∀ k, (P.keyT nx k).adv 𝒜.φ ≤ 0 ∧ (P.keyR nx k).adv 𝒜.φ ≤ 0) ∧
    ‖pj M.acc 𝒜.φ‖ ^ 2 - (chainX hP h.ext Φ e.ext).pr (okSuccess e.ext) 𝒜.φ ≤ wholeErr P Φ (Lam 𝒜.q M.rb ^ 2) ∧
    wholeErr P Φ (Lam 𝒜.q M.rb ^ 2) ≤ 1.03 * Lam 𝒜.q M.rb ^ 2 * εh + δ + (M.d + 2) ^ 2 / (Fintype.card M.K - 2) := by
  have B0 : 0 < Lam 𝒜.q M.rb ^ 2 := pow_pos (Lam_pos _ hr) 2
  have d0 : (1 : ℝ) ≤ (M.d + 2) ^ 2 := one_le_pow₀ (by linarith [Nat.cast_nonneg (α := ℝ) M.d])
  have lv := h.lev lf ch
  obtain ⟨C, c1, c2⟩ := turns (e := δ / (3 * (M.d + 2) ^ 2)) (by positivity)
  obtain ⟨P, hP, s, e1, e2, e3⟩ := par_all (M := M.ext) h.ext 𝒜 hr (τ0 := δ / (7 * Lam 𝒜.q M.rb ^ 2)) (by positivity) h0 he c1
  obtain ⟨Φ, hΦ, f1, f2, f3, -⟩ := WideBottomModel.fp_ex h.ext (ν := 2 + (M.d + 1) * (M.r * (P.on 𝒜 hr).α + 1))
    (by have := hP.α_pos; positivity) (ζ := δ / (M.d + 2) ^ 2) (by positivity) le_rfl
    (by rw [div_le_one (by positivity)]; linarith) fun _ _ _ => card_le_univ _
  have f := forks_on h.ext 𝒜 hr hP.τ0 s
  have n := keys_seen hP h lf ch i3 𝒜.φ
  have a : AdvLevels hP h.ext Φ e.ext t.ext 𝒜.φ 0 0 0 0 := ⟨le_rfl, le_rfl,
      fun j _ => advF_inj hP h.ext hΦ ht.ext (md2_ok hP h.ext lv f3.ge j)
        (prior_pick (st_le hP h.ext _ lv hΦ f3.ge j) j) i1 i2 _,
      fun j j' _ _ => advF_inj hP h.ext hΦ ht.ext (md1_ok hP h.ext (ν_le hP f3.ge))
        (prior_pick (failp_le hP h.ext _ lv hΦ f3.ge j) j') i1 i2 _,
      (Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, _, _, a, b⟩ => a (i1 b)).le⟩
  refine ⟨_, hP, Φ, hΦ, f3.ge, f1.trans f2.symm, f, a, n, (whole_chain_bound h lf ch hP hΦ f3.ge ht (f1.trans f2.symm) ne
    𝒜.φ_norm f a (fun k _ => (n k).1) fun k _ => (n k).2).trans_eq (by simp only [wholeErr, mul_zero, add_zero]; rfl), ?_⟩
  simp only [wholeErr, WideBottomModel.Par.on, e1, e2, e3, f1]
  have a : Lam 𝒜.q M.rb ^ 2 * (δ / (7 * Lam 𝒜.q M.rb ^ 2)) = δ / 7 := by
    have := (Lam_pos 𝒜.q hr).ne'; field_simp
  have b : (M.d + 2) ^ 2 * (δ / (M.d + 2) ^ 2) = δ := by field_simp
  have b' : (M.d + 2) ^ 2 * (δ / (3 * (M.d + 2) ^ 2)) = δ / 3 := by field_simp
  have c := mul_le_mul_of_nonneg_left c2 (zero_le_one.trans d0)
  have e : (M.d + 2) ^ 2 / (Fintype.card M.K - 2 : ℝ) = (M.d + 2) ^ 2 / 2 * (2 / (Fintype.card M.K - 2)) := by ring
  nlinarith
/-- main_extraction_later with one slack δ, for hashes without collisions. -/
theorem main_slack : ∃ (P₀ : WideBottomModel.Par M) (hP : (P₀.on 𝒜 hr).Hyp) (Φ : WideBottomModel.FP M),
    (P₀.on 𝒜 hr).Sites ∧ Φ.Hyp ∧ 3 + M.r * (1 + P₀.εh / P₀.τ0) ≤ Φ.ν ∧ AdvF hP h Φ t (md1 M) (exper M) 𝒜.φ 0 0 0 0 ∧
    ‖pj M.acc 𝒜.φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) 𝒜.φ
      ≤ mainErr (P₀.on 𝒜 hr) Φ (Lam 𝒜.q M.rb ^ 2) ∧
    mainErr (P₀.on 𝒜 hr) Φ (Lam 𝒜.q M.rb ^ 2) ≤ 1.03 * Lam 𝒜.q M.rb ^ 2 * εh + δ + 2 * M.d / (Fintype.card M.K - 2) := by
  have B0 : 0 < Lam 𝒜.q M.rb ^ 2 := pow_pos (Lam_pos _ hr) 2
  have m : (1 : ℝ) ≤ max (M.d : ℝ) 1 := le_max_right _ _
  obtain ⟨C, c1, c2⟩ := turns (e := δ / (30 * max (M.d : ℝ) 1)) (by positivity)
  obtain ⟨P, hP, s, e1, e2, e3⟩ := par_all h 𝒜 hr (τ0 := δ / (7 * Lam 𝒜.q M.rb ^ 2)) (by positivity) h0 he c1
  obtain ⟨Φ, hΦ, f1, f2, f3, -⟩ := WideBottomModel.fp_ex h (ν := (P.on 𝒜 hr).ν)
    (by have := hP.α_pos; rw [WideBottomModel.Par.ν]; positivity) (ζ := δ / 3) (ζ' := δ / (3 * max (M.d : ℝ) 1))
    (by positivity) (div_le_div_of_nonneg_left δ0.le (by norm_num) (by linarith)) (by linarith) fun _ _ _ => card_le_univ _
  obtain ⟨n0, n1, n2⟩ := names_seen hP h i3 𝒜.φ
  have a := advF_inj hP h hΦ ht (md1_ok hP h f3.ge) (exper_prior h) i1 i2 𝒜.φ
  refine ⟨P, hP, Φ, s, hΦ, f3.ge, a,
    (main_extraction_later hP h hΦ f3.ge ht 𝒜.φ_norm (forks_on h 𝒜 hr hP.τ0 s) a n0 n1 n2 lf).trans_eq
      (by simp only [mainErr, mul_zero, add_zero]), ?_⟩
  simp only [mainErr, WideBottomModel.Par.on, e1, e2, e3, f1, f2]
  exact rounded_term δ0 B0 fun d0 => by
    have e : max (M.d : ℝ) 1 = M.d := max_eq_left (by exact_mod_cast Nat.pos_of_ne_zero d0)
    exact ⟨by rw [e], e ▸ c2⟩
/-- depth_zero_later with one slack δ, for hashes without collisions. -/
theorem zero_slack (d : M.d = 0) : ∃ (P : WideBottomModel.Par M) (hP : P.Hyp) (Φ : WideBottomModel.FP M),
    Φ.Hyp ∧ 1 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧ P.Forks 𝒜.φ (Lam 𝒜.q M.rb ^ 2) ∧
    AdvF hP h Φ t (md0 M) (pickL M 0) 𝒜.φ 0 0 0 0 ∧ P.nameG.adv 𝒜.φ ≤ 0 ∧
    ‖pj M.acc 𝒜.φ‖ ^ 2 - (flat hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) 𝒜.φ ≤ zeroErr P Φ (Lam 𝒜.q M.rb ^ 2) ∧
    zeroErr P Φ (Lam 𝒜.q M.rb ^ 2) ≤ 1.03 * Lam 𝒜.q M.rb ^ 2 * εh + δ := by
  have B0 : 0 < Lam 𝒜.q M.rb ^ 2 := pow_pos (Lam_pos _ hr) 2
  obtain ⟨P, hP, s, e1, e2, -⟩ := par_all h 𝒜 hr (τ0 := δ / (7 * Lam 𝒜.q M.rb ^ 2)) (by positivity) h0 he le_rfl
  obtain ⟨Φ, hΦ, f1, -, f3, -⟩ := WideBottomModel.fp_ex h (ν := 1 + M.r * (P.on 𝒜 hr).α)
    (by have := hP.α_pos; positivity) (ζ := δ / 3) (ζ' := δ / 3) (by positivity) le_rfl (by linarith)
    fun _ _ _ => card_le_univ _
  have n0 := (names_seen hP h i3 𝒜.φ).1
  have a := advF_inj hP h hΦ ht (md0_ok hP h f3.ge) pick0 i1 i2 𝒜.φ
  have f := forks_on h 𝒜 hr hP.τ0 s
  refine ⟨_, hP, Φ, hΦ, f3.ge, f, a, n0,
    ((depth_zero_later hP h d lf hΦ f3.ge ht).2 _ 𝒜.φ_norm _ f _ _ _ _ _ a n0).trans_eq
      (by simp only [zeroErr, mul_zero, add_zero]), ?_⟩
  simp only [zeroErr, WideBottomModel.Par.on, e1, e2, f1]
  have : Lam 𝒜.q M.rb ^ 2 * (δ / (7 * Lam 𝒜.q M.rb ^ 2)) = δ / 7 := by
    have := (Lam_pos 𝒜.q hr).ne'; field_simp
  nlinarith
end rounded

/-- The field with 2^128 elements. -/
abbrev K := GaloisField 2 128
instance : Fintype K := Fintype.ofFinite _
instance : Inhabited K := ⟨0⟩
theorem card_K : Fintype.card K = 2 ^ 128 := by
  rw [← Nat.card_eq_fintype_card]; exact GaloisField.card 2 128 (by norm_num)
theorem four_le : 4 ≤ Fintype.card K := by rw [card_K]; norm_num
theorem small {q : ℕ} {rb n : ℝ} (hq : q ≤ 65) (hr : rb ≤ 130) (hn : n ≤ 66 ^ 2) :
    1.03 * Lam q rb ^ 2 * max ((1 / 2) ^ 127) (1 / (Fintype.card K : ℝ)) + 1 / 8 + n / (Fintype.card K - 2) ≤ 0.13 := by
  have c : (q : ℝ) ≤ 65 := by exact_mod_cast hq
  have r : √rb ≤ 12 := Real.sqrt_le_iff.2 ⟨by norm_num, by linarith⟩
  have l : Lam q rb ^ 2 ≤ 142 ^ 2 := pow_le_pow_left₀ (by unfold Lam; positivity) (by unfold Lam; linarith) 2
  rw [card_K]
  norm_num at l hn ⊢
  linarith

section chain
open Fwd
variable (d : ℕ)
/-- The forwarding chain of depth d over K: 256 columns, 127 openings, and a column v is right for x if x v = 1. -/
abbrev shape : Shape := flatShape K K 255 127 d
abbrev rules : Rules (shape d) (shape d).Code := Fwd.flat 127 d (fun x _ v => x * v = 1) True
/-- The statement 1 with the string (1, …, 1). -/
def input : Input (shape d) := flatInput 127 d 1 fun _ => 1
abbrev base : Data := (rules d).honest (input d) fun _ => True
abbrev baseTree : Tree (base d) := (rules d).tree _ _
/-- The chain in the wider model, and the same paths without their leaf. -/
abbrev chain : WideBottomModel.Data := WideBottomModel.wide (base d)
abbrev chainTree : WideBottomModel.Tree (chain d) := WideBottomModel.wideT (baseTree d)
abbrev nodes : WideBottomModel.Data := WideBottomModel.above (base d) none
abbrev nodesTree : WideBottomModel.Tree (nodes d) := WideBottomModel.aboveT (baseTree d) none
/-- The honest prover, with d + 1 classical queries. -/
def prover : (base d).Adv := (rules d).prover (input d) _
def proverFlags : Flags (prover d) 0 (d + 1) := (rules d).proverFlags (input d) _
theorem spec_hyp : ((rules d).spec ((rules d).path (input d)) fun _ => True).Hyp := Rules.hyp four_le trivial _
theorem chain_hyp : (chain d).Hyp := WideBottomModel.wide_hyp (M := base d) (spec_hyp d).data
theorem chainTree_hyp : (chainTree d).Hyp := WideBottomModel.wideT_hyp (t := baseTree d) (spec_hyp d).tree
theorem noColl : (base d).NoColl (baseTree d) := (flat_instance 127 d _ _ _ True).1
theorem accepted : ‖pj (base d).acc (prover d).φ‖ ^ 2 = 1 :=
  Rules.accepted (fun _ => trivial) (.inl (flat_opens 127 d _ True fun _ => one_mul 1))
/-- The relation is not trivial: the statement 0 has no witness, and an empty table gives no witness for any statement. -/
theorem rel_nontrivial : (∀ w, ¬ (rules d).Rel 0 w) ∧ ∀ x, ¬ (rules d).Rel x fun p => cols (M := chain d) (fun _ _ => none) 0 p :=
  ⟨(flat_cheat 127 d _ 0 0 ∅ (by norm_num) (fun _ v e => by simp at e) (by simp)).1, fun x r => by
    have := r.trans (Nat.mul_le_mul_left 2 (card_le_card (t := ∅) fun p hp => by
      simp only [mem_filter] at hp
      obtain ⟨v, (a : Sum.inr 0 = Sum.inr v), b⟩ := hp.2
      cases a; simp at b))
    simp at this⟩
theorem rb_pos : 0 < (chain d).rb := (chain_hyp d).rb_pos (default : Rec (shape d) _).1
theorem rb_eq : (chain d).rb = 2 * (d + 1) := (rules d).rb_eq ((rules d).path (input d)) fun _ => True

/-- Depth 64: the hypotheses of main_extraction_later, programs_wide, final_measurement, forks_plain and forks_flags. -/
theorem main_instance : ∃ (h : (chain 64).Hyp) (hr : 0 < (chain 64).rb) (P : WideBottomModel.Par (chain 64))
    (hP : (P.on (prover 64) hr).Hyp) (Φ : WideBottomModel.FP (chain 64)),
    Φ.Hyp ∧ 3 + (chain 64).r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧ (chainTree 64).Hyp ∧ ¬ (chain 64).bot ∧ 0 < P.τ0 ∧
    (P.on (prover 64) hr).Sites ∧ (P.onF (proverFlags 64) hr).Sites ∧
    (P.on (prover 64) hr).Forks (prover 64).φ (Lam 65 130 ^ 2) ∧ ‖(prover 64).φ‖ ^ 2 = 1 ∧
    AdvF hP h Φ (chainTree 64) (md1 _) (exper _) (prover 64).φ 0 0 0 0 ∧
    (P.on (prover 64) hr).nameG.adv (prover 64).φ ≤ 0 ∧ (P.on (prover 64) hr).nameG1.adv (prover 64).φ ≤ 0 ∧
    (P.on (prover 64) hr).nameG2.adv (prover 64).φ ≤ 0 ∧ ‖pj (chain 64).acc (prover 64).φ‖ ^ 2 = 1 ∧
    mainErr (P.on (prover 64) hr) Φ (Lam 65 130 ^ 2) ≤ 0.13 ∧
    0.87 ≤ (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) (prover 64).φ := by
  have h := chain_hyp 64
  have r : (chain 64).rb = 130 := by rw [rb_eq]; norm_num
  obtain ⟨P, hP, Φ, s, hΦ, ν, a, k, k'⟩ := main_slack h (prover 64) (rb_pos 64) (εh := chainEps (shape 64)) (δ := 1 / 8)
    (le_max_of_le_left (by positivity)) ((rules 64).eps_le _ _) (by norm_num) (by norm_num) (chainTree_hyp 64)
    (noColl 64).dg (noColl 64).tr (noColl 64).nm id
  obtain ⟨n0, n1, n2⟩ := names_seen hP h (noColl 64).nm (prover 64).φ
  have f := forks_on h (prover 64) _ hP.τ0 s
  have b := k'.trans (small (q := 65) le_rfl r.le (n := 2 * (64 : ℕ)) (by norm_num))
  have e : ‖pj (chain 64).acc (prover 64).φ‖ ^ 2 = 1 := accepted 64
  have c := k.trans b
  rw [congrArg (Lam _) r] at f b
  exact ⟨h, _, P, hP, Φ, hΦ, ν, chainTree_hyp 64, id, hP.τ0, s, ⟨s.1, s.2⟩, f, (prover 64).φ_norm, a, n0, n1, n2, e,
    b, by linarith⟩

/-- Depth 0: the hypotheses of depth_zero_later and later_programs, for the leaf with 127 openings. -/
theorem zero_instance : ∃ (h : (chain 0).Hyp) (P : WideBottomModel.Par (chain 0)) (hP : P.Hyp)
    (Φ : WideBottomModel.FP (chain 0)), (chain 0).d = 0 ∧ ¬ (chain 0).bot ∧ Φ.Hyp ∧
    1 + (chain 0).r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧ (chainTree 0).Hyp ∧ ‖(prover 0).φ‖ ^ 2 = 1 ∧
    P.Forks (prover 0).φ (Lam 1 2 ^ 2) ∧ AdvF hP h Φ (chainTree 0) (md0 _) (pickL _ 0) (prover 0).φ 0 0 0 0 ∧
    P.nameG.adv (prover 0).φ ≤ 0 ∧ ‖pj (chain 0).acc (prover 0).φ‖ ^ 2 = 1 ∧ zeroErr P Φ (Lam 1 2 ^ 2) ≤ 0.13 ∧
    0.87 ≤ (WideBottomModel.Par.flat hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) (prover 0).φ := by
  have h := chain_hyp 0
  have r : (chain 0).rb = 2 := by rw [rb_eq]; norm_num
  obtain ⟨P, hP, Φ, hΦ, ν, f, a, n0, k, k'⟩ := zero_slack h (prover 0) (rb_pos 0) (εh := chainEps (shape 0)) (δ := 1 / 8)
    (le_max_of_le_left (by positivity)) ((rules 0).eps_le _ _) (by norm_num) (by norm_num) (chainTree_hyp 0)
    (noColl 0).dg (noColl 0).tr (noColl 0).nm id rfl
  have c := small (q := 1) (rb := (chain 0).rb) (by norm_num) (by rw [r]; norm_num) (n := 0) (by norm_num)
  rw [zero_div, add_zero] at c
  have b := k'.trans c
  have c := k.trans b
  have e : ‖pj (chain 0).acc (prover 0).φ‖ ^ 2 = 1 := accepted 0
  rw [r] at f b
  exact ⟨h, P, hP, Φ, rfl, id, hΦ, ν, chainTree_hyp 0, (prover 0).φ_norm, f, a, n0, e, b, by linarith⟩

/-- The 64 nodes above the leaf: the hypotheses of node_bottom_read_bound_form. -/
theorem read_instance : ∃ (h : (nodes 64).Hyp) (P : WideBottomModel.Par (nodes 64)) (hP : P.Hyp)
    (Φ : WideBottomModel.FP (nodes 64)), (nodes 64).bot ∧ Φ.Hyp ∧ 3 + (nodes 64).r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧
    (nodesTree 64).Hyp ∧ ‖(prover 64).φ‖ ^ 2 = 1 ∧ P.Forks (prover 64).φ (Lam 65 128 ^ 2) ∧
    AdvF hP h Φ (nodesTree 64) (md1 _) (exper _) (prover 64).φ 0 0 0 0 ∧ P.nameG.adv (prover 64).φ ≤ 0 ∧
    P.nameG1.adv (prover 64).φ ≤ 0 ∧ P.nameG2.adv (prover 64).φ ≤ 0 ∧ ‖pj (nodes 64).acc (prover 64).φ‖ ^ 2 = 1 ∧
    readErr P Φ (Lam 65 128 ^ 2) ≤ 0.13 ∧ 0.87 ≤ P.reader.pr (fun o => o.2 ∈ (nodes 64).valid o.1.1.1 o.1.1.2.1 o.1.2.1) (prover 64).φ := by
  obtain ⟨h, bt, ht, hr, -⟩ := chain_one_read (rules 64) _ _ four_le trivial (noColl 64)
    (prover 64) (δ := 1 / 8) (by norm_num) (by norm_num)
  have nm : Set.InjOn (nodes 64).hnm (nodes 64).seen := (noColl 64).nm.mono WideBottomModel.above_seen
  obtain ⟨P, hP, Φ, hΦ, ν, f, a, k, k'⟩ := read_slack h (prover 64) hr (εh := chainEps (shape 64)) (δ := 1 / 8)
    (le_max_of_le_left (by positivity)) ((rules 64).eps_le _ _) (by norm_num) (by norm_num) ht (noColl 64).dg (noColl 64).tr nm bt
  obtain ⟨n0, n1, n2⟩ := names_seen hP h nm (prover 64).φ
  have r : (nodes 64).rb = 128 := by
    show ((2 : ℕ) : ℝ) * ((64 - 1 : ℕ) + 1) = 128
    norm_num
  have b := k'.trans (small (q := 65) (rb := (nodes 64).rb) le_rfl (by rw [r]; norm_num) (n := 2 * ((64 - 1 : ℕ) + 1))
    (by norm_num))
  have c := k.trans b
  have e : ‖pj (nodes 64).acc (prover 64).φ‖ ^ 2 = 1 := by
    rw [pj_congr (p := (nodes 64).acc) (q := (base 64).acc) fun b => and_iff_left (show 1 ≤ 64 by norm_num)]
    exact accepted 64
  rw [r] at f b
  exact ⟨h, _, hP, Φ, bt, hΦ, ν, ht, (prover 64).φ_norm, f, a, n0, n1, n2, e, b, by linarith⟩

/-- Depth 64: the hypotheses of whole_chain_bound and programs_chain. -/
theorem whole_instance : ∃ (h : (chain 64).Hyp) (nx : (chain 64).Item → (chain 64).Idx × (chain 64).Slot)
    (e : WideBottomModel.NExt (chain 64)) (P : WideBottomModel.Par (chain 64).ext) (hP : P.Hyp)
    (Φ : WideBottomModel.FP (chain 64).ext), ¬ (chain 64).bot ∧ (chain 64).Chain nx ∧ e.Hyp ∧ (chainTree 64).Hyp ∧ Φ.Hyp ∧
    2 + ((chain 64).d + 1) * ((chain 64).r * (1 + P.εh / P.τ0) + 1) ≤ Φ.ν ∧ Φ.ζ = Φ.ζ' ∧ ‖(prover 64).φ‖ ^ 2 = 1 ∧
    P.Forks (prover 64).φ (Lam 65 130 ^ 2) ∧ AdvLevels hP h.ext Φ e.ext (chainTree 64).ext (prover 64).φ 0 0 0 0 ∧
    (∀ k, (P.keyT nx k).adv (prover 64).φ ≤ 0 ∧ (P.keyR nx k).adv (prover 64).φ ≤ 0) ∧
    ‖pj (chain 64).acc (prover 64).φ‖ ^ 2 = 1 ∧ wholeErr P Φ (Lam 65 130 ^ 2) ≤ 0.13 ∧
    0.87 ≤ (chainX hP h.ext Φ e.ext).pr (okSuccess e.ext) (prover 64).φ := by
  obtain ⟨h, ch, he, ht, -⟩ := chain_whole (rules 64) _ _ four_le trivial (noColl 64)
    (prover 64) (δ := 1 / 8) (by norm_num) (by norm_num)
  have r : (chain 64).rb = 130 := by rw [rb_eq]; norm_num
  obtain ⟨P, hP, Φ, hΦ, ν, z, f, a, n, k, k'⟩ := whole_slack (M := chain 64) h (prover 64) (rb_pos 64)
    (εh := chainEps (shape 64)) (δ := 1 / 8) (le_max_of_le_left (by positivity)) ((rules 64).eps_le _ _) (by norm_num)
    (by norm_num) ht (noColl 64).dg (noColl 64).tr (noColl 64).nm id ch he
  have b := k'.trans (small (q := 65) le_rfl r.le (n := ((64 : ℕ) + 2) ^ 2) (by norm_num))
  have c := k.trans b
  have e : ‖pj (chain 64).acc (prover 64).φ‖ ^ 2 = 1 := accepted 64
  rw [r] at f b
  exact ⟨h, _, _, _, hP, Φ, id, ch, he, ht, hΦ, ν, z, (prover 64).φ_norm, f, a, n, e, b, by linarith⟩
end chain

section later
open WideBottomModel
/-- The toy leaf with a string in round 2, for the string (0, 1): depth 0, both columns opened, no bad challenge. -/
abbrev later : WideBottomModel.Data := Later.M K (0, 1)
theorem later_hyp : later.Hyp ∧ (Later.tree ((0, 1) : K × K)).Hyp :=
  later_string_instance (0, 1) (fun _ => one_ne_zero) four_le
/-- The hypotheses of depth_zero_later and of main_extraction_later hold with a later string, for every adversary. -/
theorem later_instance (𝒜 : Adv later.A later.Pt later.Val) : ∃ h : later.Hyp, ‖pj later.acc 𝒜.φ‖ ^ 2 = 1 ∧
    (∃ (P : WideBottomModel.Par later) (hP : P.Hyp) (Φ : WideBottomModel.FP later), Φ.Hyp ∧
      1 + later.r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧ P.Forks 𝒜.φ (Lam 𝒜.q later.rb ^ 2) ∧
      AdvF hP h Φ (Later.tree (0, 1)) (md0 _) (pickL _ 0) 𝒜.φ 0 0 0 0 ∧ P.nameG.adv 𝒜.φ ≤ 0 ∧
      zeroErr P Φ (Lam 𝒜.q later.rb ^ 2) ≤ 0.13 ∧ 0.87 ≤ (flat hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) 𝒜.φ) ∧
    ∃ (P : WideBottomModel.Par later) (hP : P.Hyp) (Φ : WideBottomModel.FP later), Φ.Hyp ∧
      3 + later.r * (1 + P.εh / P.τ0) ≤ Φ.ν ∧ P.Forks 𝒜.φ (Lam 𝒜.q later.rb ^ 2) ∧
      AdvF hP h Φ (Later.tree (0, 1)) (md1 _) (exper _) 𝒜.φ 0 0 0 0 ∧
      (P.nameG.adv 𝒜.φ ≤ 0 ∧ P.nameG1.adv 𝒜.φ ≤ 0 ∧ P.nameG2.adv 𝒜.φ ≤ 0) ∧
      mainErr P Φ (Lam 𝒜.q later.rb ^ 2) ≤ 0.13 ∧ 0.87 ≤ (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) 𝒜.φ := by
  have h := later_hyp.1
  have hr := h.rb_pos none
  have e : ‖pj later.acc 𝒜.φ‖ ^ 2 = 1 := by rw [pj_true fun _ => trivial, Module.End.one_apply, 𝒜.φ_norm]
  have i3 : Set.InjOn later.hnm later.seen := fun _ _ _ _ e => congrArg Prod.fst e
  obtain ⟨P, hP, Φ, hΦ, ν, f, a, n0, k, b⟩ := zero_slack h 𝒜 hr (εh := 0) (δ := 1 / 8) le_rfl (fun _ => by simp)
    (by norm_num) (by norm_num) later_hyp.2 (fun _ _ e => e) (fun _ _ e => e) i3 id rfl
  obtain ⟨P', hP', Φ', s, hΦ', ν', a', k', b'⟩ := main_slack h 𝒜 hr (εh := 0) (δ := 1 / 8) le_rfl (fun _ => by simp)
    (by norm_num) (by norm_num) later_hyp.2 (fun _ _ e => e) (fun _ _ e => e) i3 id
  simp only [mul_zero, Nat.cast_zero, zero_div] at b b'
  exact ⟨h, e, ⟨P, hP, Φ, hΦ, ν, f, a, n0, by linarith, by linarith⟩, _, hP', Φ', hΦ', ν', forks_on h 𝒜 hr hP'.τ0 s, a',
    names_seen hP' h i3 _, by linarith, by linarith⟩
/-- Such an adversary, which makes no query. -/
def laterProver : Adv later.A later.Pt later.Val where
  q := 0
  u _ := Matrix.of fun a a' => if a' = a then 1 else 0
  addr _ _ := none
  o _ _ := Matrix.of fun a a' => if a' = a then 1 else 0
  uniU _ := perm_uni (σ := fun _ a => a) fun _ _ => rfl
  uniO _ := by simpa [perm] using perm_uni (A := Unit) (Pt := later.Pt) (Val := later.Val) (σ := fun _ a => a) fun _ _ => rfl
  init := WithLp.toLp 2 fun _ => (((√(Fintype.card (later.Pt → later.Val)))⁻¹ : ℝ) : ℂ)
  unit := by
    rw [← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, reg_norm]
    simp only [Complex.norm_real, Real.norm_eq_abs, sq_abs, inv_sqrt_sq, Finset.sum_const, card_univ, nsmul_eq_mul,
      Fintype.card_prod, Fintype.card_unit, one_mul]
    exact mul_inv_cancel₀ (by exact_mod_cast Fintype.card_ne_zero)
  unif _ _ _ := rfl
end later

end LoggedPcdResults.WideInstances
