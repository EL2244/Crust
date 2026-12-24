import QuantumRewinding.WiderInstances
/-! Later strings, the final measurement, the one-read corollary and the chain theorem, in the wider model.
Each holds for any frames that obey the fork bound with Λ² = B (P.Forks); forks_plain and forks_flags give the two cases. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace LoggedPcdResults
set_option synthInstance.maxSize 2048
variable {M : WideBottomModel.Data}

/-- The fork bounds at the test and read sites of the wider model. -/
theorem forks_plain (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb) {P : WideBottomModel.Par M} (hτ : 0 < P.τ0)
    (s : (P.on 𝒜 hr).Sites) : (P.on 𝒜 hr).Forks 𝒜.φ ((2 * 𝒜.q + √M.rb) ^ 2) ∧ ‖𝒜.φ‖ ^ 2 = 1 :=
  ⟨WideBottomModel.Par.forks_on h 𝒜 hr hτ s, 𝒜.φ_norm⟩
theorem forks_flags (h : M.Hyp) {𝒜 : Adv M.A M.Pt M.Val} {q qc : ℕ} (L : Flags 𝒜 q qc) (hr : 0 < M.rb) {P : WideBottomModel.Par M}
    (hτ : 0 < P.τ0) (s : (P.onF L hr).Sites) : (P.onF L hr).Forks 𝒜.φ ((2 * q + √(qc + M.rb)) ^ 2) :=
  WideBottomModel.Par.forks_onF h L hr hτ s
/-- Parameters exist: Test and Search for any frames, and the Fills with accuracy ζ/r and the J chosen for later strings. -/
theorem parameters_wide (h : M.Hyp) {T : Type} [Fintype T] (f : M.Pt → Frames T M.Hs) (hf : ∀ z, (f z).Diag)
    {τ0 εh ν ζ ζ' : ℝ} (hτ : 0 < τ0) (hε : 0 ≤ εh) {C : ℕ} (hC : 1 ≤ C) {sT sR : M.Pt → ℝ} (h1 : ∀ z, 0 < sT z)
    (h2 : ∀ z, 0 < sR z) (h3 : ∀ z, sT z * dens M.ok z * M.eps z ≤ εh) (hν : 0 ≤ ν) (a : 0 < ζ') (b : ζ' ≤ ζ) (c : ζ ≤ 1)
    {np : ℕ} (p : ∀ ρ β i, (M.pos ρ β i).card ≤ np) :
    (∃ ψ μT μR nT nR n, WideBottomModel.Par.Hyp ⟨T, f, ψ, τ0, εh, sT, sR, μT, μR, nT, nR, n, C⟩) ∧
    ∃ Φ : WideBottomModel.FP M, Φ.Hyp ∧ Φ.ζ = ζ ∧ Φ.ζ' = ζ' ∧ Φ.ν = ν ∧ Φ.Jmax = ⌈Real.logb (5 / 4) (4 * M.r * (np + 1) / ζ')⌉₊ ∧
      ∀ i, Φ.N i = (M.pl i).card + 1 :=
  ⟨WideBottomModel.par_ex h f hf hτ hε hC h1 h2 h3, WideBottomModel.fp_ex h hν a b c p⟩

variable [Fintype M.Msg]
section one
open WideBottomModel.Par
variable {P : WideBottomModel.Par M} (hP : P.Hyp) (h : M.Hyp) {Φ : WideBottomModel.FP M} (hΦ : Φ.Hyp) (hν : 3 + M.r * (1 + P.εh / P.τ0) ≤ Φ.ν)
include hΦ hν
/-- A final measurement gives (o, G) with Acc(o, G), and o keeps the item. -/
theorem final_measurement (a : (extractor hP h Φ).H) (x : M.Hs) (b : M.Bs) (ne : (extractor hP h Φ).K a x b ≠ 0) :
    M.acc b ∧ ∃ j ≤ M.dep b.1, M.item b.1 j = ((extractor hP h Φ).out a).1 := extractor_on hP h hΦ hν a x b ne
variable {t : WideBottomModel.Tree M} (ht : t.Hyp)
include ht
/-- The programs are collapsing games for the named hashes; finder, extractor and reader are programs. -/
theorem programs_wide :
    (∀ i j, (fillG hP h Φ t (md1 M) (exper M) i j 0).Valid M.hdg) ∧
    (∀ i j l, (fillG hP h Φ t (md1 M) (exper M) i j (l + 1)).Valid t.htr) ∧
    P.nameG.Valid M.hnm ∧ P.nameG1.Valid M.hnm ∧ P.nameG2.Valid M.hnm ∧
    (∀ x, (finder hP h Φ (md1 M) (exper M)).wt x ≤ ‖x‖ ^ 2) ∧ (∀ x, (extractor hP h Φ).wt x ≤ ‖pj M.acc x‖ ^ 2) ∧
    ∀ x, P.reader.wt x ≤ ‖pj M.acc x‖ ^ 2 :=
  have v := fillG_valid hP h hΦ (md1_ok hP h hν) (exper_prior h) ht
  ⟨fun i j => v i j 0, fun i j l => v i j (l + 1), nameG_valid hP h, nameG1_valid hP h, nameG2_valid hP h,
    finder_wt hP h hΦ (md1_ok hP h hν) (exper_prior h), extractor_wt hP h hΦ hν, reader_wt hP h⟩
variable {φ : M.Hs} (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ} (k : P.Forks φ B) {Cdg Ctr Cnm Xdg Xtr : ℝ}
  (a : AdvF hP h Φ t (md1 M) (exper M) φ Cdg Ctr Xdg Xtr)
  (n0 : P.nameG.adv φ ≤ Cnm) (n1 : P.nameG1.adv φ ≤ Cnm) (n2 : P.nameG2.adv φ ≤ Cnm)
include hφ k a n0 n1 n2
/-- The extraction bound with later strings; its term carries Σ_i ℓ̄_i ≤ r ℓ̄ where the one-string bound carries ℓ̄. -/
theorem main_extraction_later (lf : ¬ M.bot) :
    ‖pj M.acc φ‖ ^ 2 - (extractor hP h Φ).pr (fun o => wit o.1 o.2.1 o.2.2) φ ≤ 1.03 * B * (P.εh + 2 * P.τ0) + Φ.ζ
      + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
      + (M.d + 1) * (Φ.Jmax / 2 * (M.r * Cdg + (∑ i ∈ range M.r, t.lb i : ℕ) * Ctr) + Xdg + Xtr
        + (3 + M.r * (1 + P.εh / P.τ0)) * Cnm) := main_adv hP h hΦ hν ht lf hφ k a n0 n1 n2
/-- The one-read corollary. -/
theorem node_bottom_read_bound_form (bt : M.bot) :
    ‖pj M.acc φ‖ ^ 2 - P.reader.pr (fun o => o.2 ∈ M.valid o.1.1.1 o.1.1.2.1 o.1.2.1) φ
      ≤ 1.03 * B * (P.εh + 2 * P.τ0) + Φ.ζ' + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
      + (M.d + 1) * (Φ.Jmax / 2 * (M.r * Cdg + (∑ i ∈ range M.r, t.lb i : ℕ) * Ctr) + Xdg + Xtr
        + (3 + M.r * (1 + P.εh / P.τ0)) * Cnm) + ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2)) :=
  node_bottom_read_bound hP h hΦ hν ht bt hφ k a n0 n1 n2
end one

section two
open WideBottomModel.Par
variable (h : M.Hyp) (lf : ¬ M.bot) {nx : M.Item → M.Idx × M.Slot} (ch : M.Chain nx) {P : WideBottomModel.Par M.ext} (hP : P.Hyp)
  {Φ : WideBottomModel.FP M.ext} (hΦ : Φ.Hyp) (hν : 2 + (M.d + 1) * (M.r * (1 + P.εh / P.τ0) + 1) ≤ Φ.ν) {t : WideBottomModel.Tree M} (ht : t.Hyp)
  {e : WideBottomModel.NExt M}
include lf ch hΦ hν ht
/-- The programs of the chain theorem are valid games; the extractor runs on Π only. -/
theorem programs_chain :
    (∀ j i g l, (fillG hP h.ext Φ t.ext (P.md2 j) ((st hP h.ext Φ e.ext j).bind fun _ => pickL M.ext j) i g l).Valid
      (if l = 0 then M.hdg else t.htr)) ∧
    (∀ j j' i g l, (fillG hP h.ext Φ t.ext (md1 M.ext) ((failp hP h.ext Φ e.ext j).bind fun _ => pickL M.ext j') i g l).Valid
      (if l = 0 then M.hdg else t.htr)) ∧
    (∀ j x, (finder hP h.ext Φ (P.md2 j) ((st hP h.ext Φ e.ext j).bind fun _ => pickL M.ext j)).wt x ≤ ‖x‖ ^ 2) ∧
    (∀ j j' x, (finder hP h.ext Φ (md1 M.ext) ((failp hP h.ext Φ e.ext j).bind fun _ => pickL M.ext j')).wt x ≤ ‖x‖ ^ 2) ∧
    (∀ k, (P.keyT nx k).Valid M.hnm ∧ (P.keyR nx k).Valid M.hnm) ∧
    ∀ x, (chainX hP h.ext Φ e.ext).wt x ≤ ‖pj M.acc x‖ ^ 2 :=
  have lv := h.lev lf ch
  have o1 := md1_ok hP h.ext (ν_le hP hν)
  have o2 := md2_ok hP h.ext lv hν
  have p1 := fun j => prior_pick (failp_le hP h.ext e.ext lv hΦ hν j)
  have p2 := fun j => prior_pick (st_le hP h.ext e.ext lv hΦ hν j) j
  ⟨fun j => fillG_valid hP h.ext hΦ (o2 j) (p2 j) ht.ext, fun j j' => fillG_valid hP h.ext hΦ o1 (p1 j j') ht.ext,
    fun j => finder_wt hP h.ext hΦ (o2 j) (p2 j), fun j j' => finder_wt hP h.ext hΦ o1 (p1 j j'),
    fun k => ⟨keyT_valid hP h lf ch k, keyR_valid hP h lf ch k⟩, chainX_le hP h.ext e.ext lv hΦ hν⟩
/-- The chain theorem (a whole chain), also with later strings.  The last term of Hash counts d + 1 times. -/
theorem whole_chain_bound (hζ : Φ.ζ = Φ.ζ') (he : e.Hyp) {φ : M.Hs} (hφ : ‖φ‖ ^ 2 = 1) {B : ℝ} (k : P.Forks φ B)
    {Cdg Ctr Cnm Xdg Xtr : ℝ} (a : AdvLevels hP h.ext Φ e.ext t.ext φ Cdg Ctr Xdg Xtr)
    (n0 : ∀ k ≤ M.d, (P.keyT nx k).adv φ ≤ Cnm) (n1 : ∀ k ≤ M.d, (P.keyR nx k).adv φ ≤ Cnm) :
    ‖pj M.acc φ‖ ^ 2 - (chainX hP h.ext Φ e.ext).pr (okSuccess e.ext) φ ≤ 1.03 * B * (P.εh + 2 * P.τ0)
      + (M.d + 2) ^ 2 / 2 * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ
        + (Φ.Jmax / 2 * (M.r * Cdg + (∑ i ∈ range M.r, t.lb i : ℕ) * Ctr) + Xdg + Xtr))
      + (M.d + 1) * ((2 + (M.d + 1) * (M.r * (1 + P.εh / P.τ0) + 1)) * Cnm) :=
  chain_extract hP h lf ch hΦ hν hζ ht he hφ k a n0 n1
end two

end LoggedPcdResults
