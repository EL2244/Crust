import QuantumRewinding.ClassicalMainTheorem
/-! Main results.
ev X χ = Re⟨χ|X|χ⟩;  X ≼ Y is the order of these forms;  ridge τ X = τ(X + τ)⁻¹;  pj p = [p]. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset QuantumRewinding
noncomputable section
namespace LoggedPcdResults

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- On self-adjoint operators ≼ is the Loewner order, and ridge is a true inverse. -/
theorem order {X Y : E →ₗ[ℂ] E} (hX : X.IsSymmetric) (hY : Y.IsSymmetric) : X ≼ Y ↔ X ≤ Y := le_iff_loewner hX hY
theorem ridge_inverse {X : E →ₗ[ℂ] E} (hX : Pos X) {τ : ℝ} (hτ : 0 < τ) :
    (X + (τ : ℂ) • 1) * ridge τ X = (τ : ℂ) • 1 := shift_ridge hX hτ

/-- Ridge identity. -/
theorem ridgeIdentity (S : F →ₗ[ℂ] E) {τ : ℝ} (hτ : 0 < τ) (χ : E) :
    IsLeast (Set.range fun ξ : F => ‖χ - S ξ‖ ^ 2 + τ * ‖ξ‖ ^ 2) (ev (ridge τ (S ∘ₗ S†)) χ) ∧
    IsGreatest (Set.range fun χ' : E => 2 * (⟪χ', χ⟫_ℂ).re - ‖χ'‖ ^ 2 - ‖S† χ'‖ ^ 2 / τ) (ev (ridge τ (S ∘ₗ S†)) χ) ∧
    ∀ X, Pos X → S ∘ₗ S† ≼ X → ridge τ X ≼ ridge τ (S ∘ₗ S†) :=
  ⟨⟨(ridge_attain hτ S χ).imp fun _ h => h.symm, by
      rintro _ ⟨ξ, rfl⟩; exact ridge_le (Pos.gram S) hτ S (fun _ => le_rfl) χ ξ⟩,
    ⟨⟨_, by rw [ridge_dual_eq (Pos.gram S) hτ χ, ev_gram]⟩, by
      rintro _ ⟨η, rfl⟩; simpa only [ev_gram] using ridge_dual (Pos.gram S) hτ χ η⟩,
    fun X hX h => ridge_anti hX (Pos.gram S) hτ h⟩

/-- Test.  Test applies Rot^j for j < n, so it makes n − 1 calls. -/
theorem test_bounds_form {τ : ℝ} (hτ : 0 < τ) : (∃ μ n, TestPar τ μ n ∧ (n : ℝ) - 1 ≤ 1 + 3 / √τ) ∧
    ∀ μ n, TestPar τ μ n → ∀ (ι : E →ₗ[ℂ] F) (Y : F →ₗ[ℂ] F), PIso ι → Proj Y →
      Pos (test ι Y μ n) ∧ test ι Y μ n ≼ 1 ∧ ∀ χ, ι† (ι χ) = χ →
        ev (ridge τ (ι† ∘ₗ Y ∘ₗ ι)) χ ≤ ev (test ι Y μ n) χ ∧
        ev (test ι Y μ n) χ ≤ 1.03 * ev (ridge τ (ι† ∘ₗ Y ∘ₗ ι)) χ :=
  ⟨test_calls hτ, fun _ n p _ _ hι hY => ⟨test_pos, fun χ => (test_le_one hι hY p.pos.le n χ).trans_eq (ev_one χ).symm,
    test_bounds hι hY hτ p⟩⟩

/-- Search.  Search makes C·n rotations, C copies of Y and one last measurement; it never stops. -/
theorem search_bounds {τ : ℝ} (hτ : 0 < τ) {C : ℕ} (hC : 1 ≤ C) {n : ℕ} (hn : n = ⌈√(2 / (C * τ))⌉₊)
    {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : PIso ι) (hY : Proj Y) :
    ((C * n + C + 1 : ℕ) : ℝ) ≤ √(2 * C / τ) + 2 * C + 1 ∧ (∀ y, (search (Rot ι Y) Y n C).wt y = ‖y‖ ^ 2) ∧
    ∀ χ, (search (Rot ι Y) Y n C).pr (fun b => b = false) (ι χ)
      ≤ ev (ridge τ (ι† ∘ₗ Y ∘ₗ ι)) χ + (3 / 4) ^ C * ‖χ‖ ^ 2 := by
  have h := search_n hC hτ
  rw [← hn] at h
  refine ⟨hn ▸ search_calls hC hτ, search_wt (rot_uni hι hY) hY (Nat.pos_of_ne_zero ?_) C,
    fun χ => fail_eq_pr hY C (ι χ) ▸ search_fail hι hY hτ h χ⟩
  rintro rfl; norm_num at h

theorem dephase_bounds {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : ι† ∘ₗ ι = 1) (hY : Proj Y) {n : ℕ} (hn : 2 ≤ n) (C : ℕ) :
    ∃ g : (dephase ι Y n C).H → ℝ → ℂ, (∀ h, IsFn (ι† ∘ₗ Y ∘ₗ ι) (g h) ((dephase ι Y n C).K h)) ∧
      ∀ σ, 1 / 4 ≤ σ → σ ≤ 3 / 4 → 1 - (3 / 4) ^ C ≤ ∑ h, ‖g h σ‖ ^ 2 ∧ ∑ h, ‖g h σ‖ ^ 2 ≤ 1 ∧
        ∑ h, ‖g h σ‖ ^ 2 * ((dephase ι Y n C).out h - σ) ^ 2 ≤ (Real.pi / (2 * n)) ^ 2 :=
  (dephase_spec hι hY hn C).ex

section cells
open Classical
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]

/-- Forks.  ok z lists the values with the zero bits, dens ok z = 2^(−b); s z bounds the sites at z;
a path shows at most rb sites. -/
theorem fork_sites (𝒜 : Adv A Pt Val) {rb τ0 : ℝ} (hr : 0 < rb) (hτ : 0 < τ0)
    (ok : Pt → Finset Val) (hok : ∀ z, (ok z).Nonempty) {Site : Type} [Fintype Site] (pt : Site → Pt) (s : Pt → ℝ)
    (hs : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z)
    (acc : Bas A Pt Val → Prop) (shows : Site → A → Prop)
    (hshow : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ rb)
    (hz : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ ok (pt β)) :
    ∑ β, ev ((𝒜.frames hr).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (ok (pt β))))
      (τ0 / (dens ok (pt β) * s (pt β)))) 𝒜.φ ≤ τ0 * (2 * 𝒜.q + √rb) ^ 2 :=
  forks 𝒜 hr hτ ok hok pt s hs acc shows hshow hz

/-- Test gives F̃_β between F_β and 1.03 F_β, diagonal in the other cells. -/
theorem filter_test (𝒜 : Adv A Pt Val) {rb : ℝ} (hr : 0 < rb) (p : Bas A Pt Val → Prop) (z : Pt) {S : Finset Val}
    (hS : S.Nonempty) {τ μ : ℝ} {n : ℕ} (hτ : 0 < τ) (t : TestPar τ μ n) :
    (∀ χ, ev ((𝒜.frames hr).filt (pj p) (cell z (avg S)) τ) χ ≤ ev ((𝒜.frames hr).ft (pj p) (cell z (avg S)) μ n) χ ∧
      ev ((𝒜.frames hr).ft (pj p) (cell z (avg S)) μ n) χ ≤ 1.03 * ev ((𝒜.frames hr).filt (pj p) (cell z (avg S)) τ) χ) ∧
    ∀ z' ≠ z, ∀ v, Commute (cv z' v) ((𝒜.frames hr).ft (pj p) (cell z (avg S)) μ n) :=
  ⟨(𝒜.frames hr).ft_bounds (pj_proj p) (avg_proj z hS) hτ t, fun z' ne v => (𝒜.frames hr).ft_comm (pj_proj _).sym
    (pj_comm _ _) (Frames.Diag.cv (𝒜.frames_comm hr) z' v) (cv_cell ne v _) μ n⟩

/-- Bad challenge.  D has density at most ε among the values S with the zero bits; [p] = Π_β. -/
theorem bad_challenge_bound (𝒜 : Adv A Pt Val) {rb : ℝ} (hr : 0 < rb) (z : Pt) {S : Finset Val} (hS : S.Nonempty) (D : Finset Val)
    {ε τ : ℝ} (hτ : 0 < τ) (h : ((S ∩ D).card : ℝ) ≤ ε * S.card) (p : Bas A Pt Val → Prop) :
    pj (fun b => b.2 z ∈ D) * pj p ≼ ((1 + ε / τ : ℝ) : ℂ) • (𝒜.frames hr).filt (pj p) (cell z (avg S)) τ :=
  bad_challenge (𝒜.frames_comm hr) z hS D hτ h p
end cells

section fill
variable {Ω Pl Vv Str Dg α : Type} [Fintype Pl] [DecidableEq Pl] [Fintype Vv] [DecidableEq Vv] [Fintype Str]
/-- Sanity check of the game: for an injective hash the advantage is 0. -/
theorem game_injective {h : Str → Dg} {g : Game E F Str Dg} (v : g.Valid h) (i : Function.Injective h) (ψ : E) :
    g.adv ψ = 0 := v.adv_inj i ψ
/-- The parameters of Fill exist for the chosen J. -/
theorem fill_bound_par {ν ζ N N' : ℝ} (hν : 0 ≤ ν) (ζ0 : 0 < ζ) (ζ1 : ζ ≤ 1) (N1 : 1 ≤ N') (NN : N' ≤ N) :
    ∃ n C, FillPar ν ζ N N' ⌈Real.logb (5 / 4) (2 * N' / ζ)⌉₊ n C := fillPar_ex hν ζ0 ζ1 N1 NN
/-- Fill.  p₀ is the earlier program, run on ψ; supply, energy, chains and parameters s a depend on its
outcomes a.  (1) For each epoch j and link l the explicit program is a collapsing game for h l.  (2) The bound.
(3) Fill has weight at most 1, preserves invariant subspaces and records values ω[p] only. -/
theorem fill_bound_form {h : ℕ → Str → Dg} {k : ℕ} (p₀ : Prog G E α) (hp : ∀ ψ, p₀.wt ψ ≤ ‖ψ‖ ^ 2)
    (s : α → FillIn E F Ω Pl Vv Str Dg) (o : ∀ a, (s a).Ok h k) {J : ℕ} (hJ : ∀ a, (s a).J ≤ J) :
    (∀ j l, Game.Valid (h l) (p₀.bind fun a => (s a).game j l)) ∧
    (∀ ψ (Clp : ℕ → ℝ), (∀ j < J, ∀ l < k, Game.adv (p₀.bind fun a => (s a).game j l) ψ ≤ Clp l) →
      p₀.ex (fun a x => (‖x‖ ^ 2 - (s a).fill.wt x) + (s a).fill.ex (fun tb y => ev ((s a).after tb) y) x) ψ
        ≤ p₀.ex (fun a x => ev (s a).H x + (s a).ζ * ‖x‖ ^ 2) ψ + J / 2 * ∑ l ∈ range k, Clp l) ∧
    ∀ a, (∀ x, (s a).fill.wt x ≤ ‖x‖ ^ 2) ∧
      (∀ 𝒦 : Submodule ℂ E, (∀ v ∈ 𝒦, (s a).H v ∈ 𝒦) → (∀ ω ∈ (s a).S.s, ∀ v ∈ 𝒦, (s a).S.Vc ω v ∈ 𝒦) →
        ∀ i, ∀ v ∈ 𝒦, (s a).fill.K i v ∈ 𝒦) ∧
      ∀ i x, (s a).fill.K i x ≠ 0 → ∀ p m, (s a).fill.out i p = some m →
        ∃ ω ∈ (s a).S.s, p ∈ (s a).S.opens ω ∧ (s a).S.val ω p = m :=
  ⟨fun j l => Game.Valid.after p₀ hp fun a => (o a).valid j l, FillIn.fill_bound_after p₀ s o hJ, fun a =>
    have f := (s a).S.Fill_spec (o a).pos (o a).le (o a).par (o a).places (o a).opens
    ⟨f.wt_le, f.inv, (s a).S.Fill_ent (o a).pos (o a).le (o a).par⟩⟩
theorem collide {h : ℕ → Str → Dg} {k : ℕ} {S : Supply E F Ω Pl Vv} {ch : Chains Pl Vv Str Dg} (hc : S.IsChains ch h k)
    {ω ω' : Ω} (a : ω ∈ S.s) (a' : ω' ∈ S.s) {p : Pl} (o : p ∈ S.opens ω) (o' : p ∈ S.opens ω')
    (ne : S.val ω p ≠ S.val ω' p) : ∃ l < ch.len p,
    ch.lk (S.val ω p) l ≠ ch.lk (S.val ω' p) l ∧ h l (ch.lk (S.val ω p) l) = h l (ch.lk (S.val ω' p) l) :=
  hc.collide a a' o o' ne
end fill

section read
variable {A Pt Rs K : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Rs] [DecidableEq Rs]
  [Field K] [Fintype K] [DecidableEq K] [CharP K 2] {k : ℕ}
/-- The character (−1)^tr is nontrivial, so the read statement applies to it. -/
theorem trace_character [Algebra (ZMod 2) K] :
    ∃ ψ : AddChar K ℂ, (∀ x, ψ x = (-1) ^ (Algebra.trace (ZMod 2) K x).val) ∧ ψ ≠ 1 := trace_char K
/-- Read.  [p] = Π_λ, [q] = Π_β, y the symbol, R the read (ι_λ, then Search; R.pull keeps its history in a
register), E = R.pull (Σ_valid Q_Ω).  The Q_Ω are orthogonal projectors, R is an isometry on the image of Π_λ,
each R.pull Q_Ω is diagonal in the other cells, and M Π_λ ≼ E + Π_λ F_β Π_λ + η Π_λ. -/
theorem read_bound (𝒜 : Adv A Pt (Vl K k Rs)) {rb : ℝ} (hr : 0 < rb) {ψ : AddChar K ℂ} (hψ : ψ ≠ 1)
    (hK : 4 ≤ Fintype.card K) (y : Bas A Pt (Vl K k Rs) → K) {p q : Bas A Pt (Vl K k Rs) → Prop} (hpq : ∀ b, p b → q b)
    (z : Pt) {S : Finset (Vl K k Rs)} (hS : S.Nonempty) (hSa : ∀ a a' r, (a, r) ∈ S → (a', r) ∈ S)
    (valid : Finset (Fin k → K)) {τ : ℝ} (hτ : 0 < τ) {n C : ℕ} (hn : 2 ≤ (n : ℝ) ^ 2 * C * τ) :
    let R := readP (𝒜.frames hr) ψ y p z valid n C
    let Q := Qop (𝒜.frames hr) ψ z
    Orth Q ∧ (∀ χ, R.wt χ = ‖pj p χ‖ ^ 2) ∧ (∀ z' ≠ z, ∀ v Ω, Commute (cv z' v) (R.pull (Q Ω))) ∧
    ∀ Ω ∈ valid, pj (fun b => y b = (b.2 z).1 ⬝ᵥ Ω) * pj p ≼ R.pull (∑ Ω ∈ valid, Q Ω)
      + pj p * (𝒜.frames hr).filt (pj q) (cell z (avg S)) τ * pj p
      + (((3 / 4) ^ C + 2 / (Fintype.card K - 2) : ℝ) : ℂ) • pj p :=
  have d : (𝒜.frames hr).Diag := 𝒜.frames_comm hr
  ⟨Qop_orth d hψ z, readP_wt y p z valid d hψ (Nat.pos_of_ne_zero (by rintro rfl; norm_num at hn)),
    fun z' ne v Ω => Prog.pull_comm _ (pj_proj _).sym (blk_sym fun _ => (pj_proj _).sym)
      (readP_inter y p z valid d ne v) (Qop_comm d ne v Ω),
    fun Ω hΩ => read_ineq d hψ (le_trans (by norm_num) hK) y hpq z hS hSa hΩ hτ hn⟩
end read

section depth
set_option synthInstance.maxSize 1024
variable {M : Data} [Fintype M.Msg]
/-- The hash term Hash(ζ'). -/
def Hash (J r lb : ℕ) (ν Cdg Ctr Cnm Xdg Xtr : ℝ) : ℝ := J / 2 * (r * Cdg + lb * Ctr) + Xdg + Xtr + ν * Cnm
/-- Pr[Π, no witness] = Pr[Π] − Pr[the extractor outputs a preimage m₁ of dg₁ and a witness]. -/
def failure {P : Par M} (hP : P.Hyp) (h : M.Hyp) (Φ : FP M) (φ : M.Hs) : ℝ :=
  ‖pj M.acc φ‖ ^ 2 - (Par.extractor hP h Φ).pr (fun o => Par.wit o.1 o.2.1 o.2.2) φ
/-- Success: the item is a leaf, the table's first message has its digest, and a witness meets the relation with its ports. -/
theorem witness_means {u tb ms} (w : Par.wit (M := M) u tb ms) :
    ¬ M.node u.1 ∧ ∃ m x, M.hdg m = M.dig u.1 ∧ M.Rel u.2.2 m x := ⟨w.1, _, _, w.2⟩

/-- Parameters exist for all τ₀ > 0, C ≥ 1 and 0 < ζ' ≤ ζ ≤ 1, with the J of the Fills. -/
theorem parameters (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb) {τ0 εh ζ ζ' : ℝ} (hτ : 0 < τ0) (hε : 0 ≤ εh)
    {C : ℕ} (hC : 1 ≤ C) {sT sR : M.Pt → ℝ} (h1 : ∀ z, 0 < sT z) (h2 : ∀ z, 0 < sR z)
    (h3 : ∀ z, sT z * dens M.ok z * M.eps z ≤ εh) (a : 0 < ζ') (b : ζ' ≤ ζ) (c : ζ ≤ 1) {np : ℕ}
    (p1 : ∀ ρ, (M.pos ρ).card ≤ np) (p2 : np ≤ Fintype.card M.Pos) :
    ∃ (P : Par M) (Φ : FP M), (P.on 𝒜 hr).Hyp ∧ Φ.Hyp P.ν ∧ P.τ0 = τ0 ∧ P.εh = εh ∧ P.C = C ∧ P.sT = sT ∧ P.sR = sR ∧
      Φ.ζ = ζ ∧ Φ.ζ' = ζ' ∧ Φ.Jmax = ⌈Real.logb (5 / 4) (4 * M.r * (np + 1) / ζ')⌉₊ := by
  obtain ⟨ψ, μT, μR, nT, nR, n, hP⟩ := par_ex h (fun _ => 𝒜.frames hr) (fun _ => 𝒜.frames_comm hr) hτ hε hC h1 h2 h3
  obtain ⟨J, n', C', hΦ⟩ := fp_ex h hP.ν_nonneg a b c p1 p2
  exact ⟨⟨_, fun _ => 𝒜.frames hr, ψ, τ0, εh, sT, sR, μT, μR, nT, nR, n, C⟩, _, hP, hΦ, rfl, rfl, rfl, rfl, rfl, rfl, rfl, rfl⟩

/-- The programs behind Hash are collapsing games for the named hashes; the finder and the extractor are programs,
and the extractor runs on Π only. -/
theorem programs {P : Par M} (hP : P.Hyp) (h : M.Hyp) {Φ : FP M} (hΦ : Φ.Hyp P.ν) {t : Tree M} (ht : t.Hyp) :
    (∀ i j, (Par.fillG hP h Φ t i j 0).Valid M.hdg) ∧ (∀ i j l, (Par.fillG hP h Φ t i j (l + 1)).Valid t.htr) ∧
    P.nameG.Valid M.hnm ∧ P.nameG1.Valid M.hnm ∧ P.nameG2.Valid M.hnm ∧
    (∀ x, (Par.finder hP h Φ).wt x ≤ ‖x‖ ^ 2) ∧ ∀ x, (Par.extractor hP h Φ).wt x ≤ ‖pj M.acc x‖ ^ 2 :=
  ⟨fun i j => Par.fillG_valid hP h hΦ ht i j 0, fun i j l => Par.fillG_valid hP h hΦ ht i j (l + 1),
    Par.nameG_valid hP h, Par.nameG1_valid hP h, Par.nameG2_valid hP h, Par.finder_wt hP h hΦ, Par.extractor_wt hP h hΦ⟩

variable (h : M.Hyp) (𝒜 : Adv M.A M.Pt M.Val) (hr : 0 < M.rb) {P : Par M} (hP : (P.on 𝒜 hr).Hyp)
  (s : (P.on 𝒜 hr).Sites)
include h hP s
/-- Names, with r̄ = M.rb = r(d+1), and its form for read labels. -/
theorem name_bound {Cnm : ℝ} (a : (P.on 𝒜 hr).nameG.adv 𝒜.φ ≤ Cnm) :
    ∑ u, ∑ i ∈ range (M.rd u.1), ev ((P.on 𝒜 hr).Fu u i) 𝒜.φ
      ≤ 1.03 * P.τ0 * (2 * 𝒜.q + √M.rb) ^ 2 + M.rb * Cnm := by
  have e : ∀ u i, ev ((P.on 𝒜 hr).Fu u i) (pj (M.hasI u) 𝒜.φ) = ev ((P.on 𝒜 hr).Fu u i) 𝒜.φ := fun u i => by
    simp only [Par.Fu, ev_sum, ev_sandwich (pj_proj (M.hasI u)).sym, (pj_proj (M.hasI u)).ap]
  have := (Par.Fu_sum 𝒜.φ).trans (Par.names hP h (Par.forks_on h 𝒜 hr hP.τ0 s) (Par.nameG_le h a))
  simp only [e] at this
  exact this.trans_eq (by rw [mul_assoc]; rfl)
theorem name_bound_read {Cnm : ℝ} (a : (P.on 𝒜 hr).nameG1.adv 𝒜.φ ≤ Cnm) (b : (P.on 𝒜 hr).nameG2.adv 𝒜.φ ≤ Cnm) :
    ∑ l : M.RL, ev (pj (M.hasL (.inl l)) * (P.on 𝒜 hr).FR l.1 * pj (M.hasL (.inl l))) 𝒜.φ
      ≤ 1.03 * P.τ0 * (2 * 𝒜.q + √M.rb) ^ 2 + 2 * M.d * Cnm := by
  simp only [fun l => ev_sandwich (pj_proj (M.hasL l)).sym]
  have k : (P.on 𝒜 hr).nameR0 𝒜.φ ≤ 1.03 * (P.τ0 * (2 * 𝒜.q + √M.rb) ^ 2) := (Par.forks_on h 𝒜 hr hP.τ0 s).nameR0 hP h
  change (P.on 𝒜 hr).nameR2 𝒜.φ ≤ _
  linarith [Par.nameG1_le h a, Par.nameG2_le h b]

variable {Φ : FP M} (hΦ : Φ.Hyp P.ν) {t : Tree M} (ht : t.Hyp) {Cdg Ctr Cnm Xdg Xtr : ℝ}
  (a : Par.AdvFinal hP h Φ t 𝒜.φ Cdg Ctr Cnm Xdg Xtr)
include hΦ ht a
theorem depth_zero_bound_form (d : M.d = 0) : failure hP h Φ 𝒜.φ ≤ 1.03 * (2 * 𝒜.q + √M.rb) ^ 2 * (P.εh + P.τ0) + Φ.ζ
    + Hash Φ.Jmax M.r t.lb (1 + M.r * (1 + P.εh / P.τ0)) Cdg Ctr Cnm Xdg Xtr :=
  (Par.depth_zero_bound hP h d Φ hΦ _ 𝒜.φ_norm (Par.forks_on h 𝒜 hr hP.τ0 s) (a.games hP h hΦ ht)).trans_eq (by
    rw [Hash, add_assoc _ Xdg]; rfl)
/-- Node extraction: the failure bound. -/
theorem main_extraction_bound : failure hP h Φ 𝒜.φ ≤ 1.03 * (2 * 𝒜.q + √M.rb) ^ 2 * (P.εh + 2 * P.τ0) + Φ.ζ
    + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
    + (M.d + 1) * Hash Φ.Jmax M.r t.lb (3 + M.r * (1 + P.εh / P.τ0)) Cdg Ctr Cnm Xdg Xtr :=
  (Par.main_forks hP h Φ hΦ _ 𝒜.φ_norm (Par.forks_on h 𝒜 hr hP.τ0 s) (a.games hP h hΦ ht)).trans_eq (by
    rw [Hash, add_assoc _ Xdg]; rfl)
end depth

open Classical in
/-- Classical queries: the frames commute with functions of the cells, and the fork bound holds with
Λ = 2q + √(q_c + r̄). -/
theorem classical_fork_bound {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
    {𝒜 : Adv A Pt Val} {q qc : ℕ} (L : Flags 𝒜 q qc) {rb τ0 : ℝ} (hr : 0 < rb) (hτ : 0 < τ0)
    (ok : Pt → Finset Val) (hok : ∀ z, (ok z).Nonempty) {Site : Type} [Fintype Site] (pt : Site → Pt) (s : Pt → ℝ)
    (hs : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z)
    (acc : Bas A Pt Val → Prop) (shows : Site → A → Prop)
    (hshow : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ rb)
    (hz : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ ok (pt β)) : (∀ z, (L.frames hr z).Diag) ∧
    ∑ β, ev ((L.frames hr (pt β)).filt (pj fun b => acc b ∧ shows β b.1) (cell (pt β) (avg (ok (pt β))))
      (τ0 / (dens ok (pt β) * s (pt β)))) 𝒜.φ ≤ τ0 * (2 * q + √(qc + rb)) ^ 2 :=
  ⟨L.frames_diag hr, L.forks hr hτ ok hok pt s hs acc shows hshow hz⟩
/-- main_extraction_bound with this Λ for classical queries.  The same parameters serve (Par.Hyp.onF). -/
theorem classical_main_extraction {M : Data} [Fintype M.Msg] (h : M.Hyp) {𝒜 : Adv M.A M.Pt M.Val} {q qc : ℕ} (L : Flags 𝒜 q qc)
    (hr : 0 < M.rb) {P : Par M} (hP : (P.onF L hr).Hyp) (s : (P.onF L hr).Sites) {Φ : FP M} (hΦ : Φ.Hyp P.ν)
    {t : Tree M} (ht : t.Hyp) {Cdg Ctr Cnm Xdg Xtr : ℝ} (a : Par.AdvFinal hP h Φ t 𝒜.φ Cdg Ctr Cnm Xdg Xtr) :
    failure hP h Φ 𝒜.φ ≤ 1.03 * (2 * q + √(qc + M.rb)) ^ 2 * (P.εh + 2 * P.τ0) + Φ.ζ
    + M.d * ((3 / 4) ^ P.C + 2 / (Fintype.card M.K - 2) + Φ.ζ')
    + (M.d + 1) * Hash Φ.Jmax M.r t.lb (3 + M.r * (1 + P.εh / P.τ0)) Cdg Ctr Cnm Xdg Xtr :=
  (Par.main_forks hP h Φ hΦ _ 𝒜.φ_norm (Par.forks_onF h L hr hP.τ0 s) (a.games hP h hΦ ht)).trans_eq (by
    rw [Hash, add_assoc _ Xdg]; rfl)

end LoggedPcdResults
