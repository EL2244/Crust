import QuantumRewinding.ChainNameGames
/-! Parameters for the wider model; injective hashes; classical queries. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding.WideBottomModel

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem Data.Hyp.rb_pos {M : Data} (h : M.Hyp) (z : M.Pt) : 0 < M.rb := by
  have : (0 : ℝ) < M.r := by exact_mod_cast (h.rd_pos z).trans_le (h.rd_le z)
  rw [Data.rb]; positivity
/-- Parameters of Test and Search exist, with the character (−1)^tr. -/
theorem par_ex {M : Data} (h : M.Hyp) {T : Type} [Fintype T] (f : M.Pt → Frames T M.Hs) (hf : ∀ z, (f z).Diag)
    {τ0 εh : ℝ} (hτ : 0 < τ0) (hε : 0 ≤ εh) {C : ℕ} (hC : 1 ≤ C) {sT sR : M.Pt → ℝ} (h1 : ∀ z, 0 < sT z)
    (h2 : ∀ z, 0 < sR z) (h3 : ∀ z, sT z * dens M.ok z * M.eps z ≤ εh) :
    ∃ ψ μT μR nT nR n, Par.Hyp ⟨T, f, ψ, τ0, εh, sT, sR, μT, μR, nT, nR, n, C⟩ := by
  letI := ZMod.algebra M.K 2
  obtain ⟨ψ, -, hψ⟩ := trace_char M.K
  have p : ∀ {s : M.Pt → ℝ}, (∀ z, 0 < s z) → ∀ z, 0 < τ0 / (dens M.ok z * s z) := fun k z =>
    div_pos hτ (mul_pos (dens_pos (h.ok_ne z)) (k z))
  exact ⟨ψ, _, _, _, _, _, hf, hψ, hτ, h1, h2, hε, h3, fun z => tpar_spec (p h1 z), fun z => tpar_spec (p h2 z),
    fun z => search_n hC (p h2 z)⟩
/-- Parameters of the Fills exist, with accuracy ζ/r in each round (ζ'/r for node items) and J = ⌈log_(5/4)(4r(np + 1)/ζ')⌉, where np bounds |pos|. -/
theorem fp_ex {M : Data} (h : M.Hyp) {ν ζ ζ' : ℝ} (hν : 0 ≤ ν) (a : 0 < ζ') (b : ζ' ≤ ζ) (c : ζ ≤ 1) {np : ℕ}
    (h1 : ∀ ρ β i, (M.pos ρ β i).card ≤ np) : ∃ Φ : FP M, Φ.Hyp ∧ Φ.ζ = ζ ∧ Φ.ζ' = ζ' ∧ Φ.ν = ν ∧
      Φ.Jmax = ⌈Real.logb (5 / 4) (4 * M.r * (np + 1) / ζ')⌉₊ ∧ ∀ i, Φ.N i = (M.pl i).card + 1 := by
  classical
  let z : M.Item → ℝ := fun u => if M.node u.1 then ζ' else ζ
  let N' : ℕ → ℝ := fun i => (min np (M.pl i).card : ℕ) + 1
  have r : ∀ u : M.Item, (1 : ℝ) ≤ M.r := fun u => by exact_mod_cast (h.rd_pos u.1).trans_le (h.rd_le u.1)
  have z0 : ∀ u, ζ' ≤ z u := fun u => by simp only [z]; split_ifs; exacts [le_rfl, b]
  have z1 : ∀ u, z u ≤ 1 := fun u => by simp only [z]; split_ifs; exacts [b.trans c, c]
  have k : ∀ u, 0 < z u / M.r ∧ z u / M.r ≤ 1 := fun u =>
    ⟨div_pos (a.trans_le (z0 u)) (one_pos.trans_le (r u)), (div_le_one (one_pos.trans_le (r u))).2 ((z1 u).trans (r u))⟩
  have n1 : ∀ i, 1 ≤ N' i := fun i => le_add_of_nonneg_left (Nat.cast_nonneg _)
  choose n C p using fun u i => fillPar_ex (N := (M.pl i).card + 1) hν (k u).1 (k u).2 (n1 i)
    (add_le_add (Nat.cast_le.2 (min_le_right _ _)) le_rfl)
  refine ⟨⟨ζ, ζ', ν, _, fun u _ => z u / M.r, _, N', _, n, C⟩, ⟨fun ρ β i => add_le_add (Nat.cast_le.2
    (le_min (h1 ρ β i) (card_le_card (h.pos_sub ρ β i)))) le_rfl, fun _ => le_rfl, p, fun u i =>
    Nat.ceil_mono (Real.logb_le_logb_of_le (by norm_num) (div_pos (by linarith [n1 i]) (k u).1) ?_), fun u => ?_,
    a.le.trans b, a.le⟩, rfl, rfl, rfl, rfl, fun _ => rfl⟩
  · have : N' i ≤ np + 1 := add_le_add (Nat.cast_le.2 (min_le_left _ _)) le_rfl
    rw [div_div_eq_mul_div]
    exact div_le_div₀ (by positivity) (by nlinarith [r u, n1 i]) a (z0 u)
  · show _ ≤ z u
    rw [Finset.sum_const, card_range, nsmul_eq_mul]
    exact (mul_le_mul_of_nonneg_right (Nat.cast_le.2 (h.rd_le _)) (k u).1.le).trans
      (mul_div_cancel₀ _ (one_pos.trans_le (r u)).ne').le
set_option synthInstance.maxSize 1024 in
theorem Par.advF_inj {M : Data} [Fintype M.Msg] {P : Par M} (hP : P.Hyp) (h : M.Hyp) {Φ : FP M} (hΦ : Φ.Hyp)
    {t : Tree M} (ht : t.Hyp) {md : Mode M} (ok : md.Ok P Φ.ν) {p₀ : Prog M.Hs M.Hs M.Item} (hp : Prior p₀)
    (i1 : Function.Injective M.hdg) (i2 : Function.Injective t.htr) (φ : M.Hs) : Par.AdvF hP h Φ t md p₀ φ 0 0 0 0 where
  dg i _ j _ := ((Par.fillG_valid hP h hΦ ok hp ht i j 0).adv_inj i1 φ).le
  tr i _ j _ l _ := ((Par.fillG_valid hP h hΦ ok hp ht i j (l + 1)).adv_inj i2 φ).le
  cdg := (Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, _, _, a, b⟩ => a (i1 b)).le
  ctr := (Finset.sum_eq_zero fun _ _ => if_neg fun ⟨_, _, _, _, _, _, _, a, b⟩ => a (i2 b)).le
namespace Par
variable {M : Data} {𝒜 : Adv M.A M.Pt M.Val} {q qc : ℕ}
/-- The parameters P with the frames for classical queries. -/
def onF (P : Par M) (L : Flags 𝒜 q qc) (hr : 0 < M.rb) : Par M :=
  { T := Option (Fin q × Bool), f := L.frames hr, ψ := P.ψ, τ0 := P.τ0, εh := P.εh, sT := P.sT, sR := P.sR, μT := P.μT,
    μR := P.μR, nT := P.nT, nR := P.nR, n := P.n, C := P.C }
theorem Hyp.onF {P : Par M} (hP : P.Hyp) (L : Flags 𝒜 q qc) (hr : 0 < M.rb) : (P.onF L hr).Hyp :=
  ⟨L.frames_diag hr, hP.char, hP.τ0, hP.sT, hP.sR, hP.εh0, hP.εh, hP.testT, hP.testR, hP.srch⟩
theorem forks_onF {P : Par M} (h : M.Hyp) (L : Flags 𝒜 q qc) (hr : 0 < M.rb) (hτ : 0 < P.τ0) (s : (P.onF L hr).Sites) :
    (P.onF L hr).Forks 𝒜.φ (Lam q (qc + M.rb) ^ 2) :=
  forks_of h s _ fun pt s a acc shows b c => L.forks hr hτ M.ok h.ok_ne pt s a acc shows b c
end Par

end QuantumRewinding.WideBottomModel
