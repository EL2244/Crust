import Mathlib
/-! Algebraic step, hybrid chain, dual-vector argument. -/
open Finset Matrix
namespace Walk

section Algebra
variable {F : Type*} [Field F]

open Classical in
/-- n_J = cc_J if cc_J ≠ 0, else 1 -/
noncomputable def nn (c : F) : F := if c ≠ 0 then c else 1
open Classical in
/-- chi_J (psi'_J on the page), the vector planted in the other slot of A, given psi_J, phi_J and cc_J (gamma_J on the page); psi_{J-1} = psi_J + cc_J phi_J -/
noncomputable def chi {m : Type*} (ψ φ : m → F) (c : F) : m → F := if c ≠ 0 then ψ + c • φ else ψ + φ

theorem nn_ne (c : F) : nn c ≠ 0 := by unfold nn; split_ifs with h <;> simp_all
theorem chi_sub {m : Type*} (ψ φ : m → F) (c : F) : chi ψ φ c - ψ = nn c • φ := by
  unfold chi nn; split_ifs <;> simp

/-- psi_J = sum_{J' ≥ i} cc φ (i = J+1), positions linearised as 0..Nc-1 -/
def psi {m : Type*} (Nc : ℕ) (cc : ℕ → F) (φ : ℕ → m → F) (i : ℕ) : m → F := ∑ J ∈ Ico i Nc, cc J • φ J
theorem psi_top {m : Type*} (Nc : ℕ) (cc : ℕ → F) (φ : ℕ → m → F) : psi Nc cc φ Nc = 0 := by simp [psi]
theorem psi_bot {m : Type*} (Nc : ℕ) (cc : ℕ → F) (φ : ℕ → m → F)
    (h : ∑ J ∈ range Nc, cc J • φ J = 0) : psi Nc cc φ 0 = 0 := by
  rw [psi, ← range_eq_Ico, h]
/-- psi_{J-1} sits in the chi slot if cc_J ≠ 0, and in the psi slot otherwise -/
theorem psi_next {m : Type*} (Nc : ℕ) (cc : ℕ → F) (φ : ℕ → m → F) (J : ℕ) (hJ : J < Nc) :
    (cc J ≠ 0 → psi Nc cc φ J = chi (psi Nc cc φ (J+1)) (φ J) (cc J)) ∧
    (cc J = 0 → psi Nc cc φ J = psi Nc cc φ (J+1)) := by
  have : psi Nc cc φ J = psi Nc cc φ (J+1) + cc J • φ J := by
    rw [psi, psi, sum_eq_sum_Ico_succ_bot hJ, add_comm]
  constructor
  · intro h; simp [this, chi, h]
  · intro h; rw [this, h]; simp

/-- at the root, the check equation Z^u_{J-1} = <phi_J,Z^w> + Z^r_J makes l vanish -/
theorem root_l {m : Type*} [Fintype m] (ψ φ Zw : m → F) (c zu zr : F) (hchk : zu = φ ⬝ᵥ Zw + zr) :
    nn c * (zu - zr) - (chi ψ φ c ⬝ᵥ Zw - ψ ⬝ᵥ Zw) = 0 := by
  rw [← sub_dotProduct, chi_sub, smul_dotProduct, hchk]; simp

/-- l-part: l_L + c l_R = 0 at two distinct classes c ≠ c' forces both to vanish -/
theorem l_split (lL lR c c' : F) (hc : c ≠ c') (h : lL + c * lR = 0) (h' : lL + c' * lR = 0) :
    lL = 0 ∧ lR = 0 := by
  have : (c - c') * lR = 0 := by linear_combination h - h'
  have hR : lR = 0 := (mul_eq_zero.1 this).resolve_left (sub_ne_zero.2 hc)
  exact ⟨by simpa [hR] using h, hR⟩

/-- Lemma 4. R stands for R_*, with its maps red to R_q and img to F. A vector s over R represents red ∘ s. -/
theorem line_step {R Rq ι V : Type*} [CommRing R] [CommRing Rq] [AddCommGroup V] [Module F V]
    (red : R →+* Rq) (img : R →+* F) (δ0 δ1 : ι → Rq) (Y0 Y1 : V) (l : ((ι → F) × V) →ₗ[F] F)
    (c c' : R) (u : Rˣ) (hu : c - c' = u) (s s' : ι → R)
    (hs : red ∘ s = δ0 + red c • δ1) (hs' : red ∘ s' = δ0 + red c' • δ1)
    (hl : l (img ∘ s, Y0 + img c • Y1) = 0) (hl' : l (img ∘ s', Y0 + img c' • Y1) = 0) :
    let s1 := (↑u⁻¹ : R) • (s - s')
    let s0 := s - c • s1
    red ∘ s0 = δ0 ∧ red ∘ s1 = δ1 ∧ l (img ∘ s0, Y0) = 0 ∧ l (img ∘ s1, Y1) = 0 ∧
      ∀ c'' s'', red ∘ s'' = δ0 + red c'' • δ1 →
        red ∘ ((c' - c'') • s + (c'' - c) • s' + (c - c') • s'') = 0 ∧
        ((c' - c'') • s + (c'' - c) • s' + (c - c') • s'' = 0 ↔ s'' = s0 + c'' • s1) := by
  intro s1 s0
  have e1 : (c - c') • s1 = s - s' := by rw [hu, smul_smul, Units.mul_inv, one_smul]
  have es : s = s0 + c • s1 := by simp [s0]
  have es' : s' = s0 + c' • s1 := by linear_combination (norm := module) es + e1
  have r1 : red ∘ s1 = δ1 := by
    funext i
    have a := congrFun hs i; have b := congrFun hs' i; have e := congrArg red (congrFun e1 i)
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_sub] at *
    refine ((u.isUnit.map red).mul_left_cancel ?_)
    rw [← hu, map_sub]; linear_combination e + a - b
  have r0 : red ∘ s0 = δ0 := by
    funext i
    have a := congrFun hs i; have b := congrFun r1 i
    simp only [s0, Function.comp, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, smul_eq_mul, map_mul, map_sub] at *
    rw [a, b]; ring
  have lin : ∀ d : R, l (img ∘ (s0 + d • s1), Y0 + img d • Y1) = l (img ∘ s0, Y0) + img d * l (img ∘ s1, Y1) := by
    intro d
    rw [← smul_eq_mul, ← map_smul, ← map_add]; congr 2; funext i; simp
  have hne : img c ≠ img c' := fun h => (u.isUnit.map img).ne_zero (by rw [← hu, map_sub, h, sub_self])
  obtain ⟨l0, l1⟩ := l_split _ _ _ _ hne ((lin c).symm.trans (es ▸ hl)) ((lin c').symm.trans (es' ▸ hl'))
  refine ⟨r0, r1, l0, l1, fun c'' s'' hs'' => ⟨?_, ?_⟩⟩
  · funext i
    have a := congrFun hs i; have b := congrFun hs' i; have e := congrFun hs'' i
    simp only [Function.comp, Pi.add_apply, Pi.smul_apply, Pi.zero_apply, smul_eq_mul, map_mul, map_sub,
      map_add] at *
    rw [a, b, e]; ring
  · have : (c' - c'') • s + (c'' - c) • s' + (c - c') • s'' = (c - c') • (s'' - (s0 + c'' • s1)) := by
      linear_combination (norm := module) (c' - c'') • es + (c'' - c) • es'
    rw [this, hu, u.isUnit.smul_eq_zero, sub_eq_zero]

/-- The step I_J => I_{J-1}. s1 = Dec_psi(t_w), s2 = Dec_chi(t_w) are the same for all runs k;
s3,s4,s5 = Dec of u_{j-1}, u_j, rho u_j in run k; Dn = Dec_{psi_{J-1}}(t_w). -/
theorem step {K : Type*} [Fintype K] (v ρ s3 s4 s5 : K → F) (j : ℕ) (c s1 s2 Dn S : F)
    (hv : ∑ k, v k * ρ k ^ j = c)
    (hl : ∀ k, nn c * (s3 k - s5 k) - (s2 - s1) = 0) (h5 : ∀ k, s5 k = ρ k * s4 k)
    (hD1 : c ≠ 0 → Dn = s2) (hD0 : c = 0 → Dn = s1)
    (hI : s1 = S + ∑ k, v k * ρ k ^ (j+1) * s4 k) :
    Dn = S + ∑ k, v k * ρ k ^ j * s3 k := by
  set al := (s2 - s1) / nn c with hal
  have h3 : ∀ k, s3 k = al + ρ k * s4 k := by
    intro k
    have := hl k
    have hn := nn_ne c
    rw [hal, ← h5 k]; field_simp; linear_combination this
  have hsum : ∑ k, v k * ρ k ^ j * s3 k = c * al + ∑ k, v k * ρ k ^ (j+1) * s4 k := by
    rw [← hv, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [h3 k]; ring
  have hc : c * al = Dn - s1 := by
    by_cases h : c = 0
    · rw [hD0 h, h]; simp
    · rw [hD1 h, hal]; simp only [nn, ne_eq, h, not_false_eq_true, if_true]; field_simp
  rw [hsum, hc]; linear_combination hI
end Algebra

section Chain
open MeasureTheory
variable {F : Type*} [Field F] {K : Type*} [Fintype K] {Ω : Type*}

/-- Random variables of the walk. State (b,i), i ≤ N b, is J=(b,i-1). D b i = Dec of the A-slot holding psi_J,
U b i k = Dec of u_{b,i-1} in run k; Dchi, R = the other A-slot and the rho-u part in hybrid H_{(b,j)}. -/
structure Data (F K Ω : Type*) [Field F] [Fintype K] where
  ν : ℕ
  N : ℕ → ℕ
  C : Ω → Prop                    -- family complete (and rho_k distinct)
  Def : ℕ → ℕ → Ω → Prop          -- all Dec read by I_J are defined
  cc : ℕ → ℕ → Ω → F
  ρ : K → Ω → F
  v : ℕ → K → Ω → F
  y : ℕ → K → Ω → F
  D : ℕ → ℕ → Ω → F
  Dchi : ℕ → ℕ → Ω → F
  U : ℕ → ℕ → K → Ω → F
  R : ℕ → ℕ → K → Ω → F
  hv : ∀ ω, C ω → ∀ b < ν, ∀ j < N b, ∑ k, v b k ω * ρ k ω ^ j = cc b j ω
  slot1 : ∀ b j ω, j < N b → cc b j ω ≠ 0 → D b j ω = Dchi b j ω
  slot0 : ∀ b j ω, j < N b → cc b j ω = 0 → D b j ω = D b (j+1) ω
  Ubot : ∀ b k ω, 0 < N b → U b 0 k ω = y b k ω            -- s_3 := Y_b at j=0
  Utop : ∀ b k ω, U b (N b) k ω = 0
  Npos : ∀ b < ν, 0 < N b
  glueD : ∀ b ω, D b (N b) ω = D (b+1) 0 ω                 -- same functional, same slot
  glueDef : ∀ b ω, Def (b+1) 0 ω → Def b (N b) ω

variable (X : Data F K Ω)
def Data.vy (b : ℕ) (ω : Ω) : F := ∑ k, X.v b k ω * X.y b k ω
def Data.Inv (b i : ℕ) (ω : Ω) : Prop := X.Def b i ω ∧
  X.D b i ω = ∑ b' ∈ Ico (b+1) X.ν, X.vy b' ω + ∑ k, X.v b k ω * X.ρ k ω ^ i * X.U b i k ω
/-- what the merge property delivers at the leaves of all runs in hybrid H_{(b,j)} -/
def Data.Good (b j : ℕ) (ω : Ω) : Prop := X.Def b j ω ∧
  (∀ k, nn (X.cc b j ω) * (X.U b j k ω - X.R b j k ω) - (X.Dchi b j ω - X.D b (j+1) ω) = 0) ∧
  (∀ k, X.R b j k ω = X.ρ k ω * X.U b (j+1) k ω)
def Data.E (b i : ℕ) : Set Ω := {ω | X.C ω ∧ ¬ X.Inv b i ω}
def Data.Bd (b : ℕ) : Set Ω := {ω | X.C ω ∧ ¬ (X.Def b 0 ω ∧ X.D b 0 ω = ∑ b' ∈ Ico b X.ν, X.vy b' ω)}

theorem Data.inv_step (b j : ℕ) (hb : b < X.ν) (hj : j < X.N b) (ω : Ω) (hC : X.C ω)
    (hG : X.Good b j ω) (hI : X.Inv b (j+1) ω) : X.Inv b j ω :=
  ⟨hG.1, step _ _ _ _ _ j _ _ _ _ _ (X.hv ω hC b hb j hj) hG.2.1 hG.2.2
    (X.slot1 b j ω hj) (X.slot0 b j ω hj) hI.2⟩

/-- General hybrid chain: mu b j = H_{(b,j)}, mu0 = uniform keys; per-switch costs a b j, a0; merge-error cost e; end costs et, eb. -/
theorem chain_gen [MeasurableSpace Ω] (μ : ℕ → ℕ → Measure Ω) (μ0 : Measure Ω) (a : ℕ → ℕ → ENNReal) (a0 e et eb : ENNReal)
    (glue : ∀ b < X.ν, μ b (X.N b) = μ (b+1) 0)
    (ml : ∀ b < X.ν, ∀ j < X.N b, μ b j {ω | X.C ω ∧ ¬ X.Good b j ω} ≤ e)
    (sw : ∀ b < X.ν, ∀ j < X.N b, μ b j (X.E b (j+1)) ≤ μ b (j+1) (X.E b (j+1)) + a b j)
    (top : μ X.ν 0 {ω | X.C ω ∧ ¬ (X.Def X.ν 0 ω ∧ X.D X.ν 0 ω = 0)} ≤ et)
    (bot : μ 0 0 {ω | X.C ω ∧ X.Def 0 0 ω ∧ X.D 0 0 ω ≠ 0} ≤ eb)
    (back : μ0 {ω | X.C ω ∧ ∑ b ∈ range X.ν, X.vy b ω ≠ 0} ≤
      μ 0 0 {ω | X.C ω ∧ ∑ b ∈ range X.ν, X.vy b ω ≠ 0} + a0) :
    μ0 {ω | X.C ω ∧ ∑ b ∈ range X.ν, X.vy b ω ≠ 0} ≤
      (∑ b ∈ range X.ν, ∑ j ∈ range (X.N b), (a b j + e)) + a0 + et + eb := by
  have one : ∀ b < X.ν, ∀ j < X.N b, μ b j (X.E b j) ≤ μ b (j+1) (X.E b (j+1)) + (a b j + e) := by
    intro b hb j hj
    have hsub : X.E b j ⊆ X.E b (j+1) ∪ {ω | X.C ω ∧ ¬ X.Good b j ω} := by
      intro ω ⟨hC, hI⟩
      by_cases hG : X.Good b j ω
      · exact Or.inl ⟨hC, fun h => hI (X.inv_step b j hb hj ω hC hG h)⟩
      · exact Or.inr ⟨hC, hG⟩
    calc _ ≤ _ := measure_mono hsub
      _ ≤ _ := measure_union_le _ _
      _ ≤ (μ b (j+1) (X.E b (j+1)) + a b j) + e := add_le_add (sw b hb j hj) (ml b hb j hj)
      _ = _ := by ring
  have blk : ∀ b < X.ν, μ b 0 (X.Bd b) ≤ μ (b+1) 0 (X.Bd (b+1)) + ∑ j ∈ range (X.N b), (a b j + e) := by
    intro b hb
    have h1 : ∀ i ≤ X.N b, μ b 0 (X.E b 0) ≤ μ b i (X.E b i) + ∑ j ∈ range i, (a b j + e) := by
      intro i
      induction i with
      | zero => simp
      | succ i ih =>
        intro hi
        calc _ ≤ _ := ih (by omega)
          _ ≤ (μ b (i+1) (X.E b (i+1)) + (a b i + e)) + ∑ j ∈ range i, (a b j + e) := by
              gcongr; exact one b hb i (by omega)
          _ = _ := by rw [sum_range_succ]; ring
    have h2 : X.Bd b ⊆ X.E b 0 := by
      intro ω ⟨hC, hn⟩
      refine ⟨hC, fun h => hn ⟨h.1, ?_⟩⟩
      rw [h.2, sum_eq_sum_Ico_succ_bot hb, add_comm]
      simp [Data.vy, X.Ubot _ _ _ (X.Npos b hb)]
    have h3 : X.E b (X.N b) ⊆ X.Bd (b+1) := by
      intro ω ⟨hC, hn⟩
      refine ⟨hC, fun h => hn ⟨X.glueDef _ _ h.1, ?_⟩⟩
      rw [X.glueD, h.2]; simp [X.Utop]
    calc _ ≤ _ := measure_mono h2
      _ ≤ _ := h1 _ le_rfl
      _ ≤ _ := by rw [glue b hb]; gcongr
  have all : ∀ i ≤ X.ν, μ 0 0 (X.Bd 0) ≤ μ i 0 (X.Bd i) + ∑ b ∈ range i, ∑ j ∈ range (X.N b), (a b j + e) := by
    intro i
    induction i with
    | zero => simp
    | succ i ih =>
      intro hi
      calc _ ≤ _ := ih (by omega)
        _ ≤ (μ (i+1) 0 (X.Bd (i+1)) + ∑ j ∈ range (X.N i), (a i j + e)) + ∑ b ∈ range i, ∑ j ∈ range (X.N b), (a b j + e) := by
            gcongr; exact blk i (by omega)
        _ = _ := by rw [sum_range_succ]; ring
  have htop : μ X.ν 0 (X.Bd X.ν) ≤ et := by simpa [Data.Bd] using top
  have hsub : {ω | X.C ω ∧ ∑ b ∈ range X.ν, X.vy b ω ≠ 0} ⊆
      X.Bd 0 ∪ {ω | X.C ω ∧ X.Def 0 0 ω ∧ X.D 0 0 ω ≠ 0} := by
    intro ω ⟨hC, hn⟩
    by_cases h : ω ∈ X.Bd 0
    · exact Or.inl h
    · right
      obtain ⟨h1, h2⟩ : X.Def 0 0 ω ∧ X.D 0 0 ω = ∑ b' ∈ Ico 0 X.ν, X.vy b' ω := by
        by_contra h'; exact h ⟨hC, h'⟩
      exact ⟨hC, h1, by rw [h2, ← range_eq_Ico]; exact hn⟩
  calc _ ≤ _ := back
    _ ≤ (μ 0 0 (X.Bd 0) + eb) + a0 := by
        gcongr
        exact (measure_mono hsub).trans ((measure_union_le _ _).trans (by gcongr))
    _ ≤ ((et + ∑ b ∈ range X.ν, ∑ j ∈ range (X.N b), (a b j + e)) + eb) + a0 := by
        gcongr
        exact (all _ le_rfl).trans (by gcongr)
    _ = _ := by ring

/-- Hybrid chain with uniform costs (Dec_0 := 0): with C = sum of the N_b positions, per-switch cost a and merge-error cost e, the total is C a + C e.
mu b (N b) is only a name for H_{(b+1,0)}; the last one (b+1 = ν) is a dummy with no hypothesis. -/
theorem chain [MeasurableSpace Ω] (μ : ℕ → ℕ → Measure Ω) (μ0 : Measure Ω) (a e : ENNReal) (hν : 0 < X.ν)
    (glue : ∀ b < X.ν, μ b (X.N b) = μ (b+1) 0)
    (ml : ∀ b < X.ν, ∀ j < X.N b, μ b j {ω | X.C ω ∧ ¬ X.Good b j ω} ≤ e)
    (sw : ∀ b < X.ν, ∀ j < X.N b, ¬ (b + 1 = X.ν ∧ j + 1 = X.N b) →
      μ b j (X.E b (j+1)) ≤ μ b (j+1) (X.E b (j+1)) + a)
    (top : ∀ ω, X.Def X.ν 0 ω ∧ X.D X.ν 0 ω = 0) (bot : ∀ ω, X.D 0 0 ω = 0)
    (back : μ0 {ω | X.C ω ∧ ∑ b ∈ range X.ν, X.vy b ω ≠ 0} ≤
      μ 0 0 {ω | X.C ω ∧ ∑ b ∈ range X.ν, X.vy b ω ≠ 0} + a) :
    μ0 {ω | X.C ω ∧ ∑ b ∈ range X.ν, X.vy b ω ≠ 0} ≤ (∑ b ∈ range X.ν, X.N b : ℕ) * (a + e) := by
  have := chain_gen X μ μ0 (fun b j => if b + 1 = X.ν ∧ j + 1 = X.N b then 0 else a) a e 0 0 glue ml
    (by
      intro b hb j hj
      by_cases h : b + 1 = X.ν ∧ j + 1 = X.N b
      · have : X.E b (j+1) = ∅ := by
          ext ω
          simp only [Data.E, Set.mem_empty_iff_false, iff_false]
          rintro ⟨_, hn⟩
          apply hn
          rw [h.2]
          refine ⟨X.glueDef _ _ (h.1 ▸ (top ω).1), ?_⟩
          rw [X.glueD, h.1, (top ω).2]; simp [X.Utop]
        simp [this]
      · simpa [h] using sw b hb j hj h)
    (by simp [top]) (by simp [bot]) back
  refine this.trans (le_of_eq ?_)
  obtain ⟨n, hn⟩ : ∃ n, X.ν = n + 1 := ⟨X.ν - 1, by omega⟩
  obtain ⟨k, hk⟩ : ∃ k, X.N n = k + 1 := ⟨X.N n - 1, by have := X.Npos n (by omega); omega⟩
  rw [hn, sum_range_succ, sum_range_succ (n := n), hk, sum_range_succ]
  rw [sum_congr rfl (g := fun b => (X.N b : ENNReal) * (a + e)), sum_congr rfl (s₁ := range k) (g := fun _ => a + e)]
  · simp only [sum_const, card_range, nsmul_eq_mul, and_self, if_true, ← sum_mul]; push_cast; ring
  · intro j hj; rw [mem_range] at hj; rw [if_neg (by omega)]
  · intro b hb; rw [mem_range] at hb
    rw [sum_congr rfl (g := fun _ => a + e)]
    · simp [mul_add]
    · intro j _; rw [if_neg (by omega)]

/-- The walk of an honest prover with one polynomial: witness w, rows φ_j, partial sums h of Horner's rule in
each run, and exact readings. -/
noncomputable def honestData {m : Type*} [Fintype m] (N : ℕ) (hN : 0 < N) (φ : ℕ → m → F) (w : m → F)
    (ρ v : K → F) (h : ℕ → K → F) (ht : ∀ k, h N k = 0) : Data F K Unit :=
  let cc : ℕ → F := fun j => ∑ k, v k * ρ k ^ j
  { ν := 1, N := fun b => if b = 0 then N else 0, C := fun _ => True, Def := fun _ _ _ => True,
    cc := fun _ j _ => cc j, ρ := fun k _ => ρ k, v := fun _ k _ => v k, y := fun _ k _ => h 0 k,
    D := fun b i _ => if b = 0 then psi N cc φ i ⬝ᵥ w else 0,
    Dchi := fun _ j _ => chi (psi N cc φ (j+1)) (φ j) (cc j) ⬝ᵥ w,
    U := fun b i k _ => if b = 0 then h i k else 0, R := fun _ j k _ => ρ k * h (j+1) k,
    hv := fun _ _ _ _ _ _ => rfl
    slot1 := fun b j _ hj hc => by
      by_cases hb : b = 0
      · simp only [hb, if_true] at hj ⊢; rw [(psi_next N cc φ j hj).1 hc]
      · simp [hb] at hj
    slot0 := fun b j _ hj hc => by
      by_cases hb : b = 0
      · simp only [hb, if_true] at hj ⊢; rw [(psi_next N cc φ j hj).2 hc]
      · simp [hb] at hj
    Ubot := fun b k _ hb => by by_cases h0 : b = 0 <;> simp_all
    Utop := fun b k _ => by by_cases h0 : b = 0 <;> simp_all
    Npos := fun b hb => by simp [show b = 0 by omega, hN]
    glueD := fun b _ => by by_cases h0 : b = 0 <;> simp [h0, psi_top]
    glueDef := fun _ _ _ => trivial }

/-- If Horner's rule holds and v is a parity check, the honest walk is good at every step and meets the end
conditions of chain, on a family that is good. -/
theorem honest {m : Type*} [Fintype m] (N : ℕ) (hN : 0 < N) (φ : ℕ → m → F) (w : m → F) (ρ v : K → F)
    (h : ℕ → K → F) (ht : ∀ k, h N k = 0) (hs : ∀ k, ∀ j < N, h j k = φ j ⬝ᵥ w + ρ k * h (j+1) k)
    (hγ : ∑ j ∈ range N, (∑ k, v k * ρ k ^ j) • φ j = 0) :
    let X := honestData N hN φ w ρ v h ht
    X.C () ∧ (∀ j < N, X.Good 0 j ()) ∧ (X.Def X.ν 0 () ∧ X.D X.ν 0 () = 0) ∧ X.D 0 0 () = 0 := by
  refine ⟨trivial, fun j hj => ⟨trivial, fun k => ?_, fun k => by simp [honestData]⟩,
    ⟨trivial, by simp [honestData]⟩, by simp [honestData, psi_bot _ _ _ hγ]⟩
  simpa [honestData] using root_l _ (φ j) w (∑ k, v k * ρ k ^ j) _ _ (hs k j hj)

/-- The merge error cannot be dropped from chain: a prover whose values fail the parity check meets every other
hypothesis with cost 0. One coefficient with row 0, two runs with values 0 and 1, and weights 1 and -1. -/
theorem merge_error_needed : ∃ X : Data ℚ Bool Unit, 0 < X.ν ∧ X.C () ∧
    (X.Def X.ν 0 () ∧ X.D X.ν 0 () = 0) ∧ X.D 0 0 () = 0 ∧ ∑ b ∈ range X.ν, X.vy b () ≠ 0 :=
  ⟨{ ν := 1, N := fun b => if b = 0 then 1 else 0, C := fun _ => True, Def := fun _ _ _ => True,
     cc := fun _ _ _ => 0, ρ := fun k _ => if k then 1 else 0, v := fun _ k _ => if k then 1 else -1,
     y := fun _ k _ => if k then 1 else 0, D := fun _ _ _ => 0, Dchi := fun _ _ _ => 0,
     U := fun b i k _ => if b = 0 ∧ i = 0 ∧ k then 1 else 0, R := fun _ _ _ _ => 0,
     hv := fun _ _ b hb j hj => by
       obtain rfl : b = 0 := by omega
       obtain rfl : j = 0 := by simpa using hj
       simp
     slot1 := by simp, slot0 := by simp
     Ubot := fun b k _ hb => by by_cases h0 : b = 0 <;> simp_all
     Utop := fun b k _ => by by_cases h0 : b = 0 <;> simp_all
     Npos := fun b hb => by simp [show b = 0 by omega]
     glueD := by simp, glueDef := by simp }, by simp, trivial, ⟨trivial, rfl⟩, rfl, by simp [Data.vy]⟩
end Chain

/-- integer merge lemma, gcd step: (e_L,e_R)/a in lowest terms, g | g_c and g | g_c' imply g | c-c' -/
theorem gcd_step {ι : Type*} [Fintype ι] (a g c c' : ℤ) (eL eR : ι → ℤ)
    (low : ∀ t : ℤ, t ∣ a → (∀ i, t ∣ eL i) → (∀ i, t ∣ eR i) → IsUnit t)
    (ha : g ∣ a) (h : ∀ i, g ∣ eL i + c * eR i) (h' : ∀ i, g ∣ eL i + c' * eR i) : g ∣ c - c' := by
  classical
  let G : ℤ := gcd a (gcd (univ.gcd eL) (univ.gcd eR))
  have hG : IsUnit G := low G (gcd_dvd_left _ _)
    (fun i => ((gcd_dvd_right _ _).trans (gcd_dvd_left _ _)).trans (Finset.gcd_dvd (mem_univ i)))
    (fun i => ((gcd_dvd_right _ _).trans (gcd_dvd_right _ _)).trans (Finset.gcd_dvd (mem_univ i)))
  have mg : ∀ x y : ℤ, g ∣ (c - c') * x → g ∣ (c - c') * y → g ∣ (c - c') * gcd x y := fun x y hx hy =>
    (dvd_gcd hx hy).trans (_root_.gcd_mul_left' _ _ _).dvd
  have mf : ∀ f : ι → ℤ, (∀ i, g ∣ (c - c') * f i) → g ∣ (c - c') * univ.gcd f := by
    intro f hf
    induction (univ : Finset ι) using Finset.induction_on with
    | empty => simp
    | insert i s _ ih => rw [gcd_insert]; exact mg _ _ (hf i) ih
  have : g ∣ (c - c') * G := mg _ _ (ha.mul_left _) (mg _ _ (mf _ fun i => by
      have := dvd_sub ((h' i).mul_left c) ((h i).mul_left c')
      convert this using 1; ring) (mf _ fun i => by
      have := dvd_sub (h i) (h' i)
      convert this using 1; ring))
  exact (hG.dvd_mul_right).1 this

section Dual
variable {F : Type*} [Field F]

theorem vander_onto {M N : ℕ} (hN : N ≤ M) (ρ : Fin M → F) (hρ : Function.Injective ρ) (c : Fin N → F) :
    ∃ v : Fin M → F, ∀ j : Fin N, ∑ k, v k * ρ k ^ (j : ℕ) = c j := by
  classical
  have hd : IsUnit (vandermonde ρ).det := (det_vandermonde_ne_zero_iff.2 hρ).isUnit
  let c' : Fin M → F := fun i => if h : (i : ℕ) < N then c ⟨i, h⟩ else 0
  refine ⟨c' ᵥ* (vandermonde ρ)⁻¹, fun j => ?_⟩
  have : (c' ᵥ* (vandermonde ρ)⁻¹) ᵥ* vandermonde ρ = c' := by
    rw [vecMul_vecMul, nonsing_inv_mul _ hd, vecMul_one]
  have h := congrFun this (Fin.castLE hN j)
  simpa [vecMul, dotProduct, vandermonde_apply, c'] using h

variable {B m : Type*} [Fintype B] [Fintype m] {M : ℕ} (N : B → ℕ) (ρ : Fin M → F)
  (φ : (Σ b, Fin (N b)) → m → F)

/-- v ↦ cc, cc_{bj} = sum_k v_{bk} rho_k^j -/
def Vm : (B × Fin M → F) →ₗ[F] ((Σ b, Fin (N b)) → F) where
  toFun v J := ∑ k, v (J.1, k) * ρ k ^ (J.2 : ℕ)
  map_add' u v := by ext; simp [add_mul, sum_add_distrib]
  map_smul' a v := by ext; simp [mul_sum, mul_assoc]
/-- cc ↦ cc^T Phi -/
def PhiT : ((Σ b, Fin (N b)) → F) →ₗ[F] (m → F) where
  toFun c := ∑ J, c J • φ J
  map_add' u v := by simp [add_smul, sum_add_distrib]
  map_smul' a v := by simp [smul_sum, mul_smul]
/-- w ↦ (a^(b)(rho_k))_{b,k}; its range is the code of honest evaluations -/
def Ev : (m → F) →ₗ[F] (B × Fin M → F) where
  toFun w p := ∑ j : Fin (N p.1), (φ ⟨p.1, j⟩ ⬝ᵥ w) * ρ p.2 ^ (j : ℕ)
  map_add' u v := by ext; simp [add_mul, sum_add_distrib]
  map_smul' a v := by ext; simp [mul_sum, mul_assoc]

omit [Fintype B] in
theorem Vm_surj (hN : ∀ b, N b ≤ M) (hρ : Function.Injective ρ) : Function.Surjective (Vm N ρ) := by
  intro c
  choose v hv using fun b => vander_onto (hN b) ρ hρ (fun j => c ⟨b, j⟩)
  exact ⟨fun p => v p.1 p.2, funext fun J => hv J.1 J.2⟩

theorem adj (v : B × Fin M → F) (w : m → F) :
    v ⬝ᵥ Ev N ρ φ w = PhiT N φ (Vm N ρ v) ⬝ᵥ w := by
  simp only [PhiT, Vm, Ev, LinearMap.coe_mk, AddHom.coe_mk, sum_dotProduct, smul_dotProduct, smul_eq_mul]
  rw [dotProduct, Fintype.sum_prod_type, Fintype.sum_sigma]
  refine sum_congr rfl fun b _ => ?_
  simp only [mul_sum, sum_mul]
  rw [sum_comm]
  refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => by ring

/-- the dual code is V^{-1}(ker Phi^T) -/
theorem dual_eq (v : B × Fin M → F) :
    (∀ y ∈ LinearMap.range (Ev N ρ φ), v ⬝ᵥ y = 0) ↔ PhiT N φ (Vm N ρ v) = 0 := by
  classical
  constructor
  · intro h
    ext i
    have := h _ ⟨Pi.single i 1, rfl⟩
    rw [adj] at this; simpa using this
  · rintro h _ ⟨w, rfl⟩; rw [adj, h]; simp

theorem separate {ι : Type*} [Fintype ι] (C : Submodule F (ι → F)) (y : ι → F) (hy : y ∉ C) :
    ∃ v : ι → F, (∀ c ∈ C, v ⬝ᵥ c = 0) ∧ v ⬝ᵥ y ≠ 0 := by
  classical
  have := (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff C y).not.2 hy
  push Not at this
  obtain ⟨f, hf, hfy⟩ := this
  have e : ∀ x : ι → F, (fun i => f (fun j => if i = j then 1 else 0)) ⬝ᵥ x = f x := by
    intro x; rw [LinearMap.pi_apply_eq_sum_univ f x]; simp [dotProduct, mul_comm]
  exact ⟨_, fun c hc => by rw [e]; exact (Submodule.mem_dualAnnihilator f).1 hf c hc, by rw [e]; exact hfy⟩

open Classical in
/-- two-stage sampling: cc uniform in H, v uniform in the fibre; g nonzero on f^{-1}H vanishes w.p. exactly 1/|F| -/
theorem two_stage [Fintype F] {V W : Type*} [AddCommGroup V] [AddCommGroup W] [Module F V] [Module F W]
    [Fintype V] [Fintype W] (f : V →ₗ[F] W) (hf : Function.Surjective f) (H : Submodule F W)
    (g : V →ₗ[F] F) (v0 : V) (h0 : f v0 ∈ H) (hg : g v0 ≠ 0) :
    (∑ c ∈ univ.filter (· ∈ H), (#{v | f v = c ∧ g v = 0} : ℝ) / #{v | f v = c}) / #{c | c ∈ H}
      = 1 / Fintype.card F := by
  set κ := #{v | f v = 0} with hκ
  have hfib : ∀ c, #{v | f v = c} = κ := fun c =>
    AddMonoidHom.card_fiber_eq_of_mem_range f (hf c) (hf 0)
  have κpos : 0 < κ := card_pos.2 ⟨0, by simp⟩
  have hH : 0 < #{c | c ∈ H} := card_pos.2 ⟨0, by simp⟩
  have A : #{v | f v ∈ H} = #{c | c ∈ H} * κ := by
    rw [card_eq_sum_card_fiberwise (f := f) (t := univ.filter (· ∈ H)) (fun v hv => by simpa using hv)]
    rw [sum_congr rfl (g := fun _ => κ), sum_const, smul_eq_mul]
    intro c hc; rw [← hfib c]; congr 1; ext v; simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact ⟨fun h => h.2, fun h => ⟨h ▸ hc, h⟩⟩
  have Bq : ∑ c ∈ univ.filter (· ∈ H), #{v | f v = c ∧ g v = 0} = #{v | f v ∈ H ∧ g v = 0} := by
    rw [card_eq_sum_card_fiberwise (f := f) (s := univ.filter fun v => f v ∈ H ∧ g v = 0)
      (t := univ.filter (· ∈ H)) (fun v hv => by simp at hv; simpa using hv.1)]
    refine sum_congr rfl fun c hc => ?_
    congr 1; ext v; simp only [mem_filter, mem_univ, true_and] at hc ⊢
    exact ⟨fun h => ⟨⟨h.1 ▸ hc, h.2⟩, h.1⟩, fun h => ⟨h.2, h.1.2⟩⟩
  have Cq : #{v | f v ∈ H} = Fintype.card F * #{v | f v ∈ H ∧ g v = 0} := by
    rw [card_eq_sum_card_fiberwise (f := g) (t := univ) (fun v _ => by simp)]
    rw [sum_congr rfl (g := fun _ => #{v | f v ∈ H ∧ g v = 0}), sum_const, smul_eq_mul, card_univ]
    intro t _
    refine card_bij' (fun v _ => v - (t / g v0) • v0) (fun v _ => v + (t / g v0) • v0) ?_ ?_ (by simp) (by simp)
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      refine ⟨by rw [map_sub, map_smul]; exact H.sub_mem hv.1 (H.smul_mem _ h0), ?_⟩
      rw [map_sub, map_smul, hv.2, smul_eq_mul]; field_simp; ring
    · intro v hv
      simp only [mem_filter, mem_univ, true_and] at hv ⊢
      refine ⟨by rw [map_add, map_smul]; exact H.add_mem hv.1 (H.smul_mem _ h0), ?_⟩
      rw [map_add, map_smul, hv.2, smul_eq_mul]; field_simp; ring
  simp_rw [hfib]
  rw [← sum_div, ← Nat.cast_sum, Bq]
  have : (Fintype.card F : ℝ) * #{v | f v ∈ H ∧ g v = 0} = #{c | c ∈ H} * κ := by
    exact_mod_cast Cq.symm.trans A
  have h1 : (0:ℝ) < κ := by exact_mod_cast κpos
  have h2 : (0:ℝ) < #{c | c ∈ H} := by exact_mod_cast hH
  have h3 : (0:ℝ) < Fintype.card F := by exact_mod_cast Fintype.card_pos
  field_simp; linear_combination this

open Classical in
/-- Pr over cc uniform in {cc^T Phi = 0}, then v uniform with V v = cc, of <v,y> = 0 -/
noncomputable def pz [Fintype F] (y : B × Fin M → F) : ℝ :=
  (∑ c ∈ univ.filter (fun c => PhiT N φ c = 0),
    (#{v | Vm N ρ v = c ∧ v ⬝ᵥ y = 0} : ℝ) / #{v | Vm N ρ v = c}) / #{c | PhiT N φ c = 0}

/-- y outside the code: <v,y> = 0 with probability exactly 1/|F| -/
theorem pz_out [Fintype F] (hN : ∀ b, N b ≤ M) (hρ : Function.Injective ρ) (y : B × Fin M → F)
    (hy : y ∉ LinearMap.range (Ev N ρ φ)) : pz N ρ φ y = 1 / Fintype.card F := by
  classical
  obtain ⟨v0, h1, h2⟩ := separate _ y hy
  let g : (B × Fin M → F) →ₗ[F] F :=
    { toFun := fun v => v ⬝ᵥ y, map_add' := fun a b => add_dotProduct a b y,
      map_smul' := fun a b => by simp }
  have := two_stage (Vm N ρ) (Vm_surj N ρ hN hρ) (LinearMap.ker (PhiT N φ)) g v0
    ((dual_eq N ρ φ v0).1 h1) h2
  simp only [LinearMap.mem_ker] at this
  unfold pz
  convert this

theorem pz_le [Fintype F] (y : B × Fin M → F) : pz N ρ φ y ≤ 1 := by
  classical
  unfold pz
  refine div_le_one_of_le₀ ?_ (by positivity)
  rw [card_eq_sum_ones, Nat.cast_sum]
  refine sum_le_sum fun c _ => ?_
  refine div_le_of_le_mul₀ (by positivity) (by positivity) ?_
  simp only [Nat.cast_one, one_mul, Nat.cast_le]
  exact card_le_card fun v hv => by simp at hv ⊢; exact hv.1

open Classical in
/-- Pr[C, y outside the code] ≤ Pr[C, <v,y> ≠ 0] + 1/|F| when cc is independent of the family (distribution p on families) -/
theorem fail_le [Fintype F] (hN : ∀ b, N b ≤ M) {A : Type*} (S : Finset A) (p : A → ℝ)
    (hp : ∀ x ∈ S, 0 ≤ p x) (h1 : ∑ x ∈ S, p x ≤ 1) (C : A → Prop) (r : A → Fin M → F)
    (y : A → B × Fin M → F) (hC : ∀ x, C x → Function.Injective (r x)) :
    ∑ x ∈ S with C x ∧ y x ∉ LinearMap.range (Ev N (r x) φ), p x ≤
      ∑ x ∈ S with C x, p x * (1 - pz N (r x) φ (y x)) + 1 / Fintype.card F := by
  have hq : (0:ℝ) ≤ 1 / Fintype.card F := by positivity
  calc _ ≤ ∑ x ∈ S, ((if C x then p x * (1 - pz N (r x) φ (y x)) else 0) + p x * (1 / Fintype.card F)) := by
        rw [sum_filter]
        refine sum_le_sum fun x hx => ?_
        have := hp x hx
        have hz := pz_le N (r x) φ (y x)
        by_cases h : C x ∧ y x ∉ LinearMap.range (Ev N (r x) φ)
        · simp only [h, not_false_eq_true, and_self, if_true]
          rw [pz_out N (r x) φ hN (hC x h.1) _ h.2]; exact le_of_eq (by ring)
        · simp only [h, if_false]
          split_ifs <;> [skip; skip] <;> nlinarith [mul_nonneg this hq, mul_nonneg this (sub_nonneg.2 hz)]
    _ ≤ _ := by
        rw [sum_add_distrib, ← sum_filter, ← sum_mul]
        nlinarith

end Dual
end Walk
#print axioms Walk.line_step
#print axioms Walk.gcd_step
#print axioms Walk.dual_eq
#print axioms Walk.pz_out
#print axioms Walk.fail_le
#print axioms Walk.step
#print axioms Walk.chain
#print axioms Walk.honest
#print axioms Walk.merge_error_needed
