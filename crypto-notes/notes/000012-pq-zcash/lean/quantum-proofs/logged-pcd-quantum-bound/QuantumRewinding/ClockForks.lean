import QuantumRewinding.ClockFilters
/-! The fork bound and the bad-set bound with the clock. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

/-- The eigenvalues of Z' = (1−P)Z(1−P) − Z span at most 2√p. -/
theorem zspan {P Z : E →ₗ[ℂ] E} (hP : Proj P) (hZ : Proj Z) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
    (e : P * Z * P = (p : ℂ) • P) (x : E) : |‖Z ((1 - P) x)‖ ^ 2 - ‖Z x‖ ^ 2 + p / 2 * ‖x‖ ^ 2| ≤ √p * ‖x‖ ^ 2 := by
  have a : ‖Z (P x)‖ ^ 2 = p * ‖P x‖ ^ 2 := by rw [← hZ.ev_eq, ← ev_sandwich hP.sym, e, ev_smul, hP.ev_eq]
  have b : ‖P (Z (P x))‖ ^ 2 = p ^ 2 * ‖P x‖ ^ 2 := by
    rw [← nsmul]; exact congrArg (‖·‖ ^ 2) (LinearMap.congr_fun e x)
  have c := hP.pyth (Z (P x))
  have d := hP.pyth x
  have s : Z x = Z (P x) + Z ((1 - P) x) := by rw [← map_add]; simp
  have i : ⟪Z (P x), Z ((1 - P) x)⟫_ℂ = ⟪(1 - P) (Z (P x)), (1 - P) x⟫_ℂ := by
    rw [← hZ.sym, hZ.ap, hP.compl.sym, hP.compl.ap]
  have r : (⟪(1 - P) (Z (P x)), (1 - P) x⟫_ℂ).re ^ 2 ≤ ‖(1 - P) (Z (P x))‖ ^ 2 * ‖(1 - P) x‖ ^ 2 := by
    rw [← mul_pow, ← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) ((Complex.abs_re_le_norm _).trans (norm_inner_le_norm _ _)) 2
  rw [s, nadd, i, a, ← d]
  rw [eq_sub_of_add_eq' c, a, b] at r
  have A0 := sq_nonneg ‖P x‖
  have B0 := sq_nonneg ‖(1 - P) x‖
  generalize ‖P x‖ ^ 2 = A at *
  generalize ‖(1 - P) x‖ ^ 2 = B at *
  generalize (⟪(1 - P) (Z (P x)), (1 - P) x⟫_ℂ).re = t at *
  refine abs_le_of_sq_le_sq ?_ (by positivity)
  rw [mul_pow, Real.sq_sqrt p0]
  have h1 : t ^ 2 ≤ p * (A * B) := by nlinarith [mul_nonneg (sq_nonneg p) (mul_nonneg A0 B0)]
  have h2 := mul_le_mul_of_nonneg_left h1 p0
  have h3 := mul_nonneg p0 (sq_nonneg ((B - A) / 2 + 2 * t))
  have h4 := mul_nonneg p0 (mul_nonneg (show 0 ≤ 3 - p by linarith) (sq_nonneg (B - A)))
  nlinarith

section site
variable {U O : ℕ → E →ₗ[ℂ] E} (hU : ∀ t, Uni (U t)) (hO : ∀ t, Uni (O t)) (q : ℕ) {P Z : E →ₗ[ℂ] E}
  {I : ℕ → E →ₗ[ℂ] E} (hP : Proj P) (hZ : Proj Z) (hI : ∀ t, Proj (I t)) {p : ℝ} (p0 : 0 ≤ p) (p1 : p ≤ 1)
  (e : P * Z * P = (p : ℂ) • P) (cU : ∀ t, P * U t = U t * P) (cO : ∀ t, P * O t * (1 - I t) = O t * P * (1 - I t))
  (zU : ∀ t, Z * U t = U t * Z) (zO : ∀ t, Z * O t = O t * Z) (pI : ∀ t, Commute P (I t)) (zI : ∀ t, Commute Z (I t))
  {φ : E} (h0 : fr (At U O q 0) P φ = φ)
include hU hO hP hZ hI p0 p1 e cU cO zU zO pI zI h0
theorem drift : ∀ t ≤ q, ‖Z (φ - fr (At U O q t) P φ)‖ ^ 2 ≤ 2 * √p * ∑ s ∈ range t, ‖fr (At U O q s) (I s) φ‖ ^ 2 := by
  have u : ∀ t, Uni (At U O q t) := fun t => run_uni hU hO _ _
  have z : ∀ t, fr (At U O q t) Z = Z := fun t => fr_fix (u t) (run_comm zU zO _ _)
  have w : ∀ t, fr (At U O q t) ((1 - P) * Z * (1 - P)) = (1 - fr (At U O q t) P) * Z * (1 - fr (At U O q t) P) :=
    fun t => by
      have : fr (At U O q t) (1 - P) = 1 - fr (At U O q t) P := by rw [fr, mul_sub, sub_mul, mul_one, (u t).right, fr]
      rw [← fr_mul (u t), ← fr_mul (u t), z, this]
  have pr := fun t => fr_proj (u t) hP
  have sp := fun t => zspan (pr t) hZ p0 p1 (by
    nth_rw 1 [← z t]
    rw [fr_mul (u t), fr_mul (u t), e, fr, fr, mul_smul_comm, smul_mul_assoc])
  intro t ht
  induction t with
  | zero => simp [h0]
  | succ t ih =>
    have c1 : Commute (1 - P) (1 - I t) := (Commute.one_left _).sub_left ((Commute.one_right _).sub_right (pI t))
    have c2 : Commute Z (1 - I t) := (Commute.one_right _).sub_right (zI t)
    have c3 : (1 - P) * O t * (1 - I t) = O t * (1 - P) * (1 - I t) := by
      rw [sub_mul, sub_mul, cO, mul_sub (O t), sub_mul]; simp
    have c4 : Commute (1 - P) (U (t + 1)) := (Commute.one_left _).sub_left (cU _)
    have k := fork_step hU hO (P := (1 - P) * Z * (1 - P)) (I := I t) ht ((c4.mul_left (zU _)).mul_left c4) (by
      calc _ = (1 - P) * Z * ((1 - P) * O t * (1 - I t)) := by noncomm_ring
        _ = (1 - P) * (Z * O t) * ((1 - P) * (1 - I t)) := by rw [c3]; noncomm_ring
        _ = (1 - P) * O t * (Z * (1 - I t)) * (1 - P) := by rw [zO, c1.eq]; noncomm_ring
        _ = (1 - P) * O t * (1 - I t) * Z * (1 - P) := by rw [c2.eq]; noncomm_ring
        _ = O t * (1 - P) * ((1 - I t) * Z) * (1 - P) := by rw [c3]; noncomm_ring
        _ = O t * (1 - P) * Z * ((1 - I t) * (1 - P)) := by rw [← c2.eq]; noncomm_ring
        _ = _ := by rw [← c1.eq]; noncomm_ring)
    rw [w, w] at k
    have pI := fr_proj (u t) (hI t)
    have sy := (hZ.pos.sandwich (pr t).compl.sym).sym.sub (hZ.pos.sandwich (pr (t + 1)).compl.sym).sym
    have k' := congrArg LinearMap.adjoint k
    rw [adj_mul, sym_adj sy, sym_adj pI.sym] at k'
    have k2 := ev_comm pI (k'.symm.trans k) φ
    rw [← k'] at k2
    simp only [ev_sub, ev_sandwich (pr _).compl.sym, hZ.ev_eq] at k2
    have s1 := (abs_le.1 (sp t (fr (At U O q t) (I t) φ))).1
    have s2 := (abs_le.1 (sp (t + 1) (fr (At U O q t) (I t) φ))).2
    have := ih (by omega)
    rw [Finset.sum_range_succ]
    change ‖Z ((1 - fr (At U O q t) P) φ)‖ ^ 2 ≤ _ at this
    change ‖Z ((1 - fr (At U O q (t + 1)) P) φ)‖ ^ 2 ≤ _
    linarith
theorem clock_site {rb : ℝ} (hr : 0 < rb) (c : Clock (Fin (q + 1))) (cw : ∀ t, c.w t = wt q rb t)
    (k : Fin (c.n + 1) → ℕ) (k1 : ∀ j, k j ≤ q + 1) (hk : ∀ j t, c.v t ≤ j ↔ t.1 < k j) {Pi Pb Ib : E →ₗ[ℂ] E}
    (hPi : Proj Pi) (hPb : Proj Pb) {g τβ : ℝ} (hg : 0 < g) (hτ : 0 < τβ) (iZ : Pi * Z = Pi)
    (hZP : Pb * (Z * P) = Z * P) (iI : Pi * Ib = Pi) (cI : Ib * P = P * Ib) :
    ev (c.filt Pi (fun t => fr (At U O q t) Pb) g (g * τβ / (c.n + 1))) φ ≤
      τβ * p * (Lam q rb * (2 * ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2 + ‖Ib φ‖ ^ 2 / √rb))
      + 8 * g * τβ * ((c.n + 1) * (5 / 2 * √p * ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2 + 10 * ‖Pi φ‖ ^ 2)
        + 10 * p * ∑ j, ‖if k j - 1 < q then fr (At U O q (k j - 1)) (I (k j - 1)) φ else Ib φ‖ ^ 2) := by
  have u : ∀ t, Uni (At U O q t) := fun t => run_uni hU hO _ _
  have z : ∀ t, fr (At U O q t) Z = Z := fun t => fr_fix (u t) (run_comm zU zO _ _)
  have dr := drift hU hO q hP hZ hI p0 p1 e cU cO zU zO pI zI h0
  set Pt : ℕ → E →ₗ[ℂ] E := fun t => fr (At U O q t) P with hPt
  set x : ℕ → E := fun t => if t < q then fr (At U O q t) (I t) φ else Ib φ with hx
  set y : ℕ → E := fun t => if 0 < t then x (t - 1) else 0 with hy
  have hs := Real.sqrt_pos.2 hr
  have hL := Lam_pos q hr
  have zp : ∀ t v, Z (Pt t v) = fr (At U O q t) (Z * P) v := fun t v => by rw [← fr_mul (u t), z]; rfl
  have np : ∀ t v, ‖Z (Pt t v)‖ ^ 2 ≤ p * ‖v‖ ^ 2 := fun t v => by
    rw [zp, fr_norm (u t), ← (u t).adj.norm v, Module.End.mul_apply, ← hZ.ev_eq, ← ev_sandwich hP.sym, e, ev_smul, hP.ev_eq]
    exact mul_le_mul_of_nonneg_left (hP.le _) p0
  have tel : ∀ m ≤ q, ∑ t ∈ range (m + 1), Pt t (x t - y t) = φ - Pt m φ + Pt m (x m) := fun m hm => by
    induction m with
    | zero => simp [hy, hPt, h0]
    | succ m ih =>
      have s : Pt m φ - Pt (m + 1) φ = Pt m (x m) - Pt (m + 1) (x m) := by
        simp only [hx, if_pos (show m < q from hm)]
        exact LinearMap.congr_fun (fork_step hU hO hm (cU _) (cO m)) φ
      rw [Finset.sum_range_succ, ih (by omega), map_sub, show y (m + 1) = x m from rfl, eq_add_of_sub_eq s]
      abel
  refine (c.decomp hPi (fun t => (fr_proj (u t) hPb).sym) hg hτ φ (fun t => Z (Pt t (x t - y t))) (fun t => ?_) ?_).trans
    (add_le_add ?_ (mul_le_mul_of_nonneg_left ?_ (by positivity)))
  · rw [zp, ← Module.End.mul_apply, fr_mul (u t), hZP]
  · rw [← map_sum, ← Module.End.mul_apply, iZ, Fin.sum_univ_eq_sum_range (fun t => Pt t (x t - y t)), tel q le_rfl,
      map_add, map_sub]
    simp only [hPt, hx, At_end, fr, adj_one, one_mul, mul_one, lt_irrefl, if_false]
    rw [← Module.End.mul_apply P Ib, ← cI, Module.End.mul_apply, ← Module.End.mul_apply Pi Ib, iI, sub_add_cancel]
  · rw [mul_assoc]
    refine mul_le_mul_of_nonneg_left ((Finset.sum_le_sum fun (t : Fin (q + 1)) _ =>
      div_le_div_of_nonneg_right (np t _) (c.pos t).le).trans ?_) hτ.le
    simp only [mul_div_assoc, ← Finset.mul_sum, cw]
    refine mul_le_mul_of_nonneg_left ?_ p0
    have hb : ∀ t ∈ range (q + 1), ‖x t - y t‖ ^ 2 / wt q rb t ≤
        Lam q rb * (‖x t‖ ^ 2 / (if t < q then 1 else √rb) + ‖y t‖ ^ 2) := fun t ht => by
      have ht' := Finset.mem_range.1 ht
      have g0 : 0 < (if t < q then 1 else √rb) := by split_ifs; exacts [one_pos, hs]
      have ew : wt q rb t = ((if 0 < t then 1 else 0) + (if t < q then 1 else √rb)) / Lam q rb := by
        unfold wt; congr 1; split_ifs <;> first | omega | simp
      rw [ew, div_div_eq_mul_div, mul_comm, mul_div_assoc]
      refine mul_le_mul_of_nonneg_left ?_ hL.le
      by_cases t0 : 0 < t
      · rw [if_pos t0]; exact diff_div _ _ g0
      · simp [hy, t0]
    calc _ = ∑ t ∈ range (q + 1), ‖x t - y t‖ ^ 2 / wt q rb t :=
          Fin.sum_univ_eq_sum_range (fun t => ‖x t - y t‖ ^ 2 / wt q rb t) (q + 1)
      _ ≤ _ := Finset.sum_le_sum hb
      _ = _ := by
        rw [← Finset.mul_sum, Finset.sum_add_distrib, Finset.sum_range_succ,
          Finset.sum_range_succ' (fun t => ‖y t‖ ^ 2)]
        have a1 : ∑ t ∈ range q, ‖x t‖ ^ 2 / (if t < q then 1 else √rb)
            = ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2 :=
          Finset.sum_congr rfl fun t ht => by simp [hx, Finset.mem_range.1 ht]
        have a2 : ∑ t ∈ range q, ‖y (t + 1)‖ ^ 2 = ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2 :=
          Finset.sum_congr rfl fun t ht => by simp [hy, hx, Finset.mem_range.1 ht]
        rw [a1, a2]; simp [hx, hy]; left; ring
  · refine (Finset.sum_le_sum (g := fun j => (5 / 2 * √p * ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2
      + 10 * ‖Pi φ‖ ^ 2) + 10 * p * ‖x (k j - 1)‖ ^ 2) fun j _ => ?_).trans (le_of_eq (by
        rw [Finset.sum_add_distrib, Finset.sum_const, ← Finset.mul_sum]; simp [hx, mul_add]))
    have S0 : 0 ≤ √p * ∑ t ∈ range q, ‖fr (At U O q t) (I t) φ‖ ^ 2 := by positivity
    have s : (∑ t : Fin (q + 1), if c.v t ≤ j then Z (Pt t (x t - y t)) else 0)
        = Z (∑ t ∈ range (k j), Pt t (x t - y t)) := by
      simp only [hk]
      rw [Fin.sum_univ_eq_sum_range (fun t => if t < k j then Z (Pt t (x t - y t)) else 0), ← Finset.sum_filter, map_sum]
      refine Finset.sum_congr ?_ fun _ _ => rfl
      ext t; have := k1 j; simp only [mem_filter, Finset.mem_range]; omega
    refine le_of_eq_of_le (b := (‖Z (∑ t ∈ range (k j), Pt t (x t - y t))‖ + ‖Pi φ‖) ^ 2) (by rw [← s]) ?_
    have := k1 j
    rcases hm : k j with _ | m
    · have := mul_nonneg p0 (sq_nonneg ‖x (0 - 1)‖)
      simp only [Finset.range_zero, sum_empty, map_zero, norm_zero, zero_add]
      nlinarith [sq_nonneg ‖Pi φ‖]
    · have d := (dr m (by omega)).trans (mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (range_subset_range.2 (show m ≤ q by omega)) fun _ _ _ => sq_nonneg _) (by positivity))
      have n := np m (x m)
      rw [tel m (by omega), map_add, Nat.add_sub_cancel]
      refine (pow_le_pow_left₀ (by positivity) (add_le_add (norm_add_le _ _) le_rfl) 2).trans ?_
      change ‖Z (φ - Pt m φ)‖ ^ 2 ≤ _ at d
      generalize ‖Z (φ - Pt m φ)‖ = a at *
      generalize ‖Z (Pt m (x m))‖ = b at *
      nlinarith [sq_nonneg (a - 8 * b), sq_nonneg (a - 8 * ‖Pi φ‖), sq_nonneg (b - ‖Pi φ‖)]
end site

section cells
open Classical
variable {A Pt Val : Type} [Fintype A] [Fintype Pt] [DecidableEq Pt] [Fintype Val] [DecidableEq Val]
/-- The clock of an adversary: n segments and a vertex for each time. -/
def Adv.clock (𝒜 : Adv A Pt Val) {rb : ℝ} (hr : 0 < rb) (n : ℕ) (v : Fin (𝒜.q + 1) → Fin (n + 1)) :
    Clock (Fin (𝒜.q + 1)) := ⟨n, v, (𝒜.frames hr).w, (𝒜.frames hr).pos, (𝒜.frames hr).sum⟩
/-- g₀ = 2^(−b/2) ϖ Λ² / 20(n+1)q', with p = 2^(−b). -/
def g0 (p ϖ Λ : ℝ) (n : ℕ) (q' : ℝ) : ℝ := √p * ϖ * Λ ^ 2 / (20 * (n + 1) * q')
/-- F_β with the clock, τ = g τ_β/(n+1). -/
def Adv.cfilt (𝒜 : Adv A Pt Val) {rb : ℝ} (hr : 0 < rb) (n : ℕ) (v : Fin (𝒜.q + 1) → Fin (n + 1))
    (p : Bas A Pt Val → Prop) (z : Pt) (S : Finset Val) (g τβ : ℝ) : Sp A Pt Val →ₗ[ℂ] Sp A Pt Val :=
  (𝒜.clock hr n v).filt (pj p) (fun t => fr ((𝒜.frames hr).A t) (cell z (avg S))) g (g * τβ / (n + 1))
theorem clock_bad (𝒜 : Adv A Pt Val) {rb : ℝ} (hr : 0 < rb) (n : ℕ) (v : Fin (𝒜.q + 1) → Fin (n + 1)) (z : Pt)
    {S : Finset Val} (hS : S.Nonempty) (D : Finset Val) {ε g τβ : ℝ} (hg : 0 < g) (hτ : 0 < τβ)
    (h : ((S ∩ D).card : ℝ) ≤ ε * S.card) (p : Bas A Pt Val → Prop) :
    pj (fun b => b.2 z ∈ D) * pj p ≼ ((1 + ε / τβ : ℝ) : ℂ) • 𝒜.cfilt hr n v p z S g τβ := by
  have c : (0 : ℝ) < S.card := by exact_mod_cast hS.card_pos
  have hε : 0 ≤ ε := nonneg_of_mul_nonneg_left ((Nat.cast_nonneg _).trans h) c
  have hD := pj_proj fun b : Bas A Pt Val => b.2 z ∈ D
  refine (𝒜.clock hr n v).bad (pj_proj p) hD (pj_comm _ _) hε hg hτ fun t x => ?_
  have u := (𝒜.frames hr).uni t
  have k := LinearMap.congr_fun (comm_adj hD.sym (Frames.Diag.pjc (𝒜.frames_comm hr) (fun g => g z ∈ D) t))
    (pj (fun b : Bas A Pt Val => b.2 z ∈ D) x)
  rw [Module.End.mul_apply, Module.End.mul_apply, hD.ap] at k
  rw [fr_norm u, ← u.adj.norm (pj _ x)]
  nth_rw 1 [← k]
  exact swap_bound hD (avg_proj z hS) hε (dens_bound z hS D h) _
theorem clock_forks (𝒜 : Adv A Pt Val) {rb τ0 ϖ q' bb : ℝ} (hr : 0 < rb) (r1 : 1 ≤ rb) (hτ : 0 < τ0) (hϖ : 0 < ϖ)
    (n : ℕ) {v : Fin (𝒜.q + 1) → Fin (n + 1)} (mono : Monotone v)
    (ok : Pt → Finset Val) (hok : ∀ z, (ok z).Nonempty) (b1 : 1 ≤ bb) (hb : ∀ z, 1 ≤ bb * √(dens ok z))
    (hq : 𝒜.q + 8 * bb * rb ≤ q') {Site : Type} [Fintype Site] (pt : Site → Pt) (s : Pt → ℝ)
    (hs : ∀ z, ((univ.filter fun β => pt β = z).card : ℝ) ≤ s z)
    (acc : Bas A Pt Val → Prop) (shows : Site → A → Prop)
    (hshow : ∀ a, ((univ.filter fun β => shows β a).card : ℝ) ≤ rb)
    (hz : ∀ β b, acc b → shows β b.1 → b.2 (pt β) ∈ ok (pt β)) :
    ∑ β, ev (𝒜.cfilt hr n v (fun b => acc b ∧ shows β b.1) (pt β) (ok (pt β))
      (g0 (dens ok (pt β)) ϖ (Lam 𝒜.q rb) n q') (τ0 / (dens ok (pt β) * s (pt β)))) 𝒜.φ
      ≤ (1 + ϖ) * τ0 * Lam 𝒜.q rb ^ 2 := by
  have hL := Lam_pos 𝒜.q hr
  have hsq := Real.sqrt_pos.2 hr
  have q0 : 0 < q' := lt_of_lt_of_le (by positivity) hq
  have s1 : ∀ β, 0 < s (pt β) := fun β => lt_of_lt_of_le (by
    exact_mod_cast Finset.card_pos.2 ⟨β, by simp⟩) (hs _)
  obtain ⟨k, k1, hk⟩ : ∃ k : Fin (n + 1) → ℕ, (∀ j, k j ≤ 𝒜.q + 1) ∧ ∀ j t, v t ≤ j ↔ t.1 < k j :=
    ⟨fun j => (univ.filter fun t => v t ≤ j).card, fun j => (Finset.card_le_univ _).trans (by simp), fun j t =>
      (Fin.lt_card_filter_univ_iff_apply_of_imp (fun t => v t ≤ j) fun i i' l h => (mono l).trans h).symm⟩
  obtain ⟨I, hI⟩ : ∃ I : Pt → ℕ → ℝ, ∀ z t, I z t = ‖fr (At 𝒜.U 𝒜.O 𝒜.q t) (pj fun b => 𝒜.addr t b.1 = z) 𝒜.φ‖ ^ 2 :=
    ⟨_, fun _ _ => rfl⟩
  obtain ⟨H, hH⟩ : ∃ H : Site → ℝ, ∀ β, H β = ‖pj (fun b : Bas A Pt Val => shows β b.1) 𝒜.φ‖ ^ 2 := ⟨_, fun _ => rfl⟩
  have I0 : ∀ z t, 0 ≤ I z t := fun z t => hI z t ▸ sq_nonneg _
  have H0 : ∀ β, 0 ≤ H β := fun β => hH β ▸ sq_nonneg _
  have I1 : ∀ t, ∑ z, I z t ≤ 1 := fun t => by
    have u : Uni (At 𝒜.U 𝒜.O 𝒜.q t) := run_uni 𝒜.uniU 𝒜.uniO _ _
    simp only [hI, fr_norm u]
    rw [← 𝒜.φ_norm, ← u.adj.norm]
    exact (pj_orth fun i j b h k => h.symm.trans k).sum_le _ _
  have H1 : ∑ β, H β ≤ rb := by
    simpa [𝒜.φ_norm, hH] using pj_count (fun β (b : Bas A Pt Val) => shows β b.1) (fun b => hshow b.1) 𝒜.φ
  set c0 := ϖ * τ0 * Lam 𝒜.q rb ^ 2 / q' with hc0
  have c0p : 0 < c0 := by positivity
  have ite0 : ∀ (P : Prop) [Decidable P] (x : ℝ), 0 ≤ x → 0 ≤ (if P then x else 0) ∧ 0 ≤ (if P then 0 else x) :=
    fun P _ x h => by split_ifs <;> simp [h]
  refine (Finset.sum_le_sum fun β _ => ?_).trans ((sum_sites pt s (fun z => by convert hs z)
    (fun z => (2 * τ0 * Lam 𝒜.q rb + c0) * ∑ t ∈ range 𝒜.q, I z t
      + 4 * c0 / (n + 1) * ∑ j, if k j - 1 < 𝒜.q then I z (k j - 1) else 0)
    (fun β => (τ0 * Lam 𝒜.q rb / √rb + 4 * c0 * bb) * H β + 4 * c0 / (n + 1) * ∑ j, if k j - 1 < 𝒜.q then 0 else H β)
    (fun z => add_nonneg (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => I0 _ _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (ite0 _ _ (I0 _ _)).1)))
    (fun β => add_nonneg (mul_nonneg (by positivity) (H0 _))
      (mul_nonneg (by positivity) (Finset.sum_nonneg fun _ _ => (ite0 _ _ (H0 _)).2)))).trans ?_)
  · have : Nonempty Val := ⟨(hok (pt β)).choose⟩
    have d0 := dens_pos (hok (pt β))
    have s0 := s1 β
    have cv : (0 : ℝ) < Fintype.card Val := by exact_mod_cast Fintype.card_pos
    have d1 : dens ok (pt β) ≤ 1 := (div_le_one cv).2 (by exact_mod_cast Finset.card_le_univ _)
    have r0 := Real.sqrt_pos.2 d0
    have h := clock_site (U := 𝒜.U) (O := 𝒜.O) 𝒜.uniU 𝒜.uniO 𝒜.q (P := cell (pt β) (avg univ))
      (Z := pj fun b => b.2 (pt β) ∈ ok (pt β)) (I := fun t => pj fun b => 𝒜.addr t b.1 = pt β)
      (avg_proj _ univ_nonempty) (pj_proj _) (fun _ => pj_proj _) d0.le d1
      (by rw [pj_cell, cell_mul, cell_mul, avg_diag, cell_smul]; congr 1; simp [dens])
      (fun t => cell_ctrl _ _ _) (fun t => 𝒜.query_cell t _ _)
      (fun t => pj_ctrl (fun g => g (pt β) ∈ ok (pt β)) _) (fun t => pj_ctrl (fun g => g (pt β) ∈ ok (pt β)) _)
      (fun t => (pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl).symm) (fun t => pj_comm _ _) (φ := 𝒜.φ) (by
        have u : Uni (At 𝒜.U 𝒜.O 𝒜.q 0) := run_uni 𝒜.uniU 𝒜.uniO _ _
        show (At 𝒜.U 𝒜.O 𝒜.q 0 * cell (pt β) (avg univ) * (At 𝒜.U 𝒜.O 𝒜.q 0)† * At 𝒜.U 𝒜.O 𝒜.q 0 * 𝒜.U 0 :
          Sp A Pt Val →ₗ[ℂ] _) 𝒜.init = _
        rw [mul_assoc _ _ (At 𝒜.U 𝒜.O 𝒜.q 0), u.left, mul_one, mul_assoc,
          show cell (pt β) (avg univ) * 𝒜.U 0 = 𝒜.U 0 * _ from cell_ctrl _ _ _]
        simp only [Module.End.mul_apply, 𝒜.init_unif, Adv.φ])
      hr (𝒜.clock hr n v) (fun _ => rfl) k k1 hk (Pi := pj fun b => acc b ∧ shows β b.1) (Ib := pj fun b => shows β b.1)
      (pj_proj _) (avg_proj (pt β) (hok (pt β))) (g := g0 (dens ok (pt β)) ϖ (Lam 𝒜.q rb) n q')
      (τβ := τ0 / (dens ok (pt β) * s (pt β))) (by unfold g0; positivity) (by positivity)
      (pj_mul_of fun b k => hz β b k.1 k.2) (avg_absorb _ (hok _)) (pj_mul_of fun b k => k.2)
      (pj_cell_comm _ _ _ fun _ _ _ => Iff.rfl)
    refine h.trans ?_
    have l : ‖pj (fun b : Bas A Pt Val => acc b ∧ shows β b.1) 𝒜.φ‖ ^ 2 ≤ H β := by
      rw [hH]; exact (pj_proj _).le_of (pj_proj _) (pj_mul_of' fun b k => k.2) _
    have e : ∑ j : Fin (n + 1), ‖if k j - 1 < 𝒜.q then fr (At 𝒜.U 𝒜.O 𝒜.q (k j - 1))
        (pj fun b => 𝒜.addr (k j - 1) b.1 = pt β) 𝒜.φ else pj (fun b : Bas A Pt Val => shows β b.1) 𝒜.φ‖ ^ 2
        = (∑ j, if k j - 1 < 𝒜.q then I (pt β) (k j - 1) else 0) + ∑ j, if k j - 1 < 𝒜.q then 0 else H β := by
      rw [← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun j _ => by split_ifs <;> simp [hI, hH]
    have e0 : 0 ≤ (∑ j, if k j - 1 < 𝒜.q then I (pt β) (k j - 1) else 0) + ∑ j, if k j - 1 < 𝒜.q then 0 else H β :=
      e ▸ Finset.sum_nonneg fun _ _ => sq_nonneg _
    erw [e]
    simp only [Adv.clock, ← hI, ← hH]
    generalize (∑ j, if k j - 1 < 𝒜.q then I (pt β) (k j - 1) else 0) = X at *
    generalize (∑ j, if k j - 1 < 𝒜.q then 0 else H β) = Y at *
    generalize ‖pj (fun b : Bas A Pt Val => acc b ∧ shows β b.1) 𝒜.φ‖ ^ 2 = W at *
    have r2 := Real.sq_sqrt d0.le
    have r1' : √(dens ok (pt β)) ≤ 1 := Real.sqrt_le_one.2 d1
    have m1 : W / √(dens ok (pt β)) ≤ bb * H β := by
      rw [div_le_iff₀ r0]; nlinarith [mul_le_mul_of_nonneg_right (hb (pt β)) (H0 β)]
    have m2 := mul_le_mul_of_nonneg_left m1 (show 0 ≤ 4 * c0 by positivity)
    have m3 := mul_le_mul_of_nonneg_left (mul_le_of_le_one_left e0 r1') (show 0 ≤ 4 * c0 / (n + 1) by positivity)
    refine le_of_eq_of_le (b := ((2 * τ0 * Lam 𝒜.q rb + c0) * ∑ t ∈ range 𝒜.q, I (pt β) t
      + τ0 * Lam 𝒜.q rb / √rb * H β + 4 * c0 * (W / √(dens ok (pt β)))
      + 4 * c0 / (n + 1) * (√(dens ok (pt β)) * (X + Y))) / s (pt β)) ?_
      (div_le_div_of_nonneg_right (by linarith) s0.le)
    rw [g0, hc0]
    generalize √(dens ok (pt β)) = r at *
    rw [← r2]; field_simp; ring
  · simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
    have a1 : ∑ z, ∑ t ∈ range 𝒜.q, I z t ≤ 𝒜.q := by
      rw [Finset.sum_comm]; exact (Finset.sum_le_sum fun t _ => I1 t).trans (by simp)
    have a2 : (∑ z, ∑ j, if k j - 1 < 𝒜.q then I z (k j - 1) else 0)
        + (∑ β, ∑ j, if k j - 1 < 𝒜.q then 0 else H β) ≤ (n + 1) * rb := by
      rw [Finset.sum_comm, Finset.sum_comm (s := (univ : Finset Site)), ← Finset.sum_add_distrib]
      refine (Finset.sum_le_sum (g := fun _ => rb) fun j _ => ?_).trans (by simp)
      split_ifs
      · simpa using (I1 _).trans r1
      · simpa using H1
    have a3 := mul_le_mul_of_nonneg_left a1 (show 0 ≤ 2 * τ0 * Lam 𝒜.q rb + c0 by positivity)
    have a4 := mul_le_mul_of_nonneg_left a2 (show 0 ≤ 4 * c0 / (n + 1) by positivity)
    have a5 := mul_le_mul_of_nonneg_left H1 (show 0 ≤ τ0 * Lam 𝒜.q rb / √rb + 4 * c0 * bb by positivity)
    have a6 : 4 * c0 / (n + 1) * ((n + 1) * rb) = 4 * c0 * rb := by field_simp
    have a7 : τ0 * Lam 𝒜.q rb / √rb * rb = τ0 * Lam 𝒜.q rb * √rb := by
      rw [div_mul_eq_mul_div, mul_div_assoc, Real.div_sqrt]
    have a8 := mul_le_mul_of_nonneg_left hq c0p.le
    have a9 : c0 * q' = ϖ * τ0 * Lam 𝒜.q rb ^ 2 := by rw [hc0]; field_simp
    have a10 := mul_le_mul_of_nonneg_left b1 (show 0 ≤ 4 * c0 * rb by positivity)
    have a11 : τ0 * Lam 𝒜.q rb ^ 2 = τ0 * Lam 𝒜.q rb * (2 * 𝒜.q + √rb) := by rw [sq, ← mul_assoc]; rfl
    linarith
end cells

end QuantumRewinding
