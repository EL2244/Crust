import QuantumRewinding.CollapsingGames
import QuantumRewinding.ForkBound
/-! The differing-symbols lemma for an abstract circuit. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem seek_scalar {n : ℕ} {τ σ : ℝ} (hτ : 0 < τ) (hn : 1 ≤ (n : ℝ) ^ 2 * (2 * τ)) (h0 : 0 ≤ σ) (h1 : σ ≤ 1 / 2) :
    n * ((1 - 2 * (τ / (τ + σ))) / 4) ≤ ∑ j ∈ range n, σ * (rotc σ (1, 1) j).2 ^ 2 := by
  have n0 : (0 : ℝ) ≤ n := Nat.cast_nonneg n
  have p : 0 < τ + σ := by positivity
  by_cases c : σ ≤ τ
  · have : 1 / 2 ≤ τ / (τ + σ) := by rw [le_div_iff₀ p]; linarith
    exact (mul_nonpos_of_nonneg_of_nonpos n0 (by linarith)).trans (Finset.sum_nonneg fun _ _ => by positivity)
  obtain ⟨θ, t0, t1, rfl⟩ := exists_angle h0 (by linarith)
  have e : ∑ j ∈ range n, Real.sin θ ^ 2 * (rotc (Real.sin θ ^ 2) (1, 1) j).2 ^ 2
      = n - ∑ j ∈ range n, Real.cos ((2 * j + 1) * θ) ^ 2 := by
    rw [eq_sub_iff_add_eq, ← Finset.sum_add_distrib, Finset.sum_congr rfl (g := fun _ => (1 : ℝ)) fun j _ => by
      rw [← mul_pow, mul_comm, (rotc_trig1 θ j).2, Real.sin_sq_add_cos_sq]]
    simp
  have k := csum_closed n θ
  have s0 : 0 ≤ Real.sin (2 * θ) := Real.sin_nonneg_of_nonneg_of_le_pi (by linarith) (by linarith)
  have s2 : 2 * τ ≤ Real.sin (2 * θ) ^ 2 := by
    rw [Real.sin_two_mul, mul_pow, mul_pow, Real.cos_sq']; nlinarith
  have s1 : 1 ≤ n * Real.sin (2 * θ) := by
    refine (pow_le_pow_iff_left₀ zero_le_one (by positivity) two_ne_zero).1 ?_
    rw [one_pow, mul_pow]; exact hn.trans (mul_le_mul_of_nonneg_left s2 (sq_nonneg _))
  have sp : 0 < Real.sin (2 * θ) := lt_of_le_of_ne s0 fun z => by rw [← z] at s1; norm_num at s1
  have b : ∑ j ∈ range n, Real.cos ((2 * j + 1) * θ) ^ 2 ≤ 3 / 4 * n :=
    le_of_mul_le_mul_left (by linarith [Real.sin_le_one (4 * n * θ)]) sp
  have := mul_nonneg n0 (div_pos hτ p).le
  rw [e]; linarith

section two
variable {ι : E →ₗ[ℂ] F} {Y : F →ₗ[ℂ] F} (hι : PIso ι) (hY : Proj Y)
include hι hY
theorem Y_rot {σ : ℝ} {v : E} (hv : (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v) (j : ℕ) :
    Y ((Rot ι Y ^ j) (ι v)) = ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := by
  have r : (Rot ι Y ^ j) (ι v) = ((rotc σ (1, 1) j).1 : ℂ) • (1 - Y) (ι v) + ((rotc σ (1, 1) j).2 : ℂ) • Y (ι v) := by
    rw [← rot_pow hι hY hv (1, 1) j]; simp
  rw [r]; simp [hY.ap]
omit hι in
theorem Y_fn {K : E →ₗ[ℂ] F} (g : ℝ → ℝ) (h : ∀ (σ : ℝ) v, (ι† ∘ₗ Y ∘ₗ ι) v = (σ : ℂ) • v → K v = (g σ : ℂ) • Y (ι v))
    (χ : E) : ‖K χ‖ ^ 2 = ∑ i, el (X_pos (ι := ι) hY).sym i * g (el (X_pos (ι := ι) hY).sym i) ^ 2
      * co (X_pos (ι := ι) hY).sym χ i := by
  set hX := (X_pos (ι := ι) hY).sym
  obtain ⟨G, hG⟩ := exists_fn hX fun σ => (g σ : ℂ)
  have e : K = Y ∘ₗ ι ∘ₗ G := ext_eig hX fun σ v hv => by simp only [comp_apply, hG σ v hv, map_smul, h σ v hv]
  have h4 := IsFn.ev hX (g := fun σ => σ) isFn_self (G χ)
  rw [ev_conj, hY.ev_eq] at h4
  rw [e, comp_apply, comp_apply, h4]
  exact Finset.sum_congr rfl fun i _ => by rw [hG.co hX, Complex.norm_real, Real.norm_eq_abs, sq_abs, mul_assoc]
/-- Gap and Search. -/
theorem seek {τ : ℝ} {n : ℕ} (hτ : 0 < τ) (hn : 1 ≤ (n : ℝ) ^ 2 * (2 * τ)) (h : ∀ x, ‖Y (ι x)‖ ^ 2 ≤ 1 / 2 * ‖x‖ ^ 2)
    (χ : E) (ξ : F) (e : ι† (Y ξ) = χ) :
    n * ((‖χ‖ ^ 2 - 2 * (τ * ‖ξ‖ ^ 2)) / 4) ≤ ∑ j ∈ range n, ‖Y ((Rot ι Y ^ j) (ι χ))‖ ^ 2 := by
  have r := ridge_le (X_pos (ι := ι) hY) hτ (ι† ∘ₗ Y) (fun x => le_of_eq (by
    rw [ev_gram, ev_conj, hY.ev_eq, adjoint_comp, adjoint_adjoint, sym_adj hY.sym]; rfl)) χ ξ
  rw [comp_apply, e, sub_self, norm_zero, (ridge_fn (X_pos (ι := ι) hY) hτ).ev (X_pos (ι := ι) hY).sym] at r
  refine le_trans ?_ (le_of_eq (Finset.sum_congr rfl fun j _ =>
    (Y_fn hY (K := Y ∘ₗ (Rot ι Y ^ j) ∘ₗ ι) _ (fun σ v hv => Y_rot hι hY hv j) χ).symm))
  rw [Finset.sum_comm]
  refine le_trans ?_ (Finset.sum_le_sum fun i _ => (mul_le_mul_of_nonneg_right (seek_scalar hτ hn (el_mem hι hY i).1 (by
    rw [el_eq, ev_conj, hY.ev_eq]; exact (h _).trans_eq (by rw [eb_norm, mul_one]))) (co_nonneg _ χ i)).trans_eq
      (Finset.sum_mul _ _ _))
  simp only [mul_assoc, div_mul_eq_mul_div _ (4 : ℝ), sub_mul, one_mul, ← Finset.mul_sum, ← Finset.sum_div,
    Finset.sum_sub_distrib, sum_co]
  exact mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg n)
end two

/-- The two branches of the game. -/
theorem branches {S : Type} [Fintype S] {B : S → F →ₗ[ℂ] F} (o : Orth B) {Γ M : F →ₗ[ℂ] F} (u : Uni Γ) (hM : Proj M)
    {x : F} {m : S} (a : B m (M (Γ x)) = M (Γ x)) (b : B m x = 0) (c : ∑ s, B s x = x) :
    ‖Γ† (M (Γ x)) + x‖ ^ 2 - ∑ s, ‖Γ† (B s (M (Γ x))) + B s x‖ ^ 2 = 2 * ‖M (Γ x)‖ ^ 2 := by
  have z : ∀ s, s ≠ m → B s (M (Γ x)) = 0 := fun s ne => by rw [← a, ← Module.End.mul_apply, o.orth _ _ ne]; rfl
  have e : ∀ s, ‖Γ† (B s (M (Γ x))) + B s x‖ ^ 2 = ‖B s (M (Γ x))‖ ^ 2 + ‖B s x‖ ^ 2 := fun s => by
    by_cases k : s = m
    · rw [k, b, add_zero, u.adj.norm]; simp
    · rw [z s k]; simp
  have n := o.norm_sum univ x
  rw [LinearMap.sum_apply, c] at n
  simp only [e, Finset.sum_add_distrib]
  rw [← n, Finset.sum_eq_single m (fun s _ ne => by rw [z s ne]; simp) (by simp), a, nadd, u.adj.norm,
    adjoint_inner_left, re_symm, show (⟪Γ x, M (Γ x)⟫_ℂ).re = _ from hM.ev_eq _]
  ring

/-- The circuit U_T S_(T−1) ⋯ U_1 S_0 on the state φ₀ with its steps S_j; positions p, outcomes o (root and box),
symbols.  J p lists the steps of the round of p.  Sym p o a says: valid openings for the root, with the symbol a at p. -/
structure Circ (E P O S : Type) [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] where
  T : ℕ
  (U St : ℕ → E →ₗ[ℂ] E)
  φ0 : E
  J : P → Finset (Fin T)
  Pi : P → ℕ → E →ₗ[ℂ] E
  (Fil Mk Z : P → E →ₗ[ℂ] E)
  N : P → O → E →ₗ[ℂ] E
  box : O → S
  Sym : P → O → S → E →ₗ[ℂ] E
namespace Circ
open Classical
variable {P O S : Type} [Fintype P] [Fintype O] [Fintype S] (c : Circ E P O S)
def S' (p : P) (j : ℕ) : E →ₗ[ℂ] E := c.Pi p j + c.St j * (1 - c.Pi p j)
/-- U'_j: all that follows step j, with S' for S. -/
def U' (p : P) (j : ℕ) : E →ₗ[ℂ] E := At c.U (c.S' p) c.T (j + 1) * c.U (j + 1)
/-- The state before step j; Φ = Φ_T. -/
def Φ : ℕ → E
  | 0 => c.φ0
  | j + 1 => c.U (j + 1) (c.St j (Φ j))
structure Hyp : Prop where
  uU : ∀ j, Uni (c.U j)
  uS : ∀ j, Uni (c.St j)
  unit : ‖c.φ0‖ = 1
  ne : ∀ p, (c.J p).Nonempty
  orth : ∀ j, Orth fun p => c.Pi p j
  off : ∀ p (j : Fin c.T), j ∉ c.J p → c.Pi p j = 0
  comm : ∀ p j, Commute (c.Pi p j) (c.St j)
  fil : ∀ p, Proj (c.Fil p)
  filU : ∀ p j, Commute (c.Fil p) (c.U j)
  filS : ∀ p j, Commute (c.Fil p) (c.S' p j)
  empty : ∀ p, c.Fil p c.φ0 = 0
  pmk : ∀ p, Proj (c.Mk p)
  mark : ∀ p j, c.Mk p * (c.Fil p * (c.St j - 1) * c.Pi p j) = c.Fil p * (c.St j - 1) * c.Pi p j
  Zorth : Orth c.Z
  Zfil : ∀ p, c.Z p * c.Fil p = c.Z p
  North : ∀ p, Orth (c.N p)
  Nsum : ∀ p, ∑ o, c.N p o = 1
  NZ : ∀ p o, Commute (c.N p o) (c.Z p)
  NM : ∀ p o, Commute (c.N p o) (c.Mk p)
  NU : ∀ p o, ∀ j ∈ c.J p, Commute (c.N p o) (c.U' p j)
  sym : ∀ p o, Orth (c.Sym p o)
  same : ∀ p o, c.Sym p o (c.box o) * (c.N p o * c.Mk p) = c.N p o * c.Mk p
  other : ∀ p o, c.Sym p o (c.box o) * (c.N p o * c.Z p) = 0
  valid : ∀ p o, (∑ a, c.Sym p o a) * (c.N p o * c.Z p) = c.N p o * c.Z p
abbrev Tg := Reg (Fin c.T × Bool) E
def α (p : P) (o : O) : E →ₗ[ℂ] c.Tg :=
  col fun x => (((if x.1 ∈ c.J p then (√(2 * (c.J p).card))⁻¹ else 0 : ℝ)) : ℂ) • (c.N p o * c.Z p)
def M0 (p : P) (o : O) : c.Tg →ₗ[ℂ] c.Tg := blk fun x => cond x.2 0 (c.N p o * c.Mk p)
def Ub (p : P) : c.Tg →ₗ[ℂ] c.Tg := blk fun x => c.U' p x.1
def Γ (p : P) (o : O) (j : ℕ) : c.Tg →ₗ[ℂ] c.Tg := (c.Ub p)† * Rot (c.α p o) (fr (c.Ub p) (c.M0 p o)) ^ j
def back (p : P) (o : O) (j : ℕ) : Reg Bool c.Tg →ₗ[ℂ] c.Tg := (((√2)⁻¹ : ℝ) : ℂ) • row fun b => cond b (c.Γ p o j)† 1
def sy (p : P) (o : O) (a : S) : c.Tg →ₗ[ℂ] c.Tg := amp (c.Sym p o a)
/-- The game, run on Φ: measure p and o, draw j' < n, search under a qubit |+⟩, keep success. -/
def game (n : ℕ) : Game E (Reg Bool c.Tg) S Unit :=
  Prog.meas (fun x : P × O × Fin n =>
    { dig := (), B := fun a => amp (c.sy x.1 x.2.1 a), T := (c.back x.1 x.2.1 x.2.2)† ∘ₗ c.back x.1 x.2.1 x.2.2 })
    fun x => (((√(2 * n))⁻¹ : ℝ) : ℂ) • col fun b => cond b (c.M0 x.1 x.2.1 ∘ₗ c.Γ x.1 x.2.1 x.2.2 ∘ₗ c.α x.1 x.2.1)
      (c.α x.1 x.2.1)
variable {c} (h : c.Hyp)
include h
theorem Hyp.uS' (p : P) (j : ℕ) : Uni (c.S' p j) := by
  have q := (h.orth j).proj p
  have a := q.idem
  have c1 := (h.comm p j).eq
  have c2 := comm_adj q.sym c1
  have e : (c.S' p j)† = c.Pi p j + (1 - c.Pi p j) * (c.St j)† := by
    rw [S', map_add, adj_mul, sym_adj q.sym, sym_adj q.compl.sym]
  have l : (c.S' p j)† * c.S' p j = 1 := by
    rw [e, S']
    calc _ = c.Pi p j * c.Pi p j + (c.Pi p j * c.St j) * (1 - c.Pi p j) + (1 - c.Pi p j) * ((c.St j)† * c.Pi p j)
          + (1 - c.Pi p j) * ((c.St j)† * c.St j) * (1 - c.Pi p j) := by noncomm_ring
      _ = 1 := by
        rw [c1, ← c2, (h.uS j).left, mul_one, q.compl.idem, mul_assoc, ← mul_assoc (1 - c.Pi p j), mul_sub, sub_mul, a]
        simp
  exact ⟨l, mul_eq_one_comm.1 l⟩
theorem Hyp.uU' (p : P) (j : ℕ) : Uni (c.U' p j) := (run_uni h.uU (h.uS' p) _ _).mul (h.uU _)
theorem Hyp.uUb (p : P) : Uni (c.Ub p) := by
  have l : (c.Ub p)† * c.Ub p = 1 := gram_eq Proj.one fun x => by
    simp only [Ub, reg_norm, blk_ap, (h.uU' p _).norm, Module.End.one_apply]
  exact ⟨l, mul_eq_one_comm.1 l⟩
theorem Hyp.Φ_norm : ∀ j, ‖c.Φ j‖ ^ 2 = 1
  | 0 => by rw [Φ, h.unit, one_pow]
  | j + 1 => by rw [Φ, (h.uU _).norm, (h.uS _).norm, Hyp.Φ_norm j]
/-- The filled part. -/
theorem Hyp.filled (p : P) : c.Fil p (c.Φ c.T) = ∑ j : Fin c.T, c.U' p j ((c.Fil p * (c.St j - 1) * c.Pi p j) (c.Φ j)) := by
  have cA : ∀ j, Commute (c.Fil p) (At c.U (c.S' p) c.T j) := fun j => run_comm (h.filU p) (h.filS p) _ _
  have t := Finset.sum_range_sub (fun j => c.Fil p (At c.U (c.S' p) c.T j (c.Φ j))) c.T
  rw [At_end, ← Module.End.mul_apply _ (At _ _ _ 0), (cA 0).eq, Module.End.mul_apply, Φ, h.empty, map_zero, sub_zero] at t
  rw [Fin.sum_univ_eq_sum_range fun j => c.U' p j ((c.Fil p * (c.St j - 1) * c.Pi p j) (c.Φ j))]
  refine t.symm.trans (Finset.sum_congr rfl fun j hj => ?_)
  have k : c.Fil p * c.U' p j = c.U' p j * c.Fil p := (cA _).mul_right (h.filU p _)
  rw [At_step (mem_range.1 hj), ← mul_assoc, ← U', ← Module.End.mul_apply (c.U' p j), ← mul_assoc, ← mul_assoc, ← k]
  show (c.Fil p * c.U' p j * c.St j - c.Fil p * (c.U' p j * c.S' p j)) (c.Φ j) = _
  congr 1; rw [S']; noncomm_ring
theorem Hyp.pZ (p : P) (o : O) : Proj (c.N p o * c.Z p) := ((h.North p).proj o).mul (h.Zorth.proj p) (h.NZ p o)
theorem Hyp.pM (p : P) (o : O) : Proj (c.M0 p o) := blk_proj fun x => by
  cases x.2; exacts [((h.North p).proj o).mul (h.pmk p) (h.NM p o), Proj.zero]
theorem Hyp.half (p : P) (o : O) (x : E) (b : Bool) :
    ∑ j, ‖c.α p o x (j, b)‖ ^ 2 = 1 / 2 * ‖(c.N p o * c.Z p) x‖ ^ 2 := by
  have k : (0 : ℝ) < (c.J p).card := by exact_mod_cast (h.ne p).card_pos
  simp only [α, col_ap, LinearMap.smul_apply, nsmul, ← Finset.sum_mul, ite_pow, inv_pow,
    Real.sq_sqrt (show (0 : ℝ) ≤ 2 * (c.J p).card by positivity), zero_pow two_ne_zero, Finset.sum_ite_mem, univ_inter,
    Finset.sum_const, nsmul_eq_mul]
  congr 1; field_simp
theorem Hyp.α_norm (p : P) (o : O) (x : E) : ‖c.α p o x‖ ^ 2 = ‖(c.N p o * c.Z p) x‖ ^ 2 := by
  rw [reg_norm, Fintype.sum_prod_type_right, Fintype.sum_bool, h.half, h.half]; ring
theorem Hyp.α_fix (p : P) (o : O) (x : E) : c.α p o ((c.N p o * c.Z p) x) = c.α p o x := by
  ext1 y; simp only [α, col_ap, LinearMap.smul_apply, (h.pZ p o).ap]
theorem Hyp.piso (p : P) (o : O) : PIso (c.α p o) :=
  piso_of (gram_eq (h.pZ p o) (h.α_norm p o)) (LinearMap.ext (h.α_fix p o))
theorem Hyp.uΓ (p : P) (o : O) (j : ℕ) : Uni (c.Γ p o j) :=
  (h.uUb p).adj.mul ((rot_uni (h.piso p o) (fr_proj (h.uUb p) (h.pM p o))).pow j)
theorem Hyp.wsum (x : E) : ∑ p, ∑ o, ‖(c.N p o * c.Z p) x‖ ^ 2 = ∑ p, ‖c.Z p x‖ ^ 2 :=
  Finset.sum_congr rfl fun p _ => ((h.North p).norm_sum univ _).symm.trans (by rw [h.Nsum]; rfl)
theorem Hyp.sy1 (p : P) (o : O) (y : c.Tg) : c.sy p o (c.box o) (c.M0 p o y) = c.M0 p o y := by
  ext1 ⟨j, b⟩; cases b
  exacts [LinearMap.congr_fun (h.same p o) _, map_zero _]
theorem Hyp.sy0 (p : P) (o : O) (x : E) : c.sy p o (c.box o) (c.α p o x) = 0 ∧ ∑ a, c.sy p o a (c.α p o x) = c.α p o x := by
  constructor
  · ext1 y
    exact (map_smul (c.Sym p o (c.box o)) _ _).trans ((congrArg _ (LinearMap.congr_fun (h.other p o) x)).trans (smul_zero _))
  · simp only [sy]
    rw [← LinearMap.sum_apply, amp_sum]
    ext1 y
    exact (map_smul (∑ a, c.Sym p o a) _ _).trans (congrArg _ (LinearMap.congr_fun (h.valid p o) x))
omit h in
theorem back_norm (p : P) (o : O) (j : ℕ) (y : Reg Bool c.Tg) :
    ‖c.back p o j y‖ ^ 2 = 1 / 2 * ‖(c.Γ p o j)† (y true) + y false‖ ^ 2 := by
  rw [back, LinearMap.smul_apply, nsmul, inv_pow, Real.sq_sqrt two_pos.le, row_ap, Fintype.sum_bool, one_div]; rfl
theorem Hyp.game_valid (n : ℕ) : Game.Valid (fun _ => ()) (c.game n) := by
  constructor
  · intro x
    refine le_trans ?_ ((h.wsum x).trans_le (h.Zorth.sum_le univ x))
    simp only [Prog.wt, game, Prog.ex_meas, Fintype.sum_prod_type, LinearMap.smul_apply, nsmul, col_norm, Fintype.sum_bool,
      cond_true, cond_false, comp_apply, inv_pow, Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n by positivity)]
    refine Finset.sum_le_sum fun p _ => Finset.sum_le_sum fun o _ => (Finset.sum_le_sum fun (j : Fin n) _ =>
      mul_le_mul_of_nonneg_left (add_le_add (((h.pM p o).le _).trans_eq ((h.uΓ p o j).norm _)) le_rfl)
        (by positivity)).trans ?_
    rw [Finset.sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, h.α_norm, ← two_mul, ← mul_assoc, ← mul_assoc,
      mul_right_comm (n : ℝ), mul_comm (n : ℝ)]
    exact mul_le_of_le_one_left (sq_nonneg _) mul_inv_le_one
  · rintro ⟨p, o, j⟩ x
    have os : Orth (c.sy p o) := amp_orth (h.sym p o)
    refine ⟨amp_orth os, ?_, pos_gram' _, fun y => ?_⟩
    · rw [@Finset.filter_true_of_mem _ _ (_) _ fun _ _ => Subsingleton.elim _ _]
      show ∑ a, amp (c.sy p o a) ((((√(2 * n))⁻¹ : ℝ) : ℂ) •
        col (fun b => cond b (c.M0 p o ∘ₗ c.Γ p o j ∘ₗ c.α p o) (c.α p o)) x)
        = (((√(2 * n))⁻¹ : ℝ) : ℂ) • col (fun b => cond b (c.M0 p o ∘ₗ c.Γ p o j ∘ₗ c.α p o) (c.α p o)) x
      rw [← LinearMap.sum_apply, amp_sum, map_smul]
      congr 1; ext1 b; cases b
      · exact (LinearMap.sum_apply _ _ _).trans (h.sy0 p o x).2
      · show (∑ a, c.sy p o a) (c.M0 p o _) = c.M0 p o _
        rw [← h.sy1, ← Module.End.mul_apply, os.absorb]
    · refine (ev_gram' _ _).trans_le ?_
      rw [back_norm, ev_one, reg_norm y, Fintype.sum_bool, nadd, ← (h.uΓ p o j).adj.norm (y true)]
      linarith [two_re ((c.Γ p o j)† (y true)) (y false) one_pos]
/-- The differing-symbols bound: w ≤ ζ + 8 Clp'. -/
theorem Hyp.bound {ζ : ℝ} (ζ0 : 0 < ζ) (T0 : 0 < c.T) {n : ℕ} (hn : 1 ≤ (n : ℝ) ^ 2 * (2 * (ζ / (16 * c.T ^ 2)))) :
    ∑ p, ‖c.Z p (c.Φ c.T)‖ ^ 2 ≤ ζ + 8 * Game.diff (c.game n) (c.Φ c.T) := by
  have T1 : (0 : ℝ) < c.T := by exact_mod_cast T0
  have n0 : (0 : ℝ) < n := by exact_mod_cast Nat.pos_of_ne_zero fun e => by rw [e] at hn; norm_num at hn
  set ξ : P → Fin c.T → E := fun p j => (c.Fil p * (c.St j - 1) * c.Pi p j) (c.Φ j) with hξ
  have d : Game.diff (c.game n) (c.Φ c.T)
      = (2 * n : ℝ)⁻¹ * ∑ p, ∑ o, ∑ j ∈ range n, ‖c.M0 p o (c.Γ p o j (c.α p o (c.Φ c.T)))‖ ^ 2 := by
    simp only [Game.diff, game, Prog.ex_meas, Fintype.sum_prod_type, LinearMap.smul_apply, map_smul, ev_vsmul, ev_gram',
      nsmul, back_norm, amp_ap, col_ap, cond_true, cond_false, comp_apply, ← Finset.mul_sum, ← mul_sub, inv_pow,
      Real.sq_sqrt (show (0 : ℝ) ≤ 2 * n by positivity), fun p o j => branches (B := c.sy p o) (amp_orth (h.sym p o))
        (h.uΓ p o j) (h.pM p o) (h.sy1 p o _) (h.sy0 p o (c.Φ c.T)).1 (h.sy0 p o (c.Φ c.T)).2,
      fun p o => Fin.sum_univ_eq_sum_range (fun j => ‖c.M0 p o (c.Γ p o j (c.α p o (c.Φ c.T)))‖ ^ 2) n]
    ring
  have s : ∀ p o, n * ((‖(c.N p o * c.Z p) (c.Φ c.T)‖ ^ 2 - 2 * (ζ / (16 * c.T ^ 2) * (2 * c.T * ∑ j, ‖c.N p o (ξ p j)‖ ^ 2))) / 4)
      ≤ ∑ j ∈ range n, ‖c.M0 p o (c.Γ p o j (c.α p o (c.Φ c.T)))‖ ^ 2 := fun p o => by
    have k : (0 : ℝ) < 2 * (c.J p).card := by have := (h.ne p).card_pos; positivity
    have kT : ((c.J p).card : ℝ) ≤ c.T := by exact_mod_cast (Finset.card_le_univ _).trans_eq (Fintype.card_fin _)
    set v : c.Tg := WithLp.toLp 2 fun x => cond x.2 0 (((√(2 * (c.J p).card) : ℝ) : ℂ) • c.N p o (ξ p x.1)) with hv
    have Mv : c.M0 p o v = v := by
      ext1 ⟨j, b⟩; cases b
      · refine (map_smul (c.N p o * c.Mk p) _ _).trans (congrArg _ ?_)
        rw [Module.End.mul_apply, ← Module.End.mul_apply (c.Mk p), ← (h.NM p o).eq, Module.End.mul_apply,
          ((h.North p).proj o).ap]
        exact congrArg _ (LinearMap.congr_fun (h.mark p j) _)
      · rfl
    have t := seek (h.piso p o) (fr_proj (h.uUb p) (h.pM p o)) (by positivity) hn (fun x => by
      refine le_trans ?_ (mul_le_mul_of_nonneg_left ((h.pZ p o).le x) (by norm_num))
      have q : Proj (blk fun x : Fin c.T × Bool => cond x.2 (0 : E →ₗ[ℂ] E) 1) := blk_proj fun x => by
        cases x.2; exacts [Proj.one, Proj.zero]
      refine ((fr_proj (h.uUb p) (h.pM p o)).le_of q ?_ _).trans (le_of_eq ?_)
      · rw [fr, ← mul_assoc]; congr 1
        rw [Ub, M0, blk_mul, blk_mul]; congr 1; funext x; cases x.2 <;> simp
      · rw [reg_norm, Fintype.sum_prod_type_right, Fintype.sum_bool, ← h.half p o x false]; simp)
      ((c.N p o * c.Z p) (c.Φ c.T)) (c.Ub p v) (by
        rw [fr, Module.End.mul_apply, ← Module.End.mul_apply (c.Ub p)†, (h.uUb p).left, Module.End.one_apply,
          Module.End.mul_apply, Mv, α, adj_col, row_ap, Fintype.sum_prod_type, ← h.Zfil, ← mul_assoc,
          Module.End.mul_apply _ (c.Fil p), h.filled, map_sum, mul_assoc, h.Zfil]
        refine Finset.sum_congr rfl fun j _ => ?_
        simp only [Fintype.sum_bool, sym_adj (sym_rsmul (h.pZ p o).sym _), Ub, blk_ap, hv, cond_true, cond_false, map_zero,
          zero_add, map_smul, LinearMap.smul_apply, smul_smul, ← Complex.ofReal_mul]
        split_ifs with m
        · rw [smul_zero, zero_add, inv_mul_cancel₀ (Real.sqrt_pos.2 k).ne', Complex.ofReal_one, one_smul, ← Module.End.mul_apply (c.U' p j),
            ← (h.NU p o j m).eq, (h.NZ p o).eq]
          simp only [Module.End.mul_apply, ((h.North p).proj o).ap, hξ]
        · simp [h.off p j m])
    have nv : ‖v‖ ^ 2 = 2 * (c.J p).card * ∑ j, ‖c.N p o (ξ p j)‖ ^ 2 := by
      rw [reg_norm, Fintype.sum_prod_type, Finset.mul_sum]
      simp only [Fintype.sum_bool, hv, cond_true, cond_false, nsmul, Real.sq_sqrt k.le, norm_zero, zero_pow two_ne_zero,
        zero_add]
    simp only [fr_norm (h.uUb p), h.α_fix, (h.uUb p).norm, nv] at t
    refine le_trans (mul_le_mul_of_nonneg_left ?_ n0.le) t
    gcongr
  have x4 : ∑ p, ∑ o, ∑ j, ‖c.N p o (ξ p j)‖ ^ 2 ≤ 4 * c.T := by
    refine (Finset.sum_le_sum (g := fun p => ∑ j : Fin c.T, 4 * ‖c.Pi p j (c.Φ j)‖ ^ 2) fun p _ => ?_).trans ?_
    · rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ => ((h.North p).sum_le _ _).trans (((h.fil p).le _).trans ?_)
      show ‖c.St j (c.Pi p j (c.Φ j)) - c.Pi p j (c.Φ j)‖ ^ 2 ≤ _
      have := two_re (c.St j (c.Pi p j (c.Φ j))) (-c.Pi p j (c.Φ j)) one_pos
      rw [inner_neg_right, Complex.neg_re, norm_neg, (h.uS j).norm] at this
      rw [nsub, (h.uS j).norm]; linarith
    · rw [Finset.sum_comm]
      refine (Finset.sum_le_sum (g := fun _ => (4 : ℝ)) fun j _ => ?_).trans (by simp [mul_comm])
      rw [← Finset.mul_sum]; linarith [(h.orth j).sum_le univ (c.Φ j), h.Φ_norm j]
  have t := Finset.sum_le_sum fun p (_ : p ∈ univ) => Finset.sum_le_sum fun o (_ : o ∈ univ) => s p o
  simp only [← Finset.mul_sum, ← Finset.sum_div, Finset.sum_sub_distrib, h.wsum] at t
  have y := mul_le_mul_of_nonneg_left x4 (show 0 ≤ 2 * (ζ / (16 * c.T ^ 2) * (2 * c.T)) by positivity)
  rw [show 2 * (ζ / (16 * c.T ^ 2) * (2 * c.T)) * (4 * c.T) = ζ by field_simp; ring] at y
  have z := mul_le_mul_of_nonneg_left t (show 0 ≤ (2 * n : ℝ)⁻¹ by positivity)
  rw [← d, ← mul_assoc, show (2 * n : ℝ)⁻¹ * n = 1 / 2 by field_simp] at z
  linarith
end Circ

end QuantumRewinding
