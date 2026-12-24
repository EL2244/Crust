import QuantumRewinding.MainTheorem
import QuantumRewinding.CollapsingGames
/-! The games of the name bound are collapsing games for the name hash; tools for the other games. -/
open scoped InnerProductSpace
open LinearMap hiding range
open Finset
noncomputable section
namespace QuantumRewinding

variable {E F G : Type} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
  [NormedAddCommGroup F] [InnerProductSpace ℂ F] [FiniteDimensional ℂ F]
  [NormedAddCommGroup G] [InnerProductSpace ℂ G] [FiniteDimensional ℂ G]

theorem Game.diff_smul {S D : Type} [Fintype S] (g : Game E F S D) (c : ℝ) (x : E) :
    g.diff ((c : ℂ) • x) = c ^ 2 * g.diff x := by
  simp only [Game.diff, Prog.ex, map_smul, ev_vsmul, Finset.mul_sum, mul_sub]
theorem inv_sqrt_sq' {c : ℝ} (hc : 0 ≤ c) : ((√c)⁻¹) ^ 2 = c⁻¹ := by rw [inv_pow, Real.sq_sqrt hc]

section diag
open Classical
variable {B ι S D : Type} [Fintype B] [Fintype ι] [Fintype S]
/-- Choose one of c indices in superposition and measure i: the state is [p i]φ/√c. -/
def pick (c : ℝ) (p : ι → B → Prop) : Prog (Reg B ℂ) (Reg B ℂ) ι :=
  Prog.meas (fun i => i) fun i => (((√c)⁻¹ : ℝ) : ℂ) • pj (p i)
theorem pick_wt {c : ℝ} (hc : 0 ≤ c) {p : ι → B → Prop} (h : ∀ b, ((univ.filter fun i => p i b).card : ℝ) ≤ c)
    (x : Reg B ℂ) : (pick c p).wt x ≤ ‖x‖ ^ 2 := by
  simp only [pick, Prog.wt, Prog.ex_meas, LinearMap.smul_apply, nsmul, inv_sqrt_sq' hc, ← Finset.mul_sum]
  refine (mul_le_mul_of_nonneg_left (pj_count p h x) (inv_nonneg.2 hc)).trans ?_
  rw [← mul_assoc]; exact mul_le_of_le_one_left (sq_nonneg _) inv_mul_le_one
/-- A game whose register B holds a function of the basis state. -/
def diagG (c : ℝ) (p : ι → B → Prop) (dig : ι → D) (v : ι → S → B → Prop) (T : ι → Reg B ℂ →ₗ[ℂ] Reg B ℂ) :
    Game (Reg B ℂ) (Reg B ℂ) S D :=
  (pick c p).bind fun i => Prog.one { dig := dig i, B := fun m => pj (v i m), T := T i } 1
variable {c : ℝ} {p : ι → B → Prop} {dig : ι → D} {v : ι → S → B → Prop} {T : ι → Reg B ℂ →ₗ[ℂ] Reg B ℂ}
theorem diagG_valid (hc : 0 ≤ c) (h : ∀ b, ((univ.filter fun i => p i b).card : ℝ) ≤ c) {hs : S → D}
    (uq : ∀ i m m' b, v i m b → v i m' b → m = m') (pre : ∀ i b, p i b → ∃ m, hs m = dig i ∧ v i m b)
    (pos : ∀ i, Pos (T i)) (le : ∀ i, T i ≼ 1) : (diagG c p dig v T).Valid hs := by
  refine ⟨fun x => ?_, fun ⟨i, _⟩ x => ⟨pj_orth (uq i), ?_, pos i, le i⟩⟩
  · refine le_trans (le_of_eq ?_) (pick_wt hc h x)
    simp only [diagG, Prog.wt, Prog.ex_bind, Prog.ex_one, Module.End.one_apply]
  · show ∑ m ∈ univ.filter fun m => hs m = dig i, pj (v i m) ((((√c)⁻¹ : ℝ) : ℂ) • pj (p i) x)
      = (((√c)⁻¹ : ℝ) : ℂ) • pj (p i) x
    rw [← LinearMap.sum_apply, pj_sum _ fun m _ m' _ => uq i m m', map_smul, ← Module.End.mul_apply,
      pj_mul_of' fun b hb => by
        obtain ⟨m, a, k⟩ := pre i b hb
        exact ⟨m, by simpa using a, k⟩]
theorem diagG_le (hc : 0 ≤ c) (h : ∀ b, ((univ.filter fun i => p i b).card : ℝ) ≤ c) (x : Reg B ℂ) {C : ℝ}
    (a : (diagG c p dig v T).adv x ≤ C) :
    ∑ i, ∑ m, ev (T i) (pj (p i) (pj (v i m) x)) - ∑ i, ev (T i) (pj (p i) x) ≤ c * C := by
  rcases hc.eq_or_lt with rfl | c0
  · have z : ∀ i, pj (p i) = 0 := fun i => pj_false fun b hb => by
      have := h b
      rw [Nat.cast_nonpos, Finset.card_eq_zero, Finset.filter_eq_empty_iff] at this
      exact this (mem_univ i) hb
    simp [z]
  · have e := (neg_le_abs _).trans a
    simp only [diagG, pick, Game.diff, Prog.ex_bind, Prog.ex_meas, Prog.ex_one, Module.End.one_apply,
      LinearMap.smul_apply, map_smul, ev_vsmul, inv_sqrt_sq' hc, ← Finset.mul_sum, ← mul_sub,
      Finset.sum_sub_distrib, ← Module.End.mul_apply, pj_comm (v _ _)] at e
    rw [← mul_neg, inv_mul_le_iff₀ c0, neg_sub] at e
    exact e
end diag

namespace Run
open Classical
variable {Ω Tb M : Type} [Fintype Ω] [Fintype M] {R : Run E Ω Tb M}
  {fill : ℕ → (ℕ → Tb) → (ℕ → M) → Prog E E Tb} {adv : ℕ → (ℕ → Tb) → (ℕ → M) → E → ℝ}
theorem advT_zero {i : ℕ} (h : ∀ j ≠ i, ∀ tb ms x, adv j tb ms x = 0) (k : ℕ) :
    ∀ j tb ms x, (i < j ∨ j + k ≤ i) → R.advT fill adv k j tb ms x = 0 := by
  induction k with
  | zero => intros; rfl
  | succ k ih =>
    intro j tb ms x c
    simp only [advT, h j (by omega), fun tb ms x => ih (j + 1) tb ms x (by omega), Finset.sum_const_zero,
      Prog.ex_zero, add_zero]
theorem advT_at {i : ℕ} (h : ∀ j ≠ i, ∀ tb ms x, adv j tb ms x = 0) (n : ℕ) : ∀ k j tb ms x, j + n = i → n < k →
    R.advT fill adv k j tb ms x = (R.prog fill n j tb ms).ex (fun s y => adv i s.1 s.2 y) x := by
  induction n with
  | zero =>
    rintro (_ | k) j tb ms x rfl c
    · omega
    · simp only [advT, prog, fun tb ms x => advT_zero (R := R) (fill := fill) h k (j + 1) tb ms x (by omega),
        Finset.sum_const_zero, Prog.ex_zero, add_zero, Prog.ex_one, Module.End.one_apply]
  | succ n ih =>
    rintro (_ | k) j tb ms x e c
    · omega
    · simp only [advT, prog, h j (by omega), fun tb ms x => ih k (j + 1) tb ms x (by omega) (by omega), zero_add,
        Prog.ex_bind, Prog.ex_meas]
theorem prog_wt (h : R.Ok) (w : ∀ i tb ms x, (fill i tb ms).wt x ≤ ‖x‖ ^ 2) (n : ℕ) :
    ∀ j tb ms x, (R.prog fill n j tb ms).wt x ≤ ‖x‖ ^ 2 := by
  induction n with
  | zero => intro j tb ms x; simp [prog, Prog.wt]
  | succ n ih =>
    intro j tb ms x
    simp only [prog, Prog.wt, Prog.ex_bind, Prog.ex_meas]
    exact le_trans (Prog.ex_mono _ _ fun a => (Finset.sum_le_sum fun m _ => ih _ _ _ _).trans
      ((h.North j).sum_le _ _)) (w j tb ms x)
/-- Along a history the state stays in K_i, and a property Q of the tables is kept. -/
theorem prog_inv (h : R.Ok) {ζ : ℕ → ℝ}
    (hf : ∀ i tb ms, FillSpec (R.H i tb) R.V (R.sup i tb ms) (R.full i) (ζ i) (fill i tb ms) (adv i tb ms))
    (Q : ℕ → Tb → (ℕ → M) → Prop) (loc : ∀ k i t ms m, k ≤ i → Q k t ms → Q k t (Function.update ms i m))
    (hQ : ∀ i tb ms a x, (fill i tb ms).K a x ≠ 0 → Q i ((fill i tb ms).out a) ms) (n : ℕ) :
    ∀ i tb ms, i + n = R.r → ∀ x ∈ R.𝒦 i ms, (∀ k < i, Q k (tb k) ms) → ∀ a, (R.prog fill n i tb ms).K a x ≠ 0 →
      (R.prog fill n i tb ms).K a x ∈ R.𝒦 R.r ((R.prog fill n i tb ms).out a).2 ∧
      ∀ k < R.r, Q k (((R.prog fill n i tb ms).out a).1 k) ((R.prog fill n i tb ms).out a).2 := by
  induction n with
  | zero => rintro i tb ms rfl x hx q a _; exact ⟨hx, q⟩
  | succ n ih =>
    rintro i tb ms e x hx q ⟨a, m, a'⟩ ne
    change M at m
    have cP : R.Pu * R.N i m = R.N i m * R.Pu := h.Nsum i ▸ Commute.sum_left _ _ _ fun m' _ => h.NN i i m' m
    have mem := (hf i tb ms).inv (R.𝒦 i ms) (mem_of_comm (H_comm tb h.PV fun j _ _ => h.PG j) fun l hl =>
      H_comm tb (h.NV l (by omega) _) fun j h1 h2 => h.NG l j _ (by omega) h2)
      (fun ω _ => mem_of_comm (h.PV ω) fun l hl => h.NV l (by omega) _ ω) a x hx
    have n0 : (fill i tb ms).K a x ≠ 0 := fun z => ne (by
      show (R.prog fill n (i + 1) _ _).K a' (R.N i m ((fill i tb ms).K a x)) = 0
      rw [z, map_zero, map_zero])
    refine ih (i + 1) (Function.update tb i ((fill i tb ms).out a)) (Function.update ms i m) (by omega)
      (R.N i m ((fill i tb ms).K a x)) ?_ (Nat.forall_lt_succ_right.2 ⟨fun l hl => ?_, ?_⟩) a' ne
    · have := mem_of_comm cP (fun l _ => h.NN l i (ms l) m) _ mem
      refine ⟨this.1, Nat.forall_lt_succ_right.2 ⟨fun l hl => ?_, ?_⟩⟩
      · rw [Function.update_of_ne hl.ne]; exact this.2 l hl
      · rw [Function.update_self]; exact ((h.North i).proj m).ap _
    · rw [Function.update_of_ne hl.ne]; exact loc _ _ _ _ _ hl.le (q l hl)
    · rw [Function.update_self]; exact loc _ _ _ _ _ le_rfl (hQ i tb ms a x n0)
end Run

namespace Par
open Classical
variable {M : Data} (P : Par M)
/-- The test-site game: measure the test site, B is the content of the slot, then Test. -/
def nameG : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.rb (fun (β : M.TS) b => M.acc b ∧ M.showT β b.1) (fun β => M.name (M.low β.1 0) β.2)
    (fun β R => M.hasI (M.low β.1 0, β.2, R)) P.FT
/-- The two games at read sites: B is R; then R is measured and B is R'. -/
def nameG1 : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.d (fun (β : M.RS) b => M.acc b ∧ M.showR β b.1) (fun β => M.name (M.low β.1 0) β.2.1)
    (fun β R b => ∃ R', M.hasL (.inl (β, R, R')) b) P.FR
def nameG2 : Game M.Hs M.Hs M.Cont M.Dig :=
  diagG M.d (fun (x : M.RS × M.Cont) b => ∃ R', M.hasL (.inl (x.1, x.2, R')) b)
    (fun x => M.name (M.pt (M.ent x.2 x.1.2.2.1) 0) x.1.2.2.2) (fun x R' => M.hasL (.inl (x.1, x.2, R'))) fun x => P.FR x.1
variable {P}
theorem rb_nonneg : 0 ≤ M.rb := by rw [Data.rb]; positivity
theorem card_img {ι : Type} [Fintype ι] {p : ι → Prop} {n : ℕ} (g : ℕ → ι) (h : ∀ i, p i → ∃ j < n, g j = i) :
    ((univ.filter p).card : ℝ) ≤ n := by
  have : univ.filter p ⊆ (range n).image g := fun i hi => by
    obtain ⟨j, hj, e⟩ := h i (mem_filter.1 hi).2
    exact mem_image.2 ⟨j, mem_range.2 hj, e⟩
  have c := (Finset.card_le_card this).trans Finset.card_image_le
  rw [card_range] at c; exact_mod_cast c
theorem cntT (h : M.Hyp) (b : M.Bs) :
    ((@Finset.filter _ (fun β : M.TS => M.acc b ∧ M.showT β b.1) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.rb :=
  le_trans (Nat.cast_le.2 (Finset.card_le_card fun β a => by
    simp only [mem_filter, mem_univ, true_and] at a ⊢; exact a.2)) (h.showT_card b.1)
theorem cnt1 (h : M.Hyp) (b : M.Bs) :
    ((@Finset.filter _ (fun β : M.RS => M.acc b ∧ M.showR β b.1) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.d :=
  card_img (M.rs b.1) fun _ ⟨_, j, hj, e⟩ => ⟨j, hj.trans_le (h.dep_le _), e⟩
theorem cnt2 (h : M.Hyp) (b : M.Bs) : ((@Finset.filter _
    (fun x : M.RS × M.Cont => ∃ R', M.hasL (.inl (x.1, x.2, R')) b) (fun _ => propDecidable _) univ).card : ℝ) ≤ M.d :=
  card_img (fun j => (M.rs b.1 j, M.ct b.1 (j + 1))) fun x ⟨_, k⟩ => by
    obtain ⟨_, j, hj, e⟩ := Data.hasL_inl.1 k
    exact ⟨j, hj.trans_le (h.dep_le _), Prod.ext (congrArg (·.1) e) (congrArg (·.2.1) e)⟩
theorem first_uniq (h : M.Hyp) {u u' : M.Item} {b : M.Bs} (a : M.hasI u b) (a' : M.hasI u' b) (e : u.1 = u'.1) :
    u = u' := by
  obtain ⟨ac, j, hj, rfl⟩ := a
  obtain ⟨_, j', hj', rfl⟩ := a'
  rw [h.ADistinct b ac j hj j' hj' e]
theorem site_uniq (h : M.Hyp) {β : M.RS} {x x' : M.Cont × M.Cont} {b : M.Bs} (a : M.hasL (.inl (β, x)) b)
    (a' : M.hasL (.inl (β, x')) b) : x = x' :=
  congrArg (·.2) (h.owner_uniq a a' (first_uniq h (h.hasL_owner a).1 (h.hasL_owner a').1 rfl))
theorem Hyp.FT_le (hP : P.Hyp) (h : M.Hyp) (β : M.TS) : P.FT β ≼ 1 := fun x =>
  (((P.f _).ft_le (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.testT _).pos.le _ _).trans ((pj_proj _).le _)).trans
    (ev_one x).ge
theorem Hyp.FR_le (hP : P.Hyp) (h : M.Hyp) (β : M.RS) : P.FR β ≼ 1 := fun x =>
  (((P.f _).ft_le (pj_proj _) (avg_proj _ (h.ok_ne _)) (hP.testR _).pos.le _ _).trans ((pj_proj _).le _)).trans
    (ev_one x).ge
theorem nameG_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG.Valid M.hnm :=
  diagG_valid rb_nonneg (cntT h) (fun β R R' b a a' => congrArg (·.2.2) (first_uniq h a a' rfl)) (by
    rintro β b ⟨ac, j, hj, i, hi, rfl⟩
    have k : M.hasI (M.low (M.pt (M.rc b.1 j) i) 0, M.sl b.1 j, M.ct b.1 j) b :=
      ⟨ac, j, hj, by rw [h.low_pt _ _ 0 (Nat.zero_le _) hi]; rfl⟩
    exact ⟨_, h.name_valid k, k⟩) (fun β => (P.f _).ft_pos _ _) (hP.FT_le h)
theorem nameG1_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG1.Valid M.hnm :=
  diagG_valid (Nat.cast_nonneg _) (cnt1 h) (fun β R R' b ⟨_, a⟩ ⟨_, a'⟩ => congrArg (·.1) (site_uniq h a a')) (by
    rintro β b ⟨ac, j, hj, rfl⟩
    have k : M.hasL (.inl (M.rl b.1 j)) b := Data.hasL_inl.2 ⟨ac, j, hj, rfl⟩
    exact ⟨_, h.name_valid (h.hasL_owner k).1, _, k⟩) (fun β => (P.f _).ft_pos _ _) (hP.FR_le h)
theorem nameG2_valid (hP : P.Hyp) (h : M.Hyp) : P.nameG2.Valid M.hnm :=
  diagG_valid (Nat.cast_nonneg _) (cnt2 h) (fun β R R' b a a' => congrArg (·.2) (site_uniq h a a'))
    (fun x b ⟨R', k⟩ => ⟨R', h.name_valid (h.hasL_child k).1, k⟩) (fun β => (P.f _).ft_pos _ _) fun x => hP.FR_le h x.1
theorem nameG_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG.adv φ ≤ C) : P.nameT1 φ - P.nameT2 φ ≤ M.rb * C := by
  have := diagG_le rb_nonneg (cntT h) φ a
  simpa only [nameT1, nameT2, FT, Frames.ft_Pi _ (pj_proj _)] using this
theorem nameG1_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG1.adv φ ≤ C) : P.nameR1 φ - P.nameR0 φ ≤ M.d * C := by
  have := diagG_le (Nat.cast_nonneg _) (cnt1 h) φ a
  simpa only [nameR1, nameR0, FR, Frames.ft_Pi _ (pj_proj _)] using this
theorem nameG2_le (h : M.Hyp) {φ : M.Hs} {C : ℝ} (a : P.nameG2.adv φ ≤ C) : P.nameR2 φ - P.nameR1 φ ≤ M.d * C := by
  have := diagG_le (Nat.cast_nonneg _) (cnt2 h) φ a
  have e : ∀ (β : M.RS) R R', pj (fun b => ∃ R', M.hasL (.inl (β, R, R')) b) (pj (M.hasL (.inl (β, R, R'))) φ)
      = pj (M.hasL (.inl (β, R, R'))) φ := fun β R R' => LinearMap.congr_fun (pj_mul_of' fun b hb => ⟨R', hb⟩) φ
  simp only [e] at this
  simpa only [nameR1, nameR2, Fintype.sum_prod_type] using this
end Par

end QuantumRewinding
