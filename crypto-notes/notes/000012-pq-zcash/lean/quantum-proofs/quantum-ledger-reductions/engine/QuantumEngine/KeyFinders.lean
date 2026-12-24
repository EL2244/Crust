import QuantumEngine.DeciderBound
import QuantumEngine.RunToHashGames
/-! Finders, and the key bounds on a use. -/
open scoped InnerProductSpace
open LinearMap hiding range mem_range
open Finset hiding dens
open QuantumRewinding
noncomputable section
namespace QueryEngine

open Classical
section vec
variable {α β ι : Type} [Fintype α] [Fintype β]
/-- Prepare v, then w a controlled by the basis state a. -/
def dep (v : Reg α ℂ) (w : α → Reg β ℂ) : Reg (α × β) ℂ := WithLp.toLp 2 fun x => v x.1 * w x.1 x.2
theorem dep_pj (v : Reg α ℂ) (w : α → Reg β ℂ) (p : α × β → Prop) :
    ‖pj p (dep v w)‖ ^ 2 = ∑ a, ‖v a‖ ^ 2 * ‖pj (fun b => p (a, b)) (w a)‖ ^ 2 := by
  simp only [pj_norm, Fintype.sum_prod_type, dep, norm_mul, mul_pow, mul_sum, mul_ite, mul_zero]
theorem dep_unit {v : Reg α ℂ} {w : α → Reg β ℂ} (hv : ‖v‖ ^ 2 = 1) (hw : ∀ a, ‖w a‖ ^ 2 = 1) : ‖dep v w‖ ^ 2 = 1 := by
  have := dep_pj v w fun _ => True
  simp only [pj_true fun _ => trivial, Module.End.one_apply, hw, mul_one] at this
  rw [this, ← reg_norm, hv]
theorem dep_low {v : Reg α ℂ} {w : α → Reg β ℂ} {p : α × β → Prop} (q : α → Prop) {c : ℝ}
    (h : ∀ a, v a ≠ 0 → q a → c ≤ ‖pj (fun b => p (a, b)) (w a)‖ ^ 2) : c * ‖pj q v‖ ^ 2 ≤ ‖pj p (dep v w)‖ ^ 2 := by
  rw [dep_pj, pj_norm, mul_sum]
  refine sum_le_sum fun a _ => ?_
  by_cases z : v a = 0
  · simp [z]
  split_ifs with k
  · rw [mul_comm]; exact mul_le_mul_of_nonneg_left (h a z k) (sq_nonneg _)
  · rw [mul_zero]; positivity
theorem dep_sure {v : Reg α ℂ} (hv : ‖v‖ ^ 2 = 1) {w : α → Reg β ℂ} {p : α × β → Prop} {c : ℝ}
    (h : ∀ a, v a ≠ 0 → c ≤ ‖pj (fun b => p (a, b)) (w a)‖ ^ 2) : c ≤ ‖pj p (dep v w)‖ ^ 2 := by
  simpa only [pj_true fun _ => trivial, Module.End.one_apply, hv, mul_one] using dep_low (fun _ => True) fun a z _ => h a z
theorem uni_low {p : α → Prop} {k : α} (hk : p k) : (Fintype.card α : ℝ)⁻¹ ≤ ‖pj p uni‖ ^ 2 := by
  rw [reg_norm]
  refine le_trans (le_of_eq ?_) (single_le_sum (fun _ _ => sq_nonneg _) (mem_univ k))
  rw [pj_ap, if_pos hk]; simp [uni]
theorem uni_sq [Nonempty α] : ‖(uni : Reg α ℂ)‖ ^ 2 = 1 := by rw [uni_unit, one_pow]
theorem dep_guess {w : α → Reg β ℂ} {p : α × β → Prop} {c : ℝ} (c0 : 0 ≤ c) (g : α)
    (h : c ≤ ‖pj (fun b => p (g, b)) (w g)‖ ^ 2) : c * (Fintype.card α : ℝ)⁻¹ ≤ ‖pj p (dep uni w)‖ ^ 2 :=
  (mul_le_mul_of_nonneg_left (uni_low (p := (· = g)) rfl) c0).trans (dep_low _ fun _ _ e => e ▸ h)
/-- Prepare all v i side by side. -/
def all [Fintype ι] [DecidableEq ι] (v : ι → Reg β ℂ) : Reg (ι → β) ℂ := WithLp.toLp 2 fun f => ∏ i, v i (f i)
theorem all_unit [Fintype ι] [DecidableEq ι] {v : ι → Reg β ℂ} (h : ∀ i, ‖v i‖ ^ 2 = 1) : ‖all v‖ ^ 2 = 1 := by
  rw [reg_norm]
  simp only [all, norm_prod, ← prod_pow]
  rw [← Fintype.piFinset_univ, ← Finset.prod_univ_sum (fun _ => univ) fun i b => ‖v i b‖ ^ 2]
  simp only [← reg_norm, h, prod_const_one]
/-- Amp as a unitary: j in a register. -/
def ampU (s : Reg α ℂ) (p : α → Prop) (m : ℕ) : Reg (Fin m × α) ℂ :=
  dep uni fun j => (Rot (ket s) (pj p ∘ₗ (pj p)†) ^ (j : ℕ)) s
/-- One try of Amp towards p, then a measurement. -/
def lev (s : Reg α ℂ) (p : α → Prop) (m : ℕ) : Prog ℂ ℂ α := (ampP s (pj p) m 1).bind fun _ => Prog.meas (fun k => k) QuantumRewinding.cmp
variable {s : Reg α ℂ} (hs : ‖s‖ ^ 2 = 1) (p : α → Prop) {m : ℕ}
include hs
theorem ampU_unit (hm : 0 < m) : ‖ampU s p m‖ ^ 2 = 1 :=
  have : Nonempty (Fin m) := ⟨⟨0, hm⟩⟩
  dep_unit uni_sq fun j => by rw [((rot_uni (ket_piso (unit_of hs)) (proj_piso (pj_proj _)).tgt).pow j).norm, hs]
theorem ampU_low (h : 1 ≤ 2 * ‖pj p s‖ ^ 2 * m ^ 2) : 1 / 4 ≤ ‖pj (fun x => p x.2) (ampU s p m)‖ ^ 2 := by
  refine (g1_low (((pj_proj p).le s).trans_eq hs) h).trans_eq ?_
  have t := fun j => try_good (unit_of hs) (proj_piso (pj_proj p)) j 1
  rw [ampU, dep_pj, g1, ← Fin.sum_univ_eq_sum_range (fun j => (rotc (‖pj p s‖ ^ 2) (1, 1) j).2 ^ 2), sum_div, sum_mul]
  generalize Rot (ket s) (pj p ∘ₗ (pj p)†) = R at *
  simp only [ket_ap, one_smul, sym_adj (pj_proj p).sym, mul_one] at t
  refine sum_congr rfl fun j _ => ?_
  rw [show pj (fun b => p ((j, b) : Fin m × α).2) = pj p from rfl, t, nsmul]
  simp [uni]; ring
theorem lev_ex (hm : 0 < m) (q : α → Prop) (c : ℂ) :
    (lev s p m).pr q c = ‖c‖ ^ 2 * (g1 m (‖pj p s‖ ^ 2) * ‖pj q (pj p s)‖ ^ 2) := by
  have := ampP_ex (unit_of hs) (proj_piso (pj_proj p)) hm (fun x => ‖pj q x‖ ^ 2)
    (fun a x => by rw [map_smul, norm_smul, mul_pow]) 1 c
  rw [sym_adj (pj_proj p).sym, gain, gain, mul_zero, add_zero] at this
  rw [← this]
  simp only [lev, Prog.pr, Prog.ex_bind, Prog.ex_meas, pj_norm]; rfl
theorem lev_wt (hm : 0 < m) (c : ℂ) : (lev s p m).wt c ≤ ‖c‖ ^ 2 := by
  have := lev_ex hs p hm (fun _ => True) c
  simp only [Prog.pr, if_true, pj_true fun _ => trivial, Module.End.one_apply] at this
  exact this.le.trans (mul_le_of_le_one_right (sq_nonneg _) (g1_one hm (sq_nonneg _) (((pj_proj p).le s).trans_eq hs)))
end vec

section lv
variable {B An Key : Type} [Fintype B] [Fintype An] [Fintype Key]
/-- A finder runs the program, prepares v b on fresh registers and succeeds on fl; in its case it succeeds with
chance at least 1/y.  Then, with a = (4 m^2 - 1)/(3 y) ≤ 1/4, a (1 - 1.1 a) times the π-weighted chance of the case is at most any bound X on the π-weighted success of the amplified finder. -/
theorem lv {π : Key → ℝ} (π0 : ∀ κ, 0 ≤ π κ) (φ : Key → Reg B ℂ) (hφ : ∀ κ, ‖φ κ‖ ^ 2 = 1) (v : Key → B → Reg An ℂ)
    (hv : ∀ κ b, ‖v κ b‖ ^ 2 = 1) (fl : Key → B × An → Prop) (case : Key → B → Prop) {y a X : ℝ} (y0 : 0 < y) {m : ℕ}
    (hm : 0 < m) (e : a = (4 * m ^ 2 - 1) / (3 * y)) (a1 : a ≤ 1 / 4)
    (h : ∀ κ b, case κ b → y⁻¹ ≤ ‖pj (fun x => fl κ (b, x)) (v κ b)‖ ^ 2)
    (hX : ∑ κ, π κ * (lev (dep (φ κ) (v κ)) (fl κ) m).pr (fl κ) 1 ≤ X) :
    ∑ κ, π κ * ‖pj (case κ) (φ κ)‖ ^ 2 ≤ X / (a * (1 - 1.1 * a)) := by
  have m1 : (1 : ℝ) ≤ m := by exact_mod_cast hm
  have a0 : 0 < a := e ▸ div_pos (by nlinarith) (by positivity)
  have b0 : 0 < a * (1 - 1.1 * a) := mul_pos a0 (by linarith)
  rw [le_div_iff₀' b0, mul_sum]
  refine (sum_le_sum fun κ _ => ?_).trans hX
  have u := dep_unit (hφ κ) (hv κ)
  rw [mul_left_comm, lev_ex u _ hm, norm_one, one_pow, one_mul, (pj_proj _).ap]
  refine mul_le_mul_of_nonneg_left (le_trans (mul_le_mul_of_nonneg_left (le_min (((pj_proj _).le _).trans_eq (hφ κ)) ?_)
    b0.le) (amp_try_scalar hm (sq_nonneg _) (((pj_proj _).le _).trans_eq u) y0 (by rw [e]; field_simp) a1).1) (π0 κ)
  rw [← inv_mul_le_iff₀ y0]
  exact dep_low _ fun b _ => h κ b
end lv

section finders
variable {Gs Fm Ky ι : Type} [Fintype Gs] [Nonempty Gs] [Fintype Ky] [Nonempty Ky] (key : Fm → Ky → Prop) (j m : ℕ)
/-- Guess a form, run Seek' twice. -/
def twoKeys (f : Gs → Fm) (k0 : Ky) : Reg (Gs × (Fin m × Ky) × (Fin m × Ky)) ℂ :=
  dep uni fun g => dep (ampU uni (fun k => key (f g) k ∧ k ≠ k0) m) fun x => ampU uni (fun k => key (f g) k ∧ k ≠ x.2) m
/-- Guess g, open the form f g, then the form f' g k named by its key. -/
def open2 (f : Gs → Fm) (f' : Gs → Ky → Fm) : Reg (Gs × (Ky × Bool) × (Ky × Bool)) ℂ :=
  dep uni fun g => dep (dec (key (f g)) j) fun x => dec (key (f' g x.1)) j
/-- Guess a run g of forms, open them all, and search all forms f' t for one that meets the table. -/
def openRun [Fintype ι] [DecidableEq ι] {Tg : Type} [Fintype Tg] (f : Gs → ι → Fm) (f' : Tg → Fm)
    (hit : Gs → (ι → Ky) → Tg → Ky → Prop) : Reg (Gs × (ι → Ky × Bool) × Fin m × Tg × Ky × Bool) ℂ :=
  dep uni fun g => dep (all fun i => dec (key (f g i)) j) fun x =>
    ampU (dep uni fun t => dec (key (f' t)) j) (fun y => hit g (fun i => (x i).1) y.1 y.2.1) m
variable {key j m}
theorem seek' (hm : (Fintype.card Ky : ℝ) ≤ 2 * m ^ 2) {p : Ky → Prop} (ex : ∃ k, p k) :
    1 / 4 ≤ ‖pj (fun x => p x.2) (ampU uni p m)‖ ^ 2 := by
  have N0 : (0 : ℝ) < Fintype.card Ky := by positivity
  have := mul_le_mul hm (uni_low ex.choose_spec) (by positivity) (by positivity)
  rw [mul_inv_cancel₀ N0.ne'] at this
  exact ampU_low uni_sq p (by linarith)
theorem twoKeys_spec (hm : (Fintype.card Ky : ℝ) ≤ 2 * m ^ 2) (f : Gs → Fm) (k0 : Ky) : ‖twoKeys key m f k0‖ ^ 2 = 1 ∧
    ((∃ g k k', key (f g) k ∧ key (f g) k' ∧ k ≠ k') → (16 * Fintype.card Gs : ℝ)⁻¹
      ≤ ‖pj (fun x => key (f x.1) x.2.1.2 ∧ key (f x.1) x.2.2.2 ∧ x.2.2.2 ≠ x.2.1.2) (twoKeys key m f k0)‖ ^ 2) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hm)
  refine ⟨dep_unit uni_sq fun g => dep_unit (ampU_unit uni_sq _ m0) fun x => ampU_unit uni_sq _ m0,
    fun ⟨g, k, k', a, a', ne⟩ => ?_⟩
  have ex : ∀ x, ∃ y, key (f g) y ∧ y ≠ x := fun x => by
    by_cases c : k = x; exacts [⟨k', a', c ▸ ne.symm⟩, ⟨k, a, c⟩]
  rw [mul_inv]
  refine dep_guess (by norm_num) g (le_trans ?_ (dep_low (c := 1 / 4) (fun x => key (f g) x.2 ∧ x.2 ≠ k0) fun x _ q => ?_))
  · linarith [seek' hm (ex k0)]
  · simpa only [q.1, true_and] using seek' hm (ex x.2)
variable (hj : tq Ky j ^ 2 ≤ 1)
include hj
theorem dec_sure {p q : Ky → Prop} {k : Ky} (h : ∀ k', p k' ↔ k' = k) (hq : q k) : 1 ≤ ‖pj (fun x => q x.1) (dec p j)‖ ^ 2 := by
  rw [pj_fix_iff.2 fun a ne => by rw [dec_exact hj h a ne]; exact hq, dec_unit hj]
theorem open2_spec (f : Gs → Fm) (f' : Gs → Ky → Fm) (hit : Gs → Ky → Ky → Prop) : ‖open2 key j f f'‖ ^ 2 = 1 ∧
    ((∃ g k k', (∀ y, key (f g) y ↔ y = k) ∧ (∀ y, key (f' g k) y ↔ y = k') ∧ hit g k k') → (Fintype.card Gs : ℝ)⁻¹
      ≤ ‖pj (fun x => hit x.1 x.2.1.1 x.2.2.1) (open2 key j f f')‖ ^ 2) :=
  ⟨dep_unit uni_sq fun _ => dep_unit (dec_unit hj _) fun _ => dec_unit hj _, fun ⟨g, k, k', a, a', c⟩ =>
    (one_mul _).ge.trans (dep_guess one_pos.le g (dep_sure (dec_unit hj _) fun x ne => by
      rw [dec_exact hj a x ne]; exact dec_sure (q := hit g k) hj a' c))⟩
theorem openRun_spec [Fintype ι] [DecidableEq ι] {Tg : Type} [Fintype Tg] [Nonempty Tg]
    (hm : (Fintype.card Tg : ℝ) ≤ 2 * m ^ 2) (f : Gs → ι → Fm) (f' : Tg → Fm) (hit : Gs → (ι → Ky) → Tg → Ky → Prop) :
    ‖openRun key j m f f' hit‖ ^ 2 = 1 ∧
    ((∃ g k t k', (∀ i y, key (f g i) y ↔ y = k i) ∧ (∀ y, key (f' t) y ↔ y = k') ∧ hit g k t k') →
      (4 * Fintype.card Gs : ℝ)⁻¹ ≤ ‖pj (fun x => hit x.1 (fun i => (x.2.1 i).1) x.2.2.2.1 x.2.2.2.2.1)
        (openRun key j m f f' hit)‖ ^ 2) := by
  have m0 : 0 < m := Nat.pos_of_ne_zero (by rintro rfl; norm_num at hm)
  have N0 : (0 : ℝ) < Fintype.card Tg := by positivity
  have u : ‖dep uni fun t => dec (key (f' t)) j‖ ^ 2 = 1 := dep_unit uni_sq fun _ => dec_unit hj _
  refine ⟨dep_unit uni_sq fun g => dep_unit (all_unit fun _ => dec_unit hj _) fun x => ampU_unit u _ m0,
    fun ⟨g, k, t, k', a, a', c⟩ => ?_⟩
  rw [mul_inv, ← one_div (4 : ℝ)]
  refine dep_guess (by norm_num) g (dep_sure (all_unit fun _ => dec_unit hj _) fun x ne =>
    ampU_low u (fun y => hit g (fun i => (x i).1) y.1 y.2.1) ?_)
  obtain rfl : k = fun i => (x i).1 := funext fun i => by
    rw [dec_exact hj (a i) (x i) fun z => ne (prod_eq_zero (mem_univ i) z)]
  have := mul_le_mul hm (dep_guess (w := fun t => dec (key (f' t)) j)
    (p := fun y => hit g (fun i => (x i).1) y.1 y.2.1) one_pos.le t (dec_sure (q := hit g (fun i => (x i).1) t) hj a' c)) (by positivity) (by positivity)
  rw [one_mul, mul_inv_cancel₀ N0.ne'] at this
  linarith
end finders

section two
variable {W X Y Pt K Rs Pl Key Ky : Type} {k : ℕ} [Fintype W] [Fintype X] [DecidableEq X] [Fintype Y] [Fintype Pt]
  [DecidableEq Pt] [Fintype K] [Field K] [CharP K 2] [DecidableEq K] [Fintype Rs] [DecidableEq Rs] [DecidableEq Y]
  [Nonempty Y] [LinearOrder X] [Nonempty Rs] [Fintype Key] [Fintype Ky] [Nonempty Ky] {pl : X → Pl}
/-- The numbers of the bound with Seek (j turns) and Seek' (m'). -/
structure NumK where
  β : Bg
  (Γ r n t lb j m m' : ℕ)
  (e cb Cd Ch Cf Xc : ℝ)
  cm : ℕ → ℝ
  Φ : FPar
def NumK.a (ν : NumK) : ℝ := (4 * ν.m ^ 2 - 1) / (3 * ν.n)
def NumK.bound (ν : NumK) (N : ℕ) : ℝ :=
  (1.03 * (ν.β.Lam ^ 2 * ν.e + ν.cb * ν.β.res ν.Γ N) + ν.n * ∑ i ∈ range ν.r, ν.cm i * (ν.Cd + i * ν.Ch)
    + (ν.Φ.J / 2 * (ν.lb * ν.Cf) + 4 * ν.Xc) / ν.a) / ((1 - ν.Φ.ζ) * (1 - 1.1 * ν.a))
variable (π : Key → ℝ) {𝒯 : Key → Two W X Y Pt (Vl K k Rs)}
structure FullK (ν : NumK) (U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β) (D : ∀ κ, KeyD (U κ).M Ky) : Prop where
  ok : ∀ κ, (U κ).Ok ν.e ν.cb 0 ν.cm ν.Φ ν.r ν.n ν.t ν.lb
  no : ∀ κ, ¬ (U κ).o
  W : ∀ κ, (U κ).inst.WK (D κ)
  n0 : 0 < ν.n
  ζ1 : ν.Φ.ζ < 1
  hj : tq Ky ν.j ^ 2 ≤ 1
  hm : 0 < ν.m
  hm' : (Fintype.card Ky : ℝ) ≤ 2 * ν.m' ^ 2
  a1 : ν.a ≤ 1 / 4
  entry : AdvIn π (fun κ => (U κ).inst) ν.cm ν.r ν.n ν.Cd ν.Ch
  run : AdvK π (fun κ => (U κ).inst) D ν.Φ ν.n ν.lb ν.j ν.m ν.m' ν.Cf ν.Xc
variable {π}
theorem FullK.bound (π0 : ∀ κ, 0 ≤ π κ) (π1 : ∑ κ, π κ = 1) {ν : NumK} {U : ∀ κ, Use (𝒯 κ) pl ν.Γ ν.β}
    {D : ∀ κ, KeyD (U κ).M Ky} (h : FullK π ν U D) :
    ∑ κ, π κ * ‖pj (fun b => ∃ u, ((D κ).sound u ∧ ∀ k, ¬ (D κ).valid u k) ∧ (U κ).M.occ u b) (𝒯 κ).comp.φ‖ ^ 2
      ≤ ν.bound (Fintype.card Y) := by
  rw [NumK.bound, le_div_iff₀' (mul_pos (sub_pos.2 h.ζ1) (by linarith [h.a1]))]
  exact key_mean_signed (fun κ => (h.ok κ).inst) π0 π1 h.n0 (fun κ => (h.ok κ).F1) h.entry (fun κ => (h.ok κ).none (h.no κ)) h.W
    h.hj h.hm h.hm' h.run rfl h.a1
end two

end QueryEngine
