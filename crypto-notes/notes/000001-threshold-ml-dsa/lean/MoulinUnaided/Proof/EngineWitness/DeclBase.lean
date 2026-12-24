import Moulin.Proof.Engine.BaseCube
import Moulin.Proof.Engine.EndCountBuilt
import Moulin.Proof.Engine.EndCountRun
import MoulinUnaided.Proof.EngineWitness.Plan
open _root_.Common Common.Coin Moulin.Base Moulin.Engine
noncomputable section
namespace MoulinUnaided.Engine.Witness.Decl
open Classical Finset
open scoped ENNReal
open Moulin.Engine.End (cost price)
variable {G : Setup} {α β γ : Type}

theorem exp_mono {a b : ℝ≥0∞} (h : a ≤ b) (hb : b ≠ ⊤) :
    ENNReal.ofReal (Real.exp a.toReal) ≤ .ofReal (Real.exp b.toReal) :=
  ENNReal.ofReal_le_ofReal (Real.exp_le_exp.2 (ENNReal.toReal_mono hb h))
theorem mean_false_le (p : PartyProg G α) (g : α → ℝ≥0∞) : ∀ b, b ≠ ⊤ → cost price p ≤ b →
    mean (lawD false p) g ≤ .ofReal (Real.exp b.toReal) * mean (lawD true p) g := by
  simp only [lawD_eq]
  induction p with
  | ret a =>
    intro b _ _
    simp only [lawOf, mean_pure]
    exact le_mul_of_one_le_left' (ENNReal.one_le_ofReal.2 (Real.one_le_exp ENNReal.toReal_nonneg))
  | coin n k ih =>
    intro b hb h
    rw [lawOf, lawOf, mean_bind, mean_bind, ← mean_mul]
    exact mean_mono _ fun i _ => ih i b hb ((le_iSup (fun i => cost price (k i)) i).trans h)
  | ask x k ih =>
    intro b hb h
    cases x with
    | send m =>
      rw [lawOf, lawOf, mean_bind, mean_bind, ← mean_mul]
      exact mean_mono _ fun i _ => ih i b hb ((le_iSup (fun i => cost price (k i)) i).trans h)
    | draw l =>
      rw [End.cost_draw_ask] at h
      have h1 : price l ≠ ⊤ := ne_top_of_le_ne_top hb (le_self_add.trans h)
      have h2 : (⨆ z, cost price (k z)) ≠ ⊤ := ne_top_of_le_ne_top hb (le_add_self.trans h)
      rw [lawOf, lawOf, mean_bind, mean_bind]
      refine (mean_mono _ fun z _ => ih z _ h2 (le_iSup (fun z => cost price (k z)) z)).trans ?_
      refine (mean_le_of_le (End.built_near l h1) _).trans ?_
      rw [mean_mul, ← mul_assoc, ← ENNReal.ofReal_mul (Real.exp_pos _).le, ← Real.exp_add, ← ENNReal.toReal_add h1 h2]
      exact mul_le_mul_left (exp_mono h hb) _
theorem mean_le_fac {p : PartyProg G α} (h : cost price p ≤ End.total price) (g : α → ℝ≥0∞) :
    mean (lawD false p) g ≤ .ofReal (9 / 8) * mean (lawD true p) g := by
  refine (mean_false_le p g _ ENNReal.ofReal_ne_top (h.trans End.total_price)).trans (mul_le_mul_left ?_ _)
  rw [ENNReal.toReal_ofReal (by positivity)]
  refine ENNReal.ofReal_le_ofReal ?_
  have h1 : (2 : ℝ) ^ (-75.791 : ℝ) ≤ 2 ^ (-((4 : ℕ) : ℝ)) := Real.rpow_le_rpow_of_exponent_le one_le_two (by norm_num)
  rw [Real.rpow_neg two_pos.le (4 : ℕ), Real.rpow_natCast] at h1
  have h2 := Real.add_one_le_exp (-(2 : ℝ) ^ (-75.791 : ℝ))
  rw [Real.exp_neg, le_inv_comm₀ (by linarith) (Real.exp_pos _)] at h2
  exact h2.trans (by rw [inv_le_comm₀ (by linarith) (by norm_num)]; linarith)
abbrev sixOf (p : PartyProg G ℤ) : PartyProg G (Fin 2 → Fin 1 → O) := family fun _ => family fun _ => elt 1 p
theorem cost_six (κ : Moulin.Engine.Dist → ℝ≥0∞) (p : PartyProg G ℤ) : cost κ (sixOf p) ≤ 32768 * cost κ p :=
  (End.cost_family_le fun _ => End.cost_family_le fun _ => End.cost_elt 1 p).trans (le_of_eq (by
    simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, Nat.div_one, Nat.cast_ofNat]; ring))
theorem cost_taped (j : Party G) : cost price (taped j) ≤ End.total price :=
  le_trans (End.cost_bind_le (End.cost_drawn j) fun _ => End.cost_bind_le (cost_six _ _) fun _ =>
    End.cost_bind_le (End.cost_unif _).le fun _ =>
    End.cost_bind_le (End.cost_family_le fun _ => End.cost_elt_le (End.cost_draw _).le) fun _ =>
    End.cost_bind_le (End.cost_secrets j _) fun ⟨_, _⟩ => End.cost_bind_le (cost_six _ _) fun _ =>
    End.cost_bind_le (b2 := 0) (cost_six _ _) fun _ => (le_rfl : cost price (pure _ : PartyProg G _) ≤ 0)) (by
      simp only [End.total, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul, End.cost_draw, End.cost_cube, mul_zero,
        add_zero, zero_add, Nat.div_one, Nat.cast_ofNat]
      exact le_of_eq (by ring))
theorem mean_taped_le (j : Party G) (g : Tape G → ℝ≥0∞) :
    mean (lawD false (taped j)) g ≤ .ofReal (9 / 8) * mean (lawD true (taped j)) g := mean_le_fac (cost_taped j) g

variable (e : Bool) (j : Party G)
attribute [local irreducible] family elt secrets Coin.unif Moulin.Engine.interval draw below
theorem mean_taped (g : Tape G → ℝ≥0∞) : mean (lawD e (taped j)) g = mean (lawD e (drawn j)) fun x =>
    mean (lawD e (sixOf (G := G) (draw (.wide 13 28143753123)))) fun ga => mean (lawD (G := G) e (Coin.unif _)) fun u =>
    mean (lawD e (family fun _ => elt 1 (draw (G := G) (.wide 45 0)))) fun pm => mean (lawD e (secrets j (.wide 3 0))) fun m =>
    mean (lawD e (sixOf (G := G) (Moulin.Engine.interval (3 * 2 ^ 47)))) fun cu => mean (lawD e (sixOf (G := G) (draw (.wide 15 881438214802)))) fun gb =>
      g ⟨x, ga, u, pm, m.1, m.2, cu, gb, 0⟩ := by
  simp only [taped, lawD_bind, lawD_pure, mean_bind, mean_pure]
theorem mean_taped_x (g : FirstDraws G → ℝ≥0∞) : mean (lawD e (taped j)) (fun τ => g τ.x) = mean (lawD e (drawn j)) g := by
  simp only [mean_taped, mean_const]
abbrev cubes : PartyProg G (Fin 3 → Fin 8 → ℤ) := family fun _ => family fun _ => Moulin.Engine.interval (9 * 2 ^ 152)
abbrev yms : PartyProg G (Fin 3 → Fin 256 → ℤ) :=
  family fun i => family fun _ => draw (![.wide 21 182778553957199204, .wide 5 5778, .wide 6 0] i)
theorem mean_drawn_cu (g : FirstDraws G → (Fin 3 → Fin 8 → ℤ) → ℝ≥0∞) (hg : ∀ x cu gm, g { x with cu := cu, gm := gm } = g x) :
    mean (lawD e (drawn j)) (fun x => g x x.cu) = mean (lawD e (drawn j)) fun x => mean (lawD (G := G) e cubes) (g x) := by
  have h w e' nz e0 e1 ym cu gm lo : g ⟨w, e', nz, e0, e1, ym, cu, gm, lo⟩ = g ⟨w, e', nz, e0, e1, ym, 0, 0, lo⟩ :=
    hg ⟨w, e', nz, e0, e1, ym, 0, 0, lo⟩ cu gm
  simp only [drawn, lawD_bind, lawD_pure, mean_bind, mean_pure]
  iterate 5 refine mean_congr _ fun _ _ => ?_
  conv_lhs => enter [2, cu, 2, ga, 2, u, 2, lo]; rw [h]
  conv_rhs => enter [2, cu, 2, ga, 2, u, 2, lo]; rw [h]
  simp only [mean_const]
  exact mean_comm _ _ _
theorem mean_drawn_ym (g : FirstDraws G → (Fin 3 → Fin 256 → ℤ) → ℝ≥0∞) (hg : ∀ x ym, g { x with ym := ym } = g x) :
    mean (lawD e (drawn j)) (fun x => g x x.ym) = mean (lawD e (drawn j)) fun x => mean (lawD (G := G) e yms) (g x) := by
  have h w e' nz e0 e1 ym cu gm lo : g ⟨w, e', nz, e0, e1, ym, cu, gm, lo⟩ = g ⟨w, e', nz, e0, e1, 0, cu, gm, lo⟩ :=
    hg ⟨w, e', nz, e0, e1, 0, cu, gm, lo⟩ ym
  simp only [drawn, lawD_bind, lawD_pure, mean_bind, mean_pure]
  iterate 4 refine mean_congr _ fun _ _ => ?_
  conv_lhs => enter [2, ym, 2, cu, 2, ga, 2, u, 2, lo]; rw [h]
  conv_rhs => enter [2, ym, 2, cu, 2, ga, 2, u, 2, lo]; rw [h]
  rw [mean_const]
  iterate 3 rw [mean_comm]; refine mean_congr _ fun _ _ => ?_
  exact mean_comm _ _ _
theorem mean_taped_cubes (g : Tape G → (Fin 3 → Fin 8 → ℤ) → ℝ≥0∞)
    (hg : ∀ τ cu gm, g { τ with x.cu := cu, x.gm := gm } = g τ) :
    mean (lawD e (taped j)) (fun τ => g τ τ.x.cu) = mean (lawD e (taped j)) fun τ => mean (lawD (G := G) e cubes) (g τ) := by
  rw [mean_taped, mean_taped]
  refine (mean_drawn_cu e j (fun x y => mean _ fun ga => mean _ fun u => mean _ fun pm =>
    mean _ fun m : (Moulin.Engine.Part G → O) × (Relation G → O) => mean _ fun cu => mean _ fun gb =>
      g ⟨x, ga, u, pm, m.1, m.2, cu, gb, 0⟩ y) fun x cu gm => ?_).trans (mean_congr _ fun x _ => ?_)
  · funext y
    iterate 6 refine mean_congr _ fun _ _ => ?_
    exact congrFun (hg ⟨x, _, _, _, _, _, _, _, _⟩ cu gm) y
  · iterate 5 rw [mean_comm]; refine mean_congr _ fun _ _ => ?_
    exact mean_comm _ _ _
theorem mean_taped_cu (g : FirstDraws G → (Fin 2 → Fin 1 → O) → ℝ≥0∞) : mean (lawD e (taped j)) (fun τ => g τ.x τ.cu) =
    mean (lawD e (drawn j)) fun x => mean (lawD e (sixOf (G := G) (Moulin.Engine.interval (3 * 2 ^ 47)))) (g x) := by
  simp only [mean_taped, mean_const]
theorem mean_taped_masks (g : (Moulin.Engine.Part G → O) × (Relation G → O) → (Moulin.Engine.Part G → O) × (Relation G → O) → ℝ≥0∞) :
    mean (lawD e (taped j)) (fun τ => g (τ.x.w, τ.x.e) (τ.mw, τ.me)) =
      mean (lawD e (secrets j .small)) fun a => mean (lawD e (secrets j (.wide 3 0))) (g a) := by
  simp only [mean_taped, mean_const, drawn, lawD_bind, lawD_pure, mean_bind, mean_pure]
theorem mean_eval {ι : Type} [Fintype ι] (p : ι → PartyProg G β) (i : ι) (f : β → ℝ≥0∞) :
    mean (lawD e (family p)) (fun v => f (v i)) = mean (lawD e (p i)) f := by
  rw [lawD_eq, lawD_eq, ← lawOf_family_eval _ p i, mean_map]
theorem mean_part (l : Moulin.Engine.Dist) (x : Moulin.Engine.Part G) (hx : (∀ r, x ≠ .lk r) ∧ ∀ i n, x = .rk i n → i = j) (f : O → ℝ≥0∞) :
    mean (lawD e (secrets j l)) (fun r => f (r.1 x)) = mean (lawD e (elt x.stride (draw (G := G) l))) f := by
  unfold secrets
  simp only [lawD_bind, lawD_pure, mean_bind, mean_pure, mean_const]
  rw [mean_eval, if_pos]
  cases x with
  | lk r => exact (hx.1 r rfl).elim
  | rk i n => exact hx.2 i n rfl
  | _ => trivial
theorem mean_line (l : Moulin.Engine.Dist) (x : Relation G) (hx : (∀ r, x ≠ .ko r) ∧ (∀ c, x ≠ .cl c) ∧ ∀ i n, x = .ua i n → i = j)
    (f : O → ℝ≥0∞) :
    mean (lawD e (secrets j l)) (fun r => f (r.2 x)) = mean (lawD e (elt x.stride (draw (G := G) l))) f := by
  unfold secrets
  simp only [lawD_bind, lawD_pure, mean_bind, mean_pure, mean_const]
  rw [mean_eval, if_pos]
  cases x with
  | ko r => exact (hx.1 r rfl).elim
  | cl c => exact (hx.2.1 c rfl).elim
  | ua i n => exact hx.2.2 i n rfl
  | _ => trivial

def nano (n : ℝ) : ℝ≥0∞ := .ofReal (n / 10 ^ 9)
theorem nano_add {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) : nano a + nano b = nano (a + b) := by
  rw [nano, nano, nano, ← ENNReal.ofReal_add (by positivity) (by positivity), add_div]
theorem frac_eq (a : ℕ) {b : ℕ} (hb : 0 < b) : (a : ℝ≥0∞) / b = .ofReal (a / b) := by
  rw [ENNReal.ofReal_div_of_pos (by exact_mod_cast hb), ENNReal.ofReal_natCast, ENNReal.ofReal_natCast]
theorem count_le (k : ℕ) {x n : ℝ} (h : k * x ≤ n / 10 ^ 9) : k • ENNReal.ofReal x ≤ nano n := by
  rw [nsmul_eq_mul, ← ENNReal.ofReal_natCast, ← ENNReal.ofReal_mul (by positivity)]
  exact ENNReal.ofReal_le_ofReal h
def miss (P : Prop) : ℝ≥0∞ := if P then 0 else 1
theorem ite_miss {P : Prop} {_ : Decidable P} : (if P then 0 else 1) = miss P := by unfold miss; congr
theorem miss_of {P : Prop} (h : P) : miss P = 0 := if_pos h
theorem miss_not {P : Prop} (h : ¬ P) : miss P = 1 := if_neg h
theorem miss_le_one (P : Prop) : miss P ≤ 1 := by unfold miss; split_ifs <;> simp
theorem miss_mono {P P' : Prop} (h : P' → P) : miss P ≤ miss P' := by
  by_cases h' : P'
  · rw [miss_of (h h')]; exact zero_le
  · rw [miss_not h']; exact miss_le_one _
theorem miss_and (P P' : Prop) : miss (P ∧ P') ≤ miss P + miss P' := by
  by_cases h : P
  · exact (miss_mono fun h' => ⟨h, h'⟩).trans le_add_self
  · rw [miss_not h]; exact (miss_le_one _).trans le_self_add
theorem mean_union {ι : Type} (s : Finset ι) (p : PMF α) (T : ι → α → Prop) {P : α → Prop}
    (h : ∀ a ∈ p.support, (∀ i ∈ s, T i a) → P a) :
    mean p (fun a => miss (P a)) ≤ ∑ i ∈ s, mean p fun a => miss (T i a) := by
  rw [← mean_sum]
  refine mean_mono _ fun a ha => ?_
  by_cases h' : ∀ i ∈ s, T i a
  · rw [miss_of (h a ha h')]; exact zero_le
  · obtain ⟨i, hi⟩ := not_forall.1 h'
    obtain ⟨hs, hi⟩ := Classical.not_imp.1 hi
    exact ((miss_le_one _).trans (miss_not hi).ge).trans
      (single_le_sum (f := fun i => miss (T i a)) (fun _ _ => zero_le) hs)
theorem mean_cube_out {Λ ε : ℕ} (hΛ : 0 < Λ) (hε : ε ≤ Λ) {s : ℤ} (hs : s.natAbs ≤ ε) :
    mean (lawD e (Moulin.Engine.interval (G := G) Λ)) (fun y => miss (Moulin.Engine.Inner Λ ε (y + s))) ≤ (ε : ℝ≥0∞) / Λ := by
  unfold miss
  have h0 : (Λ : ℝ≥0∞) ≠ 0 := by exact_mod_cast hΛ.ne'
  have h := mean_add (lawD e (Moulin.Engine.interval (G := G) Λ)) (fun y => if Moulin.Engine.Inner Λ ε (y + s) then 1 else 0)
    fun y => if Moulin.Engine.Inner Λ ε (y + s) then 0 else 1
  rw [mean_congr _ (g' := fun _ => 1) fun y _ => by split_ifs <;> simp, mean_const, mean_cube_inner hε hs] at h
  refine (ENNReal.add_le_add_iff_left (a := ((Λ - ε : ℕ) : ℝ≥0∞) / Λ) (ENNReal.div_ne_top (by simp) h0)).1 (h.symm.le.trans ?_)
  rw [← ENNReal.add_div, ← Nat.cast_add, Nat.sub_add_cancel hε, ENNReal.div_self h0 (by simp)]
theorem mean_co (p : PartyProg G ℤ) {d n : ℕ} (hn : n < 16384 / d) (hd : 0 < d) (f : ℤ → ℝ≥0∞) :
    mean (lawD e (elt d p)) (fun y => f (co y (d * n))) = mean (lawD e p) f := by
  rw [lawD_eq, lawOf_elt_family, mean_map, ← lawD_eq, ← mean_eval e (fun _ : Fin (16384 / d) => p) ⟨n, hn⟩]
  refine mean_congr _ fun v _ => ?_
  rw [co_poly, Nat.mul_div_cancel_left _ hd, if_pos ⟨dvd_mul_right _ _, hn⟩, nth, dif_pos hn]
end MoulinUnaided.Engine.Witness.Decl
