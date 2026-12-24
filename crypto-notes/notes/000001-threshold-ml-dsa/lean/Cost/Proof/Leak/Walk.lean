import Cost.Proof.Leak.Scalars
import Flurry.Proof.GridGame
/-! # The walk keeps to the grid -/
noncomputable section
set_option linter.unusedVariables false
set_option maxRecDepth 8000
set_option exponentiation.threshold 2000
namespace Cost.Leak
open Classical Common Flurry Finset Function
open Matrix Common.Negacyclic
open Cost.Short (rev hat unhat hatV unhatV ediv_near)
open ShortLived.Draw (norm2 spread spread_sq)
variable {n : ℕ}

theorem frac_eq (x : ℤ) : (x : ℝ) / 2 ^ 512 - _root_.round ((x : ℝ) / 2 ^ 512) = (frac x : ℝ) / 2 ^ 512 := by
  have e : _root_.round ((x : ℝ) / 2 ^ 512) = (x + 2 ^ 511) / 2 ^ 512 := by
    rw [round_eq, show (x : ℝ) / 2 ^ 512 + 1 / 2 = ((x + 2 ^ 511 : ℤ) : ℝ) / ((2 ^ 512 : ℕ) : ℝ) by push_cast; ring, Int.floor_div_natCast, Int.floor_intCast]
    rfl
  rw [e, frac, Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat, sub_div, mul_div_cancel_left₀ _ (by positivity)]
theorem fracPart_grid (g : Pair) : fracPart (gridPoint 512 g) = (fun i => (frac (g.1 i) : ℝ) / 2 ^ 512, fun i => (frac (g.2 i) : ℝ) / 2 ^ 512) :=
  Prod.ext (funext fun i => frac_eq (g.1 i)) (funext fun i => frac_eq (g.2 i))
theorem frac_abs_le (x : ℤ) : |frac x| ≤ 2 ^ 511 := by rw [frac, abs_le]; omega
theorem place_eq (i : Fin (n * 256)) : finProdFinEquiv (i.divNat, i.modNat) = i := finProdFinEquiv.apply_symm_apply i
theorem poly_place (x : Vec n ℤ) (i : Fin (n * 256)) : poly x i.divNat i.modNat = x i := congrArg x (place_eq i)
/-- A value for each root and part, read at each place. -/
def byRoot (β₁ β₂ : Fin 256 → ℝ) : Place → ℝ := Sum.elim (fun i => β₁ i.modNat) fun i => β₂ i.modNat
theorem stored_eq (s : Mem) : (stored s).ofLp = unhatP (Sum.elim (fun i => (s.1.1 i : ℝ) * ε) fun i => (s.2.1 i : ℝ) * ε) := funext fun
  | .inl i => congrArg (unhat · i.modNat) (funext fun j => div_eq_mul_one_div (poly s.1.1 i.divNat j : ℝ) (2 ^ 768))
  | .inr i => congrArg (unhat · i.modNat) (funext fun j => div_eq_mul_one_div (poly s.2.1 i.divNat j : ℝ) (2 ^ 768))
theorem hat_stored (s : Mem) : hatP (stored s).ofLp = Sum.elim (fun i => (s.1.1 i : ℝ) * ε) fun i => (s.2.1 i : ℝ) * ε := by rw [stored_eq, hatP_unhatP]
theorem unhatP_near {y y' : Place → ℝ} {B : ℝ} (h : ∀ i, |y' i - y i| ≤ B) (i : Place) : |unhatP y' i - unhatP y i| ≤ 32 * B := by
  rcases i with i | i
  exacts [unhat_near (fun j => h (.inl (finProdFinEquiv (i.divNat, j)))) _, unhat_near (fun j => h (.inr (finProdFinEquiv (i.divNat, j)))) _]
/-- The grid stores the program's vector, if that is right in the basis. -/
theorem keep_eq {large l xs b} {V : Copy} (h : ∀ i, |hatP (stored (replay large l xs)).ofLp i - hatP V.ofLp i| ≤ 2 ^ 194 * ε) :
    (grid large).keep l xs b V = stored (replay large l xs) := if_pos fun i => by
  have := unhatP_near h i
  rw [unhatP_hatP, unhatP_hatP] at this
  exact this.trans (by unfold ε; norm_num)
/-- What holds of one part after n hints. -/
def Sound (n : ℕ) {m : ℕ} (s : Part m) (β : Fin 256 → ℝ) : Prop := (∀ j, β (rev j) = β j) ∧ (∀ j, β j ≤ 1 / 16) ∧
  (∀ j, |(s.2 j : ℝ) * ε - β j| ≤ (n + 1) * (2 * ε)) ∧ ∀ i j, |(poly s.1 i j : ℝ) * ε| ≤ (n + 1) * 2 ^ 13
theorem opened_near {a d m : ℕ} {j g : Vec n ℤ} (hd : 0 < d) (ha : 36 * d ≤ a) (hm : 0 < m) (room : 25 * a ≤ 4096 * m * d) (hj : ∀ i, |j i| ≤ 2 ^ 13) :
    Sound 0 (opened a d m j g) (fun _ => d / a - 25 / (4096 * m)) ∧
    ∀ i, |((opened a d m j g).1 i : ℝ) * ε - hatV (fun k => (j k - (frac (g k) : ℝ) / 2 ^ 512) / (a / d)) i| ≤ 2 ^ 194 * ε := by
  have e := ε_pos
  have ap : 0 < a := by omega
  have d0 : (0 : ℝ) < d := by exact_mod_cast hd
  have a1 : (36 : ℝ) * d ≤ a := by exact_mod_cast ha
  have a0 : (0 : ℝ) < a := by linarith
  have m0 : (0 : ℝ) < m := by exact_mod_cast hm
  have r : (d : ℝ) / a ≤ 1 / 36 := by rw [div_le_iff₀ a0]; linarith
  have r0 : 0 ≤ (d : ℝ) / a := by positivity
  have one (i : Fin n) (k : Fin 256) : let X := hat (fun k => (poly j i k - (frac (poly g i k) : ℝ) / 2 ^ 512) / (a / d)) k
      |(poly (opened a d m j g).1 i k : ℝ) * ε - X| ≤ 2 ^ 19 * ε ∧ |X| ≤ 7300 := by
    intro X
    let z (k : Fin 256) : ℤ := poly j i k * 2 ^ 512 - frac (poly g i k)
    have zb (k) : |(z k : ℝ)| ≤ 8193 * 2 ^ 512 := by
      have : |z k| ≤ 8193 * 2 ^ 512 := by have := abs_le.1 (hj (finProdFinEquiv (i, k))); have := abs_le.1 (frac_abs_le (poly g i k)); rw [abs_le]; simp only [z, poly] at *; omega
      exact_mod_cast this
    have x : X = hat (fun k => (z k : ℝ) / 2 ^ 512) k * (d / a) := by
      simp only [X, hat, sum_mul, z]; refine sum_congr rfl fun t _ => ?_
      rw [Int.cast_sub, Int.cast_mul, Int.cast_pow, Int.cast_ofNat]; field_simp
    have hx : |hat (fun k => (z k : ℝ) / 2 ^ 512) k| ≤ 32 * 8193 := hat_le (fun t => by
      rw [abs_div, abs_of_pos (show (0 : ℝ) < 2 ^ 512 by positivity), div_le_iff₀ (by positivity)]; exact zb t) k
    have xb : |X| ≤ 7300 := by rw [x, abs_mul, abs_of_nonneg r0]; exact (mul_le_mul hx r r0 (by norm_num)).trans (by norm_num)
    have q := ediv_unit (forth z k * d) (a * 2 ^ 516 : ℕ) (by positivity)
    have t : ((forth z k * d : ℤ) : ℝ) / (((a * 2 ^ 516 : ℕ) : ℤ) : ℝ) * ε = forth z k / 2 ^ 516 * ε * (d / a) := by push_cast; ring
    have f : |(forth z k : ℝ) / 2 ^ 516 * ε * (d / a) - X| ≤ 2 ^ 18 * ε := by
      rw [x, ← sub_mul, abs_mul, abs_of_nonneg r0]
      exact (mul_le_mul (forth_near z zb k) r r0 (by positivity)).trans (by unfold ε; norm_num)
    rw [t] at q
    have y := near_trans q f
    have idle : clip (forth z k * d / (a * 2 ^ 516 : ℕ)) = forth z k * d / (a * 2 ^ 516 : ℕ) := by
      have u := le_of_near y xb
      rw [abs_mul, abs_of_pos e] at u
      have : |((forth z k * d / (a * 2 ^ 516 : ℕ) : ℤ) : ℝ)| ≤ 2 ^ 848 := le_of_mul_le_mul_right (u.trans (by unfold ε; norm_num)) e
      have : |forth z k * d / (a * 2 ^ 516 : ℕ)| ≤ 2 ^ 848 := by exact_mod_cast this
      rw [abs_le] at this
      rw [clip, min_eq_left this.2, max_eq_right this.1]
    have c₀ : poly (opened a d m j g).1 i k = clip (forth z k * d / (a * 2 ^ 516 : ℕ)) := by simp only [opened, poly, flat, divNat_pair, modNat_pair, z]
    rw [c₀, idle]
    exact ⟨y.trans (by linarith), xb⟩
  refine ⟨⟨fun _ => rfl, fun _ => ?_, fun _ => ?_, fun i k => (le_of_near (one i k).1 (one i k).2).trans (by unfold ε; norm_num)⟩, fun i => ?_⟩
  · have : (0 : ℝ) ≤ 25 / (4096 * m) := by positivity
    linarith
  · have q := ndiv_unit (2 ^ 768 * (4096 * m * d - 25 * a)) (4096 * m * a) (by positivity)
    have t : ((2 ^ 768 * (4096 * m * d - 25 * a) : ℕ) : ℝ) / ((4096 * m * a : ℕ) : ℝ) * ε = d / a - 25 / (4096 * m) := by
      rw [Nat.cast_mul, Nat.cast_sub room, Nat.cast_pow, Nat.cast_ofNat, mul_div_assoc, mul_right_comm, big_ε, one_mul]; push_cast; field_simp
    rw [t] at q
    exact q.trans (by push_cast; linarith)
  · have := (one i.divNat i.modNat).1
    rw [poly_place] at this
    exact this.trans (by linarith)
theorem table_wide : ∀ e ∈ Rows.table, 6401 ≤ norm2 e.y1 ∧ 6401 ≤ norm2 e.y2 := by decide +kernel
theorem noise_part {l : List ℕ} {k : ℕ} (h : 6401 ≤ norm2 l) (h' : norm2 l ≤ 6553600) (hk : 0 < k) (hk' : k ≤ 128) :
    k * (spread l ^ 2 - 4) = ((k * (4096 * norm2 l - 100) : ℕ) : ℝ) / 25 ∧ 2 ^ 20 ≤ ((k * (4096 * norm2 l - 100) : ℕ) : ℝ) / 25 ∧
      ((k * (4096 * norm2 l - 100) : ℕ) : ℝ) / 25 ≤ 2 ^ 38 := by
  have a : 25 * 2 ^ 20 ≤ k * (4096 * norm2 l - 100) := le_trans (by omega) (Nat.le_mul_of_pos_left _ hk)
  have b : k * (4096 * norm2 l - 100) ≤ 25 * 2 ^ 38 := (Nat.mul_le_mul hk' (show _ ≤ 4096 * 6553600 by omega)).trans (by norm_num)
  refine ⟨by rw [spread_sq, Nat.cast_mul, Nat.cast_sub (by omega)]; push_cast; ring, ?_, ?_⟩
  · rw [le_div_iff₀ (by norm_num)]; exact_mod_cast a.trans' (by norm_num)
  · rw [div_le_iff₀ (by norm_num)]; exact_mod_cast b.trans (by norm_num)
theorem Sound.fair {N w : ℕ} {s : Part n} {β c g} (h : Sound N s β) (hN : N < 2 ^ 64) (lo : 2 ^ 20 ≤ (w : ℝ) / 25) (hi : (w : ℝ) / 25 ≤ 2 ^ 38)
    (room : ∀ j, 1 / 2 ^ 26 ≤ β j - specAt c j / (w / 25)) (hg : ∀ i, |g i| ≤ 2 ^ 518) : Fair c w s g β := by
  have : (N : ℝ) + 1 ≤ 2 ^ 64 := by exact_mod_cast hN
  exact ⟨lo, hi, h.2.1, room, fun j => (h.2.2.1 j).trans (by nlinarith [ε_pos]), fun i j => (h.2.2.2 i j).trans (by linarith), hg⟩
theorem Sound.next {N : ℕ} {s : Part n} {β c w g} (h : Sound N s β) (hc : ∀ k, |c k| ≤ 1) (F : Fair c w s g β) :
    Sound (N + 1) (next c w s g) fun j => β j - specAt c j / (w / 25) := by
  refine ⟨fun j => by beta_reduce; rw [h.1, specAt, specAt, reAt_rev, imAt_rev, neg_sq], fun j => ?_, fun j => (F.spent hc j (h.2.2.1 j)).trans (by push_cast; linarith),
    fun i j => (F.next hc j i h.1).2.trans (by have := h.2.2.2 i j; push_cast; linarith)⟩
  have : 0 ≤ specAt c j / (w / 25) := div_nonneg (by unfold specAt; positivity) (by linarith [F.low])
  linarith [h.2.1 j]
theorem walkNear : WalkNear := fun large => by
  intro M Γ
  refine ⟨fun n s w => s = replay large w.drawn w.asked ∧ w.V = stored s ∧ ∃ β₁ β₂, w.b = diagM (byRoot β₁ β₂) ∧ Sound n s.1 β₁ ∧ Sound n s.2 β₂,
    fun j g hj _ => ?_, ?_⟩
  · have a₂ : M.a2 ^ 2 = ((left large).1 : ℝ) / (left large).2 := by cases large <;> norm_num [M, machine, Setting.machine, left]
    obtain ⟨g₁, n₁⟩ := opened_near (a := 625) (d := 1) (m := 50) (g := g.1) one_pos (by decide) (by decide) (by decide) hj.1
    obtain ⟨g₂, n₂⟩ := opened_near (a := (left large).1) (d := (left large).2) (m := 10) (g := g.2) (by cases large <;> decide) (by cases large <;> decide)
      (by decide) (by cases large <;> decide) hj.2
    refine ⟨rfl, keep_eq (b := M.first) fun i => ?_, _, _, matrix_ext fun y i => ?_, g₁, g₂⟩
    · rw [hat_stored]
      rcases i with i | i
      · refine le_of_eq_of_le (congrArg (fun f => |_ - hatV f i|) (funext fun k => ?_)) (n₁ i)
        simp only [Machine.copy, fracPart_grid, Sum.elim_inl, perBlock]; norm_num [M, machine, Setting.machine]
      · refine le_of_eq_of_le (congrArg (fun f => |((begun large j g).2.1 i : ℝ) * ε - hatV f i|) (funext fun k => ?_)) (n₂ i)
        simp only [Machine.copy, fracPart_grid, Sum.elim_inr, perBlock, a₂]
    · rw [hat_diagM, Bridged.first_eq, hat_block, a₂]
      have p₁ : M.π1 ^ 2 = 4096 / 25 * 50 := (spread_sq [1, 7]).trans (by norm_num [norm2])
      have p₂ : M.π2 ^ 2 = 4096 / 25 * 10 := (spread_sq [1, 3]).trans (by norm_num [norm2])
      rw [p₁, p₂, show M.a1 = 25 from rfl]
      rcases i with i | i <;> simp only [perBlock, byRoot, Sum.elim_inl, Sum.elim_inr, one_div_div] <;> norm_num
  · rintro n s w x g hn ⟨hs, hV, β₁, β₂, e, g₁, g₂⟩ ⟨-, hk, hc⟩ takes psd hg
    obtain ⟨v₁, l₁, h₁⟩ := noise_part (table_wide _ (Rows.entry_mem x.T)).1 (Rows.table_narrow _ (Rows.entry_mem x.T)).1 takes.1 hk
    obtain ⟨v₂, l₂, h₂⟩ := noise_part (table_wide _ (Rows.entry_mem x.T)).2 (Rows.table_narrow _ (Rows.entry_mem x.T)).2 takes.1 hk
    have u₁ (i) : M.noise x (.inl i) = ((x.k * (kept x.T).1 : ℕ) : ℝ) / 25 := v₁
    have u₂ (i) : M.noise x (.inr i) = ((x.k * (kept x.T).2 : ℕ) : ℝ) / 25 := v₂
    rw [e, less_diagM] at psd
    have F₁ : Fair x.c (x.k * (kept x.T).1) s.1 g.1 β₁ := g₁.fair (w := x.k * (kept x.T).1) hn l₁ h₁ (fun j => by
      simpa only [byRoot, rootOf, Sum.elim_inl, modNat_pair, u₁] using le_of_psd psd (.inl (finProdFinEquiv (0, j)))) hg.1
    have F₂ : Fair x.c (x.k * (kept x.T).2) s.2 g.2 β₂ := g₂.fair (w := x.k * (kept x.T).2) hn l₂ h₂ (fun j => by
      simpa only [byRoot, rootOf, Sum.elim_inr, modNat_pair, u₂] using le_of_psd psd (.inr (finProdFinEquiv (0, j)))) hg.2
    have ne (i) : byRoot β₁ β₂ i ≠ 0 := by
      rcases i with i | i
      exacts [(lt_of_lt_of_le (by positivity) (F₁.least _)).ne', (lt_of_lt_of_le (by positivity) (F₂.least _)).ne']
    have sym (i) : byRoot β₁ β₂ (flipP i) = byRoot β₁ β₂ i := by
      rcases i with i | i <;> simp only [byRoot, flipP, flip, Sum.map_inl, Sum.map_inr, Sum.elim_inl, Sum.elim_inr, modNat_pair, g₁.1, g₂.1]
    have pos (i) : 0 ≤ M.noise x i - specAt x.c (rootOf i) / byRoot β₁ β₂ i := by
      rcases i with i | i
      exacts [u₁ i ▸ le_trans (by norm_num) (F₁.spread _).1, u₂ i ▸ le_trans (by norm_num) (F₂.spread _).1]
    have c₁ (p : Fin 5) (j) : cellHat g (.inl (finProdFinEquiv (p, j))) = cellAt g.1 p j := Short.hatV_pair ..
    have c₂ (p : Fin 6) (j) : cellHat g (.inr (finProdFinEquiv (p, j))) = cellAt g.2 p j := Short.hatV_pair ..
    refine ⟨fun i => ?_, hs ▸ rfl, ?_, _, _, ?_, g₁.next hc F₁, g₂.next hc F₂⟩
    · rw [← unhatP_hatP (pointOf M x w g).ofLp]
      rcases i with i | i
      · refine le_of_eq_of_le (congrArg₂ (fun a f => |((centres x s g).1 a : ℝ) / 2 ^ 512 - unhat f i.modNat|) (place_eq i).symm (funext fun j => ?_))
          (F₁.centre hc i.divNat g₁.1 i.modNat)
        simp only [elt, hat_point g e ne sym pos, hV, hat_stored, pointAt, u₁, c₁, rootOf, byRoot, flipP, flip, Sum.map_inl, Sum.elim_inl, divNat_pair, modNat_pair, poly]
      · refine le_of_eq_of_le (congrArg₂ (fun a f => |((centres x s g).2 a : ℝ) / 2 ^ 512 - unhat f i.modNat|) (place_eq i).symm (funext fun j => ?_))
          (F₂.centre hc i.divNat g₂.1 i.modNat)
        simp only [elt, hat_point g e ne sym pos, hV, hat_stored, pointAt, u₂, c₂, rootOf, byRoot, flipP, flip, Sum.map_inr, Sum.elim_inr, divNat_pair, modNat_pair, poly]
    · have r : replay large (g :: w.drawn) (x :: w.asked) = after x s g := hs ▸ rfl
      refine (keep_eq (b := M.less x w.b) fun i => ?_).trans (congrArg stored r)
      rw [r, hat_stored, hat_next g e ne sym pos, hV, hat_stored]
      rcases i with i | i <;> obtain ⟨⟨p, j⟩, rfl⟩ := finProdFinEquiv.surjective i
      · simpa only [after, nextAt, u₁, c₁, rootOf, byRoot, flipP, flip, Sum.map_inl, Sum.elim_inl, divNat_pair, modNat_pair, poly] using (F₁.next hc j p g₁.1).1
      · simpa only [after, nextAt, u₂, c₂, rootOf, byRoot, flipP, flip, Sum.map_inr, Sum.elim_inr, divNat_pair, modNat_pair, poly] using (F₂.next hc j p g₂.1).1
    · change M.less x w.b = _
      rw [e, less_diagM]
      refine congrArg diagM (funext fun i => ?_)
      rcases i with i | i <;> simp only [byRoot, rootOf, Sum.elim_inl, Sum.elim_inr, u₁, u₂]
end Cost.Leak
