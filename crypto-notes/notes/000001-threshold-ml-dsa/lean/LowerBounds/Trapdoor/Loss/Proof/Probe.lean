import LowerBounds.Trapdoor.Loss.Statement
import LowerBounds.Trapdoor.Proof.Parts
/-! # The proof for extractors that lose a factor -/
noncomputable section
namespace LowerBounds.Trapdoor
open Classical Function Common
open scoped ENNReal
variable {α : Type} {Γ : Scheme} {u : ℕ}

/-- The chance that `n` draws from `q` all miss `s`, and that one of them hits it. -/
def allMiss (q : PMF α) (n : ℕ) (s : α) : ℝ≥0∞ := ex (each n fun _ => q) fun g => if ∃ i, g i = s then 0 else 1
def someHit (q : PMF α) (n : ℕ) (s : α) : ℝ≥0∞ := ex (each n fun _ => q) fun g => if ∃ i, g i = s then 1 else 0
theorem allMiss_le_one (q : PMF α) (n : ℕ) (s : α) : allMiss q n s ≤ 1 := ex_le_one _ fun g => by split_ifs <;> simp
theorem someHit_le_one (q : PMF α) (n : ℕ) (s : α) : someHit q n s ≤ 1 := ex_le_one _ fun g => by split_ifs <;> simp
theorem someHit_le (q : PMF α) (n : ℕ) (s : α) : someHit q n s ≤ n * q s := by
  calc someHit q n s ≤ ex (each n fun _ => q) fun g => ∑ i, if g i = s then 1 else 0 := ex_mono _ fun g => by
        split_ifs with h
        · obtain ⟨i, hi⟩ := h
          exact le_trans (by simp [hi]) (Finset.single_le_sum (f := fun i => if g i = s then (1 : ℝ≥0∞) else 0)
            (fun _ _ => zero_le) (Finset.mem_univ i))
        · exact zero_le
    _ = ∑ _i : Fin n, q s := by
        rw [ex_sum]
        exact Finset.sum_congr rfl fun i _ =>
          (ex_each_at n (fun _ => q) i fun a => if a = s then 1 else 0).trans (apply_eq_ex q s).symm
    _ = n * q s := by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
theorem geom {p q : ℝ≥0∞} (h : p + q = 1) : ∀ n : ℕ, n * (p * q ^ n) + q ^ n ≤ 1
  | 0 => by simp
  | n + 1 => by
    have q1 : q ≤ 1 := h ▸ le_add_self
    have a : q ^ (n + 1) ≤ q ^ n := by rw [pow_succ]; exact mul_le_of_le_one_right' q1
    calc ((n + 1 : ℕ) : ℝ≥0∞) * (p * q ^ (n + 1)) + q ^ (n + 1)
        = n * (p * q ^ (n + 1)) + (p * q ^ (n + 1) + q * q ^ n) := by push_cast; ring
      _ ≤ n * (p * q ^ n) + (p * q ^ n + q * q ^ n) := by gcongr
      _ = n * (p * q ^ n) + q ^ n := by rw [← add_mul, h, one_mul]
      _ ≤ 1 := geom h n
/-- `n` misses and then a hit. -/
theorem miss_then_hit (q : PMF α) (n : ℕ) (s : α) : allMiss q n s * q s ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
  let m : α → ℝ≥0∞ := fun a => if a = s then 0 else 1
  have h : q s + ex q m = 1 := by
    rw [apply_eq_ex q s, ← ex_add]
    refine Eq.trans (congrArg _ (funext fun a => ?_)) (ex_const q 1)
    by_cases e : a = s <;> simp [m, e]
  have e : allMiss q n s = ex q m ^ n := by
    have := ex_each_prod n (fun _ => q) fun _ => m
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin] at this
    rw [← this, allMiss]
    congr 1; funext g
    split_ifs with hg
    · obtain ⟨i, hi⟩ := hg
      exact (Finset.prod_eq_zero (Finset.mem_univ i) (by simp [m, hi])).symm
    · exact (Finset.prod_eq_one fun i _ => if_neg fun a => hg ⟨i, a⟩).symm
  rw [e, ENNReal.le_inv_iff_mul_le]
  calc ex q m ^ n * q s * (n + 1) = n * (q s * ex q m ^ n) + q s * ex q m ^ n := by ring
    _ ≤ n * (q s * ex q m ^ n) + ex q m ^ n := add_le_add le_rfl (mul_le_of_le_one_left' (PMF.coe_le_one _ _))
    _ ≤ 1 := geom h n

namespace Merge
variable (S : Merge Γ u) (j : Fin u) (d : S.Decoder) (n : ℕ)
/-- The chance that the probing attacker goes on after the trial, and that it falls silent after a probe. -/
def goesOn (w : S.View) : Option ((Fin u → Γ.Sig) × S.Y) → ℝ≥0∞
  | some (σ, y) => allMiss (d w y) n (σ j)
  | none => 0
def stops (w : S.View) : Option ((Fin u → Γ.Sig) × S.Y) → ℝ≥0∞
  | some (σ, y) => someHit (d w y) n (σ j)
  | none => 0
/-- What the probing attacker does after the trial. -/
def probe (w : S.View) : Option ((Fin u → Γ.Sig) × S.Y) → Prog S.X S.A (Option S.Out)
  | some (σ, y) => .draw (each n fun _ => d w y) fun g =>
      if ∃ i, g i = σ j then .ret none else S.give w.2 (pub w.1) (some (σ, y))
  | none => .ret none
theorem probing_eq (w : S.View) : S.probing j d n w = .draw (S.trial w) (S.probe j d n w) :=
  congrArg (Prog.draw _) (funext fun t => by rcases t with _ | ⟨σ, y⟩ <;> rfl)
theorem honest_eq (w : S.View) : S.honest w = .draw (S.trial w) (S.give w.2 (pub w.1)) :=
  congrArg (Prog.draw _) (funext fun t => by rcases t with _ | ⟨σ, y⟩ <;> rfl)
theorem acceptFrom_draw (w : S.View) (q : PMF α) (k : α → Prog S.X S.A (Option S.Out)) (s : S.oracle.σ) :
    S.acceptFrom w (.draw q k) s = ex q fun a => S.acceptFrom w (k a) s := by
  have : S.acceptFrom w (.draw q k) s = (q.bind fun a => lawWith S.oracle.answer
      ((k a).bind (S.verify w.2 (pub w.1))) s).map Prod.fst True := rfl
  rw [this, PMF.map_bind, bind_apply_ex]; rfl
/-- In the real game, probing costs at most the chance of a hit. -/
theorem honest_le_probing : S.acceptE S.honest ≤
    S.acceptE (S.probing j d n) + ex S.real fun w => ex (S.trial w) (S.stops j d n w) := by
  rw [real_eq, ex_map, acceptE, acceptE, ← ex_add]
  refine ex_mono _ fun x => ?_
  rw [honest_eq, probing_eq, acceptFrom_draw, acceptFrom_draw, ← ex_add]
  refine ex_mono _ fun t => ?_
  rcases t with _ | ⟨σ, y⟩
  · exact le_self_add
  · rw [probe, acceptFrom_draw, stops, someHit, ← ex_add, ← ex_const (each n fun _ => d x.1 y) (S.acceptFrom _ _ _)]
    refine ex_mono _ fun g => ?_
    split_ifs
    · exact le_add_left (PMF.coe_le_one _ _)
    · exact le_self_add
theorem stops_le [Nonempty S.Y] (w : S.View) : ex (S.trial w) (S.stops j d n w) ≤ ex (each u (S.signs w)) fun σ =>
    ex (S.proveAll w σ) fun y => (σ j).elim 0 (someHit (d w y) n) := by
  rw [ex_trial]
  refine ex_mono _ fun σ => ?_
  unfold step proveAll
  rcases h : allSome σ with _ | s
  · simp only [ex_pure]; exact zero_le
  · simp only [ex_map]
    rw [allSome_get h j]; exact le_rfl
end Merge

namespace Extractor
variable {S : Merge Γ u} {j : Fin u} (E : Extractor S j)
theorem probing_le (d : S.Decoder) (n : ℕ) : E.extractE (S.probing j d n) ≤ E.extractE (fun _ => .ret none) +
    ex (keys Γ u) fun k => ex (E.first k) fun r => ex (S.trial (k, r.1.1)) fun t =>
      S.goesOn j d n (k, r.1.1) t * E.afterE k r.1.1 r.1.2 r.2 t := by
  rw [extractE, extractE, ← ex_add]
  refine ex_mono _ fun k => ?_
  rw [← ex_add]
  refine ex_mono _ fun r => ?_
  have D : ∀ {β : Type} (q : PMF β) (f : β → Prog S.X S.A (Option S.Out)),
      E.rest (.draw q f) r.1.2 = .draw q fun b => E.rest (f b) r.1.2 := fun _ _ => rfl
  rw [Merge.probing_eq, D, runs_draw, ex_bind, ← ex_const (S.trial (k, r.1.1)) (ex (runs _ (E.rest (.ret none) _) _) _),
    ← ex_add]
  refine ex_mono _ fun t => ?_
  rcases t with _ | ⟨σ, y⟩
  · exact le_self_add
  · rw [Merge.probe, D, runs_draw, ex_bind, Merge.goesOn, allMiss, mul_comm, ← ex_mul_left,
      ← ex_const (each n fun _ => d (k, r.1.1) y) (ex (runs _ (E.rest (.ret none) _) _) _), ← ex_add]
    refine ex_mono _ fun g => ?_
    split_ifs
    · exact le_self_add
    · rw [mul_one]; exact le_add_self
/-- Beside the probing attacker, an extractor with no trapdoor wins with chance `1 / (n + 1)` at most, apart from forgeries. -/
theorem open_le {draw : S.View → PMF E.St} (h : E.Open draw) (n : ℕ) :
    E.extractE (S.probing j (E.redraw draw) n) ≤ ((n : ℝ≥0∞) + 1)⁻¹ + (sufE E.quiet + sufE E.forger) := by
  have g1 : ∀ w t, S.goesOn j (E.redraw draw) n w t ≤ 1 := fun w t => by
    rcases t with _ | ⟨σ, y⟩
    exacts [zero_le_one, allMiss_le_one ..]
  have a : (ex E.planted fun p => ex (S.trial p.1) fun t =>
      S.goesOn j (E.redraw draw) n p.1 t * S.right j (E.decode p.2 p.1) t) ≤ ((n : ℝ≥0∞) + 1)⁻¹ := by
    rw [h, ex_bind]
    refine (ex_mono _ fun w => ?_).trans (ex_const _ _).le
    rw [ex_map]; dsimp only; rw [ex_comm]
    refine (ex_mono _ fun t => ?_).trans (ex_const _ _).le
    rw [ex_mul_left]
    rcases t with _ | ⟨σ, y⟩
    · simp [Merge.goesOn]
    · exact miss_then_hit (E.redraw draw w y) n (σ j)
  calc _ ≤ sufE E.quiet + (((n : ℝ≥0∞) + 1)⁻¹ + sufE E.forger) :=
        (E.probing_le _ n).trans (add_le_add E.silent_le ((E.weighted_le _ g1).trans (add_le_add a le_rfl)))
    _ = _ := by ring
end Extractor

theorem loss_claim : LossClaim (Γ := Γ) (u := u) := by
  intro S _ _ E draw n ρ δ δ' φ κ β ζ P hK hρ hn hκ hζ hsum
  let H : Fin u → S.View → Option Γ.Sig → S.Y → ℝ≥0∞ := fun i w o y => o.elim 0 (someHit ((E i).redraw (draw i) w y) n)
  have H1 : ∀ i w o y, H i w o y ≤ 1 := fun i w o y => by
    cases o; exacts [zero_le_one, someHit_le_one ..]
  refine count_hits S S.real H H1 κ _ β ζ (by linarith) hζ (short_le hK S.ex_real_keys) (fun w i y h => ?_) fun j => ?_
  · calc _ ≤ ex (S.signs w i) fun o => n * hitAt ((E i).redraw (draw i) w) o y := ex_mono _ fun o => by
          cases o; exacts [zero_le, someHit_le ..]
      _ ≤ n * ENNReal.ofReal (2 ^ (-κ)) := by rw [ex_mul_left]; exact mul_le_mul' le_rfl (ex_hitAt _ _ _ h)
      _ = _ := by
          rw [neg_sub, sub_eq_add_neg, Real.rpow_add two_pos, Real.rpow_logb two_pos (by norm_num) (by exact_mod_cast hn),
            ENNReal.ofReal_mul (Nat.cast_nonneg n), ENNReal.ofReal_natCast]
  · have a := toReal_le_add ((S.honest_le_probing j ((E j).redraw (draw j)) n).trans (add_le_add le_rfl
      (ex_mono _ fun w => S.stops_le j _ n w))) (S.acceptE_le_one _)
      (ex_le_one _ fun _ => ex_le_one _ fun _ => ex_le_one _ fun _ => H1 ..)
    rw [← S.accept_eq, ← S.accept_eq] at a
    have t1 := ne_top_of_le_ne_top ENNReal.one_ne_top (sufE_le_one (E j).quiet)
    have t2 := ne_top_of_le_ne_top ENNReal.one_ne_top (sufE_le_one (E j).forger)
    have t0 : ((n : ℝ≥0∞) + 1)⁻¹ ≠ ∞ := ENNReal.inv_ne_top.2 (by simp)
    have b := ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨t0, ENNReal.add_ne_top.2 ⟨t1, t2⟩⟩)
      ((E j).open_le (P.noTrapdoor j) n)
    rw [ENNReal.toReal_add t0 (ENNReal.add_ne_top.2 ⟨t1, t2⟩), ENNReal.toReal_add t1 t2, ← Extractor.extract_eq,
      ← suf_eq, ← suf_eq, ENNReal.toReal_inv, ENNReal.toReal_add (by simp) (by simp), ENNReal.toReal_natCast,
      ENNReal.toReal_one, ← one_div] at b
    have c : S.accept (S.probing j ((E j).redraw (draw j)) n) - δ' ≤ (1 / (n + 1) + 2 * φ) / ρ := by
      rw [le_div_iff₀ hρ, mul_comm]; linarith [P.extracts j, (P.strong j).1, (P.strong j).2]
    have := P.complete
    simp only [H]; linarith

theorem Extractor.Given.first {S : Merge Γ u} {j : Fin u} {E : Extractor S j} {fixed init} (h : E.Given fixed init)
    (k : Fin u → Γ.PK × Γ.SK) (F : (S.PP × E.St) × Log Γ → ℝ≥0∞) : ex (E.first k) F = ex (fixed (pub k)) fun pp =>
      ex (runs (k j).2 (init (pub k) (others k j) pp) []) fun r => F ((pp, r.1), r.2) := by
  have : E.start (pub k) (others k j) = .draw (fixed (pub k)) fun pp =>
      (init (pub k) (others k j) pp).bind fun st => .ret (pp, st) := h _ _
  rw [Extractor.first, this, runs_draw, ex_bind]
  congr 1; funext pp
  rw [runs_bind, ex_bind]; simp only [runs_ret, ex_pure]
theorem given_claim : GivenClaim (Γ := Γ) (u := u) := by
  intro S j E fixed init h
  ext x
  rw [apply_eq_ex E.planted, apply_eq_ex (E.view.bind _), ex_bind, E.ex_view, E.ex_planted]
  simp only [h.first, ex_map, Extractor.again]
  congr 1; funext k; congr 1; funext pp
  exact (ex_const _ _).symm
theorem fixed_claim : FixedClaim (Γ := Γ) (u := u) := by
  intro S E fixed init h j j'
  have v : ∀ j (F : S.View → ℝ≥0∞), ex (E j).view F = ex (keys Γ u) fun k => ex (fixed (pub k)) fun pp => F (k, pp) :=
    fun j F => by rw [Extractor.ex_view]; simp only [(h j).first, ex_const]
  have : (E j).view = (E j').view := by ext w; rw [apply_eq_ex, apply_eq_ex (E j').view, v, v]
  rw [this, statDist_self]

theorem mldsa65_loss_claim : Mldsa65LossClaim (u := u) := by
  intro H expandA full L S _ _ E draw δ δ' hL P hs
  have l : Real.logb 2 ((2 ^ 54 : ℕ) : ℝ) = 54 := by
    rw [Nat.cast_pow, Nat.cast_ofNat, Real.logb_pow, Real.logb_self_eq_one one_lt_two]; norm_num
  refine le_trans ?_ (loss_claim S E draw _ _ δ δ' _ 25590 0 (1 / 2 ^ 13) P (keys_65 H expandA full hL S) (by norm_num)
    (by norm_num) (by rw [l]; norm_num) (by norm_num) (by norm_num at hs ⊢; linarith))
  rw [mul_comm, l]
  refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg u)
  have t := entropy_term (min (1 / 2 ^ 13) (1 / 2))
  rw [minBits]; linarith

end LowerBounds.Trapdoor
