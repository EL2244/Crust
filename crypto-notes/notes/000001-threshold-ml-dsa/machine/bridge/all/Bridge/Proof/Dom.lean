import Bridge.Statement
import Bridge.Played
/-! A program of Common beside a program of machine/ that wins whenever the first does. -/
namespace Bridge
open Threshold Skel
variable {Q A α β γ : Type}

/-- The program returns true on each path, and each draw has mass 1. -/
def Wins : Prog Q A Bool → Prop
  | .ret b => b = true
  | .ask _ k => ∀ y, Wins (k y)
  | .coin d k => d.mass = 1 ∧ ∀ b, Wins (k b)
inductive Dom : Common.Prog Q (fun _ => A) Prop → Prog Q A Bool → Prop
  | ret {a : Prop} {b : Bool} : (a → b = true) → Dom (.ret a) (.ret b)
  | ask {x k k'} : (∀ y, Dom (k y) (k' y)) → Dom (.ask x k) (.ask x k')
  | both {β : Type} {p : PMF β} {d : Skel.Dist β} {k k'} : p.map some = pmf d → (∀ b, Dom (k b) (k' b)) → Dom (.draw p k) (.coin d k')
  | lifted {β : Type} {d : Skel.Dist β} {k k'} : d.mass = 1 → (∀ b, Dom (k (some b)) (k' b)) → Dom (.draw (pmf d) k) (.coin d k')
  | left {β : Type} {p : PMF β} {k T} : (∀ b, Dom (k b) T) → Dom (.draw p k) T
  | sure {p T} : Wins T → Dom p T
  | lost {p T} : Common.Leaves (fun a : Prop => ¬ a) p → Dom p T
/-- Two programs of one shape, with draws of mass 1, whose results are related. -/
inductive Par (R : α → β → Prop) : Prog Q A α → Prog Q A β → Prop
  | ret {a b} : R a b → Par R (.ret a) (.ret b)
  | ask {x k k'} : (∀ y, Par R (k y) (k' y)) → Par R (.ask x k) (.ask x k')
  | coin {γ : Type} {d : Skel.Dist γ} {k k'} : d.mass = 1 → (∀ b, Par R (k b) (k' b)) → Par R (.coin d k) (.coin d k')

theorem pmf_of_map {p : PMF β} {d : Skel.Dist β} (h : p.map some = pmf d) (b : β) : p b = weight d (some b) := by
  rw [← show (p.map some) (some b) = weight d (some b) from congrFun (congrArg DFunLike.coe h) _, PMF.map_apply, tsum_eq_single b] <;>
    simp +contextual [eq_comm]
theorem mass_of_pmf {p : PMF β} {d : Skel.Dist β} (h : p.map some = pmf d) : d.mass = 1 := by
  have e : weight d none = 0 := by
    rw [← show (p.map some) none = weight d none from congrFun (congrArg DFunLike.coe h) _, PMF.map_apply]; simp
  rw [weight, ENNReal.ofReal_eq_zero, sub_nonpos] at e
  exact le_antisymm d.mass_le_one (by exact_mod_cast e)

section
variable {σ τ : Type} (h : Q → σ → PMF (A × σ)) (st : Step τ Q A)
/-- The chance of a true result in Common, and in machine/. -/
noncomputable def left (p : Common.Prog Q (fun _ => A) Prop) (s : σ) : ENNReal := (Common.lawWith h p s).map Prod.fst True
noncomputable def right (T : Prog Q A Bool) (t : τ) : ENNReal := .ofReal ((T.run st t).Pr (·.1))

open Classical in
theorem left_ret (a : Prop) (s : σ) : left h (.ret a) s = if a then 1 else 0 := by
  simp [left, Common.lawWith, PMF.pure_map]
theorem left_draw (p : PMF β) (k) (s : σ) : left h (.draw p k) s = ∑' b, p b * left h (k b) s := by
  simp only [left, Common.lawWith, PMF.map_bind, PMF.bind_apply]
theorem left_ask (x k) (s : σ) : left h (.ask x k) s = ∑' r, h x s r * left h (k r.1) r.2 := by
  simp only [left, Common.lawWith, PMF.map_bind, PMF.bind_apply]
theorem left_le (p) (s : σ) : left h p s ≤ 1 := PMF.coe_le_one ..
theorem pr_nonneg (T : Prog Q A Bool) (t : τ) : 0 ≤ (T.run st t).Pr (·.1) := Dist.E_nonneg _ fun _ => ind_nonneg _
theorem right_ret (b : Bool) (t : τ) : right st (.ret b) t = if b then 1 else 0 := by
  cases b <;> simp [right, Prog.run, Dist.Pr]
theorem right_coin (d : Skel.Dist β) (k) (t : τ) : right st (.coin d k) t = ∑' b, weight d (some b) * right st (k b) t := by
  simp only [right]
  rw [tsum_weight d fun b => pr_nonneg st (k b) t, Prog.run, Dist.Pr, Dist.E_bind]; rfl
theorem weight_one {d : Skel.Dist β} (m : d.mass = 1) : ∑' b, weight d (some b) = 1 := by
  simpa [show d.E (fun _ => 1) = 1 from m] using tsum_weight d (f := fun _ => 1) fun _ => zero_le_one

/-- Both hosts draw an answer from one distribution, and their states stay related by e. -/
def Alike (e : τ → σ) : Prop := ∀ x t, ∃ (μ : PMF A) (next : A → τ),
  (∀ F : A × σ → ENNReal, ∑' r, h x (e t) r * F r = ∑' y, μ y * F (y, e (next y))) ∧
  ∀ G : A × τ → ℚ, (∀ r, 0 ≤ G r) → ENNReal.ofReal ((st t x).E G) = ∑' y, μ y * .ofReal (G (y, next y))

variable {h st} {e : τ → σ} (al : Alike h st e)
include al
theorem both_ask (x : Q) (t : τ) : ∃ (μ : PMF A) (next : A → τ), (∀ k, left h (.ask x k) (e t) = ∑' y, μ y * left h (k y) (e (next y))) ∧
    ∀ k, right st (.ask x k) t = ∑' y, μ y * right st (k y) (next y) := by
  obtain ⟨μ, next, a, b⟩ := al x t
  refine ⟨μ, next, fun k => by rw [left_ask, a], fun k => ?_⟩
  simp only [right]
  rw [← b (fun r => ((k r.1).run st r.2).Pr (·.1)) fun r => pr_nonneg st _ _, Prog.run, Dist.Pr, Dist.E_bind]; rfl
theorem Wins.right {T : Prog Q A Bool} (w : Wins T) (t : τ) : right st T t = 1 := by
  induction T generalizing t with
  | ret b => cases (w : b = true); simp [right_ret]
  | ask x k ih =>
    obtain ⟨μ, next, -, b⟩ := both_ask al x t
    simp [b, ih _ (w _)]
  | coin d k ih => simp [right_coin, ih _ (w.2 _), weight_one w.1]
omit al in
theorem left_lost {p} (l : Common.Leaves (fun a : Prop => ¬ a) p) (s : σ) : left h p s = 0 := by
  induction p generalizing s with
  | ret a => rw [left_ret, if_neg l]
  | draw p k ih => simp [left_draw, ih _ (l _)]
  | ask x k ih => simp [left_ask, ih _ (l _)]
theorem Dom.le' {p} {T : Prog Q A Bool} (d : Dom p T) (t : τ) : Bridge.left h p (e t) ≤ right st T t := by
  induction d generalizing t with
  | ret i => rw [left_ret, right_ret]; split <;> simp_all
  | @ask x k k' _ ih =>
    obtain ⟨μ, next, a, b⟩ := both_ask al x t
    rw [a, b]; exact ENNReal.tsum_le_tsum fun y => by gcongr; exact ih ..
  | both m _ ih => rw [left_draw, right_coin]; exact ENNReal.tsum_le_tsum fun y => by rw [pmf_of_map m]; gcongr; exact ih ..
  | @lifted _ d _ _ m _ ih =>
    rw [left_draw, right_coin, tsum_option, show pmf d none = 0 by simp [pmf, DFunLike.coe, weight, m], zero_mul, zero_add]
    exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right (ih ..) _
  | @left _ p _ T _ ih =>
    rw [left_draw, ← one_mul (right st T t), ← p.tsum_coe, ← ENNReal.tsum_mul_right]
    exact ENNReal.tsum_le_tsum fun y => mul_le_mul_right (ih ..) _
  | sure w => rw [w.right al]; exact left_le ..
  | lost l => rw [left_lost l]; exact bot_le
theorem left_up (T : Prog Q A Bool) (t : τ) : left h ((· = some true) <$> up T) (e t) = right st T t := by
  induction T generalizing t with
  | ret b => exact (left_ret ..).trans (by cases b <;> simp [right_ret])
  | ask x k ih =>
    obtain ⟨μ, next, a, b⟩ := both_ask al x t
    exact (a _).trans ((tsum_congr fun y => congrArg _ (ih ..)).trans (b k).symm)
  | coin d k ih =>
    rw [up]
    refine (left_draw ..).trans ?_
    rw [tsum_option, right_coin]
    exact (congrArg (· + _) (mul_eq_zero_of_right _ ((left_ret ..).trans (if_neg nofun)))).trans
      ((zero_add _).trans (tsum_congr fun y => congrArg _ (ih ..)))
end

theorem tsum_pure (a : α) (F : α → ENNReal) : ∑' x, PMF.pure a x * F x = F a := by
  rw [tsum_eq_single a] <;> simp +contextual
theorem tsum_map (p : PMF α) (f : α → β) (F : β → ENNReal) : ∑' y, p.map f y * F y = ∑' x, p x * F (f x) := by
  simp only [PMF.map, PMF.bind_apply, ← ENNReal.tsum_mul_right, mul_assoc]
  rw [ENNReal.tsum_comm]
  simp only [ENNReal.tsum_mul_left, Function.comp, tsum_pure]

theorem alike_fixed (O : Q → A) : Alike (Common.Env.fixed (R := fun _ => A) O).answer (fixed O) (id : Unit → Unit) := fun x t =>
  ⟨.pure (O x), fun _ => (), fun F => by rw [tsum_pure]; exact tsum_pure .., fun G _ => by rw [tsum_pure, fixed, Dist.E_pure]⟩
theorem weight_unif (y : E2E.Y) : weight (Dist.unif (MM.univ E2E.Y)) (some y) = Common.unif E2E.Y y := by
  have n : (MM.univ E2E.Y).length = Fintype.card E2E.Y := by
    rw [← List.toFinset_card_of_nodup MM.nodup_univ]
    exact congrArg Finset.card (Finset.eq_univ_of_forall fun a => List.mem_toFinset.2 (MM.mem_univ a))
  have one {l : List E2E.Y} (h : l.Nodup) (m : y ∈ l) : lsum l (fun x => ind (@decide (x = y) (Classical.propDecidable _))) = 1 := by
    induction l with
    | nil => cases m
    | cons a l ih =>
      rw [List.nodup_cons] at h
      by_cases c : a = y
      · rw [lsum_cons, lsum_congr (g := fun _ => 0) fun x hx => by simp [show x ≠ y from fun e => h.1 (c ▸ e ▸ hx)], lsum_zero]; simp [c]
      · rw [lsum_cons, ih h.2 ((List.mem_cons.1 m).resolve_left (Ne.symm c))]; simp [c]
  rw [weight, Dist.Pr, Dist.E_unif, one MM.nodup_univ (MM.mem_univ y), n, PMF.uniformOfFintype_apply, mul_one, Rat.cast_inv, Rat.cast_natCast,
    ENNReal.ofReal_inv_of_pos (Nat.cast_pos.2 Fintype.card_pos), ENNReal.ofReal_natCast]
theorem alike_rom : Alike rom.answer (lazy (MM.univ E2E.Y)) (look : Table XQ E2E.Y → XQ → Option E2E.Y) := fun x t => by
  cases e : look t x with
  | some y => exact ⟨.pure y, fun _ => t, fun F => by simp only [rom, Common.Env.random, e]; exact (tsum_pure ..).trans (tsum_pure y fun y => F (y, look t)).symm,
      fun G _ => by rw [tsum_pure, E_lazy_some e]⟩
  | none =>
    refine ⟨Common.unif _, fun y => (x, y) :: t, fun F => ?_, fun G g => ?_⟩
    · simp only [rom, Common.Env.random, e]
      refine (tsum_map ..).trans (tsum_congr fun y => congrArg (fun u => _ * F (y, u)) (funext fun z => ?_))
      by_cases c : z = x
      · subst c; simp [look]
      · simp [look, c, Ne.symm c]
    · rw [E_lazy_none e, ← tsum_weight _ fun y => g _]; simp only [weight_unif]

theorem pr_left {E : Common.Env Q fun _ => A} {s : E.σ} (h : E.start = .pure s) (p) : E.Pr p = (left E.answer p s).toReal := by
  rw [Common.Env.Pr, Common.Env.law, h, PMF.pure_bind, left]
theorem Dom.le {p} {T : Orc Bool} (h : Dom p T) : rom.Pr p ≤ (((T.run (lazy (MM.univ E2E.Y)) []).Pr (·.1) : ℚ) : ℝ) := by
  rw [pr_left (s := look ([] : Table XQ E2E.Y)) rfl]
  exact ENNReal.toReal_le_of_le_ofReal (Rat.cast_nonneg.2 (pr_nonneg ..)) (h.le' alike_rom [])
theorem Par.dom {R : α → β → Prop} {T : Prog Q A α} {T' : Prog Q A β} (h : Par R T T') {f f'}
    (hf : ∀ a b, R a b → Dom (f (some a)) (f' b)) : Dom ((up T).bind f) (T'.bind f') := by
  induction h with
  | ret r => exact hf _ _ r
  | ask _ ih => exact .ask ih
  | coin m _ ih => rw [up, Common.Prog.bind, Prog.bind]; exact .lifted m ih
theorem sameChances : SameChances where
  random T := by
    rw [pr_left (s := look ([] : Table XQ E2E.Y)) rfl, left_up alike_rom, right, ENNReal.toReal_ofReal (Rat.cast_nonneg.2 (pr_nonneg ..))]
  fixed O T := by
    rw [pr_left (s := ()) rfl]
    exact (ENNReal.toReal_ofReal (Rat.cast_nonneg.2 (pr_nonneg ..))).symm.trans (congrArg _ (left_up (alike_fixed O) T ()).symm)

end Bridge
