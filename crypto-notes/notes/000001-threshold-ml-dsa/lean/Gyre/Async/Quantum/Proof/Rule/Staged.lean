import Gyre.Async.Proof.Keys.ReduceRest
import Gyre.Async.Quantum.Proof.Rule.LuckBase
import Gyre.Async.Quantum.Proof.Rule.Plan
open Gyre.Async.Game Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Coupling Gyre.Async.Ahead Common.Ahead Classical
open Common (mean ind mean_le mean_mono mean_add mean_const mean_mul mean_congr mean_unif_prod ind_le_one)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

theorem mean_ne_top {α : Type} (p : PMF α) {f : α → ℝ≥0∞} (h : ∀ a, f a ≤ 1) : mean p f ≠ ⊤ :=
  ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun a _ => h a)
theorem luck_nonneg (p : Game.Setup L) (a x e) : 0 ≤ luck p a x e := by
  simp only [luck, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil]
  positivity
theorem near_mono {a a' b b' x e : ℝ} (ha : a' ≤ a) (hb : b ≤ b') (h : Near a b x e) : Near a' b' x e :=
  (Real.sqrt_le_sqrt ha).trans (chains.2.2.1 a b b' x x e e (by linarith) le_rfl h)

theorem staged (hc : Core L) (hm : Masked L) (hr : Room L) (hl : Lucky L) : Staged L := fun E H a b x e hE hn hR => by
  obtain ⟨C, I₀, hI⟩ := hr E H a b
  obtain ⟨S₀, M₀, hL⟩ := hl E H a b x e hE hn hR
  refine ⟨{ I₀ with S := I₀.S ∪ S₀, M := I₀.M ∪ M₀ }, fun I hH hS hM h3 h4 h5 h6 h7 σ' G s' X Y side => ?_⟩
  have room := hI I hH (Finset.subset_union_left.trans hS) (Finset.subset_union_left.trans hM) h3 h4 h5 h6 h7
  have lk := hL I hH (Finset.subset_union_right.trans hS) (Finset.subset_union_right.trans hM)
  have near := hm E I C a b _ _ X hE hn room (hR (1 / 2 ^ 256) (by positivity)).2.2
  have drop (c : Foe L) : avgW (fun z : Wide I => worth (G z.1) (fun f g => ind (Y z.1 f g)) c s') =
      avg fun ω => worth (G ω) (fun f g => ind (Y ω f g)) c s' := by
    simp only [avgW, avg, mean_unif_prod (α := Ω I), mean_const]
  have low := worth_le_of_pure (Common.unif (Wide I)) (maskH E) (fun z f σ => ind (X z.1 f σ ∧ (E.c z.1).NoLuck σ))
    (fun z => G z.1) (fun z f g => ind (Y z.1 f g)) (fun _ _ _ => ind_le_one _) (fun _ _ _ => ind_le_one _) .init s' a 0
    fun c hc' => by
      rw [add_zero]
      exact (hc E I c σ' G s' X Y hE hc'.plain (room.own c hc') side).trans_eq (drop c).symm
  rw [add_zero] at low
  have one {σ : Type} {W : Type} (ν : PMF W) (h : W → (x : Call₂ (V L)) → σ → x.Reply × σ) (Z : W → Forgery → σ → Prop) (s) :
      mean ν (fun ω => worth (h ω) (fun f t => ind (Z ω f t)) a s) ≠ ⊤ :=
    mean_ne_top _ fun _ => worth_le_one (fun _ _ => ind_le_one _) _ _
  refine near_mono ?_ (ENNReal.toReal_mono (one _ _ _ _) (low.trans_eq (drop a))) near
  rw [sub_le_iff_le_add, ← ENNReal.toReal_ofReal (luck_nonneg E.p b x e),
    ← ENNReal.toReal_add (one _ _ _ _) ENNReal.ofReal_ne_top]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨one _ _ _ _, ENNReal.ofReal_ne_top⟩) (le_trans ?_ (add_le_add le_rfl lk))
  rw [← mean_add]
  refine mean_mono _ fun ω _ => ?_
  rw [← worth_add]
  refine worth_mono (J := fun _ => True) (fun _ _ _ => trivial) (fun f σ _ => le_trans (ind_mono fun k => ?_)
    (ind_or_le ..)) a _ trivial
  exact (Classical.em _).imp (fun n => ⟨k, n⟩) id

theorem near_mean {α : Type} (p : PMF α) (X Y : α → ℝ≥0∞) (B : α → Prop) (hX : ∀ u, X u ≤ 1) (hY : ∀ u, Y u ≤ 1)
    {c x e : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (he : 0 ≤ e) (h : ∀ u, ¬ B u → Near ((X u).toReal - c) (Y u).toReal x e) :
    Near ((mean p X).toReal - (mean p fun u => ind (B u)).toReal - c) (mean p Y).toReal x e := by
  have fB := mean_ne_top p fun u => ind_le_one (B u)
  have fY := mean_ne_top p hY
  have key (t : ℝ) (ht : 0 < t) : (mean p X).toReal - (mean p fun u => ind (B u)).toReal - c ≤
      (mean p Y).toReal + e + x ^ 2 + x * (t + ((mean p Y).toReal + e) / t) := by
    have h1 : 0 ≤ c + (e + x ^ 2 + x * (t + e / t)) := by positivity
    have h2 : 0 ≤ 1 + x / t := by positivity
    have step : mean p X ≤ (mean p fun u => ind (B u)) + (.ofReal (c + (e + x ^ 2 + x * (t + e / t))) +
        .ofReal (1 + x / t) * mean p Y) := by
      rw [← mean_mul, ← mean_const p (.ofReal (c + _)), ← mean_add, ← mean_add]
      refine mean_mono _ fun u _ => ?_
      by_cases hB : B u
      · exact (hX u).trans (le_add_right (by simp [ind, hB]))
      have fx := ne_top_of_le_ne_top ENNReal.one_ne_top (hX u)
      have fy := ne_top_of_le_ne_top ENNReal.one_ne_top (hY u)
      refine le_add_left ?_
      rw [← ENNReal.ofReal_toReal fx, ← ENNReal.ofReal_toReal fy, ← ENNReal.ofReal_mul h2,
        ← ENNReal.ofReal_add h1 (by positivity)]
      refine ENNReal.ofReal_le_ofReal ?_
      have y0 : 0 ≤ (Y u).toReal + e := by positivity
      have sq : (X u).toReal - c ≤ (√((Y u).toReal + e) + x) ^ 2 := (le_total 0 _).elim
        (fun k => chains.2.2.2 _ _ _ _ k (h u hB)) fun k => k.trans (sq_nonneg _)
      have s2 := Real.sq_sqrt y0
      have am : 2 * √((Y u).toReal + e) ≤ t + ((Y u).toReal + e) / t := by
        rw [← sub_nonneg, show t + ((Y u).toReal + e) / t - 2 * √((Y u).toReal + e) =
          (t - √((Y u).toReal + e)) ^ 2 / t by field_simp; nlinarith]
        positivity
      have e1 : x * (t + ((Y u).toReal + e) / t) = x * (t + e / t) + x / t * (Y u).toReal := by ring
      nlinarith [mul_le_mul_of_nonneg_left am hx]
    have := ENNReal.toReal_mono (by finiteness) step
    rw [ENNReal.toReal_add fB (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_mul,
      ENNReal.toReal_ofReal h1, ENNReal.toReal_ofReal h2] at this
    have e1 : x * (t + ((mean p Y).toReal + e) / t) = x * (t + e / t) + x / t * (mean p Y).toReal := by ring
    nlinarith
  have m0 : 0 ≤ (mean p Y).toReal + e := by positivity
  refine Real.sqrt_le_iff.2 ⟨by positivity, ?_⟩
  rcases m0.eq_or_lt with z | z
  · rw [← z, Real.sqrt_zero, zero_add]
    refine le_of_forall_pos_le_add fun δ hδ => (key (δ / (x + 1)) (by positivity)).trans ?_
    rw [← z, zero_div, add_zero, zero_add, mul_div_assoc', add_le_add_iff_left, div_le_iff₀ (by positivity)]
    nlinarith
  · refine (key _ (Real.sqrt_pos.2 z)).trans (le_of_eq ?_)
    rw [Real.div_sqrt, add_sq, Real.sq_sqrt m0]
    ring

theorem over_near (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (𝒜 : Adv L) (hp : p.Ok)
    (last : Last L) (𝒮 : Game.Inputs L → User) (test : Test) {c x e : ℝ} (hc : 0 ≤ c) (hx : 0 ≤ x) (he : 0 ≤ e)
    (h : ∀ E : Coupling.Env L, E.p = p → E.Fit → ∀ᶠ S in Filter.atTop,
      Near ((prob (runRest H E (𝒜 E.u) S last) fun _ => none).toReal - c)
        (prob (worldRest E.u (𝒮 S E.u) test) fun x => some (H x)).toReal x e) :
    ∀ᶠ S in Filter.atTop, Near (Coin.Pr (p.run H Ex S 𝒜 last) - unbound - c)
      (Circuit.PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (𝒮 S) test B)) x e := by
  have all : ∀ᶠ S in Filter.atTop, ∀ u : Com × (Omega → Game.Rho), ¬ Clash u.1 →
      Near ((prob (runRest H ⟨p, (u.1, u.2, Ex), hp.dims⟩ (𝒜 (u.1, u.2, Ex)) S last) fun _ => none).toReal - c)
        (prob (worldRest (u.1, u.2, Ex) (𝒮 S (u.1, u.2, Ex)) test) fun x => some (H x)).toReal x e := by
    refine Filter.eventually_all.2 fun u => ?_
    by_cases hB : Clash u.1
    · exact .of_forall fun _ h => absurd hB h
    exact (h ⟨p, (u.1, u.2, Ex), hp.dims⟩ rfl ⟨hp, binds_of hB⟩).mono fun _ h _ => h
  refine all.mono fun S hS => ?_
  have e1 : prob (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (𝒮 S) test B) (fun x => some (H x)) =
      mean (Common.unif (Com × (Omega → Game.Rho))) fun u =>
        prob (worldRest (u.1, u.2, Ex) (𝒮 S (u.1, u.2, Ex)) test) (fun x => some (H x)) := by
    rw [prob_unif, mean_unif_prod (α := Com)]
    exact mean_congr _ fun B _ => by rw [world_eq, prob_unif]
  have e2 : mean (Common.unif Com) (fun B => ind (Clash B)) =
      mean (Common.unif (Com × (Omega → Game.Rho))) fun u => ind (Clash u.1) := by
    simp only [mean_unif_prod (α := Com), mean_const]
  have := near_mean (Common.unif _) _ _ _ (fun _ => prob_le_one _ _) (fun _ => prob_le_one _ _) hc hx he hS
  rw [← e1, ← e2, ← unbound_eq, mean_unif_prod (α := Com)] at this
  rw [Pr_eq, run_eq (hD := hp.dims)]
  simp only [prob_unif]
  exact this
end Gyre.Async.Rule
