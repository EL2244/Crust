import Gyre.Async.Proof.Ordinary.All
import Gyre.Async.Quantum.Proof.Rule.CoreName
import Gyre.Async.Quantum.Proof.Rule.CoreSide
import Gyre.Async.Quantum.Proof.Rule.Hosts
import Gyre.Async.Quantum.Proof.Rule.Luck
import Gyre.Async.Quantum.Proof.Rule.MaskHost
import Gyre.Async.Quantum.Proof.Rule.MaskRoom
import Gyre.Async.Quantum.Proof.Rule.Staged
open Gyre.Async.Circuit Gyre.Async.Game Gyre.Async.Ordinary Common Common.Coin
set_option linter.unusedSectionVars false
noncomputable section
namespace Gyre.Async.Rule
open Gyre.Async.Arith Gyre.Async Gyre.Async.Base Gyre.Async.Game Gyre.Async.Digests Gyre.Async.Coupling Gyre.Async.Ahead Common.Ahead Classical
open Common (mean ind)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] [Fintype L]

theorem staged_holds : Staged L := staged core (masked named) room lucky
theorem engine_open (p : Game.Setup L) (H Ex) (𝒜 : Adv L) {q b : ℕ} {x e : ℝ → ℝ} {test : Test} (hp : p.Ok)
    (h𝒜 : Bounded 𝒜 q b) (hR : ∀ u, Rules (𝒜 u) x e) (ht : Allowed test) : ∀ᶠ S in Filter.atTop,
    Common.Near (Coin.Pr (p.real H Ex S 𝒜 test) - unbound - luck p b x e)
      (PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (p.sim H S 𝒜) test B))
      (x (1 / 2 ^ 256)) (e (1 / 2 ^ 256)) := by
  have pos := hR (0, 0, Ex) (1 / 2 ^ 256) (by positivity)
  refine over_near p H Ex 𝒜 hp _ (fun S => p.sim H S 𝒜) test (luck_nonneg ..) pos.1 pos.2.1 fun E e0 hE => ?_
  subst e0
  obtain ⟨I₀, hI⟩ := staged_holds E H (𝒜 E.u) b x e hE (h𝒜 E.u).2 (hR E.u)
  obtain ⟨T₀, K₀, C₀, hs⟩ := prob_sim H E 𝒜 ht
  filter_upwards [Filter.eventually_ge_atTop I₀.inputs] with S hS
  let I : Idx L := ⟨S.1.1, ∅, S.1.2.1, S.1.2.2, S.2, I₀.T ∪ T₀, I₀.K ∪ K₀, I₀.C ∪ C₀, H⟩
  have e1 := prob_runRest (E := E) (a := 𝒜 E.u) I (fun u c σ f => test (fun x => pure (H x)) (E.p.keysIn u c σ) f)
    (fun ω f σ => Passes ω test f (E.p.keysIn E.u (E.c ω) σ)) fun ω f σ T => by
      obtain ⟨v, hv⟩ := (Eager.valOn_test (H := ω.H) ht f (E.p.keysIn E.u (E.c ω) σ)).1
      rw [Passes, hv, show test (fun x => pure (H x)) _ f = _ from hv]
      exact prob_pure v T
  have e2 := hs I rfl Finset.subset_union_right Finset.subset_union_right Finset.subset_union_right
  have key := hI I rfl hS.1.1 hS.1.2.1 hS.1.2.2 hS.2 Finset.subset_union_left Finset.subset_union_left
    Finset.subset_union_left _ _ _ _ _ (side_sim hE ht)
  exact (congrArg₂ (fun l r : ℝ≥0∞ => Common.Near (l.toReal - _) r.toReal _ _) e1 e2).mpr key
theorem engine : Engine L := fun p H Ex 𝒜 q a x e test hp hB hb hR ht => by
  filter_upwards [engine_open p H Ex (wrap p 𝒜) hp ((carries p 𝒜 hp hB).1 q a hb) (rules_wrap p hR) ht,
    (carries p 𝒜 hp hB).2 H Ex _ ht] with S e1 e2
  exact ⟨ENNReal.toReal_nonneg, near_mono (by linarith [(abs_le.1 e2).2]) le_rfl e1⟩
theorem Close.mono {p : Game.Setup L} {a x e} {l l' r r' : ℝ} (h : Close p a x e l r) (hl : l' ≤ l) (hr : r ≤ r') :
    Close p a x e l' r' := ⟨h.1.trans hr, near_mono (by linarith) hr h.2⟩

attribute [local irreducible] Setup.sim routed world
theorem ideal_le (H Ex) (𝒮 : User) (test : Test) (n : ℕ) (h : ∀ u, (𝒮 u).Calls (· matches .commit ..) n) {T : ℝ}
    (hT : PrH H (do world (fun _ => none) Ex 𝒮 test (← Coin.unif Com)) ≤ T) :
    PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex 𝒮 test B) ≤
      ∑ j ∈ Finset.range n, hides H (toHide Ex 𝒮 test j) + T := by
  have h1 := hide_chain H Ex 𝒮 test n h
  linarith
variable (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (S : Game.Inputs L) (𝒜 : Adv L)
theorem sim_le (test : Test) {T : ℝ}
    (hT : PrH H (do world (fun _ => none) Ex (p.sim H S 𝒜) test (← Coin.unif Com)) ≤ T) :
    PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (p.sim H S 𝒜) test B) ≤
      commitments p H Ex S 𝒜 test + T :=
  ideal_le H Ex _ test p.NC (fun u =>
    Calls.mono (free (cm := 0) (cc := 1) (co := 0) p H S 𝒜 _ (by constructor <;> simp) u) (by simp)) hT
theorem routed_le : PrH H (do world (fun _ => none) Ex (p.sim H S 𝒜) forged (← Coin.unif Com)) ≤
    ∑ i ∈ Finset.range p.NG, PrH H (keyed wins Ex (routed Ex (p.sim H S 𝒜) i)) :=
  route_forged H Ex _ p.NG fun u =>
    Calls.mono (free (cm := 0) (cc := 0) (co := 1) p H S 𝒜 _ (by constructor <;> simp) u) (by simp)
attribute [local irreducible] Gyre.Online.toStock keyed terms
theorem forged_le {q a passes : ℕ} (hb : Bounded 𝒜 q a) (hL : 6 ≤ passes) :
    PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (p.sim H S 𝒜) forged B) ≤
      commitments p H Ex S 𝒜 forged + terms p H Ex (p.sim H S 𝒜) passes :=
  sim_le p H Ex S 𝒜 _ ((routed_le p H Ex S 𝒜).trans (keyed_le (Ordinary.gives hb S) hL))
theorem simulates : Simulates L := fun p H Ex 𝒜 q a i x e D hp hB hb hR =>
  (engine p H Ex 𝒜 q a x e _ hp hB hb hR (.inr ⟨D, rfl⟩)).mono fun S h =>
    h.mono le_rfl (sim_le p H Ex S _ _ (route_view H Ex _ D i).le)
theorem unforgeable : Unforgeable L := ⟨Bind.unbound_le, fun p H Ex 𝒜 q a passes x e hp hB hb hL hR =>
  have hw := (carries p 𝒜 hp hB).1 q a hb
  ⟨(engine p H Ex 𝒜 q a x e _ hp hB hb hR (.inl rfl)).mono fun S h => h.mono le_rfl (forged_le p H Ex S _ hw hL),
    fun S i => asks_le (Ordinary.gives hw S i) passes⟩⟩

theorem luck_counted (q a : ℕ) : luck p a 0 (q * ·) ≤ p.luck q a - unbound := by
  have hQ : (0 : ℝ) < (Common.q : ℝ) ^ 16 := by
    have : (0 : ℝ) < Common.q := by norm_num [Common.q]
    positivity
  simp only [luck, Setup.luck, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, Pi.zero_apply, add_zero,
    add_sub_cancel_right]
  generalize (Common.q : ℝ) ^ 16 = Q at hQ
  rw [Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity),
    Real.sq_sqrt (by positivity), le_div_iff₀ hQ]
  push_cast
  field_simp
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) q) (Nat.cast_nonneg (α := ℝ) p.eps)
  have := mul_nonneg (Nat.cast_nonneg (α := ℝ) a) (Nat.cast_nonneg (α := ℝ) p.eps)
  nlinarith
theorem tagged_of {q a : ℕ} {l c T : ℝ} (h : Close p a 0 (q * ·) l (c + T)) :
    l ≤ T + (p.luck q a + q / 2 ^ 256 + c) + unbound := by
  have h1 := luck_counted p q a
  have h2 : l - 2 * unbound - luck p a 0 (q * ·) ≤ c + T + q * (1 / 2 ^ 256) := by
    obtain ⟨h0, h⟩ := h
    rw [Common.Near, Pi.zero_apply, add_zero] at h
    exact (Real.sqrt_le_sqrt_iff (by positivity)).1 h
  rw [mul_one_div] at h2
  linarith
theorem classical : Classical L := ⟨resists_of_bounded, fun p _ _ _ _ _ _ _ _ _ h => tagged_of p h⟩
theorem claims : Engine L ∧ Simulates L ∧ Unforgeable L ∧ Hosts L ∧ Classical L :=
  ⟨engine, simulates, unforgeable, hosts, classical⟩
end Gyre.Async.Rule
