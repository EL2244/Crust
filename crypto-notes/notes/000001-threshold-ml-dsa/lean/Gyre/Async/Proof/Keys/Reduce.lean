import Gyre.Async.Proof.Keys.ReduceRest
open Common Common.Coin
noncomputable section
namespace Gyre.Async.Coupling
open Gyre.Async.Arith Gyre.Async.Arith.Forms Gyre.Async.Join Gyre.Async.Base Gyre.Async.Game Classical
open Common (mean ind mean_congr mean_const mean_mono mean_add mean_unif_prod)
open scoped ENNReal
variable {L : Type} [Field L] [Algebra Fq L] {I : Idx L} {E : Env L} {ω ω' : Ω I} {a : Foe L} {n : ℕ}
variable {σ σf : State ℕ (V L)}

theorem over_public (X Y : Com × (Omega → Game.Rho) → ℝ≥0∞) (hX : ∀ u, X u ≤ 1) (hY : ∀ u, Y u ≤ 1) (c : ℝ≥0∞) (hc : c ≠ ⊤)
    (h : ∀ u, ¬ Clash u.1 → X u ≤ Y u + c) :
    (mean (Common.unif (Com × (Omega → Game.Rho))) X).toReal ≤ (mean (Common.unif (Com × (Omega → Game.Rho))) Y).toReal + c.toReal + unbound := by
  have e : mean (Common.unif Com) (fun B => ind (Clash B)) = mean (Common.unif (Com × (Omega → Game.Rho))) fun u => ind (Clash u.1) := by
    simp only [mean_unif_prod (α := Com), mean_const]
  have h1 : mean (Common.unif (Com × (Omega → Game.Rho))) Y ≠ ⊤ := ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun u _ => hY u)
  have h2 : (mean (Common.unif (Com × (Omega → Game.Rho))) fun u => ind (Clash u.1)) ≠ ⊤ :=
    ne_top_of_le_ne_top ENNReal.one_ne_top (mean_le _ fun _ _ => ind_le_one _)
  rw [unbound_eq, e, ← ENNReal.toReal_add h1 hc, ← ENNReal.toReal_add (ENNReal.add_ne_top.2 ⟨h1, hc⟩) h2]
  refine ENNReal.toReal_mono (ENNReal.add_ne_top.2 ⟨ENNReal.add_ne_top.2 ⟨h1, hc⟩, h2⟩) ?_
  rw [← mean_const (Common.unif (Com × (Omega → Game.Rho))) c, ← mean_add, ← mean_add]
  refine mean_mono _ fun u _ => ?_
  by_cases hB : Clash u.1
  · exact (hX u).trans (le_add_left (by simp only [ind, hB, if_true, le_refl]))
  · exact (h u hB).trans le_self_add
variable [Fintype L]
theorem reduce (p : Game.Setup L) (H : Bytes → Common.Out) (Ex : Game.Rho → Arith.Mat) (𝒜 : Adv L) {q b : ℕ} {test : Test} (hp : p.Ok) (h𝒜 : Bounded 𝒜 q b)
    (ht : Allowed test) (c : ENNReal) (hc : c ≠ ⊤)
    (h : ∀ (E : Env L) (I : Idx L) (a : Foe L), E.p = p → E.Fit → Base.Plain a → a.Calls (fun x => !(x matches .old (.act _))) q →
      a.Calls (· matches .old (.act _)) b → Enough E I a → Covers E I a →
        mass I (fun ω => ∃ f, (realAt E ω a (q + b)).prog = .ret f ∧
          Passes ω test f (E.p.keysIn E.u (E.c ω) (realAt E ω a (q + b)).st)) ≤ mass I (fun ω => SimWin E ω a test (q + b)) + c) :
    ∀ᶠ S in Filter.atTop, Coin.Pr (p.real H Ex S 𝒜 test) ≤
      Circuit.PrH H (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (p.sim H S 𝒜) test B) + c.toReal + unbound := by
  have all : ∀ᶠ S in Filter.atTop, ∀ u : Com × (Omega → Game.Rho), ¬ Clash u.1 →
      prob (runRest H ⟨p, (u.1, u.2, Ex), hp.dims⟩ (𝒜 (u.1, u.2, Ex)) S fun u c σ f => test (fun x => pure (H x)) (p.keysIn u c σ) f) (fun _ => none) ≤
        prob (worldRest (u.1, u.2, Ex) (p.sim H S 𝒜 (u.1, u.2, Ex)) test) (fun x => some (H x)) + c := by
    refine Filter.eventually_all.2 fun u => ?_
    by_cases hB : Clash u.1
    · exact .of_forall fun _ h => absurd hB h
    exact (rest_le H ⟨p, (u.1, u.2, Ex), hp.dims⟩ 𝒜 ht h𝒜 c fun I a => h _ I a rfl ⟨hp, binds_of hB⟩).mono fun _ h _ => h
  refine all.mono fun S hS => ?_
  have e : prob (do let B ← Coin.unif Com; world (fun _ => some (opened B)) Ex (p.sim H S 𝒜) test B) (fun x => some (H x)) =
      mean (Common.unif (Com × (Omega → Game.Rho))) fun u => prob (worldRest (u.1, u.2, Ex) (p.sim H S 𝒜 (u.1, u.2, Ex)) test) (fun x => some (H x)) := by
    rw [prob_unif, mean_unif_prod (α := Com)]
    exact mean_congr _ fun B _ => by rw [world_eq, prob_unif]
  have := over_public _ _ (fun _ => prob_le_one _ _) (fun _ => prob_le_one _ _) c hc hS
  rw [← e, mean_unif_prod (α := Com)] at this
  rw [Pr_eq, Setup.real, run_eq (hD := hp.dims)]
  simp only [prob_unif]
  exact this
theorem holds_of (h : ∀ (E : Env L) (I : Idx L) (a : Foe L) (q b : ℕ), E.Fit → Base.Plain a →
      a.Calls (fun x => !(x matches .old (.act _))) q → a.Calls (· matches .old (.act _)) b → Covers E I a → ∀ n,
      mass I (fun ω => ¬ (E.c ω).NoLuck (realAt E ω a n).st) ≤ (91 * (q + b) * E.p.eps : ℕ) / ((Common.q ^ 16 : ℕ) : ENNReal)) :
    Holds L := fun p H Ex 𝒜 q b hp h𝒜 => by
  have all : ∀ᶠ S in Filter.atTop, ∀ u : Com × (Omega → Game.Rho), ¬ Clash u.1 →
      prob (runRest H ⟨p, (u.1, u.2, Ex), hp.dims⟩ (𝒜 (u.1, u.2, Ex)) S fun _ c σ _ =>
      pure (decide ¬ (c.Good ∧ c.BitsOk ∧ c.Reachable .none σ ∧ c.NoLuck σ))) (fun _ => none) ≤
        0 + (91 * (q + b) * p.eps : ℕ) / ((Common.q ^ 16 : ℕ) : ENNReal) := by
    refine Filter.eventually_all.2 fun u => ?_
    by_cases hB : Clash u.1
    · exact .of_forall fun _ h => absurd hB h
    have hE : Env.Fit ⟨p, (u.1, u.2, Ex), hp.dims⟩ := ⟨hp, binds_of hB⟩
    exact (sound_le H ⟨p, (u.1, u.2, Ex), hp.dims⟩ 𝒜 hE h𝒜 _ fun I a h1 h2 h3 h4 => h _ I a q b hE h1 h2 h3 h4 _).mono
      fun _ h _ => h.trans_eq (zero_add _).symm
  refine all.mono fun S hS => ?_
  have := over_public _ (fun _ => 0) (fun _ => prob_le_one _ _) (fun _ => zero_le_one) _
    (ENNReal.div_ne_top (ENNReal.natCast_ne_top _) (by simp)) hS
  rw [mean_unif_prod (α := Com)] at this
  rw [Pr_eq, run_eq (hD := hp.dims)]
  simp only [prob_unif]
  simpa only [mean_const, ENNReal.toReal_zero, zero_add, ENNReal.toReal_div, ENNReal.toReal_natCast, Setup.luck,
    Nat.cast_pow, ENNReal.toReal_pow, ENNReal.toReal_natCast] using this
end Gyre.Async.Coupling
