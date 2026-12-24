import Glaze.Game.Quantum.At228.Quantum.Statement.Whole
import Glaze.Game.Quantum.Proof.Whole.SeedsRun
import Glaze.Game.Quantum.At228.Quantum.Proof.Whole.SeedsLoop
import Glaze.Game.Quantum.At228.Proof.Engine.All
import Glaze.Game.Quantum.Proof.Whole.Seeds
/-! # Seeds cost their search

The deals are drawn apart, at the price of the dealer's own calls. The tables that they leave differ from the table of the reduction only at points that name a
hidden string, so one step of hiding serves all deals. -/
namespace Glaze.Game.At228.Quantum
export Glaze.Game.Quantum (Quantal both seedPlain seedRoot)
end Glaze.Game.At228.Quantum
namespace Glaze.Game.At228.Quantum.Whole.Unseed
export Glaze.Game.Quantum.Whole.Unseed (adv_same aside_sent calls_sent line_of_near near_after near_of_lines plain_sent sent serve_at)
end Glaze.Game.At228.Quantum.Whole.Unseed
namespace Glaze.Game.At228.Seeding
export Glaze.Game.Seeding (lacks)
end Glaze.Game.At228.Seeding
noncomputable section
namespace Glaze.Game.At228.Quantum.Whole
open Common hiding Vec
open Common.Threshold Common.KeyOnly Common.Hop JointTest Classical Function Seeding
open _root_.Quantum (Same same_of_alike shadow_serve stays_plain plain_served caps_serve caps_of_skel skel_served)
open Finset hiding image
open scoped ENNReal
namespace Unseed
variable {Γ : Setting} {D : Draws Γ.ρ Γ.R} {oneKey : Bool} {k q d h M : ℕ} {C : Finset (Party Γ.ρ)} {Z : Type} {V : Z → Type}
  {𝒜 : Quantal (All.protocol D oneKey k).scheme V}

theorem unseeding_eq (x : Move (All.protocol D oneKey k).scheme ⊕ Z) (T) :
    unseeding (V := V) x T = (·, T) <$> sent (S := (Draws.scheme D)) (setup := All.dealer D oneKey k) T x := by
  rcases x with ((_ | _) | _ | _ | _) | _ <;> rfl
theorem pointwise : Law.Pointwise (Sum.elim Move.isOracle fun _ => true) (Sum.elim Move.isOracle fun _ => true) 1
    (unseeding (D := D) (oneKey := oneKey) (k := k) (V := V)) := fun x T hx =>
  ⟨_, plain_sent (S := (Draws.scheme D)) (setup := All.dealer D oneKey k) T x hx, unseeding_eq x T⟩
theorem counts (c : 𝒜.Counts q d h M) : (unseeded C 𝒜).Counts q d h M := by
  have skel (f : Bool → Bool) {n} (x T) (u : Law.Calls (fun y => f (Sum.elim Move.isOracle (fun _ => true) y)) (𝒜.tree x).skel n) :
      Law.Calls (fun y => f (Sum.elim Move.isOracle (fun _ => true) y)) ((𝒜.tree x).serve unseeding (fun a _ => pure a) T).skel n := by
    rw [skel_served, serve_at (unseeding_eq · T)]
    exact calls_add (m := 0) (calls_add (m := 0) (one_mul n ▸ calls_via u
      (calls_sent (S := (Draws.scheme D)) (setup := All.dealer D oneKey k) T f)) fun _ => trivial) fun _ => trivial
  exact ⟨⟨c.1.1, fun x s _ => caps_of_skel (caps_serve _ (c.1.2 _) (fun f T u => plain_served pointwise u T) _) (skel id _ _ (c.1.2 _).skel)⟩,
    fun x s _ => skel not _ _ (c.2 _)⟩
/-- The reduction plays as the classical one does around the adversary's play. -/
theorem same (c : 𝒜.Counts q d h M) (ν) (x) : Same ((unseeded C 𝒜).plays (both ν Ora₄.law) x) (All.unseeded C (𝒜.plays ν) x) := by
  have e : both ν (Ora₄.law (ρ := Γ.ρ)) = laws ν Ora₄.law := funext fun z => by cases z <;> rfl
  have one (y T) : Same (aside (laws ν Ora₄.law) (((𝒜.tree y).serve unseeding (fun a _ => pure a) T).shadow 𝒜.start))
      (Prod.fst <$> (𝒜.plays ν y).serve (passing (setup := All.dealer D oneKey k) Ora₄.law) T) := by
    refine ((same_of_alike (shadow_serve _ (c.1.2 y) (fun f u => stays_plain pointwise u) _ T)).aside _).symm.trans (.of_eq ?_)
    rw [serve_at (unseeding_eq · T), Law.map_bind]
    exact (congrArg _ (bind_ret _)).trans (aside_sent ..)
  rw [e]
  intro σ g s
  refine ext_mean fun φ => ?_
  refine (mean_bind ..).trans ((mean_unif_prod _).trans (.trans ?_ (mean_bind ..).symm))
  refine congrArg _ (funext fun a => .trans ?_ (mean_bind ..).symm)
  exact congrArg _ (funext fun b => congrArg (mean · φ) (one _ _ _ g s))
theorem dim (c : 𝒜.Counts q d h M) (ν) (N : Model (Draws.scheme D)) {t : ℝ} (t0 : 0 < t) : let ε : ℝ := k / 2 ^ 256
    Dim C (k * (2 ^ 256)⁻¹) (.ofReal (1 + t)) (.ofReal ((1 + t) * (h * ε) + (1 + 1 / t) * (2 * √(d * q * ε)) ^ 2))
      (All.winning N (.random (OnEngine.glaze Γ).ν) (𝒜.plays ν) C) := by
  intro ε
  have one (x s T) : All.winning N (.random (OnEngine.glaze Γ).ν) (𝒜.plays ν) C x s T ≤ 1 := PMF.coe_le_one _ _
  refine ⟨one, fun x s Ω μ T T' few => ?_, fun x s s' e => ?_⟩
  · have := line_of_near (near_after ν Ora₄.law N (N.unapproved 0) (OnEngine.glaze Γ).ν C ((meets _ _ _ _ _).2 𝒜 q d h c.1)
      (x.1, fun i => (x.2.1 i, {}), x.2.2) s (ε := ε) (by positivity) fun z => (few z).trans_eq (by
        rw [ENNReal.ofReal_div_of_pos (by positivity), ENNReal.ofReal_natCast, ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat,
          div_eq_mul_inv])) ENNReal.toReal_nonneg (by simp only [Gains.quantum]; positivity) t0
    simp only [Gains.quantum, Nat.cast_one, Nat.cast_zero, one_mul, zero_add] at this
    rw [← ENNReal.ofReal_toReal (ne_top_of_le_ne_top ENNReal.one_ne_top (one x s T')), ← ENNReal.ofReal_mul (by positivity),
      ← ENNReal.ofReal_add (by positivity) (by positivity), ENNReal.le_ofReal_iff_toReal_le (mean_ne_top _ fun _ => one ..) (by positivity)]
    exact this.trans_eq (by rw [mul_add, add_assoc]; rfl)
  · funext T; simp only [All.winning, Seeding.after]
    rw [show (fun i => if i ∈ C then some ((x.2.1 i, ({} : D.Store)), s i) else none) = fun i => if i ∈ C then some ((x.2.1 i, {}), s' i) else none from
      funext fun i => by split; exacts [by rw [e i ‹_›], rfl]]
end Unseed
open Unseed

theorem seeds : Quantum.Seeds := by
  intro Γ D oneKey k C n Qr Z V _ ν 𝒜 q d h M row sound few c
  refine ⟨?_, counts c⟩
  have fin {E : Set (Deal Γ.ρ)} : (deal Γ.ρ).toOuterMeasure E ≠ ⊤ := (mean_ind ..).symm.trans_ne (mean_ind_ne_top _ (· ∈ E))
  have fin' := fin (E := {d | ¬ Γ.Δ.pass d})
  have rate := sound.rate
  have pos : 0 < n.R := by
    by_contra z
    nlinarith [mul_nonneg (ENNReal.toReal_nonneg (a := (deal Γ.ρ).toOuterMeasure {d | Γ.Δ.pass d})) (neg_nonneg.2 (not_lt.1 z))]
  have rest : ((deal Γ.ρ).toOuterMeasure {d | ¬ Γ.Δ.pass d}).toReal = 1 - 1 / n.R := by
    rw [eq_div_of_mul_eq pos.ne' rate |>.symm]; exact toReal_event_compl _ {d | Γ.Δ.pass d}
  have rest0 : 0 ≤ 1 - 1 / n.R := rest ▸ ENNReal.toReal_nonneg
  have env : (world₃ Γ).env = Env.random (OnEngine.glaze Γ).ν := congrArg Env.random (funext fun
    | .inl _ => rfl | .inr (.inl (.inl _)) => rfl | .inr (.inl (.inr _)) => rfl | .inr (.inr _) => rfl)
  have e (p : Prog _ _ Prop) : (Env.random (All.protocol D oneKey k).ν).law p = (Env.random (OnEngine.glaze Γ).ν).law (aside Ora₄.law p) := by
    refine (Env.law_random ..).trans (.trans ?_ ((Env.law_random ..).trans (ExpandA.Swap.lazy_aside (OnEngine.glaze Γ).ν Ora₄.law p)).symm)
    exact congrArg (lazy · p fun _ => none) (funext fun | .inl _ => rfl | .inr _ => rfl)
  rw [show (Draws.advantage D) C n Qr ((unseeded C 𝒜).plays (both ν Ora₄.law)) = ((Draws.model D) n.Qa n.Qs Qr).adv (.random (OnEngine.glaze Γ).ν) C
    (((Draws.model D) n.Qa n.Qs Qr).unapproved 0) (All.unseeded C (𝒜.plays ν)) from
      (adv_same _ _ _ _ (same c ν)).trans (congrArg (((Draws.model D) n.Qa n.Qs Qr).adv · C _ _) env)]
  have r0 : 0 ≤ ((Draws.model D) n.Qa n.Qs Qr).adv (.random (OnEngine.glaze Γ).ν) C (((Draws.model D) n.Qa n.Qs Qr).unapproved 0) (All.unseeded C (𝒜.plays ν)) :=
    ENNReal.toReal_nonneg
  refine chains.2.2.1 _ _ _ (2 * √(d * q * (k / 2 ^ 256))) _ _ _ le_rfl (by rw [seedRoot, mul_div_assoc])
    (near_of_lines (by unfold seedPlain; positivity) (by positivity) fun t t0 => ?_)
  have := loop_le (oneKey := oneKey) (dim (C := C) c ν ((Draws.model D) n.Qa n.Qs Qr) t0) (lacks row (by omega)) (lacks row (by simp)) k (j := 0)
    (μ := .pure ()) (T := fun _ _ => none) (by omega) (fun z => by simp [ind]) fun _ _ => rfl
  rw [mean_pure] at this
  replace this := (All.real_eq ..).trans_le (this.trans_eq (congrArg (_ * · + _ + _) (All.ideal_eq ..).symm))
  have top := PMF.apply_ne_top ((Env.random (OnEngine.glaze Γ).ν).law (((Draws.model D) n.Qa n.Qs Qr).game C (((Draws.model D) n.Qa n.Qs Qr).unapproved 0)
    (All.unseeded C (𝒜.plays ν)))) True
  refine (congrArg (fun μ : PMF Prop => (μ True).toReal) (e _)).trans_le ((ENNReal.toReal_mono (by finiteness) this).trans ?_)
  rw [ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_add (by finiteness) (by finiteness),
    ENNReal.toReal_add (by finiteness) (by finiteness), ENNReal.toReal_pow, rest, ENNReal.toReal_mul, ENNReal.toReal_ofReal (by positivity),
    ENNReal.toReal_ofReal (by positivity)]
  simp only [ENNReal.toReal_mul, ENNReal.toReal_natCast, ENNReal.toReal_inv, ENNReal.toReal_pow, ENNReal.toReal_ofNat]
  have small : h * (k / 2 ^ 256 : ℝ) + (k * (2 ^ (Γ.ρ.N + 2) : ℕ) * (k * (2 ^ 256)⁻¹) + (1 - 1 / n.R) ^ k) ≤ seedPlain n.R h k Γ.ρ.N := by
    rw [seedPlain, ← add_assoc]
    exact add_le_add_left (le_of_eq (by push_cast; ring)) _
  have more : (0 : ℝ) ≤ t * (k * (2 ^ (Γ.ρ.N + 2) : ℕ) * (k * (2 ^ 256)⁻¹) + (1 - 1 / n.R) ^ k) := by positivity
  have := mul_le_mul_of_nonneg_left small (show 0 ≤ 1 + t by positivity)
  simp only [Model.adv, Env.Pr]
  linarith

end Glaze.Game.At228.Quantum.Whole
