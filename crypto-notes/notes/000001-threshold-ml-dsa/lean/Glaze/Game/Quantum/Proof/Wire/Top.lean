import Glaze.Game.Quantum.Proof.Wire.Countable
import Glaze.Game.Quantum.Proof.Joined.Layers
/-! # From real messages to the ideal coins, for each adversary with gains on all oracles -/
set_option exponentiation.threshold 600
set_option maxRecDepth 8000
noncomputable section
namespace Glaze.Game.Quantum.Tossing
open Common hiding Vec
open Common.Threshold Common.Hop Common.Channels Function Classical OnEngine
open Finset hiding image
open Moulin.Engine (crs nth)
open MoulinUnaided.EngineWire (Suite naming card_piece)
open MoulinUnaided.Joined (ideal_eq)
open OnWire (limits desk)

/-- A bound in root form, at a chance of at most 1 on the right. -/
theorem loss_of_near {p r x e : ℝ} (h : Near p r x e) (p0 : 0 ≤ p) (r0 : 0 ≤ r) (r1 : r ≤ 1) (x0 : 0 ≤ x) (e0 : 0 ≤ e) :
    p ≤ r + (e + 2 * x * √(1 + e) + x ^ 2) := by
  have a : p ≤ (√(r + e) + x) ^ 2 := (Real.sq_sqrt p0).symm.trans_le (pow_le_pow_left₀ (Real.sqrt_nonneg _) h 2)
  have b : √(r + e) ≤ √(1 + e) := Real.sqrt_le_sqrt (by linarith)
  rw [add_sq, Real.sq_sqrt (add_nonneg r0 e0)] at a
  nlinarith [mul_le_mul_of_nonneg_right b x0]
theorem signed_under {v : Gains} (h : Signed v) (c n₀) : Signed (v.under c n₀) := fun _ _ m μ u => h _ _ m μ u
theorem tossRoot_nonneg {v : Gains} (h : Signed v) (N n a c : ℕ) : 0 ≤ tossRoot v N n a c :=
  add_nonneg (add_nonneg (h _ _ 0 _ (by positivity)).1 (h _ _ 0 _ (by positivity)).1) (h _ _ 0 _ (by positivity)).1
theorem tossPlain_nonneg {v : Gains} (h : Signed v) (N n a b c : ℕ) : 0 ≤ tossPlain v N n a b c :=
  add_nonneg (add_nonneg (add_nonneg (add_nonneg (add_nonneg (h _ _ 0 _ (by positivity)).2.1 (h _ _ 0 _ (by positivity)).2.2.2.1)
    (h _ _ b 0 le_rfl).2.2.2.2.2.2) (h _ _ 0 _ (by positivity)).2.1) (h _ _ 0 _ (by positivity)).2.1) (by positivity)
theorem tossRoot_under (v : Gains) (N n a c : ℕ) : tossRoot (v.under (max · 1) 0) N n a c = tossRoot v N n a c := by
  simp only [tossRoot, Gains.under, max_self, mul_zero, add_zero]
theorem tossPlain_under (v : Gains) (N n a b c : ℕ) : tossPlain (v.under (max · 1) 0) N n a b c = tossPlain v N n a b c := by
  simp only [tossPlain, Gains.under, max_self, mul_zero, add_zero]
attribute [local irreducible] tossRoot tossPlain in
theorem loss_le {p p' : ℝ} {v : Gains} {N m a b c : ℕ} (near : Near p p' (tossRoot (v.under (max · 1) 0) N (4 * m) a c)
    (tossPlain (v.under (max · 1) 0) N (4 * m) a b c)) (s : Signed v) (p0 : 0 ≤ p) (r0 : 0 ≤ p') (r1 : p' ≤ 1)
    (hN : N = 128) (ha : a = 2 ^ 512) (hb : b = 2 ^ 512) (hc : c = 2 ^ 512) : p ≤ p' + tossLoss v m := by
  rw [tossRoot_under, tossPlain_under] at near
  have := loss_of_near near p0 r0 r1 (tossRoot_nonneg s ..) (tossPlain_nonneg s ..)
  rwa [hN, ha, hb, hc] at this
variable {Γ : Setting} {C : Finset (Party Γ.ρ)} {R : ℕ} {P : Above Γ} {M : Model P.scheme} {Φ : Suite (setup Γ C R)} {r : ℕ}
attribute [local irreducible] tossRoot tossPlain tossLoss Near Game.chance Layer.run Fintype.card in
/-- From the real tosses to the ideal ones. -/
theorem tosses_le (hN : Nearby) (hP : PassesDown) {A : OnWire.Attacker M Φ} {v : Gains} {m} (s : Signed v) (b : v.Bounds isHashed A) (c : Mailed A m) :
    let D := (tossLayer Φ (rules r) ((rest C R M).after layout)).run A
    (realGame Φ.plan).chance D ≤ (idealGame Φ.plan).chance D + tossLoss v m := by
  intro D
  obtain ⟨b', n'⟩ := hP Γ P M C R Φ r A v m b c
  exact loss_le (hN Φ.plan D _ _ (signed_under s _ _) b' n') s (chance_nonneg ..) (chance_nonneg ..) (chance_le_one ..) rfl card_piece card_piece card_piece
/-- From the ideal tosses to the engine's network. -/
theorem ideal_le (hI : IdealSide) (hM : MoulinUnaided.EngineWire.Anew.Middle) (hD : MoulinUnaided.EngineWire.Anew.Ideals) (hρ : Γ.ρ ∈ rows) (hC : #C < Γ.ρ.T)
    (hF : OnEngine.Fits) {A : OnWire.Attacker M Φ} {m} (c : Mailed A m) :
    (idealGame Φ.plan).chance ((tossLayer Φ (rules r) ((rest C R M).after layout)).run A) ≤
      (MoulinUnaided.Engine.Shared.game (naming limits _) (rules r) ((rest C R M).after layout)).chance ((byPoints Φ).run A) := by
  have hG := setup_ok (R := R) hρ hC
  refine hI _ _ Φ _ _ _ A fun I => .trans ?_ (hD _ Φ _ _ (rules r) limits ((rest C R M).after layout) (OnWire.wired A) hG (hF Γ C R))
  exact hM _ Φ _ (rules r) limits (rest C R M) A m hG (hF Γ C R) (fun _ _ _ _ => rfl) (fun x => (c.1 x).of_le fun y => by cases y <;> exact id) c.2 (fun s => (desk s).seeded) fun s h a u e => by
    simp only [desk] at e
    split_ifs at e with c
    cases c; cases e
    refine ⟨rfl, rfl, fun j _ => ?_⟩
    have : j.val < 128 := (hG.1 j).2
    simp [nth, this]
theorem run_overPoints (A : OnWire.Attacker M Φ) : (overPoints M Φ r).run A =
    translate ((MoulinUnaided.Engine.Shared.simulator (F := (rest C R M).face) (naming limits _) (rules r)).run ((byPoints Φ).run A)) := by
  rw [overPoints, afterCompiler, composes, composes, Joining.run_translation]
attribute [local irreducible] Prog.Same layout crs byPoints Layer.run Game.chance tossLoss in
theorem gainedToCoins_of (hN : Nearby) (hR : RealSide) (hP : PassesDown) (hI : IdealSide) (hM : MoulinUnaided.EngineWire.Anew.Middle)
    (hD : MoulinUnaided.EngineWire.Anew.Ideals) (hF : OnEngine.Fits) (hG : Gives) (hT : Translates) : GainedToCoins := by
  intro Γ P M C R Φ r A v m hρ hC s b c
  have ok := setup_ok (R := R) hρ hC
  have h₁ := hR _ _ Φ _ (rules r) ((rest C R M).after layout) A m fun x => (c.1 x).of_le fun y => by cases y <;> exact id
  have h₂ := tosses_le (r := r) hN hP s b c
  have h₃ := ideal_le (r := r) hI hM hD hρ hC hF c
  have h₄ := MoulinUnaided.Engine.claimSharedDrawn _ _ _ (draw (M := M)) (rules r) (naming limits _) ((byPoints Φ).run A) ok
    (MoulinUnaided.matrix_names _ _ ok) (hF Γ C R) (draw_right hG)
  have h₅ := (ideal_eq ((rest C R M).after layout) _ (drawn_same hG) ((MoulinUnaided.Engine.Shared.simulator (F := (rest C R M).face)
    (naming limits _) (rules r)).run ((byPoints Φ).run A))).trans_le (hT Γ P M C R _ hρ)
  rw [← run_overPoints] at h₅
  have h₆ := h₄.trans (add_le_add_right (mul_le_mul_of_nonneg_left (a := Moulin.Engine.factor r) (add_le_add_right h₅ _) (Real.exp_pos _).le) _)
  refine (h₁.trans (add_le_add_left (h₂.trans (add_le_add_left (h₃.trans h₆) _)) _)).trans_eq ?_
  unfold allTotal allAdvantages
  dsimp only
  rw [show (rules (Γ := Γ) (C := C) (R := R) r).nb = r from rfl, show (rules (Γ := Γ) (C := C) (R := R) r).lay = layout from rfl]
  ring
end Glaze.Game.Quantum.Tossing
