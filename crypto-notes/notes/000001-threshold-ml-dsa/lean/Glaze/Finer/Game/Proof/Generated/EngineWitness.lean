import Glaze.Finer.Game.Statement.WiredEngine
import Glaze.Finer.Game.Engine.Main
import Glaze.Finer.Game.Proof.Engine.SignsPath
-- A copy of `Glaze.Game.Proof.Generated.EngineWitness` for cells of 11 bits and more signers.
/-! # Key generation beside the engine: the figure and the control -/
noncomputable section
namespace Glaze.Game.OnWire.Lifted
open Common hiding Vec
open Function Classical
open MoulinUnaided.EngineWire
theorem draws_const {Q β γ : Type} {R : Q → Type} (q : Moulin.Engine.M β) (x : Prog Q R γ) : (Moulin.Engine.draws q >>= fun _ => x).Same x := by
  induction q with
  | ret => exact .refl _
  | coin n k ih => exact .trans (Prog.Same.sample_right _ fun a _ => ih a) (Prog.Same.sample_const _ _)
  | ask y k ih => cases y <;> first | exact ih _ | exact .trans (Prog.Same.sample_right _ fun a _ => ih a) (Prog.Same.sample_const _ _)
variable {G : Moulin.Engine.Setup} {α β : Type} (K : MoulinUnaided.Engine.Rest G α) (ρ : Moulin.Engine.Rules G) (Φ : Suite G)
def up (p : Prog K.Z K.V β) : Open (K.after ρ.lay) Φ β := p.via fun y => .ask (.inl y) .ret
theorem left_back (q : Prog K.Z K.V Prop) (T) :
    (toPrf (K.after ρ.lay) (up K ρ Φ q)).serve (Common.Channels.underKeys Φ.F) T = (·, T) <$> q := by
  induction q with
  | ret => rfl
  | draw μ k ih => exact congrArg (Prog.draw μ) (funext ih)
  | ask y k ih => exact congrArg (Prog.ask y) (funext ih)
theorem base_wire (s W D h l N z) (d : (y : K.Q) → K.R y) (p : Prog K.Q K.R β) :
    ∀ k, ((p.via fun y => (·.getD (d y)) <$> call (Move.base (F := K.face) (Γ := Φ) (.inl y))).serve
      (wire limits W) D).serve (MoulinUnaided.EngineWire.below ρ s (K.after ρ.lay)) ((h, k, l), N, z) =
      (fun r : β × K.σ => ((r.1, D), (h, r.2, l), N, z)) <$> up K ρ Φ (p.serve K.answer k) := by
  induction p with
  | ret => intro k; rfl
  | draw μ f ih => intro k; exact congrArg (Prog.draw μ) (funext fun b => ih b k)
  | ask y f ih =>
    intro k
    have one : MoulinUnaided.EngineWire.below (Γ := Φ) ρ s (K.after ρ.lay) (.inl (.base (.inl y))) ((h, k, l), N, z) =
        (fun u : K.R y × K.σ => (some u.1, (h, u.2, l), N, z)) <$> up K ρ Φ (K.answer y k) := by
      simp only [MoulinUnaided.EngineWire.below, parties, Moulin.Engine.answer, Sum.isLeft_inl, if_true]
      change _ <$> Prog.via _ (_ <$> K.answer y k >>= _) = _
      erw [bind_map_left, via_bind, _root_.map_bind]
      rfl
    change (MoulinUnaided.EngineWire.below (Γ := Φ) ρ s (K.after ρ.lay) (.inl (.base (.inl y))) ((h, k, l), N, z) >>= _) = _ <$> Prog.via _ (K.answer y k >>= _)
    erw [one, bind_map_left, via_bind, _root_.map_bind]
    exact congrArg _ (funext fun u => ih u.1 u.2)
attribute [local irreducible] Moulin.Engine.crs in
theorem embedsW (p : K.I → Prog K.Q K.R α) (d : (y : K.Q) → K.R y) :
    chance ρ (K.after ρ.lay) (Φ := Φ) (fun x => (p x.1).via fun y => (·.getD (d y)) <$> call (Move.base (F := K.face) (Γ := Φ) (.inl y))) =
      (Env.random K.ν).Pr ((· = true) <$> Hop.play K.init K.answer K.last p) := by
  let q : Prog K.Z K.V Prop := (· = true) <$> Hop.play K.init K.answer K.last p
  have e : openGame ρ (K.after ρ.lay) (Φ := Φ) (fun x => (p x.1).via fun y => (·.getD (d y)) <$> call (Move.base (F := K.face) (Γ := Φ) (.inl y))) =
      (constants >>= fun _ : Moulin.Engine.Crs G => up K ρ Φ q) := by
    unfold OnWire.openGame
    refine congrArg (constants >>= ·) (funext fun s => ?_)
    simp only [q, up, Hop.play, MoulinUnaided.Engine.Rest.after, via_map, via_bind, bind_map_left, _root_.map_bind]
    refine (Law.bind_assoc _ _ _).trans (congrArg _ (funext fun y => ?_))
    change (Prog.serve (MoulinUnaided.EngineWire.below ρ s (K.after ρ.lay)) (OnWire.wired _ (y.1, s)) ((⟨[], [], 0⟩, y.2, []), fun _ _ _ => default, .init _) >>= _) = _
    rw [OnWire.wired, Common.serve_map]
    erw [base_wire, Functor.map_map, bind_map_left]
    rfl
  have c : (constants >>= fun _ : Moulin.Engine.Crs G => up K ρ Φ q).Same (up K ρ Φ q) :=
    .trans (.of_eq (Law.bind_assoc _ _ _)) (.trans (Prog.Same.right _ fun _ => Prog.Same.sample_const _ _) (draws_const _ _))
  rw [chance, e]
  have c' : (Prod.fst <$> (toPrf (K.after ρ.lay) (constants >>= fun _ : Moulin.Engine.Crs G => up K ρ Φ q)).serve (Common.Channels.underKeys Φ.F) fun _ => none).Same
      (Prod.fst <$> (toPrf (K.after ρ.lay) (up K ρ Φ q)).serve (Common.Channels.underKeys Φ.F) fun _ => none) :=
    Prog.Same.map (Prog.Same.serve (Prog.Same.via c _) _ _) _
  refine (c'.pr _).trans ?_
  rw [left_back]
  erw [Functor.map_map]
  exact congrArg _ (bind_pure (m := Prog K.Z K.V) _)
end Glaze.Game.OnWire.Lifted
namespace Glaze.Game.Generated.Engined
open Common hiding Vec
open Common.Threshold Common.KeyOnly Function Classical JointTest
open Finset hiding image
open OnEngine (setup layout rules)
theorem needsSignatures_of (h : Generated.NeedsSignatures) : NeedsSignatures := by
  intro Γ π _ test cap n Qr R₀ Φ r M all
  let K := Engined.rest π test ∅ cap n Qr (fun w => #(numbered (unsigned w))) R₀
  let d : (y : K.Q) → K.R y := fun
    | .oracle z => (laws₆ z).support_nonempty.some | .step .. => none | .corrupt _ => none | .ideal .. => none
  refine (OnWire.Lifted.embedsW K (rules r) Φ (pretender (π := π) M) d).trans ?_
  have one := h Γ π test n Qr 0 R₀ M all
  have e : (· = true) <$> Hop.play K.init K.answer K.last (pretender (π := π) M) =
      (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).game ∅ (forgedOn (fun _ vk m s => pure (π.checks vk m s)) 0) (pretender (π := π) M) := by
    have e₁ : Hop.play K.init K.answer K.last (pretender (π := π) M) = (decide ·) <$>
        (modelOn test _ _ _ R₀ n.Qa n.Qs Qr).game ∅ (forgedOn (fun _ vk m s => pure (π.checks vk m s)) 0) (pretender (π := π) M) := by
      rw [Hop.play, Model.game, Model.play, LawfulMonad.bind_assoc, _root_.map_bind]
      refine (bind_map_left _ (scheme₆ π test).setup _).trans (congrArg _ (funext fun x => ?_))
      rw [_root_.map_bind]
      have z : #(numbered (unsigned (test := test) (ora := call) (use := byKeys) (list := fun _ k => k) (π := π)
          ⟨x.1, (∅ : Finset (Party Γ.ρ)).toList.map .corrupt⟩)) = 0 := by simp [numbered, unsigned]
      rw [← z]
      rfl
    rw [e₁]
    erw [Functor.map_map]
    simp only [decide_eq_true_eq]
    exact bind_pure (m := Prog _ _) _
  rw [e]
  exact one
theorem figure_of (h : WiredFigure) : Figure := by
  intro G Φ r m q n R R₀ Qr N n' hr hm hq ht hN hR h₀ hQ hQr ha
  have a := OnEngine.Main.wireSmallTerms G Φ r m q hr hm hq ht
  have b := (OnEngine.Main.smallTerms r hr 0 (by norm_num)).1
  have c := h n R R₀ Qr N hN hR h₀ hQ hQr ha
  have p : (0:ℝ) < Moulin.Engine.factor r := Real.exp_pos _
  have s : (1.4 * 2 ^ 63 : ℝ) ≤ 2 ^ (63.5 : ℝ) := by
    have : (2:ℝ) ^ (63.5 : ℝ) = 2 ^ (63 : ℕ) * √2 := by
      rw [Real.sqrt_eq_rpow, ← Real.rpow_natCast, ← Real.rpow_add (by norm_num)]; norm_num
    rw [this, mul_comm]
    exact mul_le_mul_of_nonneg_left (Real.le_sqrt_of_sq_le (by norm_num)) (by positivity)
  have R1 : (1:ℝ) ≤ R := by exact_mod_cast hR
  have d : (R / 2 ^ (63.5 : ℝ) : ℝ) ≤ R / (1.4 * 2 ^ 63) := div_le_div_of_nonneg_left (by positivity) (by positivity) s
  have e := (mul_le_mul_of_nonneg_left (c.trans d) p.le).trans (mul_le_mul_of_nonneg_right b (by positivity))
  refine (add_le_add a e).trans ?_
  have : (1.0003:ℝ) * (R / (1.4 * 2 ^ 63)) = R * (1.0003 / (1.4 * 2 ^ 63)) := by ring
  rw [this, div_eq_mul_inv (R:ℝ)]
  have k : (1 / 2 ^ 66 + 1 / 2 ^ 148 + 1.0003 / (1.4 * 2 ^ 63) : ℝ) ≤ (2 ^ 63)⁻¹ := by norm_num
  have k' : (0:ℝ) ≤ 1 / 2 ^ 66 + 1 / 2 ^ 148 := by positivity
  nlinarith

end Glaze.Game.Generated.Engined
