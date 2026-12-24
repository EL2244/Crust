import Glaze.Centred.Game.Proof.Engine.Through
-- A copy of the first part of `Glaze.Game.Proof.Generated.EngineWitness` for lists of rows, files and three widths.
/-! # An adversary that never calls the engine has one chance beside it and without it -/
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
