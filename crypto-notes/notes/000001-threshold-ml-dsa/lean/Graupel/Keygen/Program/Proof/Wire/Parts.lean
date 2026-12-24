import Graupel.Keygen.Program.Proof.Wire.Middle
/-! # Pads and calls for one part, from the new start -/
set_option maxRecDepth 8000
noncomputable section
namespace Graupel.Keygen.Program.Fixed
open Classical Common MoulinUnaided MoulinUnaided.EngineWire
open Common.Channels hiding Suite
open Moulin.Engine (Setup Face After Rules Crs Piece Dealt)
variable {G : Setup} {α : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (K : After F α) (A : Asker F Γ α)
attribute [local irreducible] constants

/-! ## Tables by parts act as whole tables -/
theorem open_same : (openParts ρ L K A).Same (openGame ρ K (wired L (unparted A))) := by
  refine (parted_same _).trans ?_
  rw [wholly, serve_seq, openGame]
  erw [wholly_constants, bind_map_left, _root_.map_bind]
  refine .right _ fun s => ?_
  erw [serve_seq, wholly_outside, bind_map_left, _root_.map_bind]
  refine .right _ fun ⟨i, k⟩ => ?_
  have := glue (φ := fun z T => (z.1, z.2.1, Tosses.join z.2.2 T)) (below_same ρ s K) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl)
    L s.W asWhole (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (A (i, s)) (desk L s.W)
    ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _) fun _ => none
  refine .trans (.of_eq ?_) (.trans (this.left fun r => (· = true) <$> (K.last r.1.1 r.2.1.2).via fun y => .ask (.inl y) .ret) (.of_eq ?_))
  · erw [serve_seq, wiredParts, serve_map, serve_map, bind_map_left, _root_.map_bind, bind_map_left]
    refine congrArg _ (funext fun r => ?_)
    erw [serve_map, wholly_outside, Functor.map_map, Functor.map_map]
  · symm; unfold wired; dsimp only; erw [serve_map, bind_map_left]; rfl
theorem compile_same (x) : (compileParts L A x).Same (compile L (wired L (unparted A)) x) := by
  have := glue (φ := rejoin) (compiling_same L x.2) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) L (base₀ x.2).W asWhole
    (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (A (x.1, base₀ x.2)) (desk L (base₀ x.2).W) (fun _ => none, fresh Γ) fun _ => none
  refine (parted_same _).trans (.trans (.of_eq ?_) (.trans (this.map (·.1.1)) (.of_eq ?_)))
  · simp only [wiredParts, wholly, serve_map, Functor.map_map]; rfl
  · simp only [compile, wired, serve_map, Functor.map_map]; rfl

/-! ## The adversary draws the streams of pads -/
theorem openParts_eq : openParts ρ L K A = constants >>= fun s => (K.init.via fun y => .ask (.inl y) .ret) >>= fun y =>
    (A (y.1, s)).serve (moved ρ L s K) ((start L s).2, y.2) >>= fun r =>
      (· = true) <$> (K.last r.1 r.2.2).via fun y => .ask (.inl y) .ret := by
  rw [openParts, parted, serve_seq]
  erw [keeping_constants, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun s => ?_)
  erw [serve_seq, keeping_base, bind_map_left, _root_.map_bind]
  refine congrArg _ (funext fun y => ?_)
  erw [serve_seq, wiredParts, serve_map, serve_map, moved_serve ρ L s K (A (y.1, s)) ((start L s).2, y.2)]
  simp only [bind_map_left, _root_.map_bind, serve_map, keeping_base, Functor.map_map]
theorem whole_pads : (Env.random K.ν).Pr (aside (fun _ => unif _) (wholeGame Φ ρ L K A)) ≤
    (Env.random K.ν).Pr (aside (fun _ => unif _) (EngineWire.toPrf K (openParts ρ L K (drawingParts Φ A)))) := by
  rw [Env.pr_eq_mean, Env.pr_eq_mean]
  refine ENNReal.toReal_mono (mean_ne_top _ fun _ => mean_ind_le_one _ _) (mean_mono _ fun e _ => ?_)
  let hs : (x : K.Z ⊕ Handle G × In G) → Prog (K.Z ⊕ Handle G × EngineWire.Input G Piece Piece) (Two K.V fun _ => Γ.Tag × Dealt)
      (Two K.V (fun _ => Γ.Tag × Dealt) x) := fun | .inl y => .ask (.inl y) .ret | .inr y => .ask (.inr (y.1, Γ.hashed y.2)) .ret
  have wd {β : Type} (p : Open K Γ β) : EngineWire.widen K p = (p.via hs).via (lift _ Pad) := by
    rw [via_via]; exact congrArg p.via (funext fun | .inl _ => rfl | .inr _ => rfl)
  have inl {β : Type} (p : Prog K.Z K.V β) : (p.via fun y => .ask (.inl y) .ret : Wide K Γ β) =
      ((p.via fun y => .ask (.inl y) .ret : Open K Γ β).via hs).via (lift _ Pad) := by rw [via_via, via_via]; rfl
  have none₂ : Halves (H := Handle G) (X := EngineWire.Input G Piece Piece) (X' := PadInput G) (Y := Γ.Tag × Dealt) (Y' := Pad) (fun _ => none)
    (fun _ => none) fun _ => none := ⟨fun _ _ => rfl, fun _ _ => rfl⟩
  rw [aside, aside, mean_lawWith_map, mean_lawWith_map, mean_lawWith_serve, mean_lawWith_serve, wholeGame, EngineWire.toPrf, openParts_eq, via_bind,
    mean_lawWith_seq, mean_lawWith_seq, lawWith_via, lawWith_constants, lawWith_constants, mean_map, mean_map]
  refine mean_mono _ fun s _ => ?_
  erw [via_bind, mean_lawWith_seq, mean_lawWith_seq, inl]
  refine ((lift_le (.random K.ν) none₂ _ e) _ _ (fun _ => mean_ind_le_one _ _) ?_).trans_eq (by simp; rfl)
  rintro ⟨⟨i, k⟩, T, e⟩ ⟨_, T₁, _⟩ ⟨rfl, h, rfl⟩
  let net (x : Move F Γ ⊕ Small Γ) (z : (Desk G × Held Γ) × K.σ) := (moved ρ L s K x z).via hs
  have ar : (fun x (u : (Desk G × Held Γ) × K.σ) => (fun r => (r.1.1, r.1.2, r.2)) <$> (carried ρ L s x u.1).serve (atop K) u.2) = wide net :=
    funext fun
    | .inl x => funext fun z => by
      rw [carried, serve_map, ground_serve, wd, wide]; simp only [net, moved, via_map, Functor.map_map]
    | .inr _ => rfl
  refine le_of_eq_of_le (congrArg (fun p => mean (lawWith _ p _) _) ?_) ((wide_le (.random K.ν) net
    (Prod.fst <$> (A (i, s)).serve (paddingParts Φ) .init) (fun r => (((· = true) <$> (K.last r.1 r.2.2).via fun y => .ask (.inl y) .ret :
      Open K Γ Prop)).via hs) ((start L s).2, k) h e).trans_eq (congrArg (fun p => mean (lawWith _ p _) _) ?_))
  · have e1 := serve_serve_pair (fun x w => lines Φ ρ L s x w) (atop K) (A (i, s)) (start L s) k
    have e2 := serve_serve_pair (paddingParts Φ) (carried ρ L s) (A (i, s)) .init (start L s).2
    have e3 := serve_serve_pair (carried ρ L s) (atop K) ((A (i, s)).serve (paddingParts Φ) .init) (start L s).2 k
    rw [ar, e2, serve_map] at e3
    erw [e1] at e3
    rw [serve_map, bind_map_left]
    have := congrArg (· >>= fun r : ((α × Book Γ) × Desk G × Held Γ) × K.σ =>
      ((· = true) <$> (K.last r.1.1.1 r.2).via fun y => .ask (.inl y) .ret : Wide K Γ Prop)) e3
    simp only [bind_map_left] at this
    simp only [via_map, ← inl]
    exact this
  · symm
    simp only [via_map, via_serve, net]
    rfl
end Graupel.Keygen.Program.Fixed
