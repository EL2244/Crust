import MoulinCores.Proof.Engine.First.Core

/-! # The values of loose places as a parameter, and the translator's own copy -/
noncomputable section
namespace MoulinCores.Run
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Circuits Frame Over
open scoped ENNReal
/-- The same draws, with the values `τ` at the loose places of the frame `F`. -/
@[reducible] def Draws.withTau (D : Draws) {p : Profile} (F : Frame p) (τ : F.Dg → F.Values) : Draws := { D with
  tau := fun {p'} F' => if h : (⟨p', F'⟩ : Σ p, Frame p) = ⟨p, F⟩ then cast (congrArg (fun x : Σ p, Frame p => x.2.Dg → x.2.Values) h.symm) τ else 0 }
theorem Draws.withTau_tau (D : Draws) {p : Profile} (F : Frame p) (τ : F.Dg → F.Values) : (D.withTau F τ).tau F = τ := dif_pos rfl

variable [D : Draws]
namespace Core
variable {p : Profile} {F : Frame p} {C : Finset p.Party} {C' : Sets p.Party p.f} (N : Counts) (X : F.Rules C C')
/-- The true replies in the copy, for each name. -/
def ownTau (c : F.Copy C C') (rid : F.Dg) : F.Values := (c.func.records rid).elim 0 fun r => let t := c.func.streams r.req.prog rid
  r.req.prog.truth (r.hand t) 0 (r.run t 0)
/-- The host with the translator's own code. -/
abbrev hostT (key : Key) := host (served N key (Copy.move N X)) (·.2.1.book)
/-- The further calls, on the values that the copy shows. -/
def extraT (key : Key) (x : Extra F) (u : Core.Right F C C') : O F C C' (x.Reply × Core.Right F C C') :=
  @extraR (D.withTau F (ownTau u.1.1)) p F C C' N key x u
abbrev coreT (key : Key) := wider (beside (hostT N X key)) (extraT N key)
end Core
open Core

/-- The copy with uniform values at loose places is the translator's own copy, for all callers. -/
def TauRight : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
  (A : Prog (Core.Q F C C') (Core.QV F C C') Prop), Given X →
  (mean (unif _) fun τ => odds A (@coreR (D.withTau F τ) p F C C' N X key) startR) = odds A (coreT N X key) startR
/-- The same for callers with no further call. -/
def TauPlain : Prop := ∀ (p : Profile) (F : Frame p) (C : Finset p.Party) (C' : Sets p.Party p.f) (X : F.Rules C C') (N : Counts) (key : Key)
  (P : F.RunPlayer C C' (Bytes × Sig)), Given X →
  (mean (unif _) fun τ => chance P key (@hostR (D.withTau F τ) p F C C' N X key) (firstRight, fun _ => none)) =
    chance P key (hostT N X key) (firstRight, fun _ => none)

end MoulinCores.Run
