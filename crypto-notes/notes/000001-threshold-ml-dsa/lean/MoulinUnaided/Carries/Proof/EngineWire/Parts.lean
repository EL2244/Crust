import MoulinUnaided.Carries.Statement.EngineCompiled
import MoulinUnaided.Carries.Statement.EngineParts
import MoulinUnaided.Proof.EngineWire.Parts
/-! # The game and the compiler by parts -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire
open Common Common.Channels Moulin.Engine Classical Function
open MoulinUnaided.Engine (Rest)
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} {Q : Type} {R : Q → Type}

variable (ρ : Rules G) (s : Crs G) (L : Limits) (K : After F α)
theorem below_sameC (x : Op F ⊕ Prim Γ) (z : (Parties G × K.σ) × Named Γ × Tosses.State Γ.plan) (T) :
    ((fun r => (r.1.1, r.1.2.1, r.1.2.2.1, Tosses.join r.1.2.2.2 r.2)) <$> wholly (belowPartsC ρ s K (.inl x) z) T).Same
      (belowC ρ s K x (z.1, z.2.1, Tosses.join z.2.2 T)) := by
  have away {x} (e : belowPartsC ρ s K (.inl x) z = toBase (belowC ρ s K x z))
      (e' : belowC ρ s K x (z.1, z.2.1, Tosses.join z.2.2 T) = (fun r => (r.1, r.2.1, r.2.2.1, Tosses.join r.2.2.2 T)) <$> belowC ρ s K x z) :
      ((fun r => (r.1.1, r.1.2.1, r.1.2.2.1, Tosses.join r.1.2.2.2 r.2)) <$> wholly (belowPartsC ρ s K (.inl x) z) T).Same
        (belowC ρ s K x (z.1, z.2.1, Tosses.join z.2.2 T)) := .of_eq (by rw [e, e', wholly, wholly_outside, Functor.map_map])
  rcases x with x | _ | _ | _ | _ | x | _
  case inr.toss =>
    refine .trans (.of_eq ?_) ((steps_same true x z.2.2 T).map fun r => (r.1, z.1, z.2.1, r.2))
    show _ <$> wholly (_ <$> _) T = _
    rw [wholly, serve_map, Functor.map_map, Functor.map_map]
  case inr.key => exact away rfl rfl
  all_goals exact away rfl (by simp only [belowC, primitives, via_map, Functor.map_map])
attribute [local irreducible] constants in
theorem actAlikeC : ActAlikeC := fun G α F K ρ Γ L A => by
  refine ⟨(parted_same _).trans ?_, fun x => (parted_same _).trans ?_⟩
  · rw [wholly, serve_seq, openGameC]
    erw [wholly_constants, bind_map_left, _root_.map_bind]
    refine .right _ fun s => ?_
    erw [serve_seq, wholly_outside, bind_map_left, _root_.map_bind]
    refine .right _ fun ⟨i, k⟩ => ?_
    have := glue (φ := fun z T => (z.1, z.2.1, Tosses.join z.2.2 T)) (below_sameC ρ s K) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) L s.W asWhole (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
      (A (i, s)) ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩ ((⟨[], [], 0⟩, k), fun _ _ _ => default, .init _) fun _ => none
    refine .trans (.of_eq ?_) (.trans (this.left fun r => (· = true) <$> (K.last r.1.1 r.2.1.2).via fun y => .ask (.inl y) .ret) (.of_eq ?_))
    · erw [serve_seq, wiredParts, serve_map, serve_map, bind_map_left, _root_.map_bind, bind_map_left]
      refine congrArg _ (funext fun r => ?_)
      erw [serve_map, wholly_outside, Functor.map_map, Functor.map_map]
    · symm; unfold wired; dsimp only; erw [serve_map, bind_map_left]; rfl
  · have := glue (φ := rejoin) (compiling_same L x.2) (fun _ _ => rfl) (fun _ _ _ => rfl) (fun _ _ => rfl) L ((naming L G).str x.2 ⟨.make L.first⟩).W asWhole
      (fun _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (A (x.1, (naming L G).str x.2 ⟨.make L.first⟩))
      ⟨fun _ => none, fun _ => {}, fun _ => [], fun _ => none⟩ (fun _ => none, ⟨fun _ _ _ => default, fun _ => none, fun _ => none, .init _⟩) fun _ => none
    refine .trans (.of_eq ?_) (.trans (this.map (·.1.1)) (.of_eq ?_))
    · simp only [wiredParts, wholly, serve_map, Functor.map_map]
    · simp only [compile, wired, serve_map, Functor.map_map]; rfl

theorem chance_partsC (A : Asker F Γ α) : chancePartsC ρ L K A = chanceC ρ L K (unparted A) :=
  ((((show Prog.Same _ _ from (actAlikeC G α F K ρ Γ L A).1).via _).serve _ _).map _).pr _
theorem cost_partsC (A : Asker F Γ α) (n q) : costPartsC ρ L K A n q = costC ρ L K (unparted A) n q := by
  have h1 : Prog.Same _ _ := (actAlikeC G α F K ρ Γ L A).1
  unfold costPartsC costC prfMany collision toPrf toHash aside
  dsimp only
  rw [(((h1.via _).serve _ _).map _).pr _, (((h1.via _).serve _ _).map _).pr _, (((h1.serve _ _).left _).left _).pr _]
theorem terms_sameC (ν : Engine.Shared.Naming G) {B B' : F.I × Crs ν.N → Net F α} (h : ∀ x, (B x).Same (B' x)) :
    Engine.Shared.trapdoorTermsC ν ρ K B = Engine.Shared.trapdoorTermsC ν ρ K B' ∧
      Engine.Shared.hidingTermsC ν ρ K B = Engine.Shared.hidingTermsC ν ρ K B' := by
  simp only [Engine.Shared.trapdoorTermsC, Engine.Shared.hidingTermsC, learning_same (run_same _ h), and_self]
theorem realizesByPartsC (hC : CompilesC) (hR : RealizesC) : RealizesByPartsC := fun G α K D ρ Γ L A n q hG hρ hK hA hD => by
  have h2 : ∀ x, Prog.Same _ _ := (actAlikeC G α K.face (K.after ρ.lay) ρ Γ L A).2
  intro P P' ν B
  rw [chance_partsC, cost_partsC, (terms_sameC ρ P' ν h2).1, (terms_sameC ρ P' ν h2).2, chance_same _ h2, chance_same _ (run_same _ h2)]
  exact ⟨hC G α K ρ Γ L _ n q hG hρ hK hA.bounded, hR G α K D ρ Γ L _ n q hG hρ hK hA.bounded hD⟩
end MoulinUnaided.EngineWire
