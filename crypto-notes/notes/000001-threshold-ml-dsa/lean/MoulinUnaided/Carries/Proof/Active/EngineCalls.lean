import MoulinUnaided.Carries.Proof.Active.EnginePlan
import MoulinUnaided.Proof.Active.EngineCalls
/-! # The calls of the guarded adversary, and the tests of cut sides -/
set_option maxRecDepth 8000
noncomputable section
namespace MoulinUnaided.EngineWire.Apart
open Common Common.Channels Moulin.Engine Classical Finset Function
variable {G : Setup} {α β : Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ)

variable (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)
theorem tests_coreC (x : Move F Γ ⊕ Small Γ) (z : Floor K Γ) :
    (coreC ρ L s K x z).Calls (Sum.elim (fun _ => false) isTest) (256 * (Sum.elim isMessage (fun _ => false) x).toNat) := by
  refine Prog.Calls.map ((Prog.Calls.serve (k := 1) (o := Sum.elim (onPrim isTest) fun _ => false) (fun y b => ?_) ?_ _).mono (one_mul _).le)
  · rcases y with (y | y) | y
    · exact Prog.Calls.map (Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0))
    · cases y with
      | toss y => exact Prog.Calls.map (Prog.Calls.serve (o := fun _ => false) (k := 0) (fun _ _ => by exact fun _ => trivial) (.none _ 0) _)
      | _ => exact ⟨le_rfl, fun _ => trivial⟩
    · exact fun _ => trivial
  · rcases x with x | x
    · exact (Prog.Calls.via (k := 1) (fun _ => by exact ⟨(one_mul _).ge, fun _ => trivial⟩)
        (calls_wire (o := isTest) (a := 1) (b := 0) (c := 0) (fun x => by simp) L _ x z.1)).mono (by simp)
    · exact ⟨le_rfl, fun _ => trivial⟩
attribute [local irreducible] constants in
theorem fewTestsC : FewTestsC := fun G α F Γ Φ ρ L K A n q h => by
  have free {β : Type} (p : Prog K.Z K.V β) : (p.via fun y => (.ask (.inl (.inl y)) .ret : Probing K Γ _)).Calls Sum.isRight 0 :=
    Prog.Calls.via (o := fun _ => false) (k := 0) (fun _ => by exact ⟨le_rfl, fun _ => trivial⟩) (.none _ 0)
  refine (constants_free _).bind_le (b := 256 * n) (fun s => (free _).bind_le (b := 256 * n) (fun y =>
    Prog.Calls.bind_le (a := 256 * n) (b := 0) ?_ (fun _ => (free _).map) le_rfl) (by simp)) (by simp)
  refine Prog.Calls.serve (fun x u => ?_) (calls_padded Φ (o := Sum.elim isMessage fun _ => false) (fun _ _ _ _ _ _ => rfl)
    (fun x => (h.messages x).of_le fun y => by rcases y with ((_ | _ | _ | _ | _ | _ | _) | _) | _ <;> exact id) _ _).map _
  rcases x with (x | p) | y
  · exact Prog.Calls.map ((Prog.Calls.serve (tests_primTwo K) (tests_coreC ρ L s K x u.2.1) _).mono (one_mul _).le)
  · trivial
  · refine Prog.Calls.map ?_
    unfold Suite.lookup; split
    exacts [trivial, fun _ => trivial]
end MoulinUnaided.EngineWire.Apart
