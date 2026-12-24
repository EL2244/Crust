import Graupel.Keygen.Quantum.Proof.Game.Toss
import MoulinUnaided.Proof.WireKeys.Alone
/-! # The network over the tables -/
set_option maxRecDepth 8000
set_option exponentiation.threshold 600
noncomputable section
namespace Graupel.Keygen.Quantum.Game
open Classical Function Common MoulinUnaided MoulinUnaided.EngineWire
open Moulin.Engine (Setup Face After Rules Crs Top)
variable {G : Setup} {α X : Type} {RX : X → Type} {F : Face G} {Γ : Suite G} (Φ : Wider Γ) (ρ : Rules G) (L : Limits) (s : Crs G) (K : After F α)

abbrev Both (Γ : Suite G) := Com Γ × Parts.Known Γ.tables
def heldAt (z : EngineWire.Held Γ) (t : Both Γ) : EngineWire.Held Γ := (z.1, (z.2.1.1, fitted z.2.1.2 t.1), t.2)
theorem tabled_left {Q β : Type} {R : Q → Type} (p : Prog Q R β) (t : Both Γ) :
    (p.via fun y => .ask (.inl y) .ret).serve tabled t = (·, t) <$> p :=
  (serve_passed (g' := call) (fun _ => rfl) p).trans (congrArg _ (via_self p))
theorem sim_ground : Sim (ground (F := F) (Γ := Γ) ρ s) (Named.ground ρ s) tabled heldAt := by
  have away {x z} (t : Both Γ) (e : ground (F := F) ρ s (.inl x) z = (Named.ground ρ s (.inl x) z).via fun y => .ask (.inl y) .ret)
      (e' : Named.ground ρ s (.inl x) (heldAt z t) = (fun r => (r.1, heldAt r.2 t)) <$> Named.ground ρ s (.inl x) z) :
      ((fun r => (r.1.1, heldAt r.1.2 r.2)) <$> (ground (F := F) ρ s (.inl x) z).serve tabled t).Same
        (Named.ground ρ s (.inl x) (heldAt z t)) := .of_eq (by rw [e, e', tabled_left, Functor.map_map])
  rintro ((x | _ | _ | _ | _ | x | _) | y) z t
  case inl.inr.toss =>
    refine .trans (.of_eq ?_) (.trans ((toss_same x z.2.1.2 t.1 t.2).map fun r => (r.1, z.1, (z.2.1.1, r.2.1), r.2.2)) (.of_eq ?_))
    · rw [ground, serve_map, serve_via, Functor.map_map, Functor.map_map]
      exact congrArg (fun h => _ <$> Prog.serve h _ t) (funext fun _ => funext fun _ => bind_ret _)
    · rw [Named.ground, Functor.map_map]; rfl
  case inr => exact .refl _
  case inl.inr.key => exact away t rfl rfl
  all_goals exact away t rfl (by simp only [Named.ground, EngineWire.primitives, via_map, Functor.map_map, heldAt])
theorem sim_carried : Sim (carried (F := F) (Γ := Γ) ρ L s) (Named.carried ρ L s) tabled fun z t => (z.1, heldAt z.2 t) := by
  rintro (x | y) z t
  · refine .trans (.of_eq ?_) (((sim_ground ρ s).serve (wiring L s.W x z.1) z.2 t).map fun r => (r.1.1, r.1.2, r.2))
    rw [carried, serve_map, Functor.map_map, Functor.map_map]
  · exact .refl _
/-- The calls of G go last. -/
def moved {Z Y : Type} {V : Z → Type} {RY : Y → Type} : (y : Z ⊕ (X ⊕ Hashing Γ) ⊕ Y) →
    Prog ((Z ⊕ X ⊕ Y) ⊕ Hashing Γ) (Two (Two V (Two RX RY)) (Hashing.Ans Γ)) (Two V (Two (Two RX (Hashing.Ans Γ)) RY) y)
  | .inl z => .ask (.inl (.inl z)) .ret
  | .inr (.inl (.inl x)) => .ask (.inl (.inr (.inl x))) .ret
  | .inr (.inl (.inr h)) => .ask (.inr h) .ret
  | .inr (.inr y) => .ask (.inl (.inr (.inr y))) .ret
abbrev shut {Z Y : Type} {V : Z → Type} {RY : Y → Type} (y : Z ⊕ (X ⊕ Hashing Γ) ⊕ Y) (t : Both Γ) :
    Prog (Z ⊕ X ⊕ Y) (Two V (Two RX RY)) (Two V (Two (Two RX (Hashing.Ans Γ)) RY) y × Both Γ) := (moved y).serve tabled t
theorem shut_left {Z Y β : Type} {V : Z → Type} {RY : Y → Type} (p : Prog Z V β) (t : Both Γ) :
    (p.via fun y => .ask (.inl y) .ret).serve (shut (RX := RX) (RY := RY)) t = (·, t) <$> p.via fun y => .ask (.inl y) .ret :=
  serve_passed (fun _ => rfl) p
theorem atop_square (x : (Top F ⊕ Read G) ⊕ Hashing Γ) (k : K.σ) (t : Both Γ) : (atop (RX := RX) K x k).serve shut t =
    (fun r => ((r.1.1, r.2), r.1.2)) <$> (tabled x t).serve (Named.atop K) k := by
  rcases x with (x | y) | (⟨_, _, _⟩ | _ | _) | _
  · refine (shut_left _ t).trans ?_
    show _ = _ <$> (Named.atop K (.inl x) k >>= _)
    rw [_root_.map_bind, ← bind_pure_comp]; rfl
  all_goals rfl
def wholeAt (u : EngineWire.Whole Γ × K.σ) (t : Both Γ) : EngineWire.Whole Γ × K.σ := ((u.1.1, u.1.2.1, heldAt u.1.2.2 t), u.2)
theorem sim_net : Sim (net (RX := RX) Φ ρ L s K) (Named.host Φ ρ L s K) shut (wholeAt K) := by
  rintro (x | y) u t
  swap; · exact .refl _
  have a := (((sim_carried ρ L s).serve (Named.padding Φ x u.1.1) u.1.2 t).serve (Named.atop (RX := RX) K) u.2).map
    fun r => (r.1.1.1, (r.1.1.2, r.1.2), r.2)
  refine .trans (.of_eq ?_) (a.trans (.of_eq ?_))
  · rw [net, serve_map]
    erw [WireKeys.square id (atop_square K) _ u.2 t, serve_map]
    simp only [Functor.map_map]; rfl
  · rw [Named.host, Named.lines, serve_map, Functor.map_map]; rfl
end Graupel.Keygen.Quantum.Game
