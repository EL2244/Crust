import MoulinUnaided.Proof.Shared.FullHost
import MoulinUnaided.Whole.CrsGame
open _root_.Common Common.Hop Moulin.Engine MoulinUnaided.Engine.Shared MoulinUnaided.Whole.CrsLayer MoulinUnaided.Whole.CrsLayer.Any MoulinUnaided.Whole.LatticeCommit
noncomputable section
namespace MoulinUnaided.Whole.ProtocolView.Unplaced
open Classical Finset MoulinUnaided.Whole.DigestLayer
open _root_.Common (ofCoins Two Tab lazyT Leaves laws)
open MoulinUnaided.Whole.BaseView (Side Later Sighted Can left Weighs can_serve)
open MoulinUnaided.Whole.SeedLayer (lower Taking)
open MoulinUnaided.Whole.CrsLayer (upper marks Block Supply Tell Cell2 Telling)
variable {G : Setup} {F : Face G} {It Pad Share Long α β : Type} [Fintype Pad] [Nonempty Pad] [Fintype Share] [Nonempty Share]
  [Fintype Long] [Nonempty Long]
abbrev Tests := Bool × (ℕ → Prop) × (ℕ → Prop)
variable (c₀ : Tests) (V : Taking F α) (name : Digest G → Piece) (gate : ℕ → ℕ) (ρ : Rules G)
def steps (z : St ∅ V) (x : Act (upper F)) := Any.layer (X := Unit) c₀.1 name gate c₀.2.1 c₀.2.2 ρ.nb CrsLayer.pledges x z.1.1
def host (x : Act (upper F)) (z : St ∅ V) : Code V (Reply x × St ∅ V) :=
  (fun r : (Reply x × CrsLayer.Book G (ComKeys G)) × Ground ∅ V => (r.1.1, (r.1.2, r.2), ())) <$>
    (steps c₀ V name gate ρ z x).serve (server ∅ V ρ) z.1.2
attribute [local irreducible] Engine.Shared.answer Any.layer
theorem host_eq (x) (z : St ∅ V) :
    raise ((Any.entire c₀.1 name gate c₀.2.1 c₀.2.2 V ρ).host x z) = host c₀ V name gate ρ x z := by
  refine (raise_map _ _).trans ((congrArg (_ <$> ·) (raise_inner V _)).trans ?_)
  refine (Functor.map_map _ _ _).trans ?_
  refine (congrArg (_ <$> ·) ((Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (Hop.via_serve _ _ _ _)))).trans ?_
  refine (Functor.map_map _ _ _).trans (congrArg₂ (· <$> ·) rfl ?_)
  refine congrArg (fun h => Prog.serve h (steps c₀ V name gate ρ z x) z.1.2) ?_
  funext y w
  have rd (s) : ((w.2.2.2.1 s).elim (call (R := Two (Cell2 G) V.V) (Sum.inl (Sum.inr s))) pure).via (flip V) =
      read V s w.2.2.2 := by unfold read; cases w.2.2.2.1 s <;> rfl
  have st (s) (y : Move (Low F)) : ((fun r : (y.Reply × World G) × V.σ => (r.1.1, r.1.2, r.2, w.2.2)) <$>
      V.beside ((ofCoins (Engine.Shared.answer ρ (fun _ => s) (Engine.Shared.real ρ) y w.1)).serve V.around w.2.1)).via (flip V) = step ∅ V ρ s y w := by
    refine (Hop.via_map _ _ _).trans ((congrArg (_ <$> ·) (flip_beside V _)).trans ?_)
    simp only [step, engine, left, Hop.via_map, Functor.map_map]
  cases y with
  | move y => exact st _ y
  | start j t s =>
    refine (Hop.via_bind ..).trans (congrArg₂ (· >>= ·) (rd none) (funext fun c => ?_))
    cases s
    · exact st _ _
    · exact (Hop.via_bind ..).trans (congrArg₂ (· >>= ·) (rd _) (funext fun b => st _ _))
  | block s => exact (Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (rd s))
  | ring s => cases s <;> exact (Hop.via_map _ _ _).trans (congrArg (_ <$> ·) (rd _))
  | lead m =>
    obtain ⟨w, k, _ | s, T⟩ := w
    · rfl
    · exact congrArg (Prog.via (flip V)) (if_neg fun h : m.Keys ∧ m.n < 0 => Nat.not_lt_zero _ h.2)
  | _ => rfl
abbrev game : Game F.I (Reply (F := upper F)) α :=
  ⟨St ∅ V, V.Z ⊕ Point G ⊕ Option Piece, Two V.V (Cell2 G), ν V, (Any.entire c₀.1 name gate c₀.2.1 c₀.2.2 V ρ).first,
    (Any.entire c₀.1 name gate c₀.2.1 c₀.2.2 V ρ).host, (Any.entire c₀.1 name gate c₀.2.1 c₀.2.2 V ρ).last⟩
theorem law_eq (x) (z : St ∅ V × Tb V) : (game c₀ V name gate ρ).law x z =
    (lazyT (ν V) (host c₀ V name gate ρ x z.1) z.2).map fun r => (r.1.1, r.1.2, r.2) := by
  exact congrArg (fun p => PMF.map _ (lazyT _ p z.2)) (host_eq c₀ V name gate ρ x z.1)
variable {c₀ V name gate ρ}
theorem can_of_law {x} {z : St ∅ V × Tb V} {r : Reply x × St ∅ V × Tb V} (h : r ∈ ((game c₀ V name gate ρ).law x z).support) :
    Can (ν V) (host c₀ V name gate ρ x z.1) (r.1, r.2.1) := by
  rw [law_eq] at h
  obtain ⟨y, hy, rfl⟩ := (PMF.mem_support_map_iff _ _ _).1 h
  exact ⟨_, _, hy⟩
theorem host_pass {x : Act (upper F)} {y : CrsLayer.Tell F (ComKeys G) Unit} {f : y.Reply → Reply x × CrsLayer.Book G (ComKeys G)} {z}
    (h : steps c₀ V name gate ρ z x = f <$> call y) : host c₀ V name gate ρ x z =
    (fun r => ((f r.1).1, ((f r.1).2, r.2), ())) <$> server ∅ V ρ y z.1.2 := by
  rw [host, h]
  exact (Law.bind_assoc ..).trans rfl
end MoulinUnaided.Whole.ProtocolView.Unplaced
