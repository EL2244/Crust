import Rime.Proof.ExpandA.Swap
import Rime.Proof.Game.SimBase
import Rime.Proof.Shake.GroundLaw
open Common.Hop
noncomputable section
namespace Rime.Shake.Grounding
open Classical Function Shared.Games Shared.GamesRime Common Rime.Tool
variable {G : Setting} {T : Signer G} (C : Whole.Coding T) {X β : Type} (VX : X → Type) (νX : (x : X) → PMF (VX x))
theorem fixed_congr {Q Z : Type} {R : Q → Type} {V : Z → Type} (g : (z : Z) → V z) {a b : (x : Q) → Prog Z V (R x)}
    (e : ∀ x, fixed g (a x) = fixed g (b x)) (p : Prog Q R β) : fixed g (p.via a) = fixed g (p.via b) := by
  induction p with
  | ret a => rfl
  | draw p k ih => exact congrArg p.bind (funext ih)
  | ask x k ih => exact (fixed_bind g (a x) _).trans ((congrArg₂ _ (e x) (funext ih)).trans (fixed_bind g (b x) _).symm)
theorem fixed_expand {Z : Type} {V : Z → Type} (g : (z : Z) → V z) {a b : Wide.Spot → Prog Z V Wide.Stream}
    (e : ∀ x, fixed g (a x) = fixed g (b x)) (rho : Key) : fixed g (Wide.expandA a rho) = fixed g (Wide.expandA b rho) := by
  have u (c : Wide.Spot → Prog Z V Wide.Stream) : Wide.expandA c rho =
      (Wide.expandA (Z := Wide.Spot) (V := fun _ => Wide.Stream) (fun p => .ask p .ret) rho).via c := by
    rw [Wide.Swap.via_expand]; exact congrArg (Wide.expandA · rho) (funext fun p => (bind_pure _).symm)
  rw [u a, u b]; exact fixed_congr g e _
variable (g : (z : Parts T X) → Wide.Three (Rest C VX) z)
abbrev streams := Wide.byStreams (VO := Rest C VX) fun _ => False
theorem stream_eq (y : Bytes) : fixed g ((parted C VX (.inl (.inl y))).via (streams C VX)) = fixed g (joined C VX (.inl (.inl y))) := by
  have (q : Wide.Spot ⊕ Bytes) : fixed g (Prog.via (streams C VX) (match q with
      | .inl p => (.ask (.inl p) .ret : Prog (Parts T X) (Wide.Seen' (Rest C VX)) Wide.Stream) | .inr y => .ask (.inr (.inr (.inl y))) .ret)) =
      fixed g ((Prog.via halved (.ask (.inl (.inl q)) .ret : Prog (Left C X ⊕ Bytes) (Paired C VX) Wide.Stream)).via
        fun z => ofParts C VX z <$> call (toParts C z)) := by rcases q with p | y <;> rfl
  exact this (place y)
theorem matrix_eq (rho : Key) : fixed g ((parted C VX (.inr (.inl (.a rho)))).via (streams C VX)) =
    fixed g ((small C VX (.inr (.inl (.a rho)))).via (joined C VX)) := by
  have l : (parted C VX (.inr (.inl (.a rho)))).via (streams C VX) =
      Wide.expandA (fun p => .ask (.inl p) fun u => .ret u.1) rho :=
    (bind_pure (Wide.byStreams (fun _ => False) (.inr (.inl rho)))).trans (by rw [Wide.byStreams, if_neg id])
  have t : text C (.a rho) = Wide.expandA (fun p => .ask (.inl (spot p)) .ret) rho :=
    bind_pure (reads C.L (.a rho))
  rw [l, small, dif_pos (.inl ⟨rho, rfl⟩), t]
  erw [Wide.Swap.via_expand, Wide.Swap.via_expand]
  refine fixed_expand g (fun p => ?_) rho
  have := stream_eq C VX g (spot p)
  simp only [parted, place_spot] at this
  refine this.trans ?_
  exact congrArg _ ((bind_pure _).trans (bind_pure _)).symm
theorem cell_eq (S : C.Sound) (z : Ora T) (n : ∀ rho, z ≠ .a rho)
    (e : parted C VX (.inr (.inl z)) = .ask (.inr (.inr (.inr (.inr (.inl z))))) .ret)
    (t : text C z = .ask (.inr (C.code z)) fun o => .ret (C.reading (Whole.stream o) z)) :
    fixed g ((parted C VX (.inr (.inl z))).via (streams C VX)) = fixed g ((small C VX (.inr (.inl z))).via (joined C VX)) := by
  rw [e, small]
  split_ifs with h
  · have k (w : Ora T) (u : w = z) (r) : C.reading (Whole.stream (C.fill w (g (.inr (.inr (.inr (.inr (.inl w)))))) r)) z =
        g (.inr (.inr (.inr (.inr (.inl z))))) := by subst u; exact S.fill _ _ _ n
    rw [t]
    exact congrArg PMF.pure (k _ (h.resolve_left fun ⟨r, u⟩ => n r u) _).symm
  · rfl
theorem parts_eq (S : C.Sound) (z) :
    fixed g ((parted C VX z).via (streams C VX)) = fixed g ((small C VX z).via (joined C VX)) := by
  rcases z with (y | y) | z | c
  · exact (stream_eq C VX g y).trans (congrArg _ (bind_pure _).symm)
  · rfl
  · cases z with
    | a rho => exact matrix_eq C VX g rho
    | h x => exact cell_eq C VX g S _ nofun rfl rfl
    | s x => exact cell_eq C VX g S _ nofun rfl rfl
    | f x => exact cell_eq C VX g S _ nofun rfl rfl
  · rfl
theorem parted_le (S : C.Sound) [∀ z : Ora T, Countable z.Ans] [∀ x, Countable (VX x)] (p : Prog (Hash ⊕ Ora T ⊕ X) (Open C VX) Bool) :
    lazy (partsLaw C VX νX) ((p.via (parted C VX)).via (Wide.byMatrix fun _ => False)) (fun _ => none) true ≤
      lazy (laws (lawU C.L) (laws Ora.law νX)) (p.via (direct C VX)) (fun _ => none) true := by
  have : ∀ z, Countable (Wide.Three (Rest C VX) z) := by
    rintro (z | z | z | z | z | z) <;> infer_instance
  rw [direct_law, ← joined_law C VX νX S]
  refine le_of_eq_of_le (congrFun (congrArg _ (Wide.Swap.swaps tools _ Bool (Rest C VX) (restLaw C VX νX) (fun _ => False)
    (p.via (parted C VX))).symm) true) (Model.Sim.lazy_mono _ fun g => le_of_eq ?_)
  rw [Whole.via_twice, Whole.via_twice]
  exact congrFun (congrArg _ (fixed_congr g (parts_eq C VX g S) p)) true
end Rime.Shake.Grounding
