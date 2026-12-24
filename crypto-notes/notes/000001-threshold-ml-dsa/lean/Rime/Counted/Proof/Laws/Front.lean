import Rime.Counted.Proof.Flat
import Rime.Counted.Proof.Laws.Maps
import Rime.Proof.Game.Relay
import Rime.Proof.Tools.All
open Rime.Model
noncomputable section
set_option synthInstance.maxSize 2000
set_option maxRecDepth 20000
namespace Rime.Counted.Laws
open Classical Function Common Rime.Keygen Rime.Counted.Library.Programs
open Rime
open Common (Bytes Mat Vec Fq Out Prog unif call)
open Rime.Model (Keys)
open Rime.Shake (Hash spot toSpots toMat typedOf)
open Quantum (Same)
variable (x : Caps)

abbrev Tops : Bytes ⊕ Wide.Spot ⊕ Bytes → Type := Two (fun _ => Wide.Stream) (Two (fun _ => Wide.Full) fun _ => B x.L)
@[reducible] def front : Layer (Keys x.ρ x.W) (Replies (Shake.full x.C)) (Output x.ρ x.W) (Keys x.ρ x.W)
    (Upper x.ρ x.W (Ora.Ans (T := x.T))) (Output x.ρ x.W) where
  σ := Unit
  Z := Bytes ⊕ Wide.Spot ⊕ Bytes
  V := Tops x
  ν := laws (fun _ => unif _) (laws (fun _ => unif _) fun _ => unif _)
  first vk := pure (vk, ())
  host
    | .inl (.inl y), s => @dite _ (∃ p, spot p = y) (propDecidable _) (fun h => .ask (.inl (.inl (.a h.choose.1))) fun A =>
        .ask (.inr (.inr (.inl h.choose))) fun u => .ret (Wide.fill (Wide.ntt (A h.choose.2.1 h.choose.2.2)) u.1, s))
      fun _ => .ask (.inr (.inl y)) fun r => .ret (r, s)
    | .inl (.inr y), s => .ask (.inl (.inl (x.C.sort y))) fun a => .ask (.inr (.inr (.inr y))) fun r => .ret (x.C.fill _ a r, s)
    | .inr y, s => .ask (.inl (.inr y)) fun r => .ret (r, s)
  last f _ := pure f
theorem front_pos {y} (h : ∃ p, spot p = y) (s) : (front x).host (.inl (.inl y)) s = .ask (.inl (.inl (.a h.choose.1))) fun A =>
    .ask (.inr (.inr (.inl h.choose))) fun u => .ret (Wide.fill (Wide.ntt (A h.choose.2.1 h.choose.2.2)) u.1, s) := by dsimp only; rw [dif_pos h]
theorem front_neg {y} (h : ¬ ∃ p, spot p = y) (s) : (front x).host (.inl (.inl y)) s = .ask (.inr (.inl y)) fun r => .ret (r, s) := by
  dsimp only; rw [dif_neg h]
abbrev heldFront := ((((toSpots x.C).comp (toMat x.C)).comp (Model.down x.ρ x.W _)).comp (toBytes x.C true)).comp (Whole.toTyped x.C true)
theorem heldFront_run (D) : (heldFront x).run D = typedOf (w := wire x.suite) D := by
  simp only [tools.composes _ _ _ _ _ _ _ _ _ _ _ _ _ _ _]; rfl
def frontAt : (heldFront x).Z → ((front x).comp (send x)).Z
  | .inl (.inl (.inl (.inl y))) => .inl (.inl y) | .inl (.inl (.inl (.inr p))) => .inl (.inr (.inl p)) | .inr y => .inl (.inr (.inr y))
  | .inl (.inl (.inr e)) | .inl (.inr e) => e.elim
def frontOf : (z : (heldFront x).Z) → ((front x).comp (send x)).V (frontAt x z) → (heldFront x).V z
  | .inl (.inl (.inl (.inl _))), v | .inl (.inl (.inl (.inr _))), v | .inr _, v => v | .inl (.inl (.inr e)), _ | .inl (.inr e), _ => e.elim
theorem front_maps : Maps (heldFront x) ((front x).comp (send x)) (fun s => ((), s.1.1.2)) fun z => frontOf x z <$> call (frontAt x z) where
  first _ := rfl
  last _ _ := rfl
  host z s := by
    rcases z with (y | y) | y
    · dsimp only [heldFront, Layer.comp, Law.nest, toSpots]
      rcases Classical.em (∃ p, spot p = y) with h | h
      · rw [dif_pos h, dif_pos h]; rfl
      · rw [dif_neg h, dif_neg h]; rfl
    · rfl
    · obtain ⟨⟨⟨⟨_, _⟩, t⟩, _⟩, _⟩ := s
      dsimp only [heldFront, Layer.comp, Law.nest, toSpots, toMat, Wide.narrow, Model.down, send, Prog.serve, Layer.inner, map_eq, Prog.bind, right]
      rcases y with p | j | ⟨m, r⟩ | ⟨j, r⟩ | ⟨j, gid⟩ | ⟨m, _ | _ | _ | _⟩ <;> unfold relay
      · dsimp only; split_ifs <;> rfl
      iterate 5 rfl
      · dsimp only; split
        · exact congrArg (Prog.ask _) (funext fun | some _ => rfl | none => rfl)
        · rfl
      all_goals dsimp only; split <;> rfl
theorem front_same (D vk) : _root_.Quantum.Same (typedOf (w := wire x.suite) D vk) ((send x).run ((front x).run D) vk) := by
  rw [← heldFront_run, ← tools.composes]
  refine (front_maps x).same (P := fun _ => True) ⟨fun _ => Within.all _ ?_, fun _ _ => Within.all _ ?_, fun _ _ => Within.all _ ?_⟩
    (Parts.single (fun _ _ => rfl) (fun z _ => ?_) fun z z' _ _ e => ?_) D vk
  iterate 3 rintro (_ | _) <;> trivial
  · rcases z with (((y | y) | e) | e) | y <;> first | exact e.elim | exact PMF.map_id _
  · rcases z with (((y | y) | a) | a) | y <;> rcases z' with (((y' | y') | b) | b) | y' <;>
      first | exact a.elim | exact b.elim | (cases e; rfl) | cases e
theorem front_sends {D N} (h : Sends Sum.isLeft D N) : Sends Sum.isLeft ((front x).run D) N := fun i => by
  rw [← one_mul N]
  refine Small.calls_run (front x) _ _ 1 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
  rintro ((y | y) | y) s
  · exact (Classical.em (∃ p, spot p = y)).elim
      (fun h => (front_pos x h s).symm ▸ ⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩) fun h => (front_neg x h s).symm ▸ ⟨le_rfl, fun _ => trivial⟩
  exacts [⟨le_rfl, fun _ => ⟨le_rfl, fun _ => trivial⟩⟩, ⟨le_rfl, fun _ => trivial⟩]
theorem send_sends {A N} (h : Sends Sum.isLeft A N) : Sends Rime.Call.isOra ((send x).run A) (2 * N) := fun i => by
  refine Small.calls_run (send x) _ _ 2 (fun _ => trivial) ?_ (fun _ _ => trivial) h i
  rintro (z | y) s
  · exact ⟨le_rfl, fun _ => trivial⟩
  · refine Law.calls_mono (Hop.calls_via (k := 1) (Small.relay_calls Sum.isRight 2 (fun _ => le_rfl) (fun _ _ => rfl) y s) ?_) le_rfl
    rintro ((z | y) | e)
    exacts [⟨le_rfl, fun _ => trivial⟩, ⟨Bool.toNat_le _, fun _ => trivial⟩, e.elim]
end Rime.Counted.Laws
