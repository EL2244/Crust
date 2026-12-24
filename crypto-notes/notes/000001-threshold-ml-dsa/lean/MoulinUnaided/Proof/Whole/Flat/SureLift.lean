import Moulin.Proof.Chain.WitShut
import Moulin.Proof.Majority.String.WholeLift
import MoulinUnaided.Proof.Shared.OneLift
import MoulinUnaided.Proof.Whole.Flat.SurePlan
open Common.Hop Moulin.Proof MoulinUnaided.Layout MoulinUnaided.Whole.DigestLayer.OnKeys
noncomputable section
namespace MoulinUnaided.Whole.Real.Listed
open Classical Shared.Games Common MoulinUnaided.Box MoulinUnaided.Join
open Moulin.Engine
open MoulinUnaided.Whole.CrsLayer (Unset)
open Shared.Gauss (Key)
open _root_.Common (Game Layer Gains Sends onBelow)
open Common.Hop (tools)
open Common.ExpandA (Apart With widen expandA shake)
open MoulinUnaided.Whole.Parts.Layouts.Wide (Spots)
open Moulin.Proof.Box (X)
variable {G : Box.Setup} {α β : Type} (l : Places) (k : Kit G) (last : α → State G → FirmUp.Book → X Bool)
attribute [local irreducible] LatticeCommit.comKeys layoutOf placing

theorem told_ora (z t) : (told l k last).host (.inl (ora l k last z)) t =
    .ask (.inr (.inl z)) fun r => .ret (some (some ((r, none), []), []), t) :=
  (host_free rfl _ t (host_ora z)).trans rfl
theorem told_coin (p t) : (told l k last).host (.inl (.free (.oracle p))) t =
    .ask (.inr (.inr (.inl p))) fun r => .ret (some r, t) :=
  (host_free rfl _ t (host_point p)).trans rfl
theorem told_string (y t) : (told l k last).host (.inl (.free (.move (.base (.inr y))))) t = (held t y).elim
    (.ask (.inr (.inr (.inr y))) fun r => .ret (some (some r, []), t)) fun r => .ret (some (some r, []), t) := by
  refine (host_free rfl _ t (host_string y)).trans ?_
  unfold held
  cases (t.2.lines 0).2.1.2.2.2.2.1 y <;> rfl
theorem spots : Spots (told l k last) (free l k last) (Whole l k last) (streamed l k last) (fun rho => .inl (ora l k last (.a rho)))
    (fun _ r => (r.bind (·.1)).elim 0 (·.1.1)) (sorted l k last) held Unset := by
  refine ⟨?_, fun z => ?_, fun z => ?_, fun β p => ?_, fun _ => rfl, fun rho t => ⟨fun A => some (some ((A, none), []), []),
    (congrArg (fun p => (raise p).via (sorted l k last)) (told_ora l k last _ t)).trans rfl, fun _ => rfl⟩,
    fun c ok e => ?_⟩
  · rintro (z | p | x)
    exacts [Chain.countableAns z, (inferInstance : Countable (Val (eng G))), (inferInstance : Countable CrsLayer.Block)]
  · rcases z with (_ | _ | _) | _ <;> exact (bind_pure _).symm
  · rcases z with (_ | _ | _) | _ <;> exact ⟨le_rfl, fun _ => trivial⟩
  · let e : (told l k last).Z → Key ⊕ (told l k last).Z := fun | .inl (.a rho) => .inl rho | z => .inr z
    let m : (z : (told l k last).Z) → ExpandA.Apart (told l k last).V (e z) → (told l k last).V z := fun
      | .inl (.a _) => id | .inl (.h _) => id | .inl (.tie ..) => id | .inr _ => id
    refine Eq.trans ?_ (tools.tables.1 _ _ β (told l k last).V (ExpandA.Apart (told l k last).V) _ (laws (fun _ => unif Mat) (told l k last).ν)
      e m p (fun a b h => ?_) fun z => by rcases z with (_ | _ | _) | _ <;> exact PMF.map_id _)
    · congr 2; funext z; rcases z with (_ | _ | _) | _ <;> rfl
    · rcases a with (_ | _ | _) | _ <;> rcases b with (_ | _ | _) | _ <;> first | cases h; rfl | cases h
  · rcases c with (_ | _ | ((((⟨y, hy⟩ | _ | _) | y) | _ | _ | _ | _ | _ | _) | p) | _) | _ <;> try cases e
    · cases y <;> try cases e
      rename_i z
      refine ⟨.inl z, fun r => some (some ((r, none), []), []), fun _ => none, fun _ _ => rfl, fun t => (congrArg
        (fun p => (raise p).via (sorted l k last)) (told_ora l k last z t)).trans ?_⟩
      cases z
      exacts [rfl, (ok _ rfl).elim, rfl]
    · refine ⟨.inr (.inr y), fun r => some (some r, []), fun d => (d y).map fun r => some (some r, []),
        fun d h => congrArg (Option.map _) (h y), fun t => (congrArg (fun p => (raise p).via (sorted l k last))
          (told_string l k last y t)).trans ?_⟩
      dsimp only
      cases held t y <;> rfl
    · exact ⟨.inr (.inl p), fun r => some r, fun _ => none, fun _ _ => rfl, fun t =>
        (congrArg (fun p => (raise p).via (sorted l k last)) (told_coin l k last p t)).trans rfl⟩
end MoulinUnaided.Whole.Real.Listed
