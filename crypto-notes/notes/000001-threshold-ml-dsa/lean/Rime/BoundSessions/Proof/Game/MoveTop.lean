import Rime.BoundSessions.Proof.Game.MoveCode
import Rime.BoundSessions.Proof.Game.MovePass
import Rime.BoundSessions.Proof.Game.Sessions.MoveTop
open Common.Hop
namespace Rime.BoundSessions.Model
export Rime.Model (Counts Tests setting Output counting wire)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Moves

end Rime.BoundSessions.Model.Moves
noncomputable section
namespace Rime.BoundSessions.Model.Moves
open Classical Finset Function Shared.Games Shared.GamesRime Common
open scoped ENNReal
variable {ρ : Row} {W : World ρ.n} (h : Fin ρ.n)

theorem final_core (k : Counts) (least : Prop) (weak : Bool) (f : Output ρ W) (s : State ρ W) :
    final k least weak (f, 0) s = (fun b => decide (b ∧ Within k least s)) <$> core weak f s := by
  unfold final core
  cases s.description with
  | none => simp
  | some p =>
    simp only [Option.elim_some, map_then]
    refine congrArg _ (funext fun o => ?_)
    cases o with
    | none => simp
    | some g => simp only [Option.elim_some, map_then, map_pure, and_assoc, Nat.zero_le, and_true]
def run (x : Tests) (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (weak : Bool) (A : Player Φ (Output ρ W)) : Prog Φ.Z Φ.V (Prop × State ρ W) :=
  play (setup.via Φ.text) (host x Φ) (fun f s => (·, s) <$> (core weak f s).via Φ.text) A
theorem chance_run (x : Tests) (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (k least weak) (A : Player Φ (Output ρ W)) : chance x Φ k least weak A =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k least r.2)) <$> run x Φ weak A) (fun _ => none) true).toReal := by
  unfold chance game
  rw [chance_on]
  simp only [run, play, serve_map, map_then, bind_map_left, final_core, Hop.via_map, Functor.map_map]
abbrev twin (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (sh : (o : Φ.O) → Prog Φ.Z Φ.V (Φ.Rep o))
    (t : (z : Ora (signer ρ (counting W h))) → Prog Φ.Z Φ.V z.Ans) : _root_.Rime.BoundSessions.Model.Face (signer ρ (counting W h)) := ⟨Φ.Z, Φ.V, Φ.ν, Φ.O, Φ.Rep, sh, t⟩
theorem run_over (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (a : Agrees W h) (x weak) (A : Player Φ (Output ρ W)) :
    run x (twin h Φ sh t) weak (move h A) = (fun r => (r.1, mvState h r.2)) <$> run x Φ weak A := by
  have via_face {β : Type} (p : X (signer ρ W) β) : (p.via (ren h)).via t = p.via Φ.text :=
    (via_via ..).trans (congrArg (p.via ·) (funext ht))
  have one : (setup (W := counting W h)).via t = (fun r => (r.1, mvState h r.2)) <$> (setup (W := W)).via Φ.text := by
    rw [a.1, Hop.via_map, via_face]
  have two (y s) : (fun r => (backCall h y r.1, r.2)) <$> host x (twin h Φ sh t) (mvCall h y) (mvState h s) =
      (fun r => (r.1, mvState h r.2)) <$> host x Φ y s := by
    rcases y with o | y
    · show (fun r : Φ.Rep o × _ => (r.1, r.2)) <$> (·, _) <$> sh o = _ <$> (·, _) <$> Φ.shown o
      rw [hs, Functor.map_map, Functor.map_map]
    · refine (Hop.via_map _ _ _).symm.trans ((congrArg (Prog.via _) (a.2.1 x y s)).trans ((Hop.via_map ..).trans ?_))
      exact congrArg _ (via_face _)
  rw [move_named]
  refine (congrArg (· >>= _) one).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun y => ?_)) (map_then ..).symm)
  refine (congrArg (· >>= _) (serve_named (mvOut h) (mvState h) two (A y.1) y.2)).trans ?_
  refine (bind_map_left ..).trans (Eq.trans (congrArg _ (funext fun r => ?_)) (map_then ..).symm)
  show _ <$> (core weak (mvOut h r.1) (mvState h r.2)).via t = _
  rw [a.2.2, via_face, Functor.map_map]
theorem chance_over (Φ : _root_.Rime.BoundSessions.Model.Face (signer ρ W)) (sh t) (hs : ∀ o, sh o = Φ.shown o) (ht : ∀ z, (ren h z).via t = Φ.text z)
    (a : Agrees W h) (x k weak) (A : Player Φ (Output ρ W)) : chance x (twin h Φ sh t) k False weak (move h A) =
    (lazy Φ.ν ((fun r => decide (r.1 ∧ Within k False (mvState h r.2))) <$> run x Φ weak A) (fun _ => none) true).toReal := by
  rw [chance_run, run_over h Φ sh t hs ht a, Functor.map_map]

theorem within_mv {k : Counts} {s : State ρ W} (c : Within k True s) :
    ∃ j ∈ univ \ W.C, Within k False (mvState j s) := by
  obtain ⟨a, ⟨j, hj, -, b⟩, c, d⟩ := c
  refine ⟨j, by simpa using hj, by simpa [mvState] using a, ⟨j, hj, .inr rfl, ?_⟩, ?_, fun gid => ?_⟩
  · simpa only [mvState, List.countP_map, Function.comp_def] using b
  · refine le_of_eq_of_le ?_ c
    simp only [mvState, mvLog, List.countP_map]
    exact congrArg (List.countP · _) (funext fun ⟨_, _, n⟩ => by cases n <;> rfl)
  · show (under (G := setting ρ (counting W j)) (mvLog j s.log) gid).countP _ ≤ _ ∧
      #(sessionIds (under (G := setting ρ (counting W j)) (mvLog j s.log) gid)) ≤ _
    rw [under_mv]
    refine ⟨le_of_eq_of_le ?_ (d gid).1, le_of_eq_of_le (congrArg _ ?_) (d gid).2⟩
    · rw [List.countP_map]
      exact congrArg (List.countP · _) (funext fun ⟨_, n⟩ => by cases n <;> rfl)
    · unfold sessionIds
      rw [List.filterMap_map]
      exact congrArg (fun g => (List.filterMap g _).toFinset) (funext fun ⟨_, n⟩ => by cases n <;> rfl)

theorem least_of (hA : ∀ (ρ : Row) (W : World ρ.n) h, Agrees W h) : Least := fun ρ hρ W w A hw =>
  ⟨fun x k weak => by
    have e (h) : chance x _ k False weak (moved h A) = (lazy (_root_.Rime.BoundSessions.Model.both (code w)).ν ((fun r => decide (r.1 ∧
        Within k False (mvState h r.2))) <$> run x _ weak A) (fun _ => none) true).toReal :=
      chance_over h (_root_.Rime.BoundSessions.Model.both (code w)) (_root_.Rime.BoundSessions.Model.both (code (wire h w))).shown (_root_.Rime.BoundSessions.Model.both (code (wire h w))).text (face_shown h hρ hw)
        (face_text h) (hA ..) x k weak A
    simp only [e]
    rw [chance_run]
    exact lazy_union _ _ _ (fun r : Prop × State ρ W => r.1 ∧ Within k True r.2) _
      (fun h r => r.1 ∧ Within k False (mvState h r.2)) fun r c => (within_mv c.2).imp fun j b => ⟨b.1, c.1, b.2⟩,
  fun h => ⟨wired_mv h w hw, move_bounds h A, move_sends h A⟩⟩
end Rime.BoundSessions.Model.Moves
