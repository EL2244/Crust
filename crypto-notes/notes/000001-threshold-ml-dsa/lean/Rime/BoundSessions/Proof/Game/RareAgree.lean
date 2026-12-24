import Rime.BoundSessions.Proof.Game.RarePlan
import Rime.BoundSessions.Proof.Game.Sessions.RareAgree
import Rime.Proof.Game.RareUntil
namespace Rime.BoundSessions.Model

end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model
export Rime.Model (Until Until.ask Until.bind Until.refl)
end Rime.BoundSessions.Model
namespace Rime.BoundSessions.Model.Rarely

end Rime.BoundSessions.Model.Rarely
noncomputable section
namespace Rime.BoundSessions.Model.Rarely
open Classical Finset Function Shared.Games Shared.GamesRime Common
variable {G : Setting} {T : Signer G} {α β ι : Type}
def Near (p q : Y T α) : Prop := Until Zero p.run q.run
theorem Near.refl (p : Y T α) : Near p p := Until.refl _
theorem Near.bind {p q : Y T α} {f f' : α → Y T β} (h : Near p q) (h' : ∀ a, Near (f a) (f' a)) : Near (p >>= f) (q >>= f') :=
  Until.bind (p := p.run) (q := q.run) h fun | some a => h' a | none => Until.refl _
theorem near_then {p : Y T α} {f f' : α → Y T β} (h' : ∀ a, Near (f a) (f' a)) : Near (p >>= f) (p >>= f') := (Near.refl p).bind h'
theorem near_H {x : Point G} {f f' : x.Ans → Y T β} (h : ∀ a, ¬ Zero (T := T) (.h x) a → Near (f a) (f' a)) :
    Near (H x >>= f) (H x >>= f') := Until.ask (Ora.h x) _ _ h
theorem near_test {p q : Prop} {f f' : Unit → Y T β} (hp : p) (hq : q) (h : Near (f ()) (f' ())) :
    Near (test p >>= f) (test q >>= f') := by
  unfold test; rw [if_pos hp, if_pos hq]; exact h
theorem near_mapM {f f' : ι → Y T α} (h : ∀ i, Near (f i) (f' i)) (l : List ι) : Near (l.mapM f) (l.mapM f') := by
  induction l with
  | nil => exact Near.refl _
  | cons i l ih => rw [List.mapM_cons, List.mapM_cons]; exact (h i).bind fun _ => ih.bind fun _ => Near.refl _
theorem near_ite {c : Prop} [Decidable c] {p p' q q' : Y T α} (h : Near p p') (h' : Near q q') :
    Near (if c then p else q) (if c then p' else q') := by split_ifs; exacts [h, h']

theorem hide_ne {p} (y : List Key) {pad : Fin G.width → Key} (h : ¬ Zero (T := T) (.h (.pad p)) pad) : y = [] ∨ hide y pad ≠ y := by
  rcases y with _ | ⟨a, y⟩
  · exact .inl rfl
  refine .inr fun e => h ?_
  have n := congrArg List.length e
  rw [hide, List.length_zipWith, List.length_ofFn, List.length_cons] at n
  have w : 0 < G.width := by omega
  refine ⟨⟨0, w⟩, rfl, funext fun i => xor_zero (a := a i) ?_⟩
  have := congrArg (·[0]?) e
  simp only [hide, List.getElem?_zipWith, List.getElem?_ofFn, w, List.getElem?_cons_zero, dite_true, Option.some.injEq] at this
  refine Fin.ext ?_
  rw [Fin.val_ofNat, Nat.mod_eq_of_lt (show (a i).val ^^^ (pad ⟨0, w⟩ i).val < 256 from (xor a (pad ⟨0, w⟩) i).2)]
  exact congrArg (fun k : Key => (k i).val) this
theorem box_ne {s m} (a : Key) (l : List Key) {o : B (32 * G.width)} (h : ¬ Zero (T := T) (.h (.box s m)) o) :
    xorBytes (flat (a :: l)) o.bytes ≠ flat (a :: l) := fun e => h <| by
  have n := congrArg List.length e
  simp only [xorBytes, flat, List.flatMap_cons, B.bytes, List.length_zipWith, List.length_ofFn, List.length_append] at n
  refine ⟨by omega, fun k hk => xor_zero (a := a ⟨k, hk⟩) ?_⟩
  have := congrArg (·[k.val]?) e
  have u : (flat (a :: l))[k.val]? = some (a ⟨k, hk⟩) := by
    rw [flat, List.flatMap_cons, List.getElem?_append_left (by simpa [B.bytes] using hk), B.bytes, List.getElem?_ofFn, dif_pos hk]
  have v : o.bytes[k.val]? = some (o k) := by rw [B.bytes, List.getElem?_ofFn, dif_pos k.2]
  simp only [xorBytes, List.getElem?_zipWith, u, v, Option.some.injEq] at this
  exact this
variable {ρ : Row} {W : World ρ.n}
theorem near_two (e p seed i a b c d f r) :
    Near (round (W := W) ⟨false, e⟩ p seed i (.two a b c d f) (.two r)) (round ⟨true, e⟩ p seed i (.two a b c d f) (.two r)) := by
  rw [round, round]
  iterate 6 refine near_then fun _ => ?_
  refine near_then fun ⟨rho, sid⟩ => near_then fun _ => near_then fun _ => Near.bind (near_mapM (fun j => ?_) _) fun _ => ?_
  · refine near_then fun m => ?_
    rcases W.kem.enc (r j).1.ek m with ⟨enc, key⟩
    exact near_then fun _ => near_then fun y => near_H fun _ n => near_test nofun (fun _ => hide_ne y n) (Near.refl _)
  · refine near_then fun _ => near_then fun _ => near_then fun _ => near_ite (Near.refl _) ?_
    exact near_H fun _ n => near_H fun ⟨_, _⟩ n' => near_test nofun (fun _ => ⟨n, fun k z => n' ⟨k, z⟩⟩) (Near.refl _)
theorem near_four (e p seed i a b c d f g j k l m r) : Near (round (W := W) ⟨false, e⟩ p seed i (.four a b c d f g j k l m) (.four r))
    (round ⟨true, e⟩ p seed i (.four a b c d f g j k l m) (.four r)) := by
  rw [round, round]
  iterate 11 refine near_then fun _ => ?_
  exact near_H fun _ n => near_then fun _ => near_then fun _ => near_test nofun (fun _ => box_ne _ _ n) (Near.refl _)
theorem near_round (e p seed i a r) : Near (round (W := W) ⟨false, e⟩ p seed i a r) (round ⟨true, e⟩ p seed i a r) := by
  cases a <;> cases r <;> first | exact near_two .. | exact near_four .. | exact Near.refl _
theorem alike : Alike := fun ρ W e y s => by
  cases y with
  | deliver m r =>
    rw [answer.eq_def, answer.eq_def]
    dsimp only
    split
    · exact Until.bind (near_round ..) fun _ => Until.refl _
    · exact Until.refl _
  | _ => exact Until.refl _
end Rime.BoundSessions.Model.Rarely
