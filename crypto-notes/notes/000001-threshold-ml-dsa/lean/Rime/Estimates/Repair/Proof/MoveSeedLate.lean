import Rime.Estimates.Repair.Proof.MoveSeedEarly
open Common.Hop
noncomputable section
set_option linter.unusedTactic false
set_option linter.unreachableTactic false
set_option linter.unusedSimpArgs false
namespace Rime.Estimates.Repair.Moves.Seed
open Classical Finset Function Shared.Games Shared.GamesRime Common
open Rime.Estimates.Repair.Still.Keygen (Cell SeedUse)
variable {G : Setting} {T : Signer G} [M : Caps]
def lateRead : (y : KCall G ⊕ Rest T) → Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) (Two (KReply G) Rest.Ans y)
  | .inl (.ask k x) => call (Sum.inr (Keyed.Cell.base k x)) | .inl (.eval i x _) => call (Sum.inr (Keyed.Cell.own i x))
  | .inl (.show _) => pure 0 | .inr z => call (Sum.inl z)
def rank (a : Hand G) : ℕ := Fintype.equivFin (Hand G) a
def ownSpot : Hand G → Use G → Z3 T
  | .inl i, .seed x => .inr (.inr (Cell.seed i x)) | .inr k, .seed x => .inl (Spot.fresh k.1 x)
  | a, .mend gid x => .inl (Spot.mend a.home gid x)
def spot3 : Rest T ⊕ KCell G → Z3 T
  | .inl z => .inr (.inl z.1) | .inr (.base k u) => .inr (.inl (.h (u.pt k))) | .inr (.own a u) => ownSpot a u
  | .inr (.name a) => .inl (Spot.key (rank a))
def back3 : (z : Rest T ⊕ KCell G) → V3 T (spot3 z) → Two Rest.Ans (KAns G) z
  | .inl _, v
  | .inr (.base _ (.seed .host)), v | .inr (.base _ (.seed (.run ..))), v | .inr (.base _ (.seed (.mac ..))), v
  | .inr (.base _ (.seed (.box _))), v | .inr (.base _ (.mend ..)), v
  | .inr (.own (.inl _) (.seed .host)), v
  | .inr (.own (.inl _) (.seed (.run ..))), v
  | .inr (.own (.inl _) (.seed (.mac ..))), v
  | .inr (.own (.inl _) (.seed (.box _))), v
  | .inr (.own (.inl _) (.mend ..)), v
  | .inr (.own (.inr _) (.seed .host)), v
  | .inr (.own (.inr _) (.seed (.run ..))), v
  | .inr (.own (.inr _) (.seed (.mac ..))), v
  | .inr (.own (.inr _) (.seed (.box _))), v
  | .inr (.own (.inr _) (.mend ..)), v
  | .inr (.name _), v => v
theorem home_inj : Injective (Hand.home (G := G)) := by
  rintro (i | k) (i' | k') h <;> simp only [Hand.home, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq] at h
  · rw [h]
  · rw [Fin.ext h]
theorem ownSpot_inj {a a' : Hand G} {u u' : Use G} (h : ownSpot (T := T) a u = ownSpot a' u') : a = a' ∧ u = u' := by
  rcases a with i | k <;> rcases a' with i' | k' <;> rcases u with x | ⟨gid, y⟩ <;> rcases u' with x' | ⟨gid', y'⟩ <;>
    simp only [ownSpot, Sum.inl.injEq, Sum.inr.injEq, reduceCtorEq, Cell.seed.injEq, Spot.fresh.injEq, Spot.mend.injEq] at h
  all_goals first
    | (obtain ⟨rfl, rfl⟩ := h; exact ⟨rfl, rfl⟩)
    | (obtain ⟨h1, rfl⟩ := h; exact ⟨by rw [Fin.ext h1], rfl⟩)
    | (obtain ⟨h1, rfl, rfl⟩ := h; exact ⟨home_inj h1, rfl⟩)
theorem rank_inj : Injective (rank (G := G)) := fun _ _ h => (Fintype.equivFin _).injective (Fin.ext h)
theorem spot3_inj : Injective (spot3 (T := T)) := by
  rintro (⟨z, hz⟩ | (⟨k, u⟩ | ⟨a, u⟩ | a)) (⟨z', hz'⟩ | (⟨k', u'⟩ | ⟨a', u'⟩ | a')) h
  · simp only [spot3, Sum.inr.injEq, Sum.inl.injEq] at h; exact congrArg _ (Subtype.ext h)
  · simp only [spot3, Sum.inr.injEq, Sum.inl.injEq] at h; subst h; exact (pt_free _ _ hz).elim
  · rcases a' with i | k' <;> rcases u' with (_ | _ | _ | _) | _ <;> simp [spot3, ownSpot] at h
  · simp [spot3] at h
  · simp only [spot3, Sum.inr.injEq, Sum.inl.injEq] at h; subst h; exact (pt_free _ _ hz').elim
  · simp only [spot3, Sum.inr.injEq, Sum.inl.injEq, Ora.h.injEq] at h; obtain ⟨rfl, rfl⟩ := pt_inj h; rfl
  · rcases a' with i | k' <;> rcases u' with (_ | _ | _ | _) | _ <;> simp [spot3, ownSpot] at h
  · simp [spot3] at h
  · rcases a with i | k <;> rcases u with (_ | _ | _ | _) | _ <;> simp [spot3, ownSpot] at h
  · rcases a with i | k <;> rcases u with (_ | _ | _ | _) | _ <;> simp [spot3, ownSpot] at h
  · obtain ⟨rfl, rfl⟩ := ownSpot_inj h; rfl
  · rcases a with i | k <;> rcases u with (_ | _ | _ | _) | _ <;> simp [spot3, ownSpot] at h
  · simp [spot3] at h
  · simp [spot3] at h
  · rcases a' with i | k' <;> rcases u' with (_ | _ | _ | _) | _ <;> simp [spot3, ownSpot] at h
  · simp only [spot3, Sum.inl.injEq, Spot.key.injEq] at h; rw [rank_inj h]
theorem spot3_law (tl : Tools) (p : Prog (Rest T ⊕ KCell G) (Two Rest.Ans (KAns G)) Bool) :
    lazy law3 (p.via fun z => back3 z <$> call (spot3 z)) (fun _ => none) =
      lazy (laws (fun z : Rest T => z.1.law) (Keyed.Cell.law Use.law)) p fun _ => none :=
  tl.tables.1 _ _ _ _ (V3 T) _ law3 spot3 back3 p spot3_inj
    (by rintro (z | (⟨k, (_ | _ | _ | _) | _⟩ | ⟨(i | k), (_ | _ | _ | _) | _⟩ | _)) <;> exact PMF.map_id _)
theorem late_eq (tl : Tools) (c : Win) (A : Attacker T) :
    (Keyed.late (may G) Use.law).chance ((toKeyed T c).run A) = (hidden T c).chance A := by
  refine (over_box c _ _ lateRead (fun _ _ => rfl) (fun _ _ => rfl) (fun _ => rfl) A).trans ?_
  rw [← spot3_law tl, played_via, played_via, hidden, chance_on]
  refine congrArg (fun p => (lazy law3 p (fun _ => none) true).toReal) ?_
  show played c _ _ A = played c base3 route3 A
  congr 1
  · funext z; rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
  · funext h z
    rcases h with i | k
    · rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
    · by_cases hk : k < M.devices
      · simp only [hon, route3, hand, hk, dif_pos]
        rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
      · simp only [hon, route3, hand, hk, dif_neg, not_false_eq_true]
        rcases z with x | _ | _ | _ <;> (try cases x) <;> rfl
end Rime.Estimates.Repair.Moves.Seed
