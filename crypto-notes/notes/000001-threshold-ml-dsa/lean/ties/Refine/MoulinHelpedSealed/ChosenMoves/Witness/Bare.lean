import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Starts
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Controls
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Beside
import Refine.MoulinHelpedSealed.ChosenMoves.Witness.Limits
/-! # A move from T parties with one honest party -/
noncomputable section
namespace Refine.MoulinHelpedSealed.ChosenMoves
open Rust hiding le
open Classical Finset Function Common Common.Threshold MoulinHelped Shared.Games Moulin.Proof Aeneas.Std moulin_majority
open MoulinHelped.Sealed.OnBytes.ChosenMoves MoulinHelped.Sealed.OnBytes.ChosenMoves.Making
open Refine.Helped (Tables part slice)
def pair : Finset (Party eight) := {⟨0, by decide⟩, ⟨1, by decide⟩}
theorem bare_ok (rho v) : (MoulinHelped.Task.reshare (G := eight) pair ⟨0, 0, 0, rho, v⟩ 1).Ok :=
  ⟨(by decide : pair ⊆ eight.members 0), (by decide : pair.Nonempty), (by decide : 2 ≤ #pair), one_ne_zero, rfl, by decide⟩
theorem bare_takes (rho v i) : Takes (fun j => (Refine.Helped.Witness.scheme.gen (seedsAt j)).1) Refine.Helped.Witness.scheme i (.reshare pair ⟨0, 0, 0, rho, v⟩ 1) (four 0, four 4) := by
  refine ⟨four_lists honest_seeds zero_le_one 0, four_lists honest_seeds le_rfl 0, fun a _ b _ e => ?_, fun j _ => ?_⟩
  · have u : a.val < 8 := a.2; have v : b.val < 8 := b.2
    exact Fin.ext (rep_inj (by omega) (by omega) (((both_keys a).symm.trans e).trans (both_keys b)))
  · show (Making.keyAt (if _ then four 4 else four 0) j).length = 1568
    split_ifs <;> rw [four_key] <;> exact List.length_replicate
def apartAt (c : Bytes) : Tables := { Refine.Helped.Witness.tables with fn := fun | .hash y => fun _ => if y = c then 0 else 1 | .g .. => 0 | .prf .. => 0 }
theorem apartAt_call (c y : Bytes) : (apartAt c).call (.hash y) 0 = if y = c then 0 else 1 := rfl
def apart : Tables := apartAt (MoulinHelped.encode [MoulinHelped.label "cohort", four 0])
theorem apart_at (y : Bytes) : apart.hashOf "cohort" [y] 0 = if MoulinHelped.encode [MoulinHelped.label "cohort", y] = MoulinHelped.encode [MoulinHelped.label "cohort", four 0] then 0 else 1 := by
  rw [Tables.hashOf, apart, apartAt_call]
theorem apart_ne : apart.hashOf "cohort" [four 0] ≠ apart.hashOf "cohort" [four 4] := fun e => by
  have ne : MoulinHelped.encode [MoulinHelped.label "cohort", four 4] ≠ MoulinHelped.encode [MoulinHelped.label "cohort", four 0] := fun h => by
    have := Refine.Helped.Code.encode_inj_of_lengths (p := [MoulinHelped.label "cohort", four 4]) (q := [MoulinHelped.label "cohort", four 0]) (by simp only [List.map_cons, List.map_nil, four_size]) h
    have e : four 4 = four 0 := (List.cons.inj (List.cons.inj this).2).1
    have := (four_key 4 0 ⟨0, by decide⟩).symm.trans ((congrArg (Making.keyAt · (⟨0, by decide⟩ : Party eight)) e).trans (four_key 0 0 ⟨0, by decide⟩))
    exact absurd (rep_inj (by decide) (by decide) this) (by decide)
  have := congrFun e 0
  rw [apart_at, apart_at, if_pos rfl, if_neg ne] at this; cases this
theorem bare_of (starts : Starts) : Bare := fun wide => ⟨eight, Refine.Helped.Witness.scheme, pair, seedsAt, four 0, four 4, ⟨1, by decide⟩, eight_suits wide, by decide, by decide, by decide,
  fun rho v => ⟨bare_ok rho v, bare_takes rho v _⟩, ⟨apart, rfl, apart_ne⟩, fun X hedge rho v period u hK hh => by
    have tk : Takes (fun j => (X.K.gen (seedsAt j)).1) X.K ⟨1, by decide⟩ (.reshare pair ⟨0, 0, 0, rho, v⟩ 1) (four 0, four 4) := by rw [hK]; exact bare_takes rho v _
    obtain ⟨x, y, w, s, b, n, h₁, h₂, -⟩ := (starts eight X seedsAt hedge pair ⟨0, 0, 0, rho, v⟩ 1 (List.replicate 64 0) (four 0) (four 4) ⟨1, by decide⟩ period u (hK ▸ eight_suits wide) (by decide)
      (bare_ok rho v) tk (by rw [hK]; exact new_alone) hh List.length_replicate).2 (by decide)
    exact ⟨x, y, w, n, h₁, h₂⟩⟩
end Refine.MoulinHelpedSealed.ChosenMoves
