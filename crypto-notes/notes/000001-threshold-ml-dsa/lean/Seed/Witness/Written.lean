import Seed.Witness.SessionFrame
import Seed.Witness.PhaseHost
/-! # An order and a decoder that are written out

Over Z_3329, the order takes the lowest points of a set. The decoder interpolates through the f + 1 lowest senders, and
it accepts if more than 2f senders speak and all lie on the result. It is sound for session and keys phase and reads
true points. It corrects no error. -/
noncomputable section
namespace Seed.Witness.Written
open Classical Finset Seed.Phase

/-- The points 0 to 3328, in this order. -/
def rising : List Zp := List.finRange 3329
/-- The n lowest points of M. -/
def lowest (n : ℕ) (M : Finset Zp) : Finset Zp := ((rising.filter (· ∈ M)).take n).toFinset
theorem lowest_spec {n : ℕ} {M : Finset Zp} (h : n ≤ #M) : lowest n M ⊆ M ∧ #(lowest n M) = n := by
  have nd : rising.Nodup := List.nodup_finRange 3329
  have all : ∀ x, x ∈ rising := List.mem_finRange (n := 3329)
  unfold lowest
  generalize rising = l at nd all
  have e : (l.filter (· ∈ M)).toFinset = M := by ext x; simp [all]
  refine ⟨fun x hx => of_decide_eq_true (List.mem_filter.1 (List.mem_of_mem_take (List.mem_toFinset.1 hx))).2, ?_⟩
  rw [List.toFinset_card_of_nodup ((nd.filter _).sublist (List.take_sublist ..)), List.length_take_of_le]
  rwa [← List.toFinset_card_of_nodup (nd.filter _), e]

variable {M I : Type} [AddCommGroup M] [Module Zp M] (f : ℕ)
def interp (y : Zp → Option M) : Option (Zp → M) :=
  let J : Finset Zp := {j | (y j).isSome}
  let W := through (lowest (f + 1) J) fun j => (y j).getD 0
  if 2 * f < #J ∧ ∀ j ∈ J, y j = some (W j) then some W else none
theorem interp_sound : Game.Sound (F := Zp) (M := M) f (interp f) := fun y W h => by
  simp only [interp] at h
  split_ifs at h with c
  obtain rfl := Option.some.inj h
  obtain ⟨J, h1, h2⟩ := exists_subset_card_eq (Nat.succ_le_of_lt c.1)
  exact ⟨low_through (lowest_spec (by omega)).2.le _, J, h2, fun i hi => c.2 i (h1 hi)⟩
theorem interp_true {y : Zp → Option M} {W : Zp → M} {J : Finset Zp} (hW : Low f W) (hJ : 2 * f < #J)
    (on : ∀ j ∈ J, y j = some (W j)) (off : ∀ j ∉ J, y j = none) : interp f y = some W := by
  obtain ⟨h1, h2⟩ := lowest_spec (n := f + 1) (M := J) (by omega)
  have eJ : ({j | (y j).isSome} : Finset Zp) = J := by
    ext j
    by_cases c : j ∈ J
    · simp [on j c, c]
    · simp [off j c, c]
  have eW : through (lowest (f + 1) J) (fun j => (y j).getD 0) = W := funext fun x =>
    (Uq.through_congr (fun j hj => by rw [on j (h1 hj)]; rfl) x).trans (Uq.through_poly hW.poly h2.ge x)
  simp only [interp, eJ, eW]
  exact if_pos ⟨hJ, on⟩
/-- It refuses if more than f senders lie on W and one sender does not. -/
theorem interp_refuses {y : Zp → Option M} {W : Zp → M} {J : Finset Zp} (hW : Low f W) (hJ : f < #J)
    (on : ∀ j ∈ J, y j = some (W j)) {i x} (hi : y i = some x) (off : x ≠ W i) : interp f y = none := by
  by_contra e
  obtain ⟨W', h⟩ := Option.ne_none_iff_exists'.1 e
  have lo := (interp_sound f y W' h).1
  simp only [interp] at h
  split_ifs at h with c
  rw [Option.some.inj h] at c
  obtain rfl := hW.ext lo hJ fun j hj => Option.some.inj ((on j hj).symm.trans (c.2 j (by simp [on j hj])))
  exact off (Option.some.inj (hi.symm.trans (c.2 i (by simp [hi]))))
theorem interp_reads : Phase.Host.Reads (F := Zp) (M := M) f (interp f) := fun _ _ hW hJ =>
  interp_true f hW hJ (fun _ c => if_pos c) fun _ c => if_neg c
theorem session_sound : Seed.Session.Sound (F := Zp) (I := I) f (interp f) := fun y W h i =>
  let ⟨lo, J, a, b⟩ := interp_sound f y W h
  ⟨lo.apply i, J, a, fun j hj => ⟨_, b j hj, rfl⟩⟩
theorem session_finds : Session.Finds (F := Zp) (I := I) f (interp f) := fun W _ hW hJ =>
  Option.isSome_iff_exists.2 ⟨W, interp_true f (low_pi hW) hJ (fun _ c => if_pos c) fun _ c => if_neg c⟩
attribute [irreducible] lowest interp
end Seed.Witness.Written
