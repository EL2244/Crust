import MoulinHelped.Adaptive.Static.Proof.AlgShift
import MoulinHelped.Adaptive.Static.Proof.Soundness.All
/-! # Shifts that move streams between honest parties of the run alone -/
open MoulinMajority.Check MoulinHelped.Adaptive.Packed
noncomputable section
variable [MoulinHelped.Adaptive.Bad]
open MoulinMajority
namespace MoulinHelped.Adaptive.Chk
open Classical Finset
open Moulin.Engine (nth)
variable {G : Setup} {t : Task G}

theorem plain_shift (hG : G.Ok) (ht : t.Ok) (hn : t.receivers = ∅) : ∃ shift, Stop.ShiftOk t false shift ∧
    ∀ δ i j, i ∉ t.parties \ G.corrupt ∨ j ∉ t.parties \ G.corrupt → shift δ i j = 0 := by
  obtain ⟨K, hK, hKw⟩ := exists_core hG ht
  refine ⟨shiftL t false K, ⟨fun δ i j u h1 h2 => shift_other K δ i j u h1 h2, fun S _ hP hS T δ =>
    ⟨fun j hj => ⟨entry_shift hG ht (.inr hn) K S.P hS T δ hj, fun hjs => points_shift hG ht (.inr hn) hK hKw hP hS T δ hj hjs⟩,
      part_shift hG ht (.inr hn) hK hKw hP hS T δ⟩⟩, fun δ i j h => ?_⟩
  by_cases hi : i ∈ K
  swap
  · exact shift_of_not δ hi j
  have hi' := mem_sdiff.1 (hK hi)
  have hj : j ∉ t.parties \ G.corrupt := h.resolve_left (not_not.2 (mem_sdiff.2 ⟨dealers_subset t hi'.1, hi'.2⟩))
  by_cases hs : j ∈ t.dealtTo false
  · refine shift_of_mv (mv_corrupt hG ht K δ hs ?_ i)
    by_contra hc
    exact hj (mem_sdiff.2 ⟨dealers_subset t (List.mem_toFinset.2 hs), hc⟩)
  · have h1 : j ∉ t.seeded false i := fun e =>
      hs (List.mem_toFinset.1 (seeded_subset hG ht false (List.mem_toFinset.1 hi'.1) (List.mem_toFinset.2 e)))
    have h2 : ¬ t.Unseeded false i j := fun e => hs e.2.1
    funext u
    simp only [shiftL_apply, shiftArc, if_neg h1, if_neg h2, ite_self]
    rfl

/-- The table on pairs inside H. -/
def inside (H : Finset (Party G)) : Table G →ₗ[Twin] Table G where
  toFun D i j := if i ∈ H ∧ j ∈ H then D i j else 0
  map_add' D D' := by funext i j; simp only [Pi.add_apply]; split_ifs <;> simp
  map_smul' a D := by funext i j; simp only [Pi.smul_apply, RingHom.id_apply]; split_ifs <;> simp
theorem inside_apply (H : Finset (Party G)) (D : Table G) (i j) : inside H D i j = if i ∈ H ∧ j ∈ H then D i j else 0 := rfl

section
variable {i : Party G} {o o' : PartyState G} (ok : Ok t) (e : ∀ j ∈ t.parties, o'.streams j = o.streams j) (er : o'.received = o.received)
theorem holders_sub (ok : Ok t) {b : Bool} {j : Party G} (h : j ∈ dealtTo t b) : j ∈ t.parties := by
  have := Halt.mem_seats.1 h
  cases b
  · exact this
  · exact (Halt.stopFacts.sizes G t ok).sizes.2.2.2.2.2.2.1 this
theorem told_sub {b : Bool} {g : ℕ} {j : Party G} (h : j ∈ toldParties t b i g) : j ∈ dealtTo t b := by
  have o : ∀ j ∈ openParties t b g, j ∈ dealtTo t b := fun j h => (List.rotate_perm _ _).subset (List.mem_of_mem_take h)
  simp only [toldParties] at h
  split_ifs at h
  · exact o j (List.mem_of_mem_erase h)
  · exact o j (List.mem_of_mem_tail h)
  · exact o j h
include ok e
theorem poly_local (b : Bool) : poly t i o' b = poly t i o b := by
  funext x g
  simp only [poly, MoulinMajority.through]
  refine sum_congr rfl fun j hj => ?_
  rw [e j (holders_sub ok (List.mem_toFinset.1 (mem_of_mem_erase (mem_sdiff.1 hj).1)))]
theorem entry_local (b : Bool) : entry t i o' b = entry t i o b := by
  funext j
  simp only [entry, poly_local ok e]
  refine congrArg (cut _) (funext fun g => ?_)
  split_ifs with h
  · rw [e j (holders_sub ok (told_sub h))]
  · rfl
theorem tie_local : tie t i o' = tie t i o := by
  funext g s
  simp only [tie, poly_local ok e]
theorem cover_local {j : Party G} (hj : j ∈ t.parties) : cover t i o' j = cover t i o j := by
  simp only [cover, tie_local ok e]
  split_ifs
  · rw [sum_congr rfl fun k hk => by rw [e k (mem_of_mem_erase hk)]]
  · rw [e j hj]
theorem told_local : toldCovers t i o' = toldCovers t i o := by
  have h (x : ℕ) : through G.point t.parties (cover t i o') x = through G.point t.parties (cover t i o) x :=
    through_congr' G.point (fun j hj => cover_local ok e hj) x
  simp only [toldCovers, tie_local ok e, h]
theorem covers_local (hi : i ∈ t.parties) : covers t i o' = covers t i o := by
  funext n
  simp only [covers, outputs]
  refine congrArg Prod.fst (sum_congr rfl fun j hj => ?_)
  split_ifs
  · rw [cover_local ok e hi]
  · rw [e j hj]
include er in
theorem points_local (b : Bool) : points t i o' b = points t i o b := by
  simp only [points, er, poly_local ok e]
  split_ifs
  · refine congrArg (fun x => cut _ (o.received b i + cut (count t b) x)) (funext fun n => ?_)
    simp only [outputs]
    refine sum_congr rfl fun j hj => ?_
    split_ifs
    · rfl
    · rw [e j hj]
  · rfl
end

theorem packed_shift (ok : Ok t) : ∃ shift, Halt.KeptShift t shift ∧
    ∀ δ i j, i ∉ t.parties \ G.corrupt ∨ j ∉ t.parties \ G.corrupt → shift δ i j = 0 := by
  obtain ⟨shift, h0, h⟩ := Halt.keptShifts Halt.stopFacts G t ok
  have off : ∀ e i j u, (∀ b, u ≠ .point b) → (inside (t.parties \ G.corrupt) ∘ₗ shift) e i j u = 0 := fun e i j u hu => by
    simp only [LinearMap.comp_apply, inside_apply]
    split_ifs
    · exact h0 e i j u hu
    · rfl
  refine ⟨inside (t.parties \ G.corrupt) ∘ₗ shift, ⟨off, fun S hS T v e he j hj => ?_⟩, fun δ i j hij => ?_⟩
  swap
  · simp only [LinearMap.comp_apply, inside_apply]
    exact if_neg fun c => hij.elim (· c.1) (· c.2)
  have B := h S hS T v e he j hj
  have same : ∀ k ∈ t.parties, (S.holds (T + (inside (t.parties \ G.corrupt) ∘ₗ shift) e) j).streams k = (S.holds (T + shift e) j).streams k := by
    intro k hk
    simp only [SessionView.holds]
    congr 1
    split_ifs with hc
    · rfl
    · have hk' : k ∈ t.parties \ G.corrupt := mem_sdiff.2 ⟨hk, hc⟩
      simp only [Pi.add_apply, LinearMap.comp_apply, inside_apply, hj, hk', and_self, if_true]
  have hp := (mem_sdiff.1 hj).1
  exact ⟨fun k u hu => Halt.keys_off S T _ (fun i j => off e i j u hu) j k, rfl, fun b => (entry_local ok same b).trans (B.entry b),
    (told_local ok same).trans B.told, fun n hn => (congrFun (covers_local ok same hp) n).trans (B.covers n hn),
    (points_local ok same rfl false).trans B.plain, (points_local ok same rfl true).trans B.kept⟩
end MoulinHelped.Adaptive.Chk
