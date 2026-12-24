import Refine.NunatakCores.Proof.Batch.Safe.Base
import Refine.NunatakCores.Proof.Batch.Join
import Refine.NunatakCores.Proof.Batch.Deal.Base
/-! # The state at Join -/
noncomputable section
namespace Refine.NunatakCores.Prep.Sound
open Aeneas Aeneas.Std Rust nunatak_cores Refine.SeedEngine Refine.SeedEngine.Batch Classical
open seed_engine (Abort keys.Keys)
open seed_engine.program (Plan Wire Public Family)
open nunatak_cores.profile (Profile Roles)
open nunatak_cores.layout (Layout Slot Fresh Piece Origin)
open Common (Bytes)
open Refine.NunatakCores.Proof Refine.SeedEngine.Batch.Proof.Safe
open Refine.NunatakCores.Prep.Join (Fitting ofSide seenAll seenOf fitting_iff held_shaped given_facts blocks_length seen_le rankOf_isSome)
variable {sh : key.Share} {y : State} {p : Profile} {o : items.Order} {A : U32} {l : Layout} {P : Plan} {H : List items.Item} {signs : Bool}

/-- The carried items of a side are as many as the order names. -/
theorem sided_count (h : Lays p o A l P) (hf : ∀ i < attempts o * (1 + p.stages.val), Fitting p o l H signs i)
    (hl : tally o 0 true + tally o 1 true = H.length) (side : ℕ) : (ofSide H side).length = tally o side true := by
  have all : ∀ i ≤ attempts o * (1 + p.stages.val), (ofSide (H.take (seenAll o i)) side).length = seenOf o side i := by
    intro i hi
    induction i with
    | zero => simp [seenAll, seenOf, ofSide]
    | succ i ih =>
      rw [(h.even.succ hi side).2, (h.even.succ hi side).1, ← ih (by omega)]
      by_cases c : (Join.nameAt o (1 + p.stages.val) i).isSome
      · obtain ⟨z, hz, s⟩ := hf i hi c
        rw [if_pos c, List.take_add_one, hz, ofSide, List.filter_append, List.length_append]
        simp only [c, true_and, Option.toList_some, List.filter_cons, List.filter_nil, s.1, decide_eq_true_eq]
        split <;> rfl
      · simp [c]
  have := all _ le_rfl
  rwa [(h.even.last 0).2, hl, List.take_length, (h.even.last side).1] at this
theorem option_mapM_length {α β : Type} {f : α → Option β} {a : List α} {r : List β} (h : a.mapM f = some r) : r.length = a.length := by
  induction a generalizing r with
  | nil => cases h; rfl
  | cons x a ih =>
    simp only [List.mapM_cons, Option.bind_eq_bind, Option.pure_def, Option.bind_eq_some_iff, Option.some.injEq] at h
    obtain ⟨_, -, c, e, rfl⟩ := h
    simp [ih e]
theorem coarse_lengths {rid fresh n} {m : List ℕ × List ℕ} (h : coarseMasks sh rid fresh n = some m) :
    m.1.length = n * 1280 ∧ m.2.length = n * 1536 := by
  obtain ⟨a, e, rfl⟩ := Option.map_eq_some_iff.1 h
  have := option_mapM_length e
  rw [List.length_range] at this
  exact ⟨this ▸ blocks_length _ a fun _ _ => by simp [flat], this ▸ blocks_length _ a fun _ _ => by simp [flat]⟩

theorem start_facts {k salt request o held fresh l P out} (L : Lays sh.group.profile o request.preparers l P)
    (e : start sh k salt request o held fresh (.Ok (l, P)) = .ok (y, out)) :
    y.order = o ∧ y.layout = l ∧ k.me = sh.me ∧ held.length ≤ 448 ∧ (∃ h, Batch.start k salt request h P = .ok (y.x, out)) ∧
      Carries sh.group.profile y ∧ y.joint = [] ∧
      (sh.group.profile.form = .Exact → y.mask = [] ∧ y.low = []) ∧ (sh.group.profile.form = .Coarse → Masked y ∧ Lowered y) := by
  simp only [start] at e
  split at e
  · cases e
  rename_i c1
  split at e
  · cases e
  rename_i c2
  have hf := (fitting_iff L).2 c1
  obtain ⟨hl, -, me⟩ : tally o 0 true + tally o 1 true = held.length ∧ request.kid = sh.group.kid ∧ k.me = sh.me := by
    simpa only [ne_eq, not_or, not_not] using c2
  generalize e0 : Batch.start k salt request _ P = st at e
  rcases st with c | ⟨x, out'⟩
  · cases e
  have hx : x.me = k.me.val := by
    unfold Batch.start at e0
    split at e0
    · cases e0; rfl
    · cases e0
  rw [Join.ok_bind] at e
  dsimp only at e
  generalize e1 : (if o.signers.val.testBit sh.me.val = true ∧ sh.group.profile.form = .Coarse then
    coarseMasks sh x.rid fresh (attempts o) else some ([], [])) = ms at e
  rcases ms with _ | m
  · cases e
  cases e
  refine ⟨rfl, rfl, me, ?_, ⟨_, e0⟩, fun s hs side hd => ⟨by simp only [atJoin, List.length_map, List.length_range], fun v hv => ?_⟩, rfl, fun ex => ?_, fun co => ?_⟩
  · have := (seen_le o 0 (attempts o * (1 + sh.group.profile.stages.val))).2
    have : attempts o * (1 + sh.group.profile.stages.val) ≤ 64 * 7 := Nat.mul_le_mul L.even.2.2.1 L.even.2.1
    rw [← hl, ← (L.even.last 0).2]; omega
  · obtain ⟨i, hi, rfl⟩ := List.mem_map.1 hv
    replace hi : i < (givenIn (slot l s) side).length := List.mem_range.1 hi
    refine (blocks_length _ (ofSide held side) fun z hz => ?_).trans (by rw [sided_count L hf hl]; rfl)
    obtain ⟨z1, z2⟩ := List.mem_filter.1 hz
    have len := (held_shaped L hf hl z1).2.2.1
    rw [of_decide_eq_true z2, ← (given_facts L hs hd).1] at len
    have pos := (Join.size_le L.row side).2.2.2
    rw [toSlot_length, planesOf, getElem!_pos _ i (by rw [List.length_map]; omega)]
    simp [lanesOf, pos, placesIn]
  · rw [if_neg (by simp [ex])] at e1
    cases e1; exact ⟨rfl, rfl⟩
  · have key : (rankOf o.signers.val x.me).isSome → m.1.length = attempts o * 1280 ∧ m.2.length = attempts o * 1536 := fun r => by
      rw [rankOf_isSome, hx, me] at r
      rw [if_pos ⟨r, co⟩] at e1
      exact coarse_lengths e1
    exact ⟨fun r => (key r).1, fun r => (key r).2⟩

end Refine.NunatakCores.Prep.Sound
