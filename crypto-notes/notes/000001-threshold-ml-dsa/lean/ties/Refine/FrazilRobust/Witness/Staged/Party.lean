import Refine.FrazilRobust.Witness.Staged.Views
/-! A party with a held list in a dispute, an open list with a body, and a batch in its audit. -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Staging
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open frazil.key (Group)
open Common (Bytes)
open frazil_robust.holder (Holder)
open frazil_robust.stock (Held Ready Mark)
open frazil_robust.ahead (Ahead Nonce)
variable {g : Group} {s : items.Source} {S : ℕ} {h : Holder}

/-! ## The memory -/
def attempt (w : ℕ) (k : Mark) : Ready := ⟨⟨many 1280 0#u32, many 256 0#u64, many 256 0#u32⟩, many w 0#u16, last 0#u8, k⟩
def kit : items.Kit := ⟨0#u64, many 128 0#u8, ⟨0#u32, 0#u128⟩⟩
/-- A batch whose first items are spent and whose second ones are listed, and a batch after its pass. -/
def older (s : items.Source) : Held := ⟨last 1#u8, s, vec [none, some (attempt 1536 .Listed), none], vec [none, some (kit, .Masked)], vec [false, false], false⟩
def newer (s : items.Source) : Held :=
  ⟨last 2#u8, s, vec [some (attempt 0 .Sent), some (attempt 0 .Sent), none], vec [some (kit, .Free), some (kit, .Free)], vec [true, true], false⟩
theorem attempt_data {w k} : let a := (attempt w k).data; Sized 1280 q a.lanes.val ∧ Sized 256 P a.u.val ∧ Sized 256 (2 ^ 17) a.shown.val := by
  refine ⟨?_, ?_, ?_⟩ <;> exact many_sized (by omega) (by simp)
theorem kit_fits : FitKit g.profile kit := ⟨by simp [kit], many_sized (by omega) (by simp), by simp [kit]⟩
theorem shelf_fits (hs : Batched g s) : FitShelf g [older s, newer s] := by
  obtain ⟨a, k, c⟩ := hs.counts
  refine ⟨by simp, ?_, by simpa [older, newer, one, two] using one_two, by simp [older, newer]⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨hs.source, ⟨?_, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩, ?_⟩, hs.source, ⟨?_, fun x hx => ?_⟩, ⟨?_, fun x hx => ?_⟩, ?_⟩
  any_goals solve | simp [older, newer, toVec_val, a, k, c]
  · obtain rfl : x = attempt 1536 .Listed := by simpa [older, toVec_val] using hx
    exact ⟨attempt_data, by simp only [attempt, reduceCtorEq, if_false]; exact many_sized (by omega) (by simp)⟩
  · obtain rfl : x = (kit, .Masked) := by simpa [older, toVec_val] using hx
    exact kit_fits
  · obtain rfl : x = attempt 0 .Sent := by simpa [newer, toVec_val] using hx
    exact ⟨attempt_data, (if_pos rfl).mpr (List.eq_nil_of_length_eq_zero (many_length (by omega)))⟩
  · obtain rfl : x = (kit, .Free) := by simpa [newer, toVec_val] using hx
    exact kit_fits
theorem held_one : Shelf.held [older s, newer s] one = some (older s) := by simp [Shelf.held, Shelf.batch, List.findIdx?_cons, older, one]

/-! ## The lists -/
def listOn (g : Group) (S : ℕ) (s : items.Source) (i : ℕ) : Opened :=
  ⟨(one, i), [((one, i), (one, i))], false, i + 1, single S s i, zeros 64, zeros 64, .replicate (2 + 3 * g.profile.t.val) 0, [takenOf nothing], [0],
    [⟨zeros 64, zeros 32, .replicate g.profile.t.val 0, naught 1280, [], false⟩], clear g 1, none, 0⟩
def disputed (g : Group) (S : ℕ) (s : items.Source) : Opened := let n := g.profile.t.val - 1
  { (listOn g S s 0).shut with quarrel := some (⟨zeros 64, 1, zeros 64⟩, ⟨.replicate n 0, .replicate n 0⟩) }
theorem listOn_fits (r : Robust g.profile) (hS : Signers g S) (hs : Batched g s) {j i} (hj : S.testBit j) (hi : i < 2) : FitList g j (listOn g S s i) :=
  ⟨⟨single_public r hS hs hi, hj, rfl, fun _ => rfl⟩, ⟨rfl, by simp [listOn]⟩,
    fun _ => ⟨List.length_replicate, ⟨rfl, by simp [listOn]⟩, rfl, fun _ e => ⟨nothing, List.mem_singleton.1 e, fit_nothing⟩, rfl⟩,
    ⟨rfl, fun _ e => List.mem_singleton.1 e ▸ ⟨List.length_replicate, naught_bounded (by simp [q]), by simp⟩⟩, single_sent, by simp [listOn]⟩
theorem disputed_fits (r : Robust g.profile) (hS : Signers g S) (hs : Batched g s) {j} (hj : S.testBit j) : FitList g j (disputed g S s) :=
  have o := listOn_fits r hS hs hj two_pos
  ⟨o.tale, o.seats, fun e => absurd rfl e, o.bodies, o.sent, fun _ e => Option.some.inj e ▸
    ⟨le_rfl, rfl, rfl, List.length_replicate, List.length_replicate.trans (if_pos single_wide).symm⟩⟩

/-! ## The batch in work -/
/-- A formed nonce on planes of degree m, with n keys and a Commit of l bytes. -/
def nonce (m n l : ℕ) : Nonce := ⟨⟨many (m * 2816) 0#u64⟩, ⟨many 1280 0#u32, many 1280 0#u32, many (m * 256) 0#u64, many 256 0#u64⟩, many 30752 0#u8,
  ⟨many n (asK 0)⟩, ⟨many l 0#u8⟩, ⟨Array.repeat 32#usize 0#u8⟩⟩
/-- The last attempt is audited. -/
def work (s : items.Source) (n : Nonce) : Ahead := ⟨s, .Passed, last 2#u8, last 0#u8, vec [none, none, some n], ⟨vec []⟩, vec [2#usize], none, false, false⟩
theorem work_held {n y x} (e : x ∈ heldNonce (work s n) y) : y = 2 ∧ x = n := by
  rcases y with _ | _ | _ | y <;> simp [heldNonce, work, toVec_val] at e ⊢
  exact e.symm
theorem bench_met (r : Robust h.share.group.profile) (hs : Batched h.share.group s) : ∃ n, FitBench ⟨work s n, h, [older s, newer s]⟩ := by
  obtain ⟨a, k, c⟩ := hs.counts
  have := r.numbers
  let p := h.share.group.profile; let m := degreeOf h.keys.terms; let y := siteOf p s 2; let j := h.keys.me.val
  have m8 : m ≤ 8 := by unfold m degreeOf degree; split_ifs <;> omega
  have small : y.size p j < 2 ^ 32 := by
    obtain ⟨-, -, -, -, d⟩ := r.row
    have : p.digits.val ≤ 12 := by rw [d]; split_ifs <;> omega
    have : y.sent 0 j ≤ 1280 := by unfold Site.sent; split_ifs <;> simp [places]
    unfold Site.size; omega
  let n := nonce m (if y.members.testBit j then p.t.val else 0) (if y.members.testBit j then y.size p j else 0)
  have x : Sized (m * 2816) (2 ^ 17) n.x.val.val := many_sized (by omega) (by simp)
  have d : n.described.val.length = 30752 := many_length (by omega)
  refine ⟨n, shelf_fits hs, ⟨hs.source, ?_⟩, ⟨.inr (by simp [work, toVec_val, a]), fun i v e => ?_⟩, by simp [work, toVec_val], by simp [work, toVec_val, nats, a],
    ?_, by simp [work, toVec_val, a], fun i e => ?_⟩
  · rintro _ ⟨⟩
    refine ⟨by simp [work, toVec_val], fun v e => .inr ?_⟩
    obtain rfl : v = n := by simpa [work, toVec_val] using e
    exact ⟨d, x.1⟩
  · obtain ⟨rfl, rfl⟩ := work_held e
    exact ⟨many_sized (by omega) (by simp), many_sized (by omega) (by simp), many_length (show m * 256 < _ by omega), many_sized (by omega) (by simp),
      (many_length (by unfold p; split_ifs <;> omega)).trans (if_congr .rfl rfl rfl)⟩
  · intro v e
    have : v ∈ [older s, newer s] := List.mem_of_getElem? (Option.mem_bind_iff.1 e).choose_spec.2
    rcases List.mem_pair.1 this with rfl | rfl <;> rfl
  · obtain rfl : i = 2 := by simpa [work, toVec_val, nats] using e
    exact ⟨n, by simp [heldNonce, work, toVec_val], x, d, fun e => (many_length (by split_ifs <;> omega)).trans (if_pos e)⟩

theorem memory_met (hh : FitHolder h) : ∃ M, FitMemory M ∧ M.holder = h ∧ (∃ o ∈ M.lists, ¬ o.held ∧ o.bodies ≠ []) ∧ (∃ o ∈ M.lists, o.quarrel.isSome) ∧
    ∃ A ∈ M.work, A.stage = .Passed ∧ A.audited.val ≠ [] := by
  have r : Robust h.share.group.profile := hh.holds.share.group.row
  obtain ⟨s, hs⟩ := source_met r
  obtain ⟨S, hS, hj⟩ := signers_met r (j := h.keys.me.val) (hh.holds.keys.2.2.1 ▸ hh.holds.share.me)
  obtain ⟨n, hn⟩ := bench_met r hs
  let g := h.share.group
  refine ⟨⟨h, none, some (work s n), [older s, newer s], [disputed g S s, listOn g S s 1], 2, 6, 2, 1, (9, zeros 64, .ok [], none), none⟩,
    ⟨⟨hh, shelf_fits hs⟩, fun _ e => Option.some.inj e ▸ hn, ⟨by simp, ?_⟩, by simp [Disjoint', disputed, Opened.shut]⟩, rfl,
    ⟨listOn g S s 1, by simp, by simp [listOn]⟩, ⟨disputed g S s, by simp, rfl⟩, work s n, rfl, rfl, by simp [work, toVec_val]⟩
  simp only [List.forall_mem_cons, List.not_mem_nil, false_imp_iff, implies_true, and_true]
  refine ⟨⟨disputed_fits r hS hs hj, one_length, by simp [disputed, Opened.shut, listOn, one_length], fun e => absurd rfl e⟩,
    listOn_fits r hS hs hj one_lt_two, one_length, by simp [listOn, one_length], fun _ => ?_⟩
  simp [Owns, listOn, Shelf.attemptMark, Shelf.kitMark, Shelf.attempt, Shelf.kit, held_one]
  simp [older, toVec_val, attempt]

end Refine.FrazilRobust.Proof.Staging
