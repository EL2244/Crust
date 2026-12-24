import Refine.FrazilRobust.Witness.Staged.Views
/-! A coordinator in a list, with one opened body. -/
noncomputable section
namespace Refine.FrazilRobust.Proof.Staging
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Script (word vec)
open Refine.SeedEngine.Large (P)
open frazil.key (Group)
open Common (Bytes)
open frazil_robust.watch (Kept Stored)
open seed_engine.keys (Terms)
variable {g : Group} {s : items.Source} {S : ℕ}

def kept : Kept := ⟨many 1280 0#u32, many 1536 0#u16, last 0#u8, many 256 0#u32⟩
/-- The last attempt was audited. -/
def stored (s : items.Source) : Stored := ⟨last 1#u8, s, vec [some kept, some kept, none], vec [⟨0#u32, 0#u128⟩, ⟨0#u32, 0#u128⟩]⟩
def voice (g : Group) : Voice := ⟨clear g 2, [(.replicate g.profile.t.val 0, zeros 64)], some (zeros 64), zeros 32, []⟩
def course (g : Group) (S : ℕ) (s : items.Source) : Course :=
  ⟨double S s, zeros 64, (one, 0), [((one, 0), (one, 0)), ((one, 1), (one, 1))], [(zeros 64, (one, 0)), (zeros 64, (one, 1))], [nothing, nothing],
    .replicate g.profile.t.val (voice g), 0, none, 0, []⟩
def office (g : Group) (S : ℕ) (s : items.Source) : Office := let n := g.profile.n.val
  ⟨{ width := 1#usize, ahead := 1#usize, least := 1#usize, length := 2#usize }, zeros 32, 1, false, 0, [], .replicate n 0, [(stored s, 6, everyone g.profile)],
    [[], [], [(one, 1)]], .replicate n [], 9, S, .replicate n 1, everyone g.profile, .list (course g S s), none, some (zeros 64), true, [], .replicate n [],
    .replicate n [], ⟨Script.set (everyone g.profile), Script.set (everyone g.profile), 1#usize, false⟩, [], ⟨1, 2, 1, 1, 0, 0, [0, 0, 0], 0, 0, 0, 0⟩⟩

theorem course_opened (h : Robust g.profile) : (course g S s).opened = 1 := by
  have := h.numbers
  simp [Course.opened, course, show 0 < g.profile.t.val by omega, voice]
theorem course_waits (h : Robust g.profile) (hS : Signers g S) (hs : Batched g s) : Waits g (course g S s) := by
  refine ⟨⟨⟨double_public h hS hs, rfl, rfl, hS.2⟩, ⟨one_length, rfl, rfl, rfl, by simp [course], by simp [course]⟩, ⟨rfl, by simp [course], by simp [course]⟩,
    List.length_replicate, fun v hv => ?_⟩, course_opened h, rfl, rfl, fun _ v hv => ?_⟩
  all_goals rw [List.eq_of_mem_replicate hv]
  · refine ⟨(course_opened h).symm, by simp [voice], ?_⟩
    simp only [show (course g S s).tale.steps ≠ [] from List.cons_ne_nil _ _, if_true, ne_eq, not_false_eq_true]
    exact double_sent
  · rfl
theorem stored_fits (hs : Batched g s) : FitStored g (stored s) := by
  obtain ⟨a, k, -⟩ := hs.counts
  refine ⟨hs.source, by simp [stored, toVec_val, a], fun x hx => ?_, by simp [stored, toVec_val, k], by simp [stored, toVec_val]⟩
  obtain rfl : x = kept := by simpa [stored, toVec_val] using hx
  refine ⟨?_, ?_, ?_⟩ <;> exact many_sized (by omega) (by simp)
theorem office_stored (i : ℕ) : (office g S s).stored (one, i) = some (stored s, 6, everyone g.profile) := by
  simp [Office.stored, Office.place, office, stored, one, List.findIdx?_cons]
theorem office_fits {t : Terms} (hg : FirmGroup g) (v : Valid t) (u : Serves t g.profile) (hS : Signers g S) (hs : Batched g s) :
    FitOffice g t ⟨[], .replicate g.profile.n.val [], []⟩ (office g S s) ∧ Room (office g S s) := by
  have h : Robust g.profile := hg.row
  have := h.numbers
  obtain ⟨a, k, c⟩ := hs.counts
  have e : (Script.set (everyone g.profile)).val = everyone g.profile :=
    Nat.mod_eq_of_lt (everyone_lt.trans_le (Nat.pow_le_pow_right (by omega) (show _ ≤ 32 by omega)))
  have i0 : (office g S s).items 0 = [(one, 0), (one, 1)] := rfl
  have i1 : (office g S s).items 1 = [(one, 0), (one, 1)] := rfl
  have i2 : (office g S s).items 2 = [(one, 1), (one, 0)] := rfl
  refine ⟨⟨⟨hg, v, u, by simp, by simp [Scheduled, office], by simp [Chooses, office, e, everyone_lt]⟩, by simp [office],
    by simp [office, hS.2, show card 0 = 0 by decide], ⟨by simp [office], fun _ j hj => ?_⟩, ⟨rfl, by simp [office], by simp [office], fun b hb => ?_⟩, ⟨fun n hn => ?_, ?_, ?_, ?_⟩,
    .inl ⟨course_waits h hS hs, rfl, rfl, by simp [office]⟩, by simp [office], by simp [office], by simp [office, zeros], by simp [office]⟩, by simp [Room, office]⟩
  · simp [office, Proof.rising_lt hS.2 hj]
  · obtain rfl : b = (stored s, 6, everyone g.profile) := by simpa [office] using hb
    refine ⟨stored_fits hs, by simp [stored, hs.all], ?_⟩
    simp [List.range_succ, i0, i1, i2, stored, one]
  · interval_cases n <;> simp [i0, i1, i2]
  · simp [i0, Office.kept, office_stored, stored, toVec_val]
  · simp [i1, office_stored, stored, k]
  · simp [i2, office_stored, stored, c]

end Refine.FrazilRobust.Proof.Staging
