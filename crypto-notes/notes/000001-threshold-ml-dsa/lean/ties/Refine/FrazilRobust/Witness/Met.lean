import Refine.FrazilRobust.Statement.Rules
import Refine.FrazilRobust.Proof.Profile.Facts
import Refine.Frazil.Witness.Keys
import Refine.Frazil.Proof.View
import Refine.Frazil.Proof.Sources.Base
import Refine.SeedEngine.Proof.Keys.Keyed
import Refine.SeedEngineFirm.Proof.Crew
/-! Profiles, holders and coordinators that fit. -/
namespace Refine.FrazilRobust.Proof
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil_robust Refine.SeedEngine Refine.Frazil Classical
open Refine.Frazil.Witness (filled filled_val zero_expands real_met)
open frazil.profile (Profile)
open frazil.key (Group Share)

/-- The row with these numbers. -/
def rowAt (f t n s a d : Usize) (level : U64) : Profile :=
  ⟨.Three, t, n, f, s, Array.make 2#usize [a, t], d, .Three, 0#u32, level, false, .All, f, 0#u32, true, .None, 0#u8⟩
theorem rowAt_robust {f t n s a d level} (h : n.val = 3 * f.val + 1 ∧ t.val = 2 * f.val + 1 ∧ s.val = f.val + 1 ∧ rows f.val = some (a.val, level.val) ∧
    d.val = if f.val = 1 then 11 else 12) : Robust (rowAt f t n s a d level) :=
  ⟨⟨h.1, h.2.1, h.2.2.1, rfl⟩, ⟨_, h.2.2.2.1, rfl, rfl, h.2.2.2.2⟩, ⟨rfl, rfl, rfl, rfl, rfl, rfl⟩, rfl, rfl, rfl⟩
theorem rows_met (f : ℕ) (h1 : 1 ≤ f) (h8 : f ≤ 8) : ∃ p, Robust p ∧ p.f.val = f := by
  interval_cases f
  · exact ⟨rowAt 1#usize 3#usize 4#usize 2#usize 2#usize 11#usize 392718184876#u64, rowAt_robust (by simp [rows]), rfl⟩
  · exact ⟨rowAt 2#usize 5#usize 7#usize 3#usize 3#usize 12#usize 392725564251#u64, rowAt_robust (by simp [rows]), rfl⟩
  · exact ⟨rowAt 3#usize 7#usize 10#usize 4#usize 5#usize 12#usize 392743771059#u64, rowAt_robust (by simp [rows]), rfl⟩
  · exact ⟨rowAt 4#usize 9#usize 13#usize 5#usize 6#usize 12#usize 392788874764#u64, rowAt_robust (by simp [rows]), rfl⟩
  · exact ⟨rowAt 5#usize 11#usize 16#usize 6#usize 7#usize 12#usize 392901316350#u64, rowAt_robust (by simp [rows]), rfl⟩
  · exact ⟨rowAt 6#usize 13#usize 19#usize 7#usize 9#usize 12#usize 393183131647#u64, rowAt_robust (by simp [rows]), rfl⟩
  · exact ⟨rowAt 7#usize 15#usize 22#usize 8#usize 10#usize 12#usize 393892486559#u64, rowAt_robust (by simp [rows]), rfl⟩
  · exact ⟨rowAt 8#usize 17#usize 25#usize 9#usize 12#usize 12#usize 395684158919#u64, rowAt_robust (by simp [rows]), rfl⟩
theorem valid_met {p : Profile} (h : Robust p) (id : Digest) : Valid ⟨p.n, p.f, id, .Aes, p.slots⟩ := by
  obtain ⟨f1, f8, n, -, s⟩ := h.numbers
  unfold Valid
  dsimp only
  rw [n, s]
  generalize p.f.val = f at *
  interval_cases f <;> decide +kernel

theorem holder_met (W : Words64) (p : Profile) (h : Robust p) : ∃ x, FitHolder x ∧ x.share.group.profile = p := by
  obtain ⟨X, hX⟩ := real_met W fun _ _ _ => 0
  obtain ⟨-, -, s9, l9, d8, -⟩ := Proof.Keys.sizes h.tabled
  have := h.numbers
  obtain ⟨k, hk, e1, e2⟩ := SeedEngine.Witness.fits _ (valid_met h (Array.repeat 64#usize 0#u8)) 0#usize (by simp; omega)
  obtain ⟨o, -, ho⟩ := spec_imp_exists (Proof.group_new_on p (Array.make 3#usize [k.terms.holders, k.«name», k.«name»])
    (Array.repeat 32#usize 0#u8) (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) h (Proof.Keys.reds.2 (by
      intro y hy
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [Array.repeat_val] at ha
      rw [List.eq_of_mem_replicate ha, Array.repeat_val] at hx
      rw [List.eq_of_mem_replicate hx]; decide)))
  rcases o with _ | g
  · exact absurd ho zero_expands
  obtain ⟨hg, rfl, g2, -⟩ := ho
  obtain ⟨l, -, hl⟩ := spec_imp_exists ((SeedEngineFirm.Proof.keyCalls_holds W).2.2 k g.kid ⟨hk.keyed, hk.sets⟩).2
  obtain ⟨t, -, ht⟩ := spec_imp_exists (Proof.picks_holds _ hX g (hg.mono h.served)).1
  let z (n : Usize) := Array.repeat n 0#u8
  let y (n : Usize) := Array.repeat n (Array.repeat 256#usize 0#u32)
  let sh : Share := { group := g, me := k.me, own := z _, keys := z _, lanes := filled (storedLanes g.profile) (filled 1280 0#u32 (by omega)) (by omega)
                      ring := filled g.profile.slots.val (filled (deg g.profile * 2816) 0#u64 (by omega)) (by omega), gamma := filled 128 0#u64 (by omega) }
  refine ⟨⟨sh, k, ⟨k.me, ⟨.MlDsa87, g.a, z _, z _, z _, y _, y _, y _⟩, .new _, ⟨z _⟩, ⟨z _⟩, 0#u64⟩, ⟨z _, .new _, .new _⟩,
    ⟨0#u32, z _, z _, k.me, .new _, .new _, .new _⟩, l, t, (0#u64, 0#u64)⟩, ⟨⟨⟨hg, by simp [sh, e2]; omega, ⟨by simp [sh, filled_val], fun v hv => ?_⟩,
      ⟨by simp [sh, filled_val], fun v hv => ?_⟩, by simp only [sh, filled_val, List.length_replicate], fun v hv => ?_⟩, hk, by rw [e1]; exact ⟨rfl, rfl, rfl⟩,
      rfl, (List.cons.inj (List.cons.inj g2).2).1.symm⟩, hl, ht⟩, rfl⟩
  all_goals rw [filled_val] at hv
  · rw [List.eq_of_mem_replicate hv, filled_val]
    exact ⟨List.length_replicate, fun y hy => by rw [List.eq_of_mem_replicate hy]; decide⟩
  · rw [List.eq_of_mem_replicate hv, filled_val]
    exact ⟨List.length_replicate, fun y hy => by rw [List.eq_of_mem_replicate hy]; exact Nat.two_pow_pos _⟩
  · rw [List.eq_of_mem_replicate hv]; decide

theorem met_holds : Met := by
  refine ⟨rows_met, fun W p h => ?_⟩
  obtain ⟨x, hx, rfl⟩ := holder_met W p h
  refine ⟨⟨x, hx, rfl⟩, x.share.group, x.keys.terms, ⟨[], .replicate x.share.group.profile.n.val [], []⟩, ?_⟩
  generalize e : x.share.group.profile.n.val = n
  refine ⟨⟨⟨1#usize, 0#usize, 1#usize, 1#usize⟩, [], 0, false, 0, [], .replicate n 0, [], [[], [], []], .replicate n [], 0, 0, .replicate n 0, 0, .none, none,
    none, false, [], .replicate n [], .replicate n [], ⟨0#u32, 0#u32, 1#usize, false⟩, [], ⟨0, 0, 0, 0, 0, 0, [0, 0, 0], 0, 0, 0, 0⟩⟩, rfl,
    ⟨⟨hx.holds.share.group, hx.holds.keys.1.valid, hx.holds.keys.2.1, by simp [e], by simp [Scheduled], by simp [Chooses]⟩, by simp [e], by simp [show card 0 = 0 by decide], by simp,
      by simp, ⟨fun k hk => ?_, ?_⟩, by simp [FitWork]⟩, by simp [Room]⟩
  · interval_cases k <;> simp [Office.items, Office.live]
  · simp [Office.items, Office.live]

end Refine.FrazilRobust.Proof
