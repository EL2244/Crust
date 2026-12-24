import Refine.Frazil.Statement.Options
import Refine.Frazil.Witness.Batch
/-! # Rows with options, and shares on them -/
noncomputable section
namespace Refine.Frazil.Honest.Witness
open Aeneas Aeneas.Std Aeneas.Std.WP Rust frazil Refine.SeedEngine Refine.Frazil.Proof Refine.Frazil.Witness Classical
open frazil.profile (Profile)
open seed_engine.keys (Keys)
set_option maxRecDepth 100000

/-- Rows in three rounds: 3 of 4, bare and with options, 3 of 3, bare and under all guards, and the robust row 11 of 16. -/
abbrev bare : Profile := Batch.Witness.row .Three
def least : Profile := { bare with n := 3#usize, slots := 1#usize, level := 392717419247#u64 }
def guarded : Profile := { least with guards := .All }
def named : Profile := { bare with guards := .Signers 0#u32, late := true }
def pulled : Profile := { bare with levers := 31#u8 }
def robust : Profile := { bare with
  t := 11#usize, n := 16#usize, f := 5#usize, slots := 6#usize, panels := .make 2#usize [7#usize, 11#usize], digits := 12#usize,
  level := 392901316350#u64, cheaters := 5#usize, firm := true }
theorem listed : Listed bare := Batch.Witness.listed .Three
theorem pulls : ∀ i < 5, Pulls pulled i := by unfold Pulls; decide
theorem least_listed : Listed least :=
  ⟨⟨⟨⟨_, rfl, rfl, by rw [if_pos (show Three least from rfl)]; decide⟩, by rw [if_pos (show Three least from rfl)]; rfl, rfl, .inl rfl, nofun, nofun,
    fun c => absurd rfl c, fun c => absurd rfl c⟩, nofun⟩, rfl, by unfold Spreads Folds; decide, rfl, rfl, rfl⟩
theorem guarded_loose : Loose guarded := ⟨⟨least_listed.row, least_listed.kind, least_listed.seeds, least_listed.signers, nofun, nofun,
  fun _ => ⟨rfl, least_listed.flat, nofun⟩, fun c => absurd rfl c⟩, nofun⟩
theorem named_loose : Loose named :=
  ⟨⟨listed.row, listed.kind, listed.seeds, listed.signers, fun _ => rfl, nofun, fun _ => ⟨rfl, listed.flat, fun _ => ⟨by decide, .inl rfl⟩⟩,
    fun c => absurd rfl c⟩, nofun⟩
theorem pulled_loose : Loose pulled :=
  ⟨⟨listed.row, listed.kind, listed.seeds, listed.signers, nofun, nofun, fun c => absurd rfl c,
    fun _ => ⟨rfl, listed.flat, rfl, fun c => c rfl, by decide, fun _ => pulls 0 (by omega), fun _ => rfl⟩⟩, nofun⟩
theorem robust_loose : Loose robust :=
  ⟨⟨⟨_, rfl, rfl, by rw [if_pos (show Three robust from rfl)]; decide⟩, by rw [if_pos (show Three robust from rfl)]; rfl, rfl, .inl rfl, nofun,
    fun _ => ⟨rfl, rfl, rfl⟩, fun c => absurd rfl c, fun c => absurd rfl c⟩, nofun⟩

theorem zero_bytes (n : Usize) : bytes (Array.repeat n 0#u8).val = List.replicate n.val 0 := by rw [Array.repeat_val, bytes, List.map_replicate]; rfl
/-- Keys from a run for holder j, with a seal at its first count or with none. The name, the pair keys and the marks are zeros. -/
theorem keys_at (on : Prop) {t} (v : Valid t) (j : Usize) (hj : j.val < t.n.val) : ∃ k : Keys, (Either k ∧ k.terms = t ∧ k.me = j ∧
    k.origin = .Run ∧ (on ↔ k.«seal».isSome) ∧ ∀ s ∈ k.«seal», s.drawn.val = 0) ∧ k.«name» = .repeat 64#usize 0#u8 ∧
    ∀ l < t.n.val, (keyList k.pairs)[l]! = List.replicate 32 0 ∧ (on → markOf k l = List.replicate 64 0) := by
  obtain ⟨k, hk, rfl, me⟩ := SeedEngine.Witness.fits t v j hj
  have n := v.2.2.1
  let s : seed_engine.sealed.Hedge := ⟨.repeat 32#usize 0#u8, filled k.terms.n.val (.repeat 64#usize 0#u8) (by omega), .repeat 64#usize 0#u8, 0#u64⟩
  let k' : Keys := { k with
    «name» := .repeat 64#usize 0#u8, pairs := filled k.terms.n.val (.repeat 32#usize 0#u8) (by omega), origin := .Run,
    salt := .repeat 64#usize 0#u8, «seal» := if on then some s else none }
  have all (l) (hl : l < k.terms.n.val) : (keyList k'.pairs)[l]! = List.replicate 32 0 ∧ (on → markOf k' l = List.replicate 64 0) :=
    ⟨by simp [k', keyList, filled_val, hl, bytes]; rfl, fun c => by simp [k', markOf, c, s, filled_val, hl, bytes]; rfl⟩
  refine ⟨k', ⟨⟨{ hk with pairs := by simp [k', filled_val], own := (all _ hk.me).1, named := zero_bytes _, plain := rfl }, fun x hx => ?_,
    fun c => (all _ hk.me).2 (by_contra fun g => by simp [k', g] at c)⟩, rfl, me, rfl, by by_cases c : on <;> simp [k', c], fun x hx => ?_⟩, rfl, all⟩
  all_goals
    simp only [k'] at hx
    split at hx <;> cases hx
    simp [s, k', filled_val]
theorem keys_met (on : Prop) {t} (v : Valid t) : ∃ k : Keys, Either k ∧ k.terms = t ∧ k.me.val = 0 ∧
    k.origin = .Run ∧ (on ↔ k.«seal».isSome) ∧ ∀ s ∈ k.«seal», s.drawn.val = 0 :=
  (keys_at on v 0#usize (by have := v.2.1; simp; omega)).imp fun _ h => ⟨h.1.1, h.1.2.1, by rw [h.1.2.2.1]; rfl, h.1.2.2.2⟩
theorem filled_all {T : Type} {n : ℕ} {x : T} {h} {c : T → Prop} (hx : c x) : ∀ y ∈ (filled n x h).val, c y := fun y hy => by
  rw [filled_val] at hy; exact List.eq_of_mem_replicate hy ▸ hx
/-- A share that the code makes on such keys. -/
theorem share_met [X : Ext] (W : Words64) {p : Profile} (h : Loose p) (all : p.seeds = .All) {k : Keys} (hk : Either k) (serves : Serves k.terms p)
    (on : Guarded p ↔ k.«seal».isSome) : ∃ sh, ShareOn Loose sh ∧ OnFamily k p ∧ MadeOn sh k ∧ sh.group.profile = p ∧ sh.me = k.me := by
  obtain ⟨-, -, s9, l9, d8, -⟩ := Keys.sizes h.toTabled
  obtain ⟨o, -, ho⟩ := spec_imp_exists ((groups_holds W).1 p (Array.make 3#usize [k.terms.holders, k.«name», k.«name»])
    (Array.repeat 32#usize 0#u8) (Array.repeat 6#usize (Array.repeat 256#usize 0#u32)) h.toTabled (Keys.reds.2 (by
      intro y hy
      obtain ⟨a, ha, hy⟩ := List.mem_flatMap.1 hy
      obtain ⟨x, hx, rfl⟩ := List.mem_map.1 hy
      rw [Array.repeat_val] at ha
      rw [List.eq_of_mem_replicate ha, Array.repeat_val] at hx
      rw [List.eq_of_mem_replicate hx]; decide)))
  cases o with
  | none => exact absurd ho zero_expands
  | some g =>
    obtain ⟨hg, rfl, g2, -⟩ := ho
    obtain ⟨sh, -, fit, rfl, s2, -, -, -, s3, s4⟩ := spec_imp_exists ((shares_holds W).1 g none k
      (filled (storedLanes g.profile) (filled 1280 0#u32 (by omega)) (by omega))
      (filled g.profile.slots.val (filled (deg g.profile * 2816) 0#u64 (by omega)) (by omega))
      (filled 128 0#u64 (by omega)) (Array.repeat 32#usize 0#u8) hg (.inr ⟨rfl, hk⟩) serves
      ⟨⟨by simp [filled_val], filled_all ⟨by simp [filled_val], filled_all (by decide)⟩⟩,
        ⟨by simp [filled_val], filled_all ⟨by simp [filled_val], filled_all (Nat.two_pow_pos _)⟩⟩, by simp [filled_val], filled_all (by decide)⟩)
    have names : [sh.group.holders, sh.group.setup, sh.group.kid] = [k.terms.holders, k.«name», k.«name»] := g2
    simp only [List.cons.injEq] at names
    exact ⟨sh, fit.mono h, ((shares_holds W).2.2.1 _ k hk).2 ⟨all, serves⟩,
      ⟨serves, names.1.symm, names.2.1.symm, s2.symm, s3, on, fun c => s4.trans (if_pos (on.2 c))⟩, rfl, s2⟩

end Refine.Frazil.Honest.Witness
