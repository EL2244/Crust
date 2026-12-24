import Refine.SeedEngine.Proof.Later.Verdict
import Refine.SeedEngine.Witness.HonestTable
/-! # Three parties judge a check whose claim has no error -/
noncomputable section
namespace Refine.SeedEngine.Batch.Witness
open Aeneas Aeneas.Std Rust seed_engine Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit

/-- A run with one row over K, its check and its blinds. It is made by hand: it has no place, the builder refuses three parties at f = 1
where checks do not fold, and its weights at round 0 break FlowRun, so no party reaches these states. -/
def judged : Plan := { flat with
  terms := ⟨u 3, u 1, .repeat 64#usize 3#u8, .Keccak, u 1⟩
  parties := ⟨s 7, s 0, s 7, s 7, false⟩
  nodes := v [⟨.K, u 3, u 0, s 0, false, u 0, false, .Drawn (u 0) (u 0)⟩]
  steps := v [], publics := v [], folds := v [], run := true, rounds := v [v []]
  lines := v [⟨.K, u 1, ⟨v [], none, none⟩, none, none, some (u 0), w 0, none, v [], u 0⟩]
  regions := v [⟨.RunBlind, .All, .Word, u 0, s 0, (u 0, u 0), none, true, u 12, u 0⟩]
  checks := v [⟨u 0, v [⟨.K, v [], us [0], u 0, v [], v [], false, none, u 1, u 0, v [], v [], false⟩], u 1, (u 0, u 1), (u 0, u 1), w 0⟩] }
def judge (j : ℕ) : Online := ⟨⟨judged, j, [], [], [], .Prepared, 0, ⟨fun _ => .none, fun _ => .none, fun _ => .none, fun _ => .none, []⟩,
  none, [], none, [], [], [], none, []⟩, [[]], [⟨0, 0, 0, .k ⟨fun _ => ⟨[], [], [], [], 0⟩, []⟩⟩]⟩
theorem covered_K (k u g) : ∀ (ends : List ℕ) v, ∃ l, covered k [.K] u g ends v = some l
  | [], v => ⟨v, rfl⟩
  | _ :: ends, _ => covered_K k u g ends _
theorem all_some {α β : Type} {f : α → Option β} (h : ∀ a, ∃ b, f a = some b) (l : List α) : ∃ r, l.mapM f = some r := by
  choose g hg using h
  exact ⟨l.map g, Codes.mapM_some.2 (by rw [List.map_map]; exact List.map_congr_left fun a _ => hg a)⟩

theorem judged_plain : Plain judged := by decide +kernel
theorem judged_met (aes) {k} (A : Matched judged k) : ∃ y M, Later.Judged aes judged k 1 0 judge y M ∧ ringsIn judged 1 = [.K] := by
  have pl := judged_plain
  have rings : (checkOf judged 0).folds.val.map (·.ring) = [.K] := by decide +kernel
  have fold : foldsAt judged 0 0 = ⟨.K, v [], us [0], u 0, v [], v [], false, none, u 1, u 0, v [], v [], false⟩ := rfl
  have due : verdictIn judged 1 = some 0 := by decide +kernel
  have ri : ringsIn judged 1 = [.K] := by simp [ringsIn, due, rings]
  have key (j) : ∃ a, (judge j).judge aes (k j) 0 = .ok a := by
    let T (t : ℕ) := (covered (k j) [.K] t [] ((listed (preparers judged)).erase j) ((judge j).blindedTo aes (k j) 0 t)).map fun l =>
      (List.zipWith (encode (deg judged)) [.K] l).flatten
    have each (t) : ∃ b, T t = some b := by
      obtain ⟨l, e⟩ := covered_K (k j) t [] ((listed (preparers judged)).erase j) ((judge j).blindedTo aes (k j) 0 t)
      exact ⟨_, by simp only [T, e]; rfl⟩
    obtain ⟨out, e1⟩ := all_some each ((listed (preparers judged)).erase j)
    obtain ⟨kept, e2⟩ := each j
    refine ⟨_, need_bind.2 ⟨⟨Nat.one_pos, rfl, fun a ha => ?_⟩, draws_bind.2 ⟨out, e1, draws_bind.2 ⟨kept, e2, rfl⟩⟩⟩⟩
    obtain rfl := List.mem_singleton.1 ha
    refine ⟨rfl, nofun, fun b hb => ?_⟩
    obtain rfl := List.mem_singleton.1 hb
    have : Among judged .RunBlind 0 0 1 0 := ⟨le_rfl, Nat.one_pos, rfl, rfl⟩
    exact fun c => nomatch (if_pos this).symm.trans c
  choose a ha using key
  have none (j) : sentBy judged 1 j (places judged 1) = 0 := by
    have : places judged 1 = [] := rfl
    simp [sentBy, bundled, bundledFirst, ringBundled, ringBundles, bundle, lanesIn, packedIn, this, ringBytes, show deg judged = 2 by decide +kernel,
      show judged.terms.slots.val = 1 from rfl]
  have zero (j t) : (judge j).blindedTo aes (k j) 0 t = [.k [0]] := by
    have z : ∀ l : List K, (List.zipWith (· * ·) l [0]).sum = 0 := fun l => by cases l <;> simp
    simp [Online.blindedTo, judge, blindSum, Pending.folds, fold, Check.tested, Check.Side.tested, Check.order, Check.checkK, Vec.ks, dot, v, us, u,
      Check.Parts.error, Check.Parts.size, Check.Parts.near, Check.Parts.far, Check.upto, Check.Parts.laid, SeedEngine.Triple.error,
      SeedEngine.inner, nats, z]
  refine ⟨fun j => (a j).2, (ranks judged).map fun t => (a (holder judged t)).1,
    ⟨⟨pl, rfl, due⟩, A, ⟨[], fun j => (a j).1, fun j _ => ⟨rfl, rfl, rfl, ha j⟩, fun t ht => ?_⟩, fun t _ i hi => ?_⟩, ri⟩
  · have := List.mem_range.1 ht
    simp [none, ranks, this]
  · obtain rfl : i = 0 := by simpa [ri] using hi
    simp only [zero, ri, show allTargets judged = [0, 1, 2] by decide +kernel]
    simp [Vec.zero, Vec.add]
theorem judgingMet_holds : JudgingMet := fun aes => by
  obtain ⟨k, id, A, -⟩ := agree judged.terms judged_plain.terms
  obtain ⟨y, M, J, ri⟩ := judged_met aes (A.matched judged_plain)
  exact ⟨judged, k, 1, 0, judge, y, M, ⟨J.plan, ⟨_, _, A⟩, J.judge, J.zero⟩, by decide +kernel, ri⟩

end Refine.SeedEngine.Batch.Witness
