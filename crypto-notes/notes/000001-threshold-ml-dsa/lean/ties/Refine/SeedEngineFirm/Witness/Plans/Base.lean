import Refine.SeedEngineFirm.Statement.Met
import Refine.SeedEngineFirm.Proof.Builder
import Refine.SeedEngine.Proof.Full.Runs.Stages
import Refine.SeedEngine.Proof.Program.Drawn
/-! # Four holders with two slots, and the empty programs among three or four of them -/
noncomputable section
namespace Refine.SeedEngineFirm.Met.Plans
open Aeneas Aeneas.Std seed_engine Classical
open Rust hiding vec
open Refine.SeedEngine Refine.SeedEngine.Batch
open seed_engine.program hiding Ring Unit
open Build (word vec card vec_val word_val)
open Full (mapM_cons' mapM_nil')

def four : keys.Terms := ⟨4#usize, 1#usize, Array.repeat 64#usize 0#u8, .Keccak, 2#usize⟩
theorem valid : Valid four := by unfold Valid; simp [four]
theorem c15 : card 15#u32 = 4 := by decide
theorem c7 : card 7#u32 = 3 := by decide
theorem c3 : card 3#u32 = 2 := by decide
theorem l15 : listed 15 = [0, 1, 2, 3] := by decide
theorem l7 : listed 7 = [0, 1, 2] := by decide
theorem l3 : listed 3 = [0, 1] := by decide
theorem l0 : listed 0 = [] := by decide
theorem set3 : Build.set 3 = 3#u32 := by decide
theorem one_word {j : ℕ} (h : j < 32) : (Build.one (word j)).val = 2 ^ j := by
  have : 2 ^ j < 2 ^ 32 := Nat.pow_lt_pow_right (by norm_num) h
  rw [Build.one, word_val (by omega), Nat.mod_eq_of_lt h, Build.set_val this]
theorem word_inj {a b : ℕ} (ha : a < 2 ^ 32) (hb : b < 2 ^ 32) : word a = word b ↔ a = b :=
  ⟨fun e => by rw [← word_val ha, e, word_val hb], congrArg _⟩
/-- The empty program among U, with this narrow panel and span. -/
def empty (U narrow : U32) (folds run audit : Bool) (span : ℕ) : Program :=
  ⟨⟨four, ⟨U, 0#u32, U, narrow, folds⟩, vec [], vec [], vec [], vec [], vec [], vec [], vec [], vec [], 0#usize, 0#usize,
    none, 0#usize, vec [], run, vec [], false, vec [],
    some ⟨word span, vec [], audit, vec [], vec [], vec [], vec [], 0#usize, (0#usize, 0#usize)⟩, none⟩, 0#usize, true, !run, (0#usize, 0#usize),
    ⟨false, vec [], 0#usize, 0#usize, 0#usize, vec [], (0#usize, 0#usize, 0#usize), 0#usize, 0#u64⟩, none, false, false⟩
theorem among15 : Builder.among four 15#u32 false = empty 15#u32 3#u32 false false false 2 := by
  simp [Builder.among, Build.new, empty, four, c15, l15, set3]
theorem among7 : Builder.among four 7#u32 false = empty 7#u32 3#u32 true false false 1 := by
  simp [Builder.among, Build.new, empty, four, c7, l7, set3]
theorem run7 : Builder.run four 7#u32 = empty 7#u32 7#u32 true true false 1 := by
  simp [Builder.run, Builder.among, Build.new, empty, four, c7]
theorem audit7 : Builder.audit four 7#u32 = empty 7#u32 7#u32 true true true 1 := by
  simp [Builder.audit, Builder.onFirm, Builder.among, Build.new, empty, four, c7]
theorem deg4 : degreeOf four = 4 := by decide
/-- With no place modulo 2^n, a round has bundles of bits and of residues alone. -/
theorem bundles_small (P : Plan) (r : ℕ) (h : ∀ p ∈ places P r, ∀ n, (step P p).ring ≠ .Z n) : SeedEngineFirm.bundles P r =
    ((List.range (Check.upto P.terms.slots.val (span P))).flatMap fun k =>
      let on (ring : Ring) := (bundleOn P r ring (span P * k) (min (span P) (P.terms.slots.val - span P * k))).toList
      on .Bit ++ on .Residue ++ on .Short).mapIdx fun i l => { l with word := if P.run then some i else none } := by
  have z (n first len) : bundleOn P r (zRing n) first len = none := by
    have : (places P r).filterMap (fun p => ((step P p).packed.filter fun s =>
        (step P p).ring = zRing n ∧ first ≤ s.val ∧ s.val < first + len).map fun s => (p, s.val)) = [] := by
      refine List.filterMap_eq_nil_iff.2 fun p hp => ?_
      simp [zRing, h p hp]
    simp only [bundleOn, this]
    simp
  have e {α β : Type} (f : α → Option β) (a : α) (l : List α) : (a :: l).filterMap f = (f a).toList ++ l.filterMap f := by
    cases c : f a <;> simp [c]
  simp only [SeedEngineFirm.bundles, List.filterMap_append, List.filterMap_map, Function.comp_def, z, e, List.filterMap_nil,
    List.filterMap_eq_nil_iff.2 fun _ _ => rfl, List.append_nil, List.append_assoc]
/-- finish on a program with no ties, stage by stage. -/
theorem finish_of {c c3 c4 c5 : Program} {P : Plan} (h3 : Builder.weigh (Build.opening (Builder.widened c)) = c3)
    (h4 : Builder.onFirm ({ · with owners := vec (Builder.owners c3.plan) }) (Build.need c3 (Builder.Searched c3.plan)) = c4)
    (h5 : (Builder.tallied (Full.everyLine c3.plan) c3.plan.weighed.val c4).2 = c5)
    (h6 : { c5.plan with regions := vec (Build.placed c5.plan.regions.val), rounds := Full.filed c5.plan (lastReveal c5.plan) } = P)
    (first : c.refused = false ∧ c.plan.run = false ∧ c.plan.ties.val = [] ∧ c.plan.numbers.val = [] ∧ Build.ServeOnce c.plan)
    (last : c5.refused = false ∧ (∀ k ∈ tallies P, k.tests.val.length ≤ 3) ∧ lastReveal c5.plan < 256 ∧
      (∀ x ∈ c5.plan.nodes.val, x.ready.val < lastReveal c5.plan) ∧ ∀ u ∈ c5.plan.publics.val, u.ready.val < lastReveal c5.plan)
    (bounds : ∀ k < 4, reach P k ≤ streamEnd k) : Builder.finish c = some P := by
  have t : ¬ (Build.opening (Builder.widened c)).plan.ties.val ≠ [] := by
    unfold Builder.widened
    dsimp only
    split <;> simpa [Build.opening, Build.need, Builder.onFirm] using first.2.2.1
  have e : Builder.closed c = Builder.ending c5 := by simp only [Builder.closed, if_neg t, h3, h4, h5]
  have p : (Builder.ending c5).plan = P := h6
  have r : (Builder.ending c5).refused = false := by
    simp only [Builder.ending, h6, Build.need, last.1, Bool.false_or, Bool.not_eq_false', decide_eq_true_eq]
    exact ⟨last.2.1, last.2.2.1, last.2.2.2.1, last.2.2.2.2, bounds⟩
  rw [Builder.finish, e, if_pos ⟨first.1, first.2.1, by simp [Full.Tests, Full.Deals, first], by simp [Full.Tests, Full.Deals, first],
    first.2.2.2.2, r⟩, p]

end Refine.SeedEngineFirm.Met.Plans
