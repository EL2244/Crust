import Refine.Glaze.Witness.Reach.Prove
import Refine.Glaze.Proof.Carried.Answer
/-! # One family of functions for all calls -/
noncomputable section
namespace Refine.Glaze.Play
open Rust Classical Function MeasureTheory
open Common (Bytes Fq q Prog Two Out Dig Pad Pair Seed fixed lawWith call sample)
open Common.Threshold (Command Forgery Adversary Config Log)
open Common.KeyOnly (Public)
open Fips204 (R)
open Mldsa (read)
open _root_.JointTest (Chal Rules)
open _root_.Glaze.Game hiding Pool Coins Four Coin Block Setting Series number
namespace Relay
variable {Y : Setup}
/-- The functions X, held to the lengths that the steps read. -/
def guarded (X : Outer) : Outer := { X with
  steer := fun k mu w => (X.steer k mu w).filter fun y => Glaze.Small 1 y.c
  blockCommit := fun c s x => (X.blockCommit c s x).map (·.filter (·.length = 64))
  leaf := fun c s x => (X.leaf c s x).map (·.filter (·.length = 1035))
  leafDigest := fun c k x s => if (X.leafDigest c k x s).length = 64 then X.leafDigest c k x s else .replicate 64 0 }
/-- The table g, with the values that X reads for a pool of no block. -/
def repool (X : Outer) (g : Y.Tables) : Y.Tables
  | .inr (.pool seed id i 0) => ((pooled 0 _ (stream X.H "glaze/pool" [str seed, str id, two i]) 0).map (·.1)).getD (g _)
  | z => g z
theorem repool_other (X : Outer) (g : Y.Tables) (z) (h : ∀ a b c, z ≠ .inr (.pool a b c 0)) : repool X g z = g z := by
  unfold repool; split
  exacts [(h _ _ _ rfl).elim, rfl]
theorem repool_drawn (X : Outer) {g : Y.Tables} (hg : Y.Drawn g) : Y.Drawn (repool X g) := fun z => by
  by_cases c : ∃ a b c, z = .inr (.pool a b c 0)
  swap; · rw [repool_other X g z fun a b d e => c ⟨a, b, d, e⟩]; exact hg z
  obtain ⟨a, b, c, rfl⟩ := c
  generalize repool X g _ = v
  obtain ⟨x, y, z, w⟩ := v
  refine (PMF.mem_support_bind_iff _ _ _).2 ⟨x, Reach.mem_each fun j => absurd j.isLt (by simp), ?_⟩
  exact (PMF.mem_support_bind_iff _ _ _).2 ⟨y, Reach.mem_unif _, (PMF.mem_support_bind_iff _ _ _).2 ⟨z, Reach.mem_unif _,
    (PMF.mem_support_bind_iff _ _ _).2 ⟨w, Reach.mem_unif _, (PMF.mem_support_pure_iff _ _).2 rfl⟩⟩⟩
theorem reads_both {X : Outer} {g : Y.Tables} {φ} (h : ReadsAll X g φ 1) {B} (hB : B ≤ 1) : ReadsAll (guarded X) (repool X g) φ B := by
  refine ⟨fun z => ?_, fun k mu w => ?_, fun b seed κ f hs hb e => ?_, fun b seed x hb => ?_, h.proves, h.verifies⟩
  · have := h.gives z
    rcases z with (x | (x | x) | x) | x
    · exact this
    · cases x <;> exact this
    · cases x <;> exact this
    · cases x <;> try exact this
      exact fun a b => by
        show ite _ _ _ = _
        rw [this a b, if_pos (str_length _)]; rfl
    · cases x <;> try exact this
      rename_i seed id i n
      rintro rfl l
      obtain rfl | rfl : n = 0 ∨ n = 1 := by omega
      · show ∃ j, pooled 0 _ (stream X.H _ _) 0 = some (Option.getD (Option.map _ (pooled 0 _ _ 0)) _, j)
        rcases e : pooled (0 : ℕ) (0 * Y.ρ.K) (stream X.H "glaze/pool" [str seed, str id, two i]) 0 with _ | ⟨v, j⟩
        · simp [pooled, draws] at e
        · exact ⟨j, rfl⟩
      · exact this rfl l
  · have := h.steers k mu w
    show Option.map _ (Option.filter _ _) = (picked g k mu w).map chal
    rcases e : X.steer k mu (padList w) with _ | y <;> rw [e] at this
    · exact this
    rw [← this, Option.filter_some, if_pos]
    obtain ⟨c, hc, e'⟩ := Option.map_eq_some_iff.1 this.symm
    obtain ⟨j, hj, rfl⟩ := Option.map_eq_some_iff.1 hc
    have pf {cs : Fin 64 → Chal} (hj : Y.rules.pick k w cs = some j) : JointTest.Fit (cs j) := by
      unfold JointTest.Rules.pick at hj
      dsimp only at hj
      split at hj
      · simpa using (List.mem_filter.1 (List.mem_of_head? hj)).2
      · simpa using (List.mem_filter.1 (List.argmin_mem hj)).2
    have fit := pf hj
    rw [decide_eq_true_eq, show y.c = _ from e'.symm]
    intro v hv
    obtain ⟨t, ht, rfl⟩ := Vector.getElem_of_mem hv
    rw [chal, Vector.getElem_ofFn]
    exact (fit.2.2 ⟨t, ht⟩).trans_lt (by norm_num)
  · show Option.map _ _ = _
    rw [h.commits b seed κ f hs hb e]; simp
  · show Option.map _ _ = _
    rw [h.opens b seed x hb]
    split <;> simp [Answer.leaf_length, sealedAt, repool, *]
/-- K, with these functions on the one table. -/
def oneFamily (K : Calls Y) (g : Y.Tables) (hg : Y.Drawn g) : Calls Y where
  φ := K.φ
  X h B := if h = repool (K.X g 1) g ∧ B ≤ 1 then guarded (K.X g 1) else K.X h B
  reads h B d := by
    split
    · rename_i c; rw [c.1]; exact reads_both (K.reads g 1 hg) c.2
    · exact K.reads h B d
theorem oneFamily_X (K : Calls Y) (g hg) {B} (hB : B ≤ 1) : (oneFamily K g hg).X (repool (K.X g 1) g) B = guarded (K.X g 1) := if_pos ⟨rfl, hB⟩
end Relay

end Refine.Glaze.Play
