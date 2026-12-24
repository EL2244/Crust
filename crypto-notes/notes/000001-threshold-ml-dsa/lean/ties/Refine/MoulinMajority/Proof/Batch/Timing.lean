import Refine.MoulinMajority.Proof.Batch.Tools
import Refine.MoulinMajority.Proof.Rounds
import Rust.MoulinMajority.Funs.Coins
open Moulin MoulinMajority
/-! # Products written one after the other

The programs on shared bits write products under plain masks and read nothing else of the engine. Timing is all that their
lemmas take from it, so they serve plain and packed sharings alike. -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Moulin
open Rust
open Classical Shared.Games Moulin.Proof Aeneas Aeneas.Std Aeneas.Std.WP Result moulin_core moulin_majority Refine.Moulin.Circ
variable {S : Type} [AddCommGroup S] [Module Fp S] [One S]

/-- W w l says that the work w has written the claims l in this round, on the points that a reads. It has room for cap claims. -/
structure Timing (a : S → Fp) (W : coins.Work → List (Relation S) → Prop) (cap : ℕ) : Prop where
  times : ∀ w l x y X Y, W w l → l.length < cap → Fp1 x (a X) → Fp1 y (a Y) →
    coins.Work.times w x y ⦃ w' => W w' (l ++ [timesClaim X Y]) ⦄
theorem claimList_succ (mask : Option Bool) (n : ℕ) (p : Pairs S) (v : ℕ → S) :
    claimList mask (n + 1) p v = claimList mask n p v ++ [⟨p.map fun x => (x.1 n, x.2 n), v n, mask⟩] := by
  simp [claimList, List.range_succ]
variable {a : S → Fp} {W : coins.Work → List (Relation S) → Prop} {cap : ℕ}
/-- The products of neighbouring bits. -/
theorem pairs_spec (T : Timing a W cap) {w l} (h : W w l) (bits : Slice U64) {n : ℕ} {b : ℕ → S} (hb : Fps bits.val (2 * n) fun i => a (b i))
    (room : l.length + n ≤ cap) : coins.Work.pairs w bits ⦃ w' =>
      W w' (l ++ claimList (some false) n [(fun i => b (2 * i + 1), fun i => b (2 * i))] 0) ⦄ := by
  unfold coins.Work.pairs coins.Work.pairs_loop
  have hl := hb.1
  step as ⟨m, hm⟩
  have hm' : m.val = n := by scalar_tac
  refine span_loop _ (fun i w' => W w' (l ++ claimList (some false) i [(fun i => b (2 * i + 1), fun i => b (2 * i))] 0)) _ _ _ _
    (by simp) (by simpa [claimList] using h) (fun i it it' s _ hi e I => ?_) fun it it' s e I => ?_
  · unfold coins.Work.pairs_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨i1, h1⟩; step as ⟨i2, h2⟩
    refine spec_bind (fps_slice hb i2 (by omega)) fun f hf => ?_
    step as ⟨i3, h3⟩
    refine spec_bind (fps_slice hb i3 (by omega)) fun g hg => ?_
    rw [h2, h1] at hf; rw [h3] at hg
    refine spec_bind (T.times s _ f g _ _ I (by simp; omega) hf hg) fun w' hw => ?_
    refine (spec_ok _).2 ⟨w', rfl, ?_⟩
    rw [claimList_succ, ← List.append_assoc]; exact hw
  · unfold coins.Work.pairs_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨s, rfl, hm' ▸ I⟩
end Refine.Moulin
