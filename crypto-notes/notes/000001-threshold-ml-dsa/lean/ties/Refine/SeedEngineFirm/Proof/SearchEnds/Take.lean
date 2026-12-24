import Refine.SeedEngineFirm.Proof.SearchEnds.Cuts
import Refine.SeedEngineFirm.Proof.SearchEnds.Key
import Refine.SeedEngineFirm.Proof.Dispute.Facts
import Refine.SeedEngineFirm.Proof.SearchEnds.Row
import Refine.SeedEngineFirm.Proof.SearchEnds.Padded
import Refine.SeedEngineFirm.Proof.SearchEnds.Ties
/-! # Each path keeps the invariant -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Dispute.Ends
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open seed_engine.program.firm (Test Last Summed Tallied)
open Finset hiding fold
open seed_engine.firm.dispute
open Common (Bytes)
variable {R T : Type} [CommRing R] {C : Dead R T} {I : field.Whole T} {v : View R} {len A n : ℕ} {log : ℕ → ℕ → Bytes} {W : Walk R}
variable {board : Board} {setup : Bytes} {U : ℕ} {answers : List (Option Bytes)}

theorem all_some {α : Type} : ∀ {l : List (Option α)}, none ∉ l → l = l.reduceOption.map some
  | [], _ => rfl
  | none :: _, h => (h (.head _)).elim
  | some a :: l, h => by simpa using all_some (l := l) fun m => h (.tail _ m)
/-- The answers to a question. -/
theorem good_take (h : Setting C I v len log A) (hf : failed v.P log = some v.test) (inv : Inv C v n W) (e : U = W.asked) (h0 : U ≠ 0)
    (hU : U < 2 ^ v.P.terms.n.val) (hl : answers.length = (members U).card) (s : Sound C v A W U answers) :
    Good C v n (take C v W log board setup U answers) := by
  subst e
  by_cases late : none ∈ answers
  · obtain ⟨j, hj, ej⟩ := List.getElem_of_mem late
    have : Good C v n (stop W (.late (names W.asked (answers[·]! = none)))) :=
      ⟨names_pos (j := j) (by rwa [listed_length, ← hl]) ((getElem!_pos answers j hj).trans ej), trivial⟩
    cases hw : W.wait <;> simp only [take, hl, not_le.2 hU, hw, ne_eq, not_true, or_self, if_false, late, if_true] <;>
      first | exact this | simp [Inv, hw] at inv
  have ea := all_some late
  generalize ey : answers.reduceOption = y at ea
  have hy : y.length = (members W.asked).card := by rw [← hl, ea, List.length_map]
  have s' : Sound C v A W W.asked (y.map some) := ea ▸ s
  have all (k : W.asked = preparers v.P) : ByRank v.P y := hy.trans (congrArg (fun U => (members U).card) k)
  have i := inv
  cases hw : W.wait <;> simp only [take, hl, not_le.2 hU, hw, ne_eq, not_true, or_self, if_false, late, ey] <;> simp only [Inv, hw] at i
  exacts [good_start h hf inv hw (all i.2.1) s', good_levels h inv hw (all i.2.1) s', good_parts h inv hw hy h0 hU, good_term h inv hw (all i.2.1) s',
    good_part h inv hw (all i.2.1) s', good_padded h inv hw, good_ties h inv hw, good_sworn i]
theorem good_path (h : Setting C I v len log A) (hf : failed v.P log = some v.test) {y} (p : Path C v A log board setup n y) :
    n ≤ 32 ∧ ∃ m, Good C v m y ∧ n = m + if ∃ V q, y.1 = .ask V q then 1 else 0 := by
  induction p with
  | first => exact ⟨by omega, 0, good_all h (by omega) ⟨rfl, rfl, rfl⟩, by rw [if_pos ⟨_, _, rfl⟩]⟩
  | next n y U answers z _ hy hl s ez ih =>
    obtain ⟨le, m, ⟨g1, g2⟩, en⟩ := ih
    have g : Good C v n z := by
      rw [ez]
      rcases hy with ⟨q, e⟩ | ⟨⟨q, e⟩, hU⟩
      · rw [if_pos ⟨_, _, e⟩] at en
        simp only [e] at g1 g2
        exact good_take h hf (en ▸ g2.2.2.2) g2.1 g1 g2.2.1 hl s
      · simp only [e] at g2
        obtain ⟨r, a, b, hw, ne⟩ := g2
        simp only [Sound, hw] at s
        simp only [take, hl, not_le.2 hU, hw, ne_eq, not_true, or_self, if_false]
        exact good_point h ne hU hl s
    refine ⟨?_, n, g, rfl⟩
    split
    · next c =>
      obtain ⟨V, q, e⟩ := c
      have := g.2
      simp only [e] at this
      exact this.2.2.1
    · exact le
theorem ends_on (M : Words64) {D : ℕ → Dead R T} (L : ∀ (v : View R) len, Rules v.toSeen len → Tested (D (deg v.P)) v → Laws (D (deg v.P)) v.P I) :
    EndsOn D := fun v len _ _ _ _ r s t o e l p f a b _ _ k =>
  let ⟨x, _, g, _⟩ := good_path ⟨M, L v len r t, r, r.facts s, t, t.facts (L v len r t) r, o, e, l, p, a, b⟩ f k
  ⟨x, g.1⟩

end Refine.SeedEngineFirm.Dispute.Ends
