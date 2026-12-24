import Refine.Glaze.Proof.Bytes.Cell
import Refine.Glaze.Proof.Bytes.Laws
import Refine.Glaze.Proof.Bytes.Apart
/-! # The points with one stream -/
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
variable {Y : Setup}

theorem one_spot {c : Prop} {y : Spot} (h : (if c then [y] else []) ≠ []) : c := by
  by_contra n; exact h (if_neg n)
/-- The words of the dithers. -/
def wordsAt (n : ℕ) (f : Flow) (i : ℕ) : Option ((Fin n → Word 192) × ℕ) := (draws (word f) n i).map fun y => (fun k => y.1.getD k 0, y.2)
theorem gives_words {n : ℕ} {f : Flow} {v} : (∃ j, draws (word f) n 0 = some (List.ofFn v, j)) ↔ f ∈ gives (wordsAt n) 0 v := by
  refine ⟨fun ⟨j, e⟩ => ⟨j, by rw [wordsAt, e]; simp⟩, fun ⟨j, e⟩ => ?_⟩
  obtain ⟨⟨l, j'⟩, e', e⟩ := Option.map_eq_some_iff.1 e
  cases e
  refine ⟨_, e'.trans (congrArg some (Prod.ext (List.ext_getElem (by simp [draws_length e']) fun k h _ => by simp [h]) rfl))⟩
theorem link_iff {f : Flow} {v : Glaze.Game.Four} : (drawF f 4 0).map (fun x => Glaze.four x.1) = some (four v) ↔ f ∈ gives (scoresAt 4) 0 v := by
  rw [gives_scores, Option.map_eq_some_iff]
  exact exists_congr fun y => and_congr_right' funext_iff
theorem pad_iff {f : Flow} {v : Glaze.Game.Ext} : (drawF f 3 0).map (fun x => three x.1) = some (ext v) ↔ f ∈ gives (scoresAt 3) 0 v := by
  rw [gives_scores, Option.map_eq_some_iff]
  exact exists_congr fun y => and_congr_right' (Moulin.coords.symm.injective.eq_iff.trans funext_iff)

theorem plain_cells (z : Y.Point) (h : spots z ≠ []) (n : ¬ Point.Turns z) (w : ¬ Point.Weighs z) (na : ¬ Point.Argues z) : Nonempty (Cell z) := by
  rcases z with (x | (z | z) | z) | z
  · exact (h rfl).elim
  · cases z with
    | padCommit id i b s =>
      have c := one_spot h
      exact cell_of _ _ (if_pos c) _ (law_string 64) (fun _ m => m) (fun X B v => (imp_iff_right c).trans gives_string.symm) fun _ _ => .rfl
    | cellPad id i b s k =>
      have c := one_spot h
      refine cell_of _ _ (if_pos c) _ law_cells (fun _ m => m) (fun X B v => (imp_iff_right c).trans ?_) fun _ _ => .rfl
      rw [gives_cells, cellPad, stream]
    | content id tag b mu cms sums =>
      have c := one_spot h
      exact cell_of _ _ (if_pos c) _ (law_string 64) (fun _ m => m)
        (fun X B v => ((imp_iff_right c.1).trans ((imp_iff_right c.2.1).trans (imp_iff_right c.2.2))).trans gives_string.symm) fun _ _ => .rfl
    | mask key ct k =>
      have c := one_spot h
      exact cell_of _ _ (if_pos c) masksAt (law_masks.congr (fun _ _ => rfl) (if_pos c)) (fun _ _ => PMF.mem_support_uniformOfFintype _)
        (fun X B v => (imp_iff_right c).trans gives_masks.symm) fun _ _ => .rfl
  · cases z with
    | tossCommit id i s => exact cell_of _ _ (if_pos trivial) _ (law_string 64) (fun _ m => m) (fun X B v => gives_string.symm) fun _ _ => .rfl
    | checkCommit id i s => exact cell_of _ _ (if_pos trivial) _ (law_string 64) (fun _ m => m) (fun X B v => gives_string.symm) fun _ _ => .rfl
    | toss tr id l =>
      have c := one_spot h
      exact cell_of _ _ (if_pos c) _ (law_string 64) (fun _ m => m) (fun X B v => (imp_iff_right c).trans gives_string.symm) fun _ _ => .rfl
    | link seed => exact cell_of _ _ (if_pos trivial) _ (law_scores 4) (fun _ m => m) (fun X B v => link_iff) fun _ _ => .rfl
    | tossOut => exact (n rfl).elim
    | checkSeed id seed l => exact cell_of _ _ (if_pos trivial) _ (law_string 64) (fun _ m => m) (fun X B v => gives_string.symm) fun _ _ => .rfl
    | weights => exact (w rfl).elim
    | view seed seed' links =>
      have c := one_spot h
      exact cell_of _ _ (if_pos c) _ (law_string 64) (fun _ m => m) (fun X B v => (imp_iff_right c).trans gives_string.symm) fun _ _ => .rfl
    | pads => exact (h rfl).elim
    | checkPad key id view i l =>
      have c := one_spot h
      refine cell_of _ _ (if_pos c) _ (law_scores 3) (fun _ m => m) (fun X B v => (imp_iff_right c).trans (Iff.trans ?_ pad_iff)) fun _ _ => .rfl
      unfold pairPad stream
      rw [min_eq_left (Fin.lt_def.1 c).le, max_eq_right (Fin.lt_def.1 c).le]
    | shareCommit id i x salt => exact cell_of _ _ (if_pos trivial) _ (law_string 64) (fun _ m => m) (fun X B v => gives_string.symm) fun _ _ => .rfl
  · cases z with
    | tree l r =>
      exact cell_of _ _ rfl _ (law_string 64) (fun _ m => m) (fun X B v => gives_string.symm) fun h v =>
        ⟨fun e X c => by rw [Gives, node, c _ (.head _)]; exact e,
          fun e => e ⟨curry h, default, default, default, default, default, default, default⟩ fun _ _ => rfl⟩
    | _ => exact (na ⟨_, by_contra fun f => h (if_neg f), rfl⟩).elim
  · cases z with
    | salt seed id i => exact cell_of _ _ (if_pos trivial) _ (law_string 32) (fun _ m => m) (fun X B v => gives_string.symm) fun _ _ => .rfl
    | commit seed b =>
      have c := one_spot h
      exact cell_of _ _ (if_pos c) _ (law_string Y.L) (fun _ m => m) (fun X B v => (imp_iff_right c).trans
        (gives_fun (S := string Y.L) (e := (· + Y.L))).symm) fun _ _ => .rfl
    | score seed b =>
      have c := one_spot h
      exact cell_of _ _ (if_pos c) (wordsAt Y.ρ.K) (law_word.tuple _ 0) (fun _ m => m) (fun X B v => (imp_iff_right c).trans gives_words) fun _ _ => .rfl
    | _ => exact (h rfl).elim

end Refine.Glaze.Play
