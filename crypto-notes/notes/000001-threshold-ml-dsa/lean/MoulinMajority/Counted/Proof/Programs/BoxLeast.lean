import Moulin.Counted.BlocksPad
import Moulin.Counted.Enc
import Moulin.Counted.IntVec
import MoulinMajority.Counted.Proof.Programs.BoxBase
open Cost
noncomputable section
set_option synthInstance.checkSynthOrder false
set_option linter.unusedVariables false
set_option linter.unusedSectionVars false
set_option exponentiation.threshold 400
set_option synthInstance.maxSize 8000
set_option synthInstance.maxHeartbeats 200000
set_option maxRecDepth 8000
namespace MoulinMajority.Counted.Programs.Box
open Classical Finset Shared.Games Shared.GamesMoulin Moulin.Proof Cost.Val Common
open Cost.Data (code)
open Moulin.Proof.Box (Ora Output X Stage Run Caps forges Finds)
open scoped ENNReal
variable {E : Library} {v : Val} {c c' c'' ct ch : Code}
  {a b m m' m'' n B f : ℕ}

section
variable (g : Fin n → ℤ)
def Before (j k : Fin n) : Prop := g j < g k ∨ g j = g k ∧ j < k
def place (k : Fin n) : ℕ := #{j | g j < g k ∨ g j = g k ∧ j < k}
def sorted : List (Fin n) := (List.finRange n).mergeSort fun k k' => g k < g k' ∨ g k = g k' ∧ k ≤ k'
theorem sorted_perm : (sorted g).Perm (List.finRange n) := List.mergeSort_perm _ _
theorem sorted_before {i j : ℕ} (hj : j < (sorted g).length) (e : i < j) : Before g (sorted g)[i] (sorted g)[j] := by
  have p : (sorted g).Pairwise fun k k' => decide (g k < g k' ∨ g k = g k' ∧ k ≤ k') = true :=
    List.pairwise_mergeSort (fun a b c h h' => by simp only [decide_eq_true_eq] at *; omega)
      (fun a b => by simp only [Bool.or_eq_true, decide_eq_true_eq]; omega) _
  have h := List.pairwise_iff_getElem.1 p i j (by omega) hj e
  have d := List.pairwise_iff_getElem.1 ((sorted_perm g).nodup_iff.2 (List.nodup_finRange n)) i j (by omega) hj e
  simp only [decide_eq_true_eq] at h
  unfold Before; omega
theorem place_sorted {j : ℕ} (hj : j < (sorted g).length) : place g (sorted g)[j] = j := by
  have d := (sorted_perm g).nodup_iff.2 (List.nodup_finRange n)
  have : ({k | g k < g (sorted g)[j] ∨ g k = g (sorted g)[j] ∧ k < (sorted g)[j]} : Finset (Fin n)) = ((sorted g).take j).toFinset := by
    ext k
    simp only [mem_filter, mem_univ, true_and, List.mem_toFinset, List.mem_take_iff_getElem]
    refine ⟨fun h => ?_, fun ⟨i, hi, e⟩ => e ▸ sorted_before g hj (by omega)⟩
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((sorted_perm g).mem_iff.2 (List.mem_finRange k))
    refine ⟨i, ?_, rfl⟩
    rcases lt_trichotomy i j with e | rfl | e
    · omega
    · omega
    · have := sorted_before g hi e; unfold Before at this; omega
  rw [place, this, List.toFinset_card_of_nodup (d.sublist (List.take_sublist _ _)), List.length_take]; omega
theorem sorted_val {j : ℕ} (hj : j < n) (z : Fin n) : ((sorted g).getD j z).val = ∑ k, if place g k = j then k.val else 0 := by
  have l : j < (sorted g).length := by rw [(sorted_perm g).length_eq, List.length_finRange]; exact hj
  rw [List.getD_eq_getElem _ _ l, sum_eq_single (sorted g)[j], if_pos (place_sorted g l)]
  · intro k _ e
    obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem ((sorted_perm g).mem_iff.2 (List.mem_finRange k))
    rw [place_sorted g hi]
    exact if_neg fun e' => e (by subst e'; rfl)
  · simp
end

instance : Fact (14 ≤ 23) := ⟨by decide⟩
theorem moved_made : Made (2 ^ 14 + 2 ^ 11) fun c => ∀ E (x : (Mat × Digits) × Fin 8192) w,
    _root_.Cost.both (_root_.Cost.both mat (pad 14)) (sized (wd 8192)) x w → Ev E w (moved x.1.1 x.1.2 x.2) (pad 14) c (2 ^ 26 + 2 ^ 24) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (by unfold moved column; infer_instance) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evMoved {A wt k ρ} [h : Ev E v ((A, wt), k) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both (_root_.Cost.both mat (pad 14)) (sized (wd 8192)))] :
    Ev E v (moved A wt k) (pad 14) (.comp moved_made.code c) (m + (2 ^ 26 + 2 ^ 24) + 1) := h.useAs' s (moved_made.spec E ((A, wt), k))
theorem score_made : Made (2 ^ 11) fun c => ∀ E (x : Row × Digits) w, _root_.Cost.both row (pad 14) x w →
    Ev E w (score x.1 x.2) (sized 70) c (2 ^ 24) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := sized _) (by unfold score; infer_instance) (fun _ => sized_le (by decide +kernel)) (by decide +kernel),
    Sized.out.trans (by decide +kernel)⟩
instance evScore {r p ρ} [h : Ev E v (r, p) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both row (pad 14))] :
    Ev E v (score r p) (sized 70) (.comp score_made.code c) (m + 2 ^ 24 + 1) := h.useAs' s (score_made.spec E (r, p))
abbrev shifts : _root_.Cost.Rep (Fin 16 → Fin 8192) := table (sized (wd 8192))
theorem firsts_made : Made (2 ^ 10) fun c => ∀ E (g : Fin 8192 → ℤ) w, table (sized 70) g w →
    Ev E w (fun j : Fin 16 => (sorted g).getD j 0) shifts c (2 ^ 38) := by
  apply Exists.intro
  refine ⟨fun E g w p => ?_, ?_⟩
  · have : Has _ g w := ⟨p⟩
    have h := Ev.once (E := E) (v := w) (x := place g) (f := fun z (j : Fin 16) => ∑ k, if z k = j.val then k.val else 0)
      (r := table (upto 8192)) (r' := table (sized _)) (by unfold place; infer_instance) fun _ => inferInstance
    refine (h.as fun u e j => ⟨?_, ?_⟩).le (by decide +kernel)
    · rw [(e j).1]; exact congrArg num (sorted_val g (by omega) 0).symm
    · rw [(e j).1]; simp only [← sorted_val g (show j.val < 8192 by omega) 0]; exact Small.out ((sorted g).getD j 0)
  · exact Sized.out.trans (by decide +kernel)
theorem least_made : Made (2 ^ 15) fun c => ∀ E (x : Row × Mat × Digits) w, _root_.Cost.both row (_root_.Cost.both mat (pad 14)) x w →
    Ev E w (least x.1 x.2.1 x.2.2) shifts c (2 ^ 41) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.le (Ev.comp (e := fun k => score x.1 (moved x.2.1 x.2.2 k)) (r := table (sized 70)) inferInstance
      (firsts_made.spec E _)) (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evLeast {r A wt ρ} [h : Ev E v (r, A, wt) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both row (_root_.Cost.both mat (pad 14)))] :
    Ev E v (least r A wt) shifts (.comp least_made.code c) (m + 2 ^ 41 + 1) := h.useAs' s (least_made.spec E (r, A, wt))
def pointsAt (A : Mat) (mu : Bytes) (wt : Digits) (k : Fin 16 → Fin 8192) (j : Fin 16) : Bytes :=
  mu ++ w1Encode (bucket (moved A wt (k j)))
theorem bucket_made : Made (2 ^ 9) fun c => ∀ E (x : Digits) w, pad 14 x w → Ev E w (bucket x) w1vec c (2 ^ 22) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) (by unfold bucket; infer_instance) (fun _ t i => ⟨(t i).1, (t i).1 ▸ Small.out _⟩)
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evBucket {x ρ} [h : Ev E v x ρ c m] [s : _root_.Cost.Sub ρ (pad 14)] :
    Ev E v (bucket x) w1vec (.comp bucket_made.code c) (m + 2 ^ 22 + 1) := h.useAs' s (bucket_made.spec E x)
theorem pointsAt_made : Made (2 ^ 15) fun c => ∀ E (x : Mat × Bytes × Digits × (Fin 16 → Fin 8192)) w,
    _root_.Cost.both mat (_root_.Cost.both (sized 520) (_root_.Cost.both (pad 14) shifts)) x w →
    Ev E w (pointsAt x.1 x.2.1 x.2.2.1 x.2.2.2) (table (sized (2 ^ 13))) c (2 ^ 34) :=
  ⟨_, fun E x w p => by
    have : Has _ x w := ⟨p⟩
    exact Ev.mono (r := table (sized _)) (by unfold pointsAt; infer_instance) (fun _ t i => sized_le (by decide +kernel) (t i))
      (by decide +kernel), Sized.out.trans (by decide +kernel)⟩
instance evPointsAt {A mu wt k ρ} [h : Ev E v (A, mu, wt, k) ρ c m] [s : _root_.Cost.Sub ρ (_root_.Cost.both mat (_root_.Cost.both (sized 520) (_root_.Cost.both (pad 14) shifts)))] :
    Ev E v (pointsAt A mu wt k) (table (sized (2 ^ 13))) (.comp pointsAt_made.code c) (m + 2 ^ 34 + 1) :=
  h.useAs' s (pointsAt_made.spec E (A, mu, wt, k))
end MoulinMajority.Counted.Programs.Box
