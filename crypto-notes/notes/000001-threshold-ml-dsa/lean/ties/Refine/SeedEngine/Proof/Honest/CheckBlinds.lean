import Refine.SeedEngine.Proof.Honest.CheckBase
import Refine.SeedEngine.Proof.Draw.Pointed
/-! # Blinded sums of tested wires that vanish -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Batch.Check.Proof
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open seed_engine.program hiding Ring Unit
open Finset hiding fold
variable {R : Type} [CommRing R] {C : Checks R} {pt slot : ℕ → R} {P : Plan} {f : Folds} {S : ℕ}

theorem silent_sum {e d κ n off : ℕ} (hx : ∀ i ∈ members S, ∀ j ∈ members S, i ≠ j → IsUnit (pt i - pt j)) (hd : e + d < (members S).card)
    {b : ℕ → ℕ → List R} {β : List R} (hb : ∀ s < κ, ∀ i, OnCurve pt (slot s) S e (fun j => (b j s).getD i 0) (β.getD i 0))
    {y : ℕ → List R} (hy : Vanish pt slot S d κ n y) :
    ∑ j ∈ members S, ∑ s ∈ range κ, dot ((b j s).drop off) (((y j).drop (n * s)).take n) * weight pt (slot s) S j = 0 := by
  obtain ⟨-, Δ, h⟩ := hy
  have e1 (j s) : dot ((b j s).drop off) (((y j).drop (n * s)).take n) = ∑ i ∈ range n, (b j s).getD (off + i) 0 * (y j).getD (n * s + i) 0 := by
    rw [dot_getD _ _ (n := n) (by simp only [List.length_take]; omega)]
    exact sum_congr rfl fun i hi => by simp [List.getD_eq_getElem?_getD, mem_range.1 hi]
  rw [sum_comm, sum_congr rfl (g := fun s => ∑ i ∈ range n, β.getD (off + i) 0 * Δ s i) fun s hs => ?_, sum_comm]
  · exact sum_eq_zero fun i hi => by rw [← mul_sum, (h i (mem_range.1 hi)).1, mul_zero]
  · rw [← (OnCurve.sum (range n) fun i hi => (hb s (mem_range.1 hs) (off + i)).mul ((h i (mem_range.1 hi)).2 s (mem_range.1 hs))).interp hx hd]
    exact sum_congr rfl fun j _ => by rw [e1, mul_comm]

theorem flat_chunks {m : ℕ} (c : ℕ → List R) : ∀ κ, (∀ s < κ, (c s).length = m) → ((List.range κ).flatMap c).length = m * κ ∧
    ∀ s < κ, ∀ i < m, ((List.range κ).flatMap c).getD (m * s + i) 0 = (c s).getD i 0
  | 0, _ => by simp
  | κ + 1, h => by
    obtain ⟨a, b⟩ := flat_chunks c κ fun s hs => h s (by omega)
    rw [List.range_succ, List.flatMap_append, List.flatMap_singleton]
    refine ⟨by rw [List.length_append, a, h κ (by omega), Nat.mul_succ], fun s hs i hi => ?_⟩
    rcases Nat.lt_succ_iff_lt_or_eq.1 hs with hs | rfl
    · have : m * (s + 1) ≤ m * κ := Nat.mul_le_mul_left _ hs
      rw [List.getD_append _ _ _ _ (by rw [a]; rw [Nat.mul_succ] at this; omega), b s hs i hi]
    · rw [List.getD_append_right _ _ _ _ (by omega), a, Nat.add_sub_cancel_left]
/-- One more tested wire in each slot. -/
theorem vanish_join {d κ n : ℕ} {y g : ℕ → List R} (hy : Vanish pt slot S d κ n y) (hg : Vanish pt slot S d κ 1 g) :
    Vanish pt slot S d κ (n + 1) fun j => (List.range κ).flatMap fun s => ((y j).drop (n * s)).take n ++ [(g j).getD s 0] := by
  obtain ⟨l1, Δ, h⟩ := hy
  obtain ⟨-, Γ, h'⟩ := hg
  have len (j) (hj : j ∈ members S) (s) (hs : s < κ) : (((y j).drop (n * s)).take n).length = n := by
    have : n * (s + 1) ≤ n * κ := Nat.mul_le_mul_left _ hs
    rw [List.length_take, List.length_drop, l1 j hj]; rw [Nat.mul_succ] at this; omega
  have c (j) (hj : j ∈ members S) := flat_chunks (m := n + 1) (fun s => ((y j).drop (n * s)).take n ++ [(g j).getD s 0]) κ
    fun s hs => by rw [List.length_append, len j hj s hs]; rfl
  refine ⟨fun j hj => (c j hj).1, fun s i => if i < n then Δ s i else Γ s 0, fun i hi => ?_⟩
  by_cases k : i < n
  · simp only [if_pos k]
    refine ⟨(h i k).1, fun s hs => ((h i k).2 s hs).congr (fun j hj => ?_) rfl⟩
    rw [(c j hj).2 s hs i hi, List.getD_append _ _ _ _ (by rw [len j hj s hs]; exact k)]
    simp [List.getD_eq_getElem?_getD, k]
  · simp only [if_neg k]
    refine ⟨(h' 0 one_pos).1, fun s hs => ((h' 0 one_pos).2 s hs).congr (fun j hj => ?_) rfl⟩
    rw [(c j hj).2 s hs i hi, List.getD_append_right _ _ _ _ (by rw [len j hj s hs]; omega), len j hj s hs, show i - n = 0 by omega]
    simp
theorem vanish_congr {d κ n : ℕ} {y y' : ℕ → List R} (h : Vanish pt slot S d κ n y) (e : ∀ j ∈ members S, y j = y' j) :
    Vanish pt slot S d κ n y' := by
  obtain ⟨l, Δ, h⟩ := h
  exact ⟨fun j hj => e j hj ▸ l j hj, Δ, fun i hi => ⟨(h i hi).1, fun s hs => ((h i hi).2 s hs).congr (fun j hj => by rw [e j hj]) rfl⟩⟩
theorem inF_weight (S j s : ℕ) : inF (weightQ S j s) = weight pointF (slotF s) S j := by
  simp only [weightQ, weight, pointF, slotF, slotQ, ← toF_eq, map_prod, map_mul, map_sub]
  exact prod_congr rfl fun l _ => by rw [← map_sub toF (pointQ j), toF_eq (Ring.inverse _), Draw.inF_inverse, toF_eq (pointQ j - _)]

theorem _root_.Refine.SeedEngine.Batch.Proof.blindsSilence_holds : BlindsSilence := fun aes P k x d ok hP hd hx h v _ i hi => by
  obtain ⟨⟨β, hb⟩, c, hc, ht⟩ := h i hi
  have bl := (ok.blinds _ (List.getElem_mem hi)).1
  have gp (r : Ring) : (∃ t, GapIn P r t) ↔ r = .F ∧ P.link.isSome := by
    have := ok.link
    split at this <;> rename_i li
    · rw [gapIn_plain hP this.1.ties]; simp [this.2, li]
    · simp [GapIn, this, li]
  rw [gp] at bl
  have lt {j} (hj : j ∈ members (preparers P)) := lt_of_member ok.plain.preparers_lt hj
  have e (j) (hj : j ∈ members (preparers P)) : ((x j).withBlinds aes (k j)).blindedIn v i =
      ((x j).withBlinds aes (k j)).blinded v (P.folds.val[i], c j) := by
    have : ((P.folds.val.zip (x j).claims).map (((x j).withBlinds aes (k j)).blinded v))[i]? =
        some (((x j).withBlinds aes (k j)).blinded v (P.folds.val[i], c j)) := by
      rw [List.getElem?_map, (List.getElem?_zip_eq_some (z := (P.folds.val[i], c j))).2 ⟨List.getElem?_eq_getElem hi, hc j hj⟩]; rfl
    rw [Party.blindedIn, show ((x j).withBlinds aes (k j)).plan = P from (hx j hj).1, getElem!_def]
    rw [show ((x j).withBlinds aes (k j)).claims = (x j).claims from rfl, this]
  have wh := hP.rings_whole (List.mem_map_of_mem (f := (·.ring)) (List.getElem_mem hi))
  generalize P.folds.val[i] = f at *
  have pl (j) (hj : j ∈ members (preparers P)) : ((x j).withBlinds aes (k j)).plan = P := (hx j hj).1
  have me (j) (hj : j ∈ members (preparers P)) : ((x j).withBlinds aes (k j)).me = j := (hx j hj).2.1
  dsimp only
  rw [sum_congr rfl fun j hj => by rw [e j hj], sum_congr rfl (f := fun j => (Party.blindedIn _ v i).fs.getD 0 0) fun j hj => by rw [e j hj]]
  by_cases r : f.ring = .K
  · rw [if_pos r] at ht
    have n : f.tested.val = if f.last.isSome then 2 else if order f = [] then 0 else 1 := by simpa [r] using bl
    refine ⟨Eq.trans (sum_congr rfl fun j hj => ?_) (silent_sum (off := f.tested.val * v) (fun a ha b hb => apartE ok.plain.terms (lt ha) (lt hb)) hd
      (fun s hs i => ((hb s hs).2.2 i).1) (n ▸ ht)), sum_eq_zero fun j _ => by simp [Party.blinded, r, Vec.fs]⟩
    have : ((x j).withBlinds aes (k j)).testedIn (f, c j) = tested P f ((x j).withBlinds aes (k j)).mem (c j) := by
      have no : ¬ ∃ t, GapIn ((x j).withBlinds aes (k j)).plan f.ring t := by rw [pl j hj, gp]; simp [r]
      unfold Party.testedIn
      dsimp only
      split
      exacts [(if_neg no).trans (by rw [pl j hj]), by rw [pl j hj]]
    simp only [Party.blinded, r, this, pl j hj, me j hj]
    rfl
  · rw [if_neg r] at ht
    have rF : f.ring = .F := wh.resolve_left r
    have V : Vanish pointF slotF (preparers P) d (1 + f.further.val.length) f.tested.val
        fun j => (((x j).withBlinds aes (k j)).testedIn (f, c j)).fs := by
      by_cases li : P.link.isSome
      · have n : f.tested.val = (if f.last.isSome then 2 else if order f = [] then 0 else 1) + 1 := by simpa [rF, li] using bl
        rw [n]
        refine vanish_congr (vanish_join ht.1 (ht.2 li)) fun j hj => ?_
        obtain ⟨z, ez⟩ := Option.isSome_iff_exists.1 ((hx j hj).2.2.trans li)
        have ez' : ((x j).withBlinds aes (k j)).link = some z := ez
        have yes : ∃ t, GapIn ((x j).withBlinds aes (k j)).plan f.ring t := by rw [pl j hj, gp]; exact ⟨rF, li⟩
        simp only [Party.testedIn, ez', if_pos yes]
        simp only [ez, n, Nat.add_sub_cancel, pl j hj, Option.elim, linkGap, if_true,
          if_neg (show ¬ f.ring = .P26 by simp [rF]), Vec.fs]
        exact List.flatMap_congr fun s hs => by rw [getD_range_map, if_pos (List.mem_range.1 hs)]
      · have n : f.tested.val = if f.last.isSome then 2 else if order f = [] then 0 else 1 := by simpa [li] using bl
        rw [n]
        refine vanish_congr ht.1 fun j hj => ?_
        have ez : ((x j).withBlinds aes (k j)).link = none := by
          have := (hx j hj).2.2
          show (x j).link = none
          simp_all
        simp only [Party.testedIn, ez, pl j hj]
    refine ⟨sum_eq_zero fun j _ => by simp [Party.blinded, rF, Vec.ks], Eq.trans (sum_congr rfl fun j hj => ?_)
      (silent_sum (off := f.tested.val * v) (fun a ha b hb => apartF ok.plain.terms (lt ha) (lt hb)) hd (fun s hs i => ((hb s hs).2.2 i).2.1) V)⟩
    simp only [Party.blinded, rF, pl j hj, me j hj, weightsAt, inF_weight]
    rfl

end Refine.SeedEngine.Batch.Check.Proof
