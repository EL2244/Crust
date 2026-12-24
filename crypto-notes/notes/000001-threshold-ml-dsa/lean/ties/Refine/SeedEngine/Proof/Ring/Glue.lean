import Refine.SeedEngine.Proof.Ring.Defs
import Refine.SeedEngine.Proof.Ring.Fit
import Refine.SeedEngine.Proof.Ring.Lists
/-! # The readings of the statement are those of the lemmas -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngine.Polys.Ring
open Aeneas Aeneas.Std Aeneas.Std.WP Result ControlFlow Rust seed_engine Refine.SeedEngine.Proof _root_.SeedEngine
open Finset hiding fold
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check.Proof
open Refine.SeedEngine.Batch.Check (upto blocks Parts Factor blend inSlot)
open Refine.SeedEngine.Batch.Check.Wide
open Refine.Mldsa (Gives read)
variable {W R : Type} [CommRing R] {I : lam.Word W} {φ : W → R} {x : R}
variable {w n : ℕ} {val : W → ℕ} {P : Plan} {f : Folds} {s : store.Store}

/-- The counts of wires. -/
def cnt (P : Plan) (w : ℕ) : ℕ := (node P w).count.val
theorem elW_eq : elW n val = inL n val := funext fun a => by
  rw [elW, along_sm]; exact sm_congr fun i _ => (rd_num val _ i).symm
theorem elL_eq : elL n = ev (w64 (Lam n)) (genL n) := funext (elL_ev n)
theorem degree_deg (P : Plan) : Degree (deg P) := by
  unfold deg degreeOf degree Degree; split_ifs <;> simp
theorem getD_groups {T : Type} {B : ℕ} (hB : 0 < B) (g : T → ℕ → R) (l : List T) (k : ℕ) :
    (l.flatMap fun e => (List.range B).map (g e)).getD k 0 = rd (fun e => g e (k % B)) l (k / B) := by
  induction l generalizing k with
  | nil => simp [rd]
  | cons a l ih =>
    rw [List.flatMap_cons]
    by_cases c : k < B
    · rw [List.getD_append _ _ _ _ (by simpa using c), getD_range_map, if_pos c, Nat.div_eq_of_lt c, Nat.mod_eq_of_lt c]; simp [rd]
    · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le (not_lt.1 c)
      rw [List.getD_append_right _ _ _ _ (by simp), List.length_map, List.length_range, Nat.add_sub_cancel_left, ih, Nat.add_mod_left,
        Nat.add_div_left _ hB]
      simp [rd]
theorem HasPoints.wired {a : ℕ} (h : HasPoints P s a) : Wired s (deg P) (cnt P a) a := by
  obtain ⟨l, k, e, -, hl⟩ := h
  exact ⟨(List.getElem?_eq_some_iff.1 e).1, by simpa [words, e, Batch.Proof.wideOf, cnt] using hl⟩
theorem HasPoints.length {a : ℕ} (h : HasPoints P s a) : ((seen n P s).points a).length = cnt P a := by
  obtain ⟨l, k, e, r, -⟩ := h
  simp [seen, e, r, pointsG, cnt]
theorem HasPoints.getD (h1 : 1 ≤ n) {a : ℕ} (h : HasPoints P s a) (i : ℕ) :
    ((seen n P s).points a).getD i 0 = pts (zetaL (deg P) n) (deg P) (cnt P) s a i := by
  obtain ⟨l, k, e, r, -⟩ := h
  simp only [seen, e, r, pointsG, List.map_map, getD_range_map, pts, pt, cnt, words, Option.map_some, Option.getD_some, Batch.Proof.wideOf]
  split
  · rw [Function.comp, laneG, intoL_along (degree_deg P) h1, along_sm]
    exact sm_congr fun c _ => (rd_w64 _ _).symm
  · rfl
theorem forms_of_pairs {b : ℕ} {p c : ℕ → ℕ → R} (h : ∀ m < b, p m m = c m m) (h' : ∀ k < b, ∀ m < k, p m k + p k m = c m k + c k m) :
    Forms b p c := ⟨h, fun a => by
  rw [← sum_pairs a p, ← sum_pairs a c]
  refine sum_congr rfl fun m hm => congrArg _ (sum_congr rfl fun k hk => congrArg _ ?_)
  split
  · exact h m (mem_range.1 hm)
  · split
    · exact h' k (mem_range.1 hk) m ‹_›
    · rfl⟩
theorem cross_crs (a b : List R) : cross a b = crs (a.getD · 0) (b.getD · 0) := rfl
theorem getD_rd {T : Type} (g : T → R) (l : List T) : ((l.map g).getD · 0) = rd g l := funext (rd_getD g l)

section Carries
variable {l : ℕ} {c : check.ring.Side W} {σ : Side (Lam n)} (h : Carries n P f val l c σ)
include h
theorem Carries.powers (h1 : 1 ≤ n) : Powers (num (Lam n) val) (genL n) (zetaL (deg P) n) (deg P) c.e c.powers.val := by
  obtain ⟨-, he, hp⟩ := h.ring
  refine ⟨he, (zetaL_spec (degree_deg P) h1).1, by simpa using congrArg List.length hp, fun k hk => ?_⟩
  rw [← rd_getD, ← show elW n val = ev _ _ from elW_eq, hp, getD_range_map, if_pos hk]
theorem Carries.level (h0 : c.entries.val ≠ []) : l = 0 ∧ 0 < groups P f := by
  have := h.entries.1
  have p := List.length_pos_iff.2 h0
  split at this
  · exact ⟨‹_ ∧ _›.2, by omega⟩
  · omega
theorem Carries.named (hg : GroupsThere P f s l) : ∀ e ∈ c.entries.val, (HasPoints P s e.left.val ∧ HasPoints P s e.right.val) ∧
    Named s (deg P) (cnt P) c.weights.val.length e := fun e he => by
  obtain ⟨a, b, c1, c2, c3⟩ := h.entries.2 e he
  have l0 := (Carries.level h (List.ne_nil_of_mem he)).1
  exact ⟨⟨hg l0 _ a, hg l0 _ b⟩, HasPoints.wired (hg l0 _ a), HasPoints.wired (hg l0 _ b), c1.le, c2.le, c3⟩
theorem Carries.left (h1 : 1 ≤ n) (hg : GroupsThere P f s l) : ((leftLanes n val c (seen n P s).points).getD · 0) =
    leftAt (genL n) (rd (inL n val) c.weights.val) (pts (zetaL (deg P) n) (deg P) (cnt P) s) c.entries.val := funext fun k => by
  rw [leftLanes, getD_groups (by norm_num), leftAt]
  exact rd_congr (fun e he => by rw [rd_getD, elW_eq, HasPoints.getD h1 (Carries.named h hg e he).1.1]) _
theorem Carries.right (h1 : 1 ≤ n) (hg : GroupsThere P f s l) : ((rightLanes n c (seen n P s).points).getD · 0) =
    rightAt (pts (zetaL (deg P) n) (deg P) (cnt P) s) c.entries.val := funext fun k => by
  rw [rightLanes, getD_groups (by norm_num), rightAt]
  exact rd_congr (fun e he => by rw [HasPoints.getD h1 (Carries.named h hg e he).1.2]) _
theorem Carries.folded (h0 : f.blocks.val ≠ []) (x : ℕ → List (Lam n)) : c.x.val ≠ [] ∧ (σ.main x).xw = c.x.val.map (inL n val) ∧
    (σ.main x).yw = c.y.val.map (inL n val) ∧ (σ.main x).z = inL n val c.z ∧ (σ.main x).xs = leftLanes n val c x ∧
    (σ.main x).ys = rightLanes n c x := by
  have := h.main x
  dsimp only at this
  rwa [if_neg h0, elW_eq] at this
theorem Carries.near (h0 : f.blocks.val ≠ []) (x : ℕ → List (Lam n)) (b : ℕ) :
    (σ.main x).near (checkL n) b = 256 * upto c.entries.val.length b := by
  rw [Parts.near, (Carries.folded h h0 x).2.2.2.2.1]
  simp [leftLanes, checkL, List.length_flatMap]
end Carries

theorem lams_push {a : List lam.Lam} {y : List (Lam n)} {c z} (h : List.Forall₂ (IsL n) a y) (h' : IsL n c z) :
    List.Forall₂ (IsL n) (a ++ [c]) (y ++ [z]) := List.rel_append h (.cons h' .nil)
theorem read_lam (L : Laws I φ) {β : Type} (a : lam.Lam) {k : Poly W → Result β} {post : β → Prop}
    (h : ∀ r, ev φ x r = ev (w64 R) x a → k r ⦃ post ⦄) : (do let s ← lift (Array.to_slice a); let r ← lam.read I s; k r) ⦃ post ⦄ := by
  simp only [lift, bind_tc_ok]
  exact spec_bind (read_spec L _) fun r hr => h r (sm_congr fun i hi => by rw [hr i hi]; simp)

end Refine.SeedEngine.Polys.Ring
