import Refine.SeedEngineFirm.Proof.Honest.Account.Zero
import Refine.SeedEngine.Proof.Full.Least
/-! # The levels keep a zero error and end on one entry -/
noncomputable section
set_option linter.unusedSectionVars false
namespace Refine.SeedEngineFirm.Honest.Account
open Aeneas Aeneas.Std Rust seed_engine _root_.SeedEngine Classical
open Refine.SeedEngine Refine.SeedEngine.Batch Refine.SeedEngine.Batch.Check
open seed_engine.program hiding Ring Unit
open Common (Bytes)
open Prove (Rows Grid Star Book Six overTwo)
open Refine.SeedEngine.Batch.Check.Proof
variable {R : Type} [CommRing R] {C : Checks R}

theorem parts_weigh {α : Type} {step : α → List R → Check.Parts R → Check.Parts R} {size : α → ℕ} {good : α × List R → Prop} (l : List (α × List R))
    (h : ∀ a ∈ l, ∀ n c, Long n c → Long (n + size a.1) (step a.1 a.2 c) ∧ (good a → Clean c → Clean (step a.1 a.2 c))) {n c} (hc : Long n c) :
    Long (n + ((l.map (·.1)).map size).sum) (l.foldl (fun p a => step a.1 a.2 p) c) ∧
      ((∀ a ∈ l, good a) → Clean c → Clean (l.foldl (fun p a => step a.1 a.2 p) c)) := by
  induction l generalizing n c with
  | nil => exact ⟨hc, fun _ e => e⟩
  | cons a l ih =>
    obtain ⟨h1, h2⟩ := h a (by simp) n c hc
    obtain ⟨h3, h4⟩ := ih (fun b hb => h b (by simp [hb])) h1
    exact ⟨by simpa [Nat.add_assoc] using h3, fun g e => h4 (fun b hb => g b (by simp [hb])) (h2 (g a (by simp)) e)⟩
/-- The entries of a first claim on n products. -/
def wide (n : ℕ) : ℕ := if n = 0 then 0 else n + 1
theorem ended_long {n} {c : Check.Parts R} (h : Long n c) (x : List R) : Long (wide n) (Book.ended c x) ∧ (Clean c → Clean (Book.ended c x)) := by
  simp only [Book.ended, wide, ← List.length_eq_zero_iff, h.2.1]
  split_ifs with e
  · exact ⟨e ▸ h, id⟩
  · exact ⟨⟨h.1, by simp [h.2.1], by simp [h.2.2]⟩, fun z => (dot_append (h.2.1.trans h.2.2.symm)).trans (by simpa [dot, Clean] using z)⟩
/-- The weights serve all grids and stars. -/
def Wts.Fit (w : Wts) (y : Book) : Prop := w.grids.length = y.grids.length ∧ w.stars.length = y.stars.length
theorem first_long {y : Book} (o : y.Ok) (c : y.Closed) {w : Wts} (hw : w.Fit y) (x : Six List) :
    Both (fun _ i p _ => Long (wide (y.sizes[i]!)[1]!) p ∧ (y.Zero → (∀ u ∈ w.stars, IsUnit (1 + u.getD 0 0 ^ 256)) → Clean p)) (first y w x) x := by
  obtain ⟨o1, o2, o3, o4, o5, o6⟩ := o.rows
  obtain ⟨c1, c2, c3, c4, c5, c6⟩ := c
  have one {R : Type} [CommRing R] {r : Rows R} (o : r.Ok) (c : r.Closed) (w x : List R) {Z U : Prop} (z : Z → r.Zero) :
      Long (wide (r.left.length + 0)) (Book.ended (r.weigh w) x) ∧ (Z → U → Clean (Book.ended (r.weigh w) x)) :=
    ⟨(ended_long (rows_weigh o c w).1 x).1, fun a _ => (ended_long (rows_weigh o c w).1 x).2 ((rows_weigh o c w).2 (z a))⟩
  refine ⟨one o1 c1 _ _ (·.1), one o2 c2 _ _ (·.2.1), ?_, ?_, one o5 c5 _ _ (·.2.2.2.2.1), one o6 c6 _ _ (·.2.2.2.2.2.1)⟩
  · have := parts_weigh (step := Grid.weigh) (size := fun g => g.outer * g.inner) (good := fun a => ∀ v ∈ a.1.values, v = 0) (y.grids.zip w.grids)
      (fun a ha n c hc => grid_weigh (o.parts.2.1 _ (List.of_mem_zip ha).1) _ hc) (rows_weigh o3 c3 w.rows.p).1
    rw [List.map_fst_zip hw.1.ge] at this
    exact ⟨(ended_long this.1 _).1, fun z _ => (ended_long this.1 _).2
      (this.2 (fun a ha => z.2.2.2.2.2.2.2 _ (List.of_mem_zip ha).1) ((rows_weigh o3 c3 _).2 z.2.2.1))⟩
  · have := parts_weigh (step := Star.weigh) (size := (·.rights.flatten.length))
      (good := fun a => IsUnit (1 + a.2.getD 0 0 ^ 256) ∧ ∀ p < a.1.lin.length, a.1.value p = 0) (y.stars.zip w.stars)
      (fun a ha n c hc => (star_weigh (o.parts.1 _ (List.of_mem_zip ha).1) _ hc).imp_right fun h g => h g.1 g.2) (rows_weigh o4 c4 w.rows.a).1
    rw [List.map_fst_zip hw.2.ge] at this
    exact ⟨(ended_long this.1 _).1, fun z u => (ended_long this.1 _).2 (this.2 (fun a ha => ⟨u _ (List.of_mem_zip ha).2,
      z.2.2.2.2.2.2.1 _ (List.of_mem_zip ha).1⟩) ((rows_weigh o4 c4 _).2 z.2.2.2.1))⟩

theorem next_long {n} {p : Check.Parts R} (h : Long n p) {b} (hb : 0 < b) (kept z) : Long (upto n b) (p.next C b false kept z) := by
  simp [Long, Check.Parts.next, Check.Parts.size, Check.Parts.near, Check.Parts.far, h.1, h.2.1, upto_zero hb]
theorem clean_iff {n} {p : Check.Parts R} (h : Long n p) : Clean p ↔ p.error C = 0 := by
  rw [error_eq p (by simp [h.1]), h.1, Clean, sub_eq_zero]; simp [dot]
theorem levels_long {bs : List ℕ} (hb : ∀ b ∈ bs, 2 ≤ b ∧ b ≤ 8) {n p} (h : Long n p) (kept z k) : Long (upto n (bs.take k).prod) (levels C bs kept z k p) := by
  induction k with
  | zero => simpa [upto_one, levels] using h
  | succ k ih =>
    rw [levels_succ]
    split_ifs with e
    · have := (hb _ (List.getElem_mem e)).1
      rw [List.prod_take_succ _ _ e, ← upto_upto n (List.prod_pos fun b c => by have := hb b (List.mem_of_mem_take c); omega) (by omega),
        getElem!_pos bs k e]
      exact next_long ih (by omega) _ _
    · rwa [List.take_of_length_le (by omega)] at ih ⊢
theorem levels_clean (hn : Nodes C.nodes) (p0 : 0 < C.pack) {bs : List ℕ} (hb : ∀ b ∈ bs, 2 ≤ b ∧ b ≤ 8) {n p} (h : Long n p) (c : Clean p) {kept z k}
    (hk : ∀ l < k, l < bs.length → kept l = (levels C bs kept z l p).values C bs[l]!) : Clean (levels C bs kept z k p) := by
  induction k with
  | zero => exact c
  | succ k ih =>
    have ih := ih fun l hl => hk l (by omega)
    have a := levels_long (C := C) hb h kept z k
    rw [levels_succ]
    split_ifs with e
    · have := hb _ (List.getElem_mem e)
      rw [← getElem!_pos bs k e] at this
      rw [clean_iff (C := C) (next_long a (by omega) _ _), hk k (by omega) e]
      exact next_zero hn p0 (by omega) this.2 (by simp [a.1]) ((clean_iff a).1 ih) _ _
    · exact ih
/-- The blocks for n products. -/
def blocksFor (n : ℕ) : List ℕ := if n = 0 then [] else Full.least n 0
theorem blocks_small (n : ℕ) : ∀ b ∈ blocksFor n, 2 ≤ b ∧ b ≤ 8 := by
  unfold blocksFor
  split_ifs
  exacts [nofun, Full.least_small _ _]
theorem blocks_nil (n : ℕ) : blocksFor n = [] ↔ n = 0 := by
  unfold blocksFor
  split_ifs with c
  · exact iff_of_true rfl c
  · exact iff_of_false (List.length_pos_iff.1 (Full.least_length n 0 ▸ Full.depth_pos (Nat.pos_of_ne_zero c) 0)) c
theorem levels_end {n p} (h : Long (wide n) p) (kept z) {k} (hk : (blocksFor n).length ≤ k) :
    Long (if blocksFor n = [] then 0 else 1) (levels C (blocksFor n) kept z k p) := by
  have := levels_long (C := C) (blocks_small n) h kept z k
  rw [List.take_of_length_le hk] at this
  convert this using 1
  by_cases c : n = 0
  · simp [c, blocksFor, wide, upto]
  · have := (Full.least_facts n 0).2.1
    simp only [blocks_nil, c, if_false, wide]
    rw [blocksFor, if_neg c]
    exact le_antisymm (upto_pos (by omega) (by omega)) (upto_le_of (by omega) (by omega))
theorem gap_zero {P : Prop} [Decidable P] {p : Check.Parts R} (h : Long (if P then 0 else 1) p) (c : Clean p) {x} (hx : ¬ P → x = p.xw.getD 0 0) (θ) :
    gap p x true θ = 0 := by
  obtain ⟨-, h1, h2⟩ := h
  unfold gap Clean at *
  split_ifs at h1 h2 with e
  · simp [← c, List.length_eq_zero_iff.1 h1, dot]
  · obtain ⟨a, e1⟩ := List.length_eq_one_iff.1 h1
    obtain ⟨b, e2⟩ := List.length_eq_one_iff.1 h2
    simp [← c, hx e, e1, e2, dot]

end Refine.SeedEngineFirm.Honest.Account
