import RobustTables.Proof.Joined.Plan
import RobustTools.Proof.FormsAffine

/-! # Joined accounts: the form `Δ` is affine -/
noncomputable section
namespace RobustTables.Groups
open Finset Function Classical Common RobustTools
open RobustTools.Checks (said coin omega depth Straight)
open RobustTools.Proof.Form (affine mem_mul mem_add mem_sub mem_neg mem_sum mem_list affine_const affine_at Inside affine_wires getD_mem mem_products)
open SeedEngine (Triple)

namespace Shape
variable {T η K : Type} [CommRing K] (x : Grouped η K)
/-- All rows, those of inputs first. -/
def lines : List (Row (η × (ℕ → K)) K) := x.inner.mapIdx (fun i q => ⟨q.toQuad.less i, fun g => q.other g ∘ Prod.fst⟩) ++ x.rows
theorem spread_all : x.spread.all = (lines x).zipIdx.map (Prod.map (·.spread (x.shared.map (· ∘ Prod.fst))) id) := by
  rw [Claim.all, ← List.zipIdx_map, lines, List.map_append]
  congr 2
  refine List.ext_getElem (by simp [Grouped.spread]) fun i _ _ => ?_
  simp only [Grouped.spread, List.getElem_mapIdx, List.getElem_map, Quad.less, Row.spread, List.map_append]
  congr 2
  exact List.ext_getElem (by simp) fun _ _ _ => by simp [comp_def]
theorem own_all : x.own.all = (lines x).zipIdx.map (Prod.map (·.toQuad) id) := by
  rw [Claim.all, ← List.zipIdx_map, lines, List.map_append]
  congr 2
  exact List.ext_getElem (by simp [Grouped.own]) fun i _ _ => by simp [Grouped.own]
theorem others_eq (g : ℕ) : x.others g = (lines x).map (·.other g) := by
  rw [Grouped.others, lines, List.map_append]
  congr 1
  exact List.ext_getElem (by simp) fun i _ _ => by simp
theorem others_sum (g : ℕ) (ω : ℕ → K) (v : η × (ℕ → K)) :
    ((x.others g).zipIdx.map fun y => ω y.2 * y.1 v) = (lines x).zipIdx.map fun y => ω y.2 * y.1.other g v := by
  rw [others_eq, List.zipIdx_map, List.map_map]; rfl
variable {x}
/-- A test on all factors of the spread holds on those of each row, and on the shared factors beside it. -/
theorem all_lines {P : (η × (ℕ → K) → K) → Prop} (s : ∀ y ∈ x.spread.all, y.1.All P) {q : Row (η × (ℕ → K)) K × ℕ} (hq : q ∈ (lines x).zipIdx) :
    q.1.toQuad.All P ∧ ∀ g (hg : g < x.shared.length), P (q.1.other g) ∧ P (x.shared[g] ∘ Prod.fst) := by
  have := s _ (spread_all x ▸ List.mem_map_of_mem hq)
  refine ⟨⟨fun y hy => this.1 y (List.mem_append_right _ hy), this.2⟩, fun g hg => this.1 (_, _) (List.mem_append_left _ ?_)⟩
  exact List.mem_mapIdx.2 ⟨g, by simpa using hg, by rw [List.getElem_map]; rfl⟩
theorem all_own {P : (η × (ℕ → K) → K) → Prop} (s : ∀ y ∈ x.spread.all, y.1.All P) : ∀ y ∈ x.own.all, y.1.All P := fun y hy => by
  rw [own_all] at hy
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hy
  exact (all_lines s hq).1
/-- A statement with a product has a row. -/
theorem exists_line (p : ¬ x.spread.Plain) : ∃ q, q ∈ (lines x).zipIdx := by
  cases e : (lines x).zipIdx with
  | nil => exact absurd (by rw [Claim.Plain, Claim.products, spread_all, e]; rfl) p
  | cons q _ => exact ⟨q, List.mem_cons_self⟩
theorem mem_when {M : Submodule K (T → K)} {P : Prop} [Decidable P] {φ ψ : T → K} (h : P → φ ∈ M) (h' : ¬ P → ψ ∈ M) :
    (fun u => if P then φ u else ψ u) ∈ M := by
  split_ifs with p; exacts [h p, h' p]
/-- The new `Z` reads the old one and the kept values alone. -/
theorem next_Z {M : Submodule K (T → K)} {c : T → Triple Unit K} (h : (fun u => (c u).Z ()) ∈ M) {g : T → ℕ → K} (hg : ∀ m, (g · m) ∈ M)
    (ν : ℕ → K) (b B : ℕ) (z : K) : (fun u => ((c u).next ν b B () (g u) z).Z ()) ∈ M := by
  simp only [Triple.next, if_true]
  exact mem_add (mem_mul _ h) (mem_sub (mem_sum _ fun m _ => mem_mul _ (hg m)) (mem_mul _ (mem_sum _ fun m _ => hg m)))
variable {A : Submodule K (η → K)} (h1 : 1 ∈ A) (ω e : ℕ → K) (w : Claim η K)
include h1
/-- The first claim of a plain statement of degree two is affine, on the wires of any statement. -/
theorem plain_inside {y : Claim η K} (s : ∀ z ∈ y.all, z.1.All (Affine A)) :
    Inside (affine A Mask) fun h => y.start ω (w.wires h e) (h.2 .last) := by
  have p (z) (hz : z ∈ y.products) : Affine A z.2.1 ∧ Affine A z.2.2 := by
    obtain ⟨q, hq, -, hp⟩ := mem_products hz
    exact (s q hq).1 _ hp
  refine ⟨fun k => getD_mem _ (fun z hz => mem_mul _ (affine_wires _ h1 (p z hz).1 _)) (l' := [fun h => h.2 .last])
    (fun _ h => List.mem_singleton.1 h ▸ affine_at _ _) k, fun k => ?_, mem_neg (mem_list _ fun q hq => mem_mul _ (affine_wires _ h1 (s q hq).2 _))⟩
  simpa only [Claim.start, List.map_nil, List.append_nil] using getD_mem _ (fun z hz => affine_wires w h1 (p z hz).2 e) (l' := []) (by simp) k
theorem start_inside (s : ∀ z ∈ x.spread.all, z.1.All (Affine A)) (p : ¬ x.spread.Plain) :
    Inside (affine A Mask) fun h => x.start ω (w.wires h e) (h.2 .last) := by
  have own := plain_inside h1 ω e w (all_own s)
  obtain ⟨q, hq⟩ := exists_line p
  refine ⟨fun k => mem_when (fun hk => ?_) fun _ => own.1 _, fun k => mem_when (fun hk => ?_) fun _ => own.2.1 _, own.2.2⟩
  · simp only [others_sum]
    exact mem_list _ fun y hy => mem_mul _ (affine_wires w h1 ((all_lines s hy).2 k hk).1 e)
  · simp only [List.getD_eq_getElem?_getD, List.getElem?_map, List.getElem?_eq_getElem hk, Option.map_some, Option.getD_some]
    exact affine_wires w h1 ((all_lines s hq).2 k hk).2 e
end Shape
open Shape

variable {G : Checks} {S : Statement G} {t : G.Talk} {c : G.Rg}
theorem folded_affine (ok : G.Ok) (s : Straight (spread S)) (p : ¬ (spread S c).Plain) (n : ℕ) :
    Inside (affine (G.forms c) Mask) fun h => folded S t c h n := by
  induction n with
  | zero => exact start_inside (ok c).1 _ _ _ (s c) p
  | succ n ih => exact ih.next (fun m => mem_add (affine_at _ _) (affine_const (ok c).1 _)) ..
theorem folded_Z (ok : G.Ok) (s : Straight (spread S)) (n : ℕ) : (fun h => (folded S t c h n).Z ()) ∈ affine (G.forms c) Mask := by
  induction n with
  | zero => exact (plain_inside (ok c).1 _ _ _ (all_own (s c))).2.2
  | succ n ih => exact next_Z ih (fun m => mem_add (affine_at _ _) (affine_const (ok c).1 _)) ..

theorem deltaAffine : DeltaAffine := fun G S t c ok s => by
  change (fun h => delta S t c h) ∈ affine (G.forms c) Mask
  unfold delta
  by_cases p : (spread S c).Plain
  · simp only [if_pos p]; exact mem_neg (folded_Z ok s _)
  · have := folded_affine (t := t) ok s p (spread S c).blocks.length
    simp only [if_neg p]
    exact mem_add (mem_sub (mem_mul _ (this.2.1 0)) this.2.2) (mem_mul _ (mem_sub (this.1 0) (affine_const (ok c).1 _)))

end RobustTables.Groups
