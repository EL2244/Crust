import Ml87.Glaze.Joined.Proof.Argument.StepsBase
-- A copy of `Glaze.Joined.Proof.Argument.StepsStay` at the constants of ML-DSA-87.
/-! # What a table gives under the name of a cheater stays -/
noncomputable section
namespace Glaze.Game.Joined.Argument
open Common hiding Vec
open Common.Threshold Polynomial Function Classical
open Finset hiding image
open scoped ENNReal
open Glaze.Game.Argument (Tied Costs Leads Single anyOf_spec anyOf_none anyOf_some anyOf_eq bind_same walk_stays lawWith_each_still ind_exists_le mean_union ro_keeps mean_seed mean_some mean_given)
variable {Γ : Setting} {α β : Type} {κ : Kind} {C : Finset (Party Γ.ρ)} {s s' : Lab Γ}

namespace Extends
variable (h : Extends C s s') (t : Tidy C s)
include h t
theorem forkWalk {root : Seed} (k : root ∈ s.known) (p : ℕ) :
    HashTree.walk (fun x => anyOf fun z => s'.table (.fork z.1 z.2) = some x) 14 p root = HashTree.walk (fun x => anyOf fun z => s.table (.fork z.1 z.2) = some x) 14 p root ∧
    ∀ y, HashTree.walk (fun x => anyOf fun z => s.table (.fork z.1 z.2) = some x) 14 p root = some y → y ∈ s.known :=
  walk_stays (K := (· ∈ s.known)) (fun x hx => congrArg anyOf (funext fun z => propext (h.old (z := .fork z.1 z.2) trivial hx)))
    (fun x y e => have e := anyOf_spec e; have c := (t.closed (.fork y.1 y.2) x trivial e).2; ⟨c (by simp [holds]), c (by simp [holds])⟩) 14 p k
theorem treeWalk (b : Name Γ) {root : Seed} (k : root ∈ s.known) (d p : ℕ) :
    HashTree.walk (fun x => anyOf fun z => s'.table (.tree b z.1 z.2) = some x) d p root = HashTree.walk (fun x => anyOf fun z => s.table (.tree b z.1 z.2) = some x) d p root ∧
    ∀ y, HashTree.walk (fun x => anyOf fun z => s.table (.tree b z.1 z.2) = some x) d p root = some y → y ∈ s.known :=
  walk_stays (K := (· ∈ s.known)) (fun x hx => congrArg anyOf (funext fun z => propext (h.old (z := .tree b z.1 z.2) trivial hx)))
    (fun x y e => have e := anyOf_spec e; have c := (t.closed (.tree b y.1 y.2) x trivial e).2; ⟨c (by simp [holds]), c (by simp [holds])⟩) d p k
theorem leafAt {b : Name Γ} (c : b.2.1 ∈ C) {root : Seed} (k : root ∈ s.known) : s'.table.leafAt κ b root = s.table.leafAt κ b root :=
  funext fun p => bind_same (h.forkWalk t k p).1 fun x e => congrArg anyOf (funext fun v => propext (h.old (z := .leaf κ b p v) c ((h.forkWalk t k p).2 x e)))
theorem passing {b : Name Γ} (c : b.2.1 ∈ C) {y : Seed × Degree κ} (k : y.1 ∈ s.known) (γ) : s'.table.passing b y γ = s.table.passing b y γ :=
  funext fun p => by unfold Table₃.passing; rw [h.leafAt t c k]
theorem linesOf {b : Name Γ} (c : b.2.1 ∈ C) {y : Seed × Degree κ} (k : y.1 ∈ s.known) : linesOf s'.table b y = linesOf s.table b y :=
  funext fun γ => by unfold Argument.linesOf; rw [h.passing t c k]
theorem columns {b : Name Γ} (c : b.2.1 ∈ C) {y : Seed × Degree κ} (k : y.1 ∈ s.known) : s'.table.columns b y = s.table.columns b y :=
  funext fun γ => by unfold Table₃.columns; rw [h.passing t c k]
theorem opened {b : Name Γ} (c : b.2.1 ∈ C) (K) {root : Seed} (k : root ∈ s.known) : s'.table.opened b K root = s.table.opened b K root := funext fun n => by
  unfold Table₃.opened
  split_ifs
  · exact bind_same (h.treeWalk t b k _ _).1 fun d e => congrArg _ (congrArg anyOf (funext fun x => propext
      (h.old (z := .entries b n x.1 x.2) c ((h.treeWalk t b k _ _).2 d e))))
  · rfl
theorem lines {u : Start Γ κ} (c : u.name.2.1 ∈ C) (o : s.chal (tested u) ≠ none) : s'.lines u = s.lines u := by
  unfold Lab.lines; rw [h.chal_eq (z := .degree ..) o, h.linesOf t c (y := (u.root, u.test)) (t.roots _ u.name _ o)]
theorem spots {u : Start Γ κ} (c : u.name.2.1 ∈ C) (o : s.chal (tested u) ≠ none) (e v) : s'.spots u e v = s.spots u e v := by
  unfold Lab.spots; rw [h.lines t c o, h.chal_eq (z := .degree ..) o, funext (h.passing t c (y := (u.root, u.test)) (t.roots _ u.name _ o))]
/-- The test of luck stays at the challenge of a cheater whose earlier challenges are drawn. -/
theorem unlucky {z : Ora₃ Γ} (c : Foul C z) (r : Ready s z) (k : holds z ⊆ s.known ∨ s'.table = s.table) (w : z.Ans) : s'.Unlucky z w ↔ s.Unlucky z w := by
  cases z with
  | degree κ b root =>
    simp only [Lab.Unlucky]
    rcases k with k | k
    · rw [h.leafAt t c (k (mem_singleton_self _))]
    · rw [k]
  | matrix u => simp only [Lab.Unlucky]; rw [h.lines t c r]
  | mix κ u => simp only [Lab.Unlucky]; rw [h.lines t c r]
  | points κ u q n => simp only [Lab.Unlucky]; rw [h.lines t c r.1, h.chal_eq r.2]
  | finish κ u q n v n' => simp only [Lab.Unlucky]; rw [h.chal_eq r.2.2]; simp only [h.spots t c r.1]
  | _ => exact c.elim
/-- The old challenges of cheaters stay lucky. -/
theorem lucky (z w) (o : s.full z = some w) (c : Foul C z) : Ready s' z ∧ ¬ s'.Unlucky z w :=
  ⟨h.ready (t.lucky z w o c).1, fun u => (t.lucky z w o c).2 ((h.unlucky t c (t.lucky z w o c).1 (.inl (by
    cases z with
    | degree κ b root => exact singleton_subset_iff.2 (t.roots κ b root (by rw [← s.full_challenge (z := .degree ..) trivial, o]; simp))
    | fork | tree | node | digest => exact c.elim
    | _ => exact empty_subset _)) w).1 u)⟩
end Extends

/-- The degree test of a block in the table has its challenge. -/
theorem Tidy.behind (t : Tidy C s) {b : Name Γ} {d y} (e : s.table.behind κ b d = some y) : s.chal (.degree κ b y.1) ≠ none :=
  t.tested _ _ _ y.2 (by rw [anyOf_spec e]; simp)
theorem Extends.matrixAt (h : Extends C s s') (t : Tidy C s) {b : Name Γ} (c : b.2.1 ∈ C) {d} (k : d ∈ s.known) : matrixAt s' κ b d = matrixAt s κ b d :=
  bind_same (congrArg anyOf (funext fun y => propext (h.old (z := .digest κ b y.1 y.2) trivial k))) fun y e => by
    rw [h.chal_eq (t.behind e), h.columns t c (t.roots _ _ _ (t.behind e))]
theorem stays : Stays := fun Γ C s s' t h => ⟨fun r K c k => by
  refine bind_same (congrArg anyOf (funext fun y => propext (h.old (z := .node (r.1, r.2.1, r.2.2.1) y.1 y.2) trivial k))) fun y e => ?_
  have e := anyOf_spec e
  have held := (t.closed (.node (r.1, r.2.1, r.2.2.1) y.1 y.2) _ trivial e).2
  rw [h.matrixAt t (b := (r.1, r.2.1, r.2.2.1)) c (held (by simp [holds])), h.opened t (b := (r.1, r.2.1, r.2.2.1)) c K (held (by simp [holds]))],
  fun r c k => by unfold pulledKey; rw [h.matrixAt t (b := (r.1, r.2.1, 0)) c k]⟩

/-! ## Extraction reads nothing new -/
theorem Tidy.matrix (t : Tidy C s) (κ : Kind) (b : Name Γ) (d : Seed) :
    lawWith (ro Ora₃.law) (s.table.matrix κ b d) s.chal = .pure (matrixAt s κ b d, s.chal) := by
  unfold Table₃.matrix matrixAt
  rcases e : s.table.behind κ b d with _ | y
  · rfl
  · obtain ⟨γ, g⟩ := Option.ne_none_iff_exists'.1 (t.behind e)
    simp only [Option.elim, Option.bind_some, g]
    rw [lawWith_map, ora₃, lawWith_call, ro_some _ g, PMF.pure_map]
theorem Tidy.sheet (t : Tidy C s) (r : Node Γ) (K : ℕ) :
    lawWith (ro Ora₃.law) (s.table.sheet (r.1, r.2.1, r.2.2.1) K r.2.2.2) s.chal = .pure (pulled s r K, s.chal) := by
  unfold Table₃.sheet pulled
  dsimp only
  generalize anyOf _ = o
  rcases o with _ | y
  · rfl
  · simp only [Option.elim, Option.bind_some]
    rw [lawWith_map, t.matrix, PMF.pure_map]
theorem looks : Looks := fun Γ C s s' id l K x e t h => by
  obtain ⟨T, m, rfl, -⟩ := goes_look.1 h
  unfold Table₃.extract at m
  rw [lawWith_seq, lawWith_each_still (v := fun b : Fin x.nodes.length => pulled s (id, l, b, x.nodes[b]) K) fun b => t.sheet (id, l, b, x.nodes[b]) K,
    PMF.pure_bind, lawWith_seq, t.matrix, PMF.pure_bind, lawWith_pure, PMF.mem_support_pure_iff] at m
  cases m
  refine ⟨rfl, fun b u hu => ?_, rfl⟩
  obtain ⟨lt, rfl⟩ := List.getElem?_eq_some_iff.1 hu
  exact dif_pos lt

end Glaze.Game.Joined.Argument
