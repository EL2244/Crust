import Refine.SeedEngine.Proof.Full.DrawnLoops
/-! # The loop that adds the wires of a masked place -/
noncomputable section
namespace Refine.SeedEngine.Batch.Full.Code
open Aeneas Aeneas.Std Aeneas.Std.WP Result seed_engine Classical
open Rust hiding vec
open seed_engine.program hiding Ring Unit
open Refine.SeedEngine.Proof Refine.SeedEngine.Batch.Proof
open Build (word set ruled vec snoc Makes card Within most need wire IsBits one addNode addShown bare addStep addLine knows Admits told head
  readyOf Panel countOf upto)
open Build.Code (eq_ok of_eq unc idx sidx idxMut push_eq len_eq slen_eq new_eq add_eq add_wide mul_wide sub_eq larger_eq last_eq ext' ext''
  need_need need_congr need_true need_eq nodeAt count_at ready_at readyPublic_at shown_eq' bits_eq knows_eq panel_eq plain_eq
  idxMut_last idx_last ceil_eq)
variable {c : Program} {n : ℕ}
open Build (word_val vec_val snoc_val vec_eq word_eq)

/-- The fields of a program, as the loop carries them. -/
def flat (x : Program × alloc.vec.Vec Wire) := (x.1.plan.terms, x.1.plan.parties, x.1.plan.nodes, x.1.plan.steps, x.1.plan.publics, x.1.plan.lines,
  x.1.plan.regions, x.1.plan.ties, x.1.plan.numbers, x.1.plan.factors, x.1.plan.factors_ready, x.1.plan.own_wires, x.1.plan.link,
  x.1.plan.weighed, x.1.plan.folds, x.1.plan.run, x.1.plan.checks, x.1.plan.covered, x.1.plan.rounds, x.1.plan.firm, x.1.plan.seals, x.1.slot, x.1.follows, x.1.packs, x.1.«name», x.1.growth,
  x.1.wide, x.1.hides, x.1.refused, x.2)
/-- The state after j turns. -/
def outs (d : Program) (S : alloc.vec.Vec Step) (s : Step) (M : List Wire) (x : ℕ → Node) (count j : ℕ) : Program × alloc.vec.Vec Wire :=
  let o := (List.range' d.plan.nodes.val.length j).map word
  (need { d with plan.nodes := vec (d.plan.nodes.val ++ (List.range j).map x), plan.steps := snoc S { s with also := vec (M.zip o).tail } }
    (j = 0 ∨ 0 < count), vec o)
theorem zip_more {α β : Type} [Inhabited α] (M : List α) (o : List β) (y : β) (h : o.length < M.length) :
    M.zip (o ++ [y]) = M.zip o ++ [(M[o.length]!, y)] := by
  induction M generalizing o with
  | nil => simp at h
  | cons a M ih => cases o with
    | nil => simp
    | cons b o => simp [ih o (by simpa using h)]
theorem outs_eq [Mode] (d : Program) {ring : Ring} (hr : WireRing ring) (S : alloc.vec.Vec Step) (s : Step) (hS : d.plan.steps = snoc S s)
    (ha : s.also = vec []) (M : List Wire) (σ : ℕ → Usize) (hk : M.length ≤ 33) (h1 : d.plan.nodes.val.length + 40 < 2 ^ 32)
    (h2 : S.val.length + 1 < 2 ^ 32) (hM : ∀ i < M.length, M[i]!.val < d.plan.nodes.val.length ∧ (d.plan.nodes.val[M[i]!.val]!).slot = σ i)
    (known : U32) (count round : Usize) :
    Program.masked_in_loop ⟨0#usize, (vec M).len⟩ d.plan.terms d.plan.parties d.plan.nodes d.plan.steps d.plan.publics d.plan.lines
      d.plan.regions d.plan.ties d.plan.numbers d.plan.factors d.plan.factors_ready d.plan.own_wires d.plan.link d.plan.weighed d.plan.folds
      d.plan.run d.plan.checks d.plan.covered d.plan.rounds d.plan.firm d.plan.seals d.slot d.follows d.packs d.«name» d.growth d.wide d.hides d.refused (word S.val.length) known ring count round
      (vec M) (vec []) = ok (flat (outs d S s M (fun i => ⟨ring, count, round, known, false, σ i, false, .Shown⟩) count.val M.length)) := by
  have hv : (vec M).val = M := vec_val (by omega)
  have hk' : (vec M).len.val = M.length := by simp [hv]
  unfold Program.masked_in_loop
  refine range_eq _ (fun j => flat (outs d S s M (fun i => ⟨ring, count, round, known, false, σ i, false, .Shown⟩) count.val j))
    _ _ _ _ (by simp) ?_ ?_ ?_
  · simp [flat, outs, hS, ← ha, need]
  · intro i it it' _ hi e
    rw [hk'] at hi
    obtain ⟨m1, m2⟩ := hM _ hi
    generalize hx : (fun i => (⟨ring, count, round, known, false, σ i, false, .Shown⟩ : Node)) = x
    have e4 : (vec (d.plan.nodes.val ++ (List.range i.val).map x)).val = _ := vec_val (by simp; omega)
    have e5 : (vec ((List.range' d.plan.nodes.val.length i.val).map word)).val = _ := vec_val (by simp; omega)
    have l4 : (vec (d.plan.nodes.val ++ (List.range i.val).map x)).val.length = d.plan.nodes.val.length + i.val := by rw [e4]; simp
    have l5 : (vec ((List.range' d.plan.nodes.val.length i.val).map word)).val.length = i.val := by rw [e5]; simp
    have g1 (y : Node) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Node)
        (snoc (vec (d.plan.nodes.val ++ (List.range i.val).map x)) y) M[i.val]! = ok d.plan.nodes.val[M[i.val]!.val]! := by
      rw [idx _ _ (by rw [snoc_val _ (by omega), List.length_append]; omega), snoc_val _ (by omega), e4, List.append_assoc,
        Build.getElem!_prefix (List.prefix_append ..) m1]
    have g2 (w : Wire) : alloc.vec.Vec.index (core.slice.index.SliceIndexUsizeSlice Wire)
        (snoc (vec ((List.range' d.plan.nodes.val.length i.val).map word)) w) i = ok w := by
      have := idx_last (vec ((List.range' d.plan.nodes.val.length i.val).map word)) w (by omega)
      rwa [l5, Build.word_of_val] at this
    have g3 (y : Node) := idxMut_last (vec (d.plan.nodes.val ++ (List.range i.val).map x)) y (by omega)
    have g4 (y : Step) := idxMut_last S y h2
    have nx : snoc (vec (d.plan.nodes.val ++ (List.range i.val).map x)) ⟨ring, count, round, known, false, σ i.val, false, .Shown⟩ =
        vec (d.plan.nodes.val ++ (List.range (i.val + 1)).map x) := by
      rw [snoc_vec _ _ (by simp; omega), List.range_succ, List.map_append, List.append_assoc, ← hx]; rfl
    have no : snoc (vec ((List.range' d.plan.nodes.val.length i.val).map word)) (word (d.plan.nodes.val.length + i.val)) =
        vec ((List.range' d.plan.nodes.val.length (i.val + 1)).map word) := by
      rw [snoc_vec _ _ (by simp; omega), List.range'_concat]; simp
    have rf : ∀ b : Bool, ((b || !@decide (i.val = 0 ∨ 0 < count.val) (propDecidable _)) || !@decide (0 < count.val) (propDecidable _)) =
        (b || !@decide (i.val + 1 = 0 ∨ 0 < count.val) (propDecidable _)) := by
      intro b; by_cases 0 < count.val <;> simp [*]
    simp only [flat, outs, need]
    unfold Program.masked_in_loop.body
    rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from e, bind_tc_ok, uncurry_apply_pair]
    dsimp only
    rw [node_eq hr (by simp only; omega), bind_tc_ok]
    simp only [addNode, need, uncurry_apply_pair, push_eq _ _ (show (vec ((List.range' d.plan.nodes.val.length i.val).map word)).val.length + 1 < _
      by omega), bind_tc_ok, idx (vec M) i (by rw [hv]; exact hi), hv, g1, g2, g3, g4, m2, nx, rf]
    simp only [l4, no]
    by_cases z : i.val = 0
    · refine (if_neg (by scalar_tac)).trans ?_
      have : (M.zip ((List.range' d.plan.nodes.val.length (i.val + 1)).map word)).tail =
          (M.zip ((List.range' d.plan.nodes.val.length i.val).map word)).tail := by
        rw [z]; cases M <;> simp
      rw [this]
    · refine (if_pos (by scalar_tac)).trans ?_
      have lz : (M.zip ((List.range' d.plan.nodes.val.length i.val).map word)).length = i.val := by simp; omega
      rw [push_eq _ _ (by rw [vec_val (by simp; omega)]; simp; omega), bind_tc_ok, snoc_vec _ _ (by simp; omega),
        ← List.tail_append_of_ne_nil (by intro q; rw [q] at lz; exact z lz.symm), List.range'_concat, List.map_append, List.map_singleton,
        zip_more _ _ _ (by simpa using hi)]
      simp
  · intro it it' e
    simp only [flat, hk']
    unfold Program.masked_in_loop.body
    rw [show core.iter.range.IteratorRange.next core.iter.range.StepUsize it = _ from e, bind_tc_ok, uncurry_apply_pair]

end Refine.SeedEngine.Batch.Full.Code
