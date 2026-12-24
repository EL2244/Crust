import Refine.Seed.Statement.SessionTop
import Refine.Seed.Proof.SessionTop.CarriesTools
import Refine.Seed.Proof.Session.Orders
import Refine.Seed.Proof.Log

/-! # The wrapper reads and writes posts as the machine does, once it has learned the digests that they need -/

set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Wrap

open Aeneas Aeneas.Std varve Classical Common Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Member Body Ctx Step Inbox Post Part Joins Dealing File dom)
open _root_.Seed.Session.Real (Draws In)

theorem bodyOf_congr {H H' : Calls} {st : setup.Setup} {π : Process} {m m' : Member (model st) (types st)}
    (h1 : H'.kemValid = H.kemValid) (h2 : H'.part [] = H.part []) (h3 : m'.last = m.last) (h4 : m'.joins = m.joins)
    (h5 : m'.counted = m.counted) : bodyOf H' st π m' = bodyOf H st π m := by
  funext i x
  have e : digestsOf H' st = digestsOf H st := by
    funext l j; unfold digestsOf; rw [h2]
  cases m; cases m'
  dsimp only at h3 h4 h5
  subst h3 h4 h5
  unfold bodyOf
  rw [h1, e]
  rfl

theorem posts_congr {H H' : Log.Calls} {n keys run step r} {b : List ℕ} (hv : H'.verify = H.verify)
    (h : ∀ e ∈ (Log.entriesFrom b 0).getD [], H'.post run (e.sender % 256) (Log.within b e.head) =
      H.post run (e.sender % 256) (Log.within b e.head) ∧ H'.part (Log.within b e.part) = H.part (Log.within b e.part)) :
    Log.posts H' n keys run step r b = Log.posts H n keys run step r b := by
  unfold Log.posts
  rcases he : Log.entriesFrom b 0 with _ | es
  · rfl
  rw [he, Option.getD_some] at h
  have : es.filterMap (Log.accept H' n keys run step r b) = es.filterMap (Log.accept H n keys run step r b) :=
    List.filterMap_congr fun e hm => by
      unfold Log.accept Log.signedBy
      dsimp only
      rw [(h e hm).1, (h e hm).2, hv]
  rw [Option.map_some, Option.map_some, this]

variable {Pr : Type} {st : setup.Setup} {G : Given Pr} {vk : Pr ⊕ Party → Vk} {z z' : Z st G} {T : Posts}
  {m m' : Member (model st) (τ st G)} {π : Pr}

/-- The four inputs that mark missing and failing parts. -/
def marks (st : setup.Setup) (G : Given Pr) : List (In (frame st G) Dig) :=
  [.part none, .part (some (none, some 0)), .part (some (none, none)), .slice none]
/-- The table z' holds the true digests of the inputs l. -/
def Knows (z z' : Z st G) (l : List (In (frame st G) Dig)) : Prop := ∀ i ∈ l, z'.hash i = z.hash i

theorem absent_eq (h : Knows z z' (marks st G)) : absent z' = absent z := h _ (by simp [marks])
theorem turn_eq (h : Knows z z' (marks st G)) : turn z' = turn z := by
  have f : ∀ P, failing z' P = failing z P := fun P => by
    unfold failing
    split_ifs
    · exact h _ (by simp [marks])
    · exact h _ (by simp [marks])
  funext M i d j
  unfold turn
  rw [absent_eq h, f]
theorem bodyUp_eq (h : Knows z z' (marks st G)) : bodyUp vk z' = bodyUp vk z := by
  funext M i b
  cases b <;> simp only [bodyUp, turn_eq h]
theorem bodyDown_eq (h : Knows z z' (marks st G)) : bodyDown vk z' = bodyDown vk z := by
  funext M i b
  cases b <;> simp only [bodyDown, turn_eq h]
theorem Near.last (h : Near m m') : m'.last = m.last := by obtain ⟨_, rfl, -⟩ := h; rfl
theorem Near.joins (h : Near m m') : m'.joins = m.joins := by obtain ⟨_, rfl, -⟩ := h; rfl
theorem Near.counted (h : Near m m') : m'.counted = m.counted := by obtain ⟨_, rfl, -⟩ := h; rfl
theorem down_counted (h : Knows z z' (marks st G)) (hn : Near m m') : (down vk z' m').counted = (down vk z m).counted := by
  simp only [down, turn_eq h, hn.joins, hn.counted]
theorem down_joins (hn : Near m m') : (down vk z' m').joins = (down vk z m).joins := by
  simp only [down, hn.joins]
theorem down_last (hn : Near m m') : (down vk z' m').last = (down vk z m).last := hn.last

theorem postIn_eq (h : Knows z z' (marks st G)) (hn : Near m m') : postIn vk z' m' = postIn vk z m := by
  funext c j head
  have e : ∀ s : Step, bodyOf { G.base with part := fun _ => absent z' } st ⟨0, 0, 0⟩ { down vk z' m' with last := some s } =
      bodyOf { G.base with part := fun _ => absent z } st ⟨0, 0, 0⟩ { down vk z m with last := some s } := fun s =>
    bodyOf_congr rfl (absent_eq h) rfl (down_joins (vk := vk) (z := z) (z' := z') hn) (down_counted (vk := vk) h hn)
  unfold postIn
  simp only [e, bodyUp_eq h, hn.joins]
theorem partIn_eq (hn : Near m m') : partIn m' = partIn m := by
  funext b
  unfold partIn
  rw [hn.last, hn.counted]
theorem post_eq (h : Knows z z' (marks st G)) (hn : Near m m') {c j head} (hk : Knows z z' (postIn vk z m c j head).toList) :
    (reading vk z' T m').post c j head = (reading vk z T m).post c j head := by
  show ((postIn vk z' m' c j head).map z'.hash).getD _ = ((postIn vk z m c j head).map z.hash).getD _
  rw [postIn_eq h hn]
  rcases e : postIn vk z m c j head with _ | i
  · rfl
  · exact hk i (by simp [e])
theorem part_eq (hn : Near m m') {b} (hk : Knows z z' [partIn m b]) :
    (reading vk z' T m').part b = (reading vk z T m).part b := by
  show z'.hash (partIn m' b) = z.hash (partIn m b)
  rw [partIn_eq hn]
  exact hk _ (List.mem_singleton_self _)
theorem partIn_nil : partIn m [] = if number m.last < 7 then .part none else .slice none := by
  simp [partIn]
theorem part_nil (h : Knows z z' (marks st G)) (hn : Near m m') :
    (reading vk z' T m').part [] = (reading vk z T m).part [] := part_eq hn fun i hi => by
  rw [List.mem_singleton.1 hi, partIn_nil]
  split_ifs
  · exact h _ (by simp [marks])
  · exact h _ (by simp [marks])

/-- The inputs that a delivery's heads and parts hold. -/
def entryInputs (vk : Pr ⊕ Party → Vk) (z : Z st G) (m : Member (model st) (τ st G)) (c : Dig) (b : List ℕ) :
    List (In (frame st G) Dig) := ((Log.entriesFrom b 0).getD []).flatMap fun e =>
  (postIn vk z m c (e.sender % 256) (Log.within b e.head)).toList ++ [partIn m (Log.within b e.part)]
theorem entryInputs_eq (h : Knows z z' (marks st G)) (hn : Near m m') {c b} :
    entryInputs vk z' m' c b = entryInputs vk z m c b := by
  unfold entryInputs
  rw [postIn_eq h hn, partIn_eq hn]
theorem messages_eq (h : Knows z z' (marks st G)) (hn : Near m m') {c b} (hk : Knows z z' (entryInputs vk z m c b)) :
    messages vk z' T m' π c b = messages vk z T m π c b := by
  have e : ∀ n ring step r, Log.posts (reading vk z' T m').toCalls n ring c step r b =
      Log.posts (reading vk z T m).toCalls n ring c step r b := fun _ _ _ _ =>
    posts_congr rfl fun e he => ⟨post_eq h hn fun i hi =>
      hk i (List.mem_flatMap.2 ⟨e, he, List.mem_append_left _ hi⟩), part_eq hn fun i hi =>
        hk i (List.mem_flatMap.2 ⟨e, he, List.mem_append_right _ hi⟩)⟩
  unfold messages
  simp only [e, hn.last, hn.joins]
theorem inboxOf_eq (h : Knows z z' (marks st G)) (hn : Near m m') :
    inboxOf (reading vk z' T m') st (proc G π 0) (down vk z' m') =
      inboxOf (reading vk z T m) st (proc G π 0) (down vk z m) := by
  funext x i
  unfold inboxOf
  rw [bodyOf_congr (H := reading vk z T m) (H' := reading vk z' T m') (m := down vk z m) (m' := down vk z' m') rfl
    (part_nil h hn) (down_last hn) (down_joins hn) (down_counted h hn)]
theorem inboxUp_eq (h : Knows z z' (marks st G)) (hn : Near m m') : inboxUp vk z' T m' π = inboxUp vk z T m π := by
  funext x i
  unfold inboxUp
  rw [inboxOf_eq h hn, bodyUp_eq h, hn.joins]
theorem refused_eq (h : Knows z z' (marks st G)) (hn : Near m m') : refused vk z' T m' π = refused vk z T m π := by
  funext x
  unfold refused refusal
  rw [inboxOf_eq h hn, down_last hn]

theorem partsOf_eq (h : Knows z z' (marks st G)) (hn : Near m m') : partsOf vk z' T m' π = partsOf vk z T m π := by
  funext y
  unfold partsOf partsBytes _root_.Seed.Session.dealers
  rw [bodyDown_eq h, hn.joins, down_counted h hn]
theorem headOf_eq (h : Knows z z' (marks st G)) (hn : Near m m') {y}
    (hk : Knows z z' ((partsOf vk z T m π y).map (partIn m))) : headOf vk z' T m' π y = headOf vk z T m π y := by
  unfold SessionTop.headOf Log.headOf
  rw [partsOf_eq h hn, bodyDown_eq h, hn.joins, hn.last]
  refine congrArg₂ (· ++ ·) (congrArg _ ?_) ?_
  · exact List.flatMap_congr fun p hp => congrArg _ (part_eq hn fun i hi =>
      hk i (List.mem_singleton.1 hi ▸ List.mem_map_of_mem hp))
  · unfold bodyBytes _root_.Seed.Session.members _root_.Seed.Session.missing _root_.Seed.Session.dealers
    rw [down_joins (z := z) hn, down_counted h hn]
theorem sealed_eq (h : Knows z z' (marks st G)) (hn : Near m m') {y}
    (hk : Knows z z' ((partsOf vk z T m π y).map (partIn m))) : sealed vk z' T m' π y = sealed vk z T m π y := by
  funext s
  unfold sealed
  rw [headOf_eq h hn hk, partsOf_eq h hn]
theorem toSign_eq (h : Knows z z' (marks st G)) (hn : Near m m') {y}
    (hk : Knows z z' ((partsOf vk z T m π y).map (partIn m)))
    (hp : Knows z z' (postIn vk z m (digestOf G y.1) (G.point π).val (headOf vk z T m π y)).toList) :
    toSign vk z' T m' π y = toSign vk z T m π y := by
  unfold SessionTop.toSign
  rw [headOf_eq h hn hk, post_eq h hn hp, hn.last]

end Refine.Seed.SessionTop.Proof.Wrap
