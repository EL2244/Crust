import Refine.Seed.Proof.SessionTop.RareCells

/-! # What a process reads of a delivery follows from few cells -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Refine.Seed.SessionTop.Proof.Cells

open Aeneas Aeneas.Std varve Classical Common Refine.Seed Refine.Seed.Session Refine.Seed.SessionTop
open _root_.Seed.Session (Plan Env Member Body Ctx Step Inbox Post Part Joins Dealing File dom runOf countedCtx echoCtx)
open _root_.Seed.Session.Real (In Secrets joinList)

variable {Pr : Type} {st : setup.Setup} {G : Given Pr}

section Tools
variable {I D β γ X : Type} {n m : ℕ} {f : (I → D) → β}
/-- Cells with their values. -/
def withVals (h : I → D) (L : List I) : List (I × D) := L.map fun a => (a, h a)
theorem withVals_agree {h h' : I → D} {L : List I} (e : withVals h' L = withVals h L) : ∀ a ∈ L, h' a = h a :=
  fun a x => (Prod.mk.inj (List.map_inj_left.1 e a x)).2
theorem withVals_eq {h h' : I → D} {L : List I} (e : ∀ a ∈ L, h' a = h a) : withVals h' L = withVals h L :=
  List.map_congr_left fun a x => by rw [e a x]
theorem Dec.more {g : (I → D) → γ} (d : Dec Set.univ n f)
    (e : ∀ h₀, Dec {h ∈ Set.univ | f h = f h₀} m g) : Dec Set.univ (n + m) fun h => (f h, g h) :=
  d.bind fun h₀ _ => (e h₀).of fun _ y _ y' w => by rw [w, y.2, y'.2]
/-- Reads cells that f names. -/
theorem Dec.read (d : Dec Set.univ n f) (L : (I → D) → List I) (e : ∀ h h', f h' = f h → L h' = L h)
    (hl : ∀ h, (L h).length ≤ m) : Dec Set.univ (n + m) fun h => (f h, withVals h (L h)) :=
  d.more fun _ => Dec.cells (fun h y h' y' => e h h' (y'.2.trans y.2.symm)) fun h _ => hl h
/-- Goes on from a value that f fixes. -/
theorem Dec.next (d : Dec Set.univ n f) (a : (I → D) → X) (g : X → (I → D) → γ) (e : ∀ h h', f h' = f h → a h' = a h)
    (hg : ∀ h, Dec Set.univ m (g (a h))) : Dec Set.univ (n + m) fun h => (f h, g (a h) h) :=
  d.more fun _ => Dec.at (fun h _ => hg h) fun h y h' y' => e h h' (y'.2.trans y.2.symm)
theorem flat_le {α δ : Type} {l : List α} {g : α → List δ} (h : ∀ a, (g a).length ≤ m) :
    (l.flatMap g).length ≤ l.length * m := by
  induction l with
  | nil => simp
  | cons a l ih => rw [List.flatMap_cons, List.length_append, List.length_cons]; have := h a; nlinarith
end Tools

section Machine
open _root_.Seed.Session
variable {F S U V P : Type} [Field F] {p : _root_.Seed.Setup F S U V P} {τ : Types} {q : Plan p τ} {e : Env p τ}
  {m m' : Member p τ} {l : List F} {i : Inbox p τ} {y : Post p τ}
theorem settle_within (h : settle q e m = some (m', y)) (h1 : ∀ j ∉ l, m.held j = none) (h2 : ∀ j ∉ l, m.files j = none) :
    (∀ j ∉ l, m'.counted j = none) ∧ ∀ j ∉ l, m'.files j = none := by
  unfold settle plain at h
  dsimp only at h
  split_ifs at h <;> obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h) <;>
    exact ⟨fun j c => by dsimp only; rw [h1 j c]; rfl, h2⟩
/-- A round counts posts and lists files at the places of l alone. -/
theorem local_within (hm : Within l m) (hi : ∀ j ∉ l, i j = none) (h : _root_.Seed.Session.round q e m i = some (m', y)) :
    (∀ j ∉ l, m'.counted j = none) ∧ ∀ j ∉ l, m'.files j = none := by
  have keep {a : Member p τ} {b : Post p τ} (h : some (a, b) = some (m', y)) (h1 : a.counted = m.counted)
      (h2 : a.files = m.files) : (∀ j ∉ l, m'.counted j = none) ∧ ∀ j ∉ l, m'.files j = none := by
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    rw [h1, h2]
    exact ⟨hm.counted, hm.files⟩
  unfold _root_.Seed.Session.round at h
  split at h
  · exact keep h rfl rfl
  · exact keep (Option.ite_none_right_eq_some.1 h).2 rfl rfl
  · exact keep h rfl rfl
  · rw [answer_eq, answered] at h
    split_ifs at h
    · exact settle_within h hm.held hm.files
    · exact keep h rfl rfl
  · unfold file at h
    exact settle_within h hm.held hm.files
  · unfold echo at h
    dsimp only at h
    split_ifs at h
    obtain ⟨rfl, -⟩ := Prod.mk.inj (Option.some.inj h)
    exact ⟨hm.counted, fun j c => by simp [hi j c]⟩
  · exact keep (Option.ite_none_left_eq_some.1 h).2 rfl rfl
  · obtain ⟨W, -, h⟩ := Option.map_eq_some_iff.1 h
    exact keep (congrArg some h) rfl rfl
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact keep h rfl rfl
  · obtain ⟨W, -, h⟩ := Option.bind_eq_some_iff.1 h
    obtain ⟨g, -, h⟩ := Option.bind_eq_some_iff.1 h
    exact keep h rfl rfl
  · cases h
theorem context_of_names {q' : Plan p τ} (h : names q' e m = names q e m) : context q' e m = context q e m := by
  simp only [names, Prod.mk.injEq] at h
  simp only [context, h.1, h.2.2.1, h.2.2.2.2]
end Machine

/-! ## Bytes, read under two sets of calls -/
theorem bodyOf_congr {H H' : Calls} (h1 : H'.part [] = H.part []) (h2 : H'.kemValid = H.kemValid) (π : Process)
    (r : Member (model st) (types st)) : bodyOf H' st π r = bodyOf H st π r := by
  have e : digestsOf H' st = digestsOf H st := by funext l j; simp only [digestsOf, h1]
  funext i s
  unfold bodyOf
  rw [e, h2]
  rfl
theorem posts_congr {H H' : Log.Calls} (hv : H'.verify = H.verify) {n keys c step r b}
    (h : ∀ e ∈ (Log.entriesFrom b 0).getD [], H'.post c (e.sender % 256) (Log.within b e.head) =
      H.post c (e.sender % 256) (Log.within b e.head) ∧ H'.part (Log.within b e.part) = H.part (Log.within b e.part)) :
    Log.posts H' n keys c step r b = Log.posts H n keys c step r b := by
  unfold Log.posts
  rcases he : Log.entriesFrom b 0 with _ | es
  · rfl
  rw [he] at h
  rw [Option.map_some, Option.map_some, List.filterMap_congr (f := Log.accept H' n keys c step r b)
    (g := Log.accept H n keys c step r b) fun e x => ?_]
  unfold Log.accept Log.signedBy
  dsimp only
  rw [hv, (h e x).1, (h e x).2]
theorem inbox_out (hs : SetupOk st) {H : Log.Calls} {keys c step r b ps}
    (h : Log.posts H st.n.val keys c step r b = some ps) {j : F} (hj : j ∉ parties st) : Log.inbox b ps j = none := by
  obtain ⟨es, -, rfl⟩ := Option.map_eq_some_iff.1 h
  rw [Log.inbox, Option.map_eq_none_iff, List.find?_eq_none]
  intro a ha e
  obtain ⟨k, hk, ha⟩ := List.mem_filterMap.1 ha
  refine hj (List.mem_map.2 ⟨k, hk, ?_⟩)
  rw [← (Log.Proof.firstOf_some ha).1]
  exact of_decide_eq_true e

/-! ## The four fixed cells -/
variable (st G) in
def fixedCells : List (Cell st G) :=
  [.inl (.part none), .inl (.part (some (none, some 0))), .inl (.part (some (none, none))), .inl (.slice none)]
variable {vk : Pr ⊕ Party → Vk} {z : Z st G} {h h' : Cell st G → Dig} (b : ∀ a ∈ fixedCells st G, h' a = h a)
include b
theorem absent_eq : absent (zOf z h') = absent (zOf z h) := b _ (by simp [fixedCells])
theorem failing_eq (P : Prop) : failing (zOf z h') P = failing (zOf z h) P := by
  unfold failing
  split_ifs
  · exact b _ (by simp [fixedCells])
  · exact b _ (by simp [fixedCells])
theorem turn_eq : turn (zOf z h') = turn (zOf z h) := by
  funext M i d j; simp only [turn, absent_eq b, failing_eq b]
theorem down_eq : down vk (zOf z h') = down vk (zOf z h) := by funext m; simp only [down, turn_eq b]
theorem bodyUp_eq : bodyUp vk (zOf z h') = bodyUp vk (zOf z h) := by
  funext M i y; cases y <;> simp only [bodyUp, turn_eq b]
theorem bodyDown_eq : bodyDown vk (zOf z h') = bodyDown vk (zOf z h) := by
  funext M i y; cases y <;> simp only [bodyDown, turn_eq b]
theorem local_postIn : postIn vk (zOf z h') = postIn vk (zOf z h) := by
  funext m c j u; simp only [postIn, absent_eq b, down_eq b, bodyUp_eq b]
theorem postCell_eq : postCell vk (zOf z h') = postCell vk (zOf z h) := by
  funext m c j u; simp only [postCell, local_postIn b]
theorem headCells_eq : headCells vk (zOf z h') = headCells vk (zOf z h) := by
  funext m c u; simp only [headCells, postCell_eq b]
theorem nil_eq (m) : (reading vk (zOf z h') (tOf h') m).part [] = (reading vk (zOf z h) (tOf h) m).part [] := by
  show h' (.inl (partIn m [])) = h (.inl (partIn m []))
  refine b _ ?_
  unfold partIn
  dsimp only
  split_ifs <;> simp_all [fixedCells]
theorem inboxOf_eq (m π r) : inboxOf (reading vk (zOf z h') (tOf h') m) st π r =
    inboxOf (reading vk (zOf z h) (tOf h) m) st π r := by
  funext ms j; simp only [inboxOf, bodyOf_congr (nil_eq b m) rfl]
theorem inboxUp_eq (m π) : inboxUp vk (zOf z h') (tOf h') m π = inboxUp vk (zOf z h) (tOf h) m π := by
  funext ms j; simp only [inboxUp, inboxOf_eq b, down_eq b, bodyUp_eq b]
theorem refused_eq (m π) : refused vk (zOf z h') (tOf h') m π = refused vk (zOf z h) (tOf h) m π := by
  funext ms; simp only [refused, refusal, inboxOf_eq b, down_eq b]
theorem partsOf_eq (m π y) : partsOf vk (zOf z h') (tOf h') m π y = partsOf vk (zOf z h) (tOf h) m π y := by
  simp only [partsOf, down_eq b, bodyDown_eq b]; rfl
theorem post_same {m c j u} (e : ∀ a ∈ postCell vk (zOf z h) m c j u, h' a = h a) :
    (reading vk (zOf z h') (tOf h') m).post c j u = (reading vk (zOf z h) (tOf h) m).post c j u := by
  rw [post_eq, post_eq, valOf_of, valOf_of, postCell_eq b]
  cases w : postCell vk (zOf z h) m c j u with
  | none => rfl
  | some a => exact e a w
theorem headOf_same {m π y} (e : ∀ u ∈ partsOf vk (zOf z h) (tOf h) m π y, h' (.inl (partIn m u)) = h (.inl (partIn m u))) :
    headOf vk (zOf z h') (tOf h') m π y = headOf vk (zOf z h) (tOf h) m π y := by
  unfold headOf Log.headOf
  rw [partsOf_eq b, down_eq b, bodyDown_eq b, List.flatMap_congr
    (f := fun u => Log.bytesOf ((reading vk (zOf z h') (tOf h') m).toCalls.part u)) (g := fun u =>
    Log.bytesOf ((reading vk (zOf z h) (tOf h) m).toCalls.part u)) fun u x => congrArg Log.bytesOf (e u x)]
  rfl
/-- The cells of a delivery's heads and parts. -/
def entryCells (vk : Pr ⊕ Party → Vk) (z : Z st G) (m : Member (model st) (τ st G)) (c : Dig) (u : List ℕ) :
    List (Cell st G) :=
  headCells vk z m c u ++ ((Log.entriesFrom u 0).getD []).map fun e => .inl (partIn m (Log.within u e.part))
theorem messages_same {m π c u} (e : ∀ a ∈ entryCells vk (zOf z h) m c u, h' a = h a) :
    messages vk (zOf z h') (tOf h') m π c u = messages vk (zOf z h) (tOf h) m π c u := by
  unfold messages
  dsimp only
  rw [posts_congr (H := (reading vk (zOf z h) (tOf h) m).toCalls) (H' := (reading vk (zOf z h') (tOf h') m).toCalls)
    rfl fun y x => ⟨post_same b fun a w => e a (List.mem_append_left _ (List.mem_filterMap.2 ⟨y, x, w⟩)),
      e (.inl (partIn m (Log.within u y.part))) (List.mem_append_right _ (List.mem_map.2 ⟨y, x, rfl⟩))⟩]
omit b
theorem inboxUp_out (hs : SetupOk st) {z : Z st G} {T m π c u ms} (e : messages vk z T m π c u = some ms) {j : F}
    (hj : j ∉ parties st) : inboxUp vk z T m π ms j = none := by
  have : ms j = none := by
    unfold messages at e
    dsimp only at e
    by_cases c : m.last = none
    · rw [if_pos c] at e
      cases e; rfl
    · rw [if_neg c] at e
      obtain ⟨ps, hp, rfl⟩ := Option.map_eq_some_iff.1 e
      exact inbox_out hs hp hj
  simp only [inboxUp, inboxOf, this, Option.bind_none, Option.map_none, Option.filter_none]
theorem partsOf_length {z : Z st G} {T m π y} : (partsOf vk z T m π y).length ≤ st.n.val := by
  unfold partsOf partsBytes
  split <;> simp [parties]
theorem partCells_length (y : F → Option (Part (model st) (τ st G))) : (partCells y).length ≤ st.n.val :=
  (List.length_filterMap_le ..).trans (by simp [parties])

end Refine.Seed.SessionTop.Proof.Cells
