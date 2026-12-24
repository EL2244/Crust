import Seed.Proof.PhaseDigestsUp
/-! # What was read back stays so, and reads the digest's table at hashed inputs alone -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}
variable {h h' : In w.toCore Hs → Hs} {c : Code w.toCore Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs} {δ : Hs}

section Stable
variable (hc : Clear h L' J') (hL : L ⊆ L') (hJ : J ⊆ J') (hi : Closed h L J)
include hc hL hJ hi
theorem upId_stable (hk : Known h L J δ) : upId h c L δ = upId h c L' δ := by
  unfold upId
  rw [← pick_stable hc hL hJ hk]
  rcases e : pick h L .id δ with _ | a
  · rfl
  have k := hi _ (pick_some e).1
  simp only [Option.bind_some, ← pick_stable hc hL hJ (k _ (mem_insert_self _ _)),
    ← upList_stable hc hL hJ fun δ a => k δ (mem_insert_of_mem a)]
theorem upCounted_stable (hk : Known h L J δ) : upCounted h c L δ = upCounted h c L' δ := by
  unfold upCounted
  rw [← pick_stable hc hL hJ hk]
  refine Option.bind_congr fun a e => ?_
  have k := hi _ (pick_some e).1
  rw [← pick_stable hc hL hJ (k _ (mem_insert_self _ _))]
  refine Option.bind_congr fun r _ => ?_
  split_ifs with hp
  · have : ∀ i, (a.2 i).map (upId h c L) = (a.2 i).map (upId h c L') := fun i => Option.map_congr fun y e' =>
      upId_stable hc hL hJ hi (k _ (mem_insert_of_mem (mem_biUnion.2 ⟨i, by_contra fun hn => (by
        rw [hp i hn] at e'; cases e'), Option.mem_toFinset.2 e'⟩)))
    rw [funext this]
  · rfl
theorem upRead_stable (hk : Known h L J δ) : upRead h c L δ = upRead h c L' δ := by
  unfold upRead
  rw [← pick_stable hc hL hJ hk]
  refine congrArg (fun t : Option w.τ.Read => t.getD _) (Option.bind_congr fun a e => ?_)
  have k := hi _ (pick_some e).1
  rw [← upCounted_stable hc hL hJ hi (k _ (mem_insert_self _ _))]
  refine Option.bind_congr fun r _ => ?_
  split_ifs with hp
  · have : ∀ j, (a.2 j).map (upList h c L .slice c.label') = (a.2 j).map (upList h c L' .slice c.label') := fun j =>
      Option.map_congr fun u e' => upList_stable hc hL hJ fun δ m =>
        k δ (mem_insert_of_mem (mem_biUnion.2 ⟨j, (hp j u e').1, by rwa [e']⟩))
    rw [funext this]
  · rfl
theorem upGo_stable (hk : Known h L J δ) : upGo h c L δ = upGo h c L' δ := by
  unfold upGo
  rw [← pick_stable hc hL hJ hk]
  refine congrArg (fun t : Option w.τ.Go => t.getD _) (Option.bind_congr fun a e => ?_)
  rw [← upCounted_stable hc hL hJ hi (hi _ (pick_some e).1 _ (mem_singleton_self _))]
theorem upB_stable {b : Body F (τ w.toCore Hs)} (hb : Parses h b) (hk : ∀ δ ∈ names b, Known h L J δ) :
    upB h c L b = upB h c L' b := by
  cases b with
  | deal d => simp only [upB, upList_stable hc hL hJ hk]
  | state x =>
    have : ∀ i, (x i).map (Prod.map id (upId h c L)) = (x i).map (Prod.map id (upId h c L')) := fun i =>
      Option.map_congr fun y e => congrArg (Prod.mk y.1) (upId_stable hc hL hJ hi (hk _ (mem_biUnion.2
        ⟨i, by_contra fun hn => (by rw [hb i hn] at e; cases e), by simp [e]⟩)))
    simp only [upB, this]
  | spread y => simp only [upB, upList_stable hc hL hJ hk]
  | gather y =>
    rcases y with _ | y
    · simp only [upB, Option.map_none]
    · simp only [upB, Option.map_some, Prod.map, upRead_stable hc hL hJ hi (hk _ (mem_singleton_self _))]
  | decide y =>
    rcases y with _ | y
    · simp only [upB, Option.map_none]
    · exact congrArg (Body.decide (τ := w.τ)) (Option.map_congr fun u e => by
        cases e; exact upGo_stable hc hL hJ hi (hk _ (mem_singleton_self _)))
  | spreadKeys y =>
    rcases y with _ | y
    · simp only [upB, Option.map_none]
    · simp only [upB, Option.map_some, upList_stable hc hL hJ hk]
  | _ => rfl
theorem upCtx_stable {u : Ctx (τ w.toCore Hs)} (hk : ∀ δ ∈ namesC u, Known h L J δ) : upCtx h c L u = upCtx h c L' u := by
  cases u with
  | run δ => simp only [upCtx, pick_stable hc hL hJ (hk _ (mem_singleton_self _))]
  | counted δ => simp only [upCtx, upCounted_stable hc hL hJ hi (hk _ (mem_singleton_self _))]
  | go δ => simp only [upCtx, upGo_stable hc hL hJ hi (hk _ (mem_singleton_self _))]
  | _ => rfl
theorem OkC.mono {u} (a : OkC h c L J u) : OkC h c L' J' u :=
  ⟨(upCtx_stable hc hL hJ hi a.2).symm.trans a.1, fun δ m => (a.2 δ m).mono hL hJ⟩
theorem OkB.mono {b} (a : OkB h c L J b) : OkB h c L' J' b :=
  ⟨(upB_stable hc hL hJ hi a.2.1 a.2.2).symm.trans a.1, a.2.1, fun δ m => (a.2.2 δ m).mono hL hJ⟩
end Stable
theorem BackL.mono {t : Option β → In w.toCore Hs} {lb rd u} (b : BackL h c L t lb rd u) (hc : Clear h L' J') (hL : L ⊆ L')
    (hJ : J ⊆ J') (hk : ∀ δ ∈ w.base.committee.image (dgList h c t rd u), Known h L J δ) : BackL h c L' t lb rd u :=
  (upList_stable hc hL hJ hk).symm.trans b
theorem Neat.mono (hc : Clear h L' J') (hL : L ⊆ L') (hJ : J ⊆ J') (hi : Closed h L J) {a} (n : Neat h c L a) :
    Neat h c L' a := ⟨hL n.1, fun i y e => let ⟨a1, a2, a3, a4⟩ := n.2 i y e
  ⟨a1, hL a2, a3.mono hc hL hJ fun δ m => hi _ a4 δ (mem_insert_of_mem m), hL a4⟩⟩

/-! ## Tables that agree on the hashed inputs -/
section Same
variable (ag : ∀ a ∈ L, h' a = h a) (b0 : .part none ∈ L ∧ .slice none ∈ L)
include ag b0
theorem parses_same : Parses (w := w.toCore) h' = Parses h := funext fun b => by
  rcases b with _ | _ | _ | _ | _ | _ | _ | _ | (_ | _) | _ | _ | _ <;> simp only [Parses, ag _ b0.1, ag _ b0.2]
theorem up_same : upB h' c L = upB h c L ∧ upCtx h' c L = upCtx h c L := by
  have e1 : upId h' c L = upId h c L := by
    funext δ; simp only [upId, pick_same ag, upList_same ag, parses_same ag b0]
  have e2 : upCounted h' c L = upCounted h c L := by funext δ; simp only [upCounted, pick_same ag, e1]
  have e3 : upRead h' c L = upRead h c L := by
    funext δ; simp only [upRead, pick_same ag, upList_same ag, parses_same ag b0, e2]
  have e4 : upGo h' c L = upGo h c L := by funext δ; simp only [upGo, pick_same ag, e2]
  refine ⟨funext fun b => ?_, funext fun b => ?_⟩
  · cases b <;> simp only [upB, upList_same ag, e1, e3, e4]
  · cases b <;> simp only [upCtx, pick_same ag, e2, e4]
theorem upB_same : upB h' c L = upB h c L := (up_same ag b0).1
theorem upX_same : upX h' c L = upX h c L := by
  have e : upGot h' c L = upGot h c L := by
    funext j a
    rcases a with ⟨b, y, u⟩
    cases b <;> simp only [upGot, upB_same ag b0, pick_same ag]
  funext j y
  simp only [upX, e, upB_same ag b0, (up_same ag b0).2, parses_same ag b0]
theorem OkB.same (h0 : (0 : F) ∉ w.base.committee) {b} (a : OkB h c L J b) : dgB h' c b = dgB h c b := by
  have := dg_upB (c := c) (L := L) h0 ((parses_same ag b0).symm ▸ a.2.1)
  rwa [upB_same ag b0, a.1] at this
theorem Neat.same {a} (n : Neat h c L a) : inCounted h' c a = inCounted h c a := by
  unfold inCounted
  rw [ag _ n.1]
  refine congrArg (fun t => In.counted (_, t)) (funext fun i => ?_)
  cases e : a.2 i with
  | none => rfl
  | some y =>
    obtain ⟨-, a2, a3, a4⟩ := n.2 i y e
    have : inId h' c y = inId h c y := by simp only [inId, dgD, ag _ a2, a3.same ag b0.1]
    simp only [Option.map_some, dgId, this, ag _ a4]
theorem BackC.same (h0 : (0 : F) ∉ w.base.committee) {u} (a : BackC h c L u) : dgCtx h' c u = dgCtx h c u := by
  have := dg_upCtx (h := h') (c := c) (L := L) h0 (dgCtx h c u)
  rwa [(up_same ag b0).2, a] at this
end Same
end Seed.Phase.Real
