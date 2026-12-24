import Seed.Statement.PhaseDigests
import Seed.Proof.PhaseMove
import Seed.Proof.PhaseDigestsCount
/-! # Digests and objects: what is read back, and what stays so -/
set_option linter.unusedSectionVars false
noncomputable section
namespace Seed.Phase.Real
open Classical Finset Common
open scoped ENNReal
variable {F : Type} [Field F] {K G Col I V Dg Tl Root Bs Sd Cn EK DK Ct Hs α β : Type} {k f : ℕ}
  [Fintype Bs] [Fintype EK] [Fintype Ct] {w : Game F (kinds F Bs EK Ct f) K G Col I V Dg Tl Root k f}

section Defs
variable (h : In w.toCore Hs → Hs) (c : Code w.toCore Hs) (L : Finset (In w.toCore Hs)) (J : Finset Hs)
/-- No two inputs of L share a digest, and none has a digest of J. -/
abbrev Clear : Prop := Tree.Apart h L J
/-- The digest has an input in L, or was named before it had one. -/
def Known (δ : Hs) : Prop := δ ∈ J ∨ ∃ a ∈ L, h a = δ
/-- The digests inside an input. -/
def inner : In w.toCore Hs → Finset Hs
  | .id a => insert a.1 (w.base.committee.image a.2.2.1)
  | .counted a => insert a.1 (w.base.committee.biUnion fun i => (a.2 i).toFinset)
  | .read a => insert a.1 (w.base.committee.biUnion fun j => ((a.2 j).map w.base.committee.image).getD ∅)
  | .go a => {a.1} | _ => ∅
def Closed : Prop := ∀ a ∈ L, ∀ δ ∈ inner a, Known h L J δ
/-- The digests that a body names. -/
def names : Body F (τ w.toCore Hs) → Finset Hs
  | .deal d => w.base.committee.image d.1
  | .state y => w.base.committee.biUnion fun i => ((y i).map (·.2)).toFinset
  | .spread y | .spreadKeys (some y) => w.base.committee.image y
  | .gather (some a) => {a.1} | .decide (some a) => {a} | _ => ∅
def BackL (t : Option β → In w.toCore Hs) (lb : Hs → β) (rd : β → Hs) (y : F → Option β) : Prop :=
  upList h c L t lb (dgList h c t rd y) = y
abbrev BackP := BackL h c L .part c.label c.read
abbrev BackS := BackL h c L .slice c.label' c.read'
def BackB (b : Body F w.τ) : Prop := upB h c L (dgB h c b) = b
/-- The body is read back from its digests, which are known and in their places. -/
def OkB (b : Body F w.τ) : Prop := BackB h c L b ∧ Parses h (dgB h c b) ∧ ∀ δ ∈ names (dgB h c b), Known h L J δ
/-- The posts that a counts were hashed, with all that they hold. -/
def Neat (a : w.τ.Counted) : Prop := .run a.1 ∈ L ∧ ∀ i, ∀ y ∈ a.2 i, i ∈ w.base.committee ∧ .run y.1 ∈ L ∧
  BackP h c L y.2.2.1 ∧ inId h c y ∈ L
def namesC : Ctx (τ w.toCore Hs) → Finset Hs | .run δ | .counted δ | .go δ => {δ} | _ => ∅
def BackC (u : Ctx w.τ) : Prop := upCtx h c L (dgCtx h c u) = u
def OkC (u : Ctx w.τ) : Prop := BackC h c L u ∧ ∀ δ ∈ namesC (dgCtx h c u), Known h L J δ
/-- The context of an honest party was hashed. -/
def Made : Ctx w.τ → Prop
  | .run r => .run r ∈ L | .counted a => Neat h c L a ∧ inCounted h c a ∈ L
  | .go a => Neat h c L a.1 ∧ inCounted h c a.1 ∈ L ∧ inGo h c a ∈ L | _ => True
end Defs

variable {h h' : In w.toCore Hs → Hs} {c : Code w.toCore Hs} {L L' : Finset (In w.toCore Hs)} {J J' : Finset Hs} {δ : Hs}
section Pick
variable {t : β → In w.toCore Hs}
theorem pick_some {b : β} (e : pick h L t δ = some b) : t b ∈ L ∧ h (t b) = δ := by
  unfold pick at e
  split_ifs at e with a
  cases e
  exact a.choose_spec
theorem pick_none : pick h L t δ = none ↔ ∀ b, t b ∈ L → h (t b) ≠ δ := by
  unfold pick
  split_ifs with a <;> simp_all
theorem pick_eq (hc : Set.InjOn h L) (ht : Function.Injective t) {b : β} (hb : t b ∈ L) :
    pick h L t (h (t b)) = some b := by
  cases e : pick h L t (h (t b)) with
  | none => exact absurd rfl (pick_none.1 e b hb)
  | some b' => rw [ht (hc (pick_some e).1 hb (pick_some e).2)]
theorem pick_congr (e : ∀ b, t b ∈ L ∧ h (t b) = δ ↔ t b ∈ L' ∧ h' (t b) = δ) : pick h L t δ = pick h' L' t δ := by
  unfold pick
  simp only [e]
theorem pick_stable (hc : Clear h L' J') (hL : L ⊆ L') (hJ : J ⊆ J') (hk : Known h L J δ) :
    pick h L t δ = pick h L' t δ := pick_congr fun b => ⟨fun a => ⟨hL a.1, a.2⟩, fun a => ⟨by
  rcases hk with hk | ⟨u, hu, e⟩
  · exact absurd (hJ hk) (a.2 ▸ hc.2 _ a.1)
  · exact hc.1 (hL hu) a.1 (e.trans a.2.symm) ▸ hu, a.2⟩⟩
theorem pick_same (ag : ∀ a ∈ L, h' a = h a) : pick h' L t = pick h L t :=
  funext fun _ => pick_congr fun b => and_congr_right fun a => by rw [ag _ a]
end Pick
theorem Known.mono (hL : L ⊆ L') (hJ : J ⊆ J') (hk : Known h L J δ) : Known h L' J' δ :=
  hk.imp (@hJ _) fun ⟨a, ha, e⟩ => ⟨a, hL ha, e⟩
theorem Clear.mono (hL : L ⊆ L') (hJ : J ⊆ J') (hc : Clear h L' J') : Clear h L J :=
  ⟨hc.1.mono hL, fun a ha e => hc.2 a (hL ha) (hJ e)⟩

/-! ## Lists of parts and of slices -/
section Lists
variable {t : Option β → In w.toCore Hs} {lb : Hs → β} {rd : β → Hs} {y y' : F → Hs} {u : F → Option β} {j : F}
theorem upList_free (hj : j ∈ w.base.committee) : upList h c L t lb y (c.free j) =
    if pick h L t (y j) = none then some (lb (y j)) else none := by
  have e : ∃ i ∈ w.base.committee, c.free i = c.free j := ⟨j, hj, rfl⟩
  rw [upList, if_neg (c.free_out j hj).1, dif_pos e, c.free_inj e.choose_spec.1 hj e.choose_spec.2]
theorem dg_upList (hr : ∀ δ, rd (lb δ) = δ) (hj : j ∈ w.base.committee) :
    dgList h c t rd (upList h c L t lb y) j = y j := by
  rw [dgList, if_pos hj, upList_free hj, upList, if_pos hj]
  cases e : pick h L t (y j) with
  | none => simp [hr]
  | some b => simpa using (pick_some e).2
theorem dg_upList' (hr : ∀ δ, rd (lb δ) = δ) (hp : ∀ j ∉ w.base.committee, y j = h (t none)) :
    dgList h c t rd (upList h c L t lb y) = y := funext fun j => by
  by_cases hj : j ∈ w.base.committee
  · exact dg_upList hr hj
  · rw [dgList, if_neg hj, hp j hj]
theorem upList_zero (h0 : (0 : F) ∉ w.base.committee) : upList h c L t lb y 0 = none := by
  rw [upList, if_neg h0, dif_neg fun ⟨i, hi, e⟩ => (c.free_out i hi).2 e]
theorem upList_congr (e : ∀ j ∈ w.base.committee, y j = y' j ∧ pick h L t (y j) = pick h' L' t (y j)) :
    upList h c L t lb y = upList h' c L' t lb y' := funext fun j => by
  unfold upList
  split_ifs with h1 h2 h3 h4 h4
  · rw [(e j h1).2, (e j h1).1]
  · rw [(e _ h2.choose_spec.1).1]
  · exact absurd (by rw [← (e _ h2.choose_spec.1).1, ← (e _ h2.choose_spec.1).2]; exact h3) h4
  · exact absurd (by rw [(e _ h2.choose_spec.1).2, (e _ h2.choose_spec.1).1]; exact h4) h3
  · rfl
  · rfl
theorem back_up (hr : ∀ δ, rd (lb δ) = δ) : BackL h c L t lb rd (upList h c L t lb y) :=
  upList_congr fun _ hj => ⟨dg_upList hr hj, rfl⟩
theorem dgList_out (hj : j ∉ w.base.committee) : dgList h c t rd u j = h (t none) := if_neg hj
theorem dgList_plain (hu : ∀ j ∉ w.base.committee, u j = none) : dgList h c t rd u = fun j => h (t (u j)) :=
  funext fun j => by
    by_cases hj : j ∈ w.base.committee
    · rw [dgList, if_pos hj, hu _ (c.free_out j hj).1]; rfl
    · rw [dgList_out hj, hu j hj]
theorem back_plain (hc : Set.InjOn h L) (ht : Function.Injective t) (hu : ∀ j ∉ w.base.committee, u j = none)
    (hL : ∀ j ∈ w.base.committee, t (u j) ∈ L) : BackL h c L t lb rd u := by
  rw [BackL, dgList_plain hu]
  funext j
  unfold upList
  split_ifs with h1 h2 h3
  · rw [pick_eq hc ht (hL j h1)]; rfl
  · rw [pick_eq hc ht (hL _ h2.choose_spec.1)] at h3; cases h3
  · exact (hu j h1).symm
  · exact (hu j h1).symm
theorem BackL.zero (b : BackL h c L t lb rd u) (h0 : (0 : F) ∉ w.base.committee) : u 0 = none := by
  rw [← b]; exact upList_zero h0
theorem BackL.pick (b : BackL h c L t lb rd u) (hj : j ∈ w.base.committee) :
    (u (c.free j) = none ∧ pick h L t (dgList h c t rd u j) = some (u j)) ∨
      (u (c.free j) ≠ none ∧ u j = none ∧ pick h L t (dgList h c t rd u j) = none) := by
  have e1 := congrFun b (c.free j)
  have e2 := congrFun b j
  rw [upList_free hj] at e1
  rw [upList, if_pos hj] at e2
  cases e : Real.pick h L t (dgList h c t rd u j) with
  | none => rw [e] at e2; rw [if_pos e] at e1; exact .inr ⟨by rw [← e1]; nofun, e2.symm, rfl⟩
  | some b => rw [e] at e2; rw [if_neg (by rw [e]; nofun)] at e1; exact .inl ⟨e1.symm, congrArg some e2⟩
/-- A hashed value passes the test on digests if it is the value in its place. -/
theorem BackL.test (b : BackL h c L t lb rd u) (hc : Set.InjOn h L) (ht : Function.Injective t)
    (hj : j ∈ w.base.committee) {a} (ha : t a ∈ L) (hn : a = none → u (c.free j) = none) :
    h (t a) = dgList h c t rd u j ↔ a = u j := by
  rcases b.pick hj with ⟨-, e⟩ | ⟨e1, e2, e⟩
  · exact ⟨fun x => ht (hc ha (pick_some e).1 (x.trans (pick_some e).2.symm)), fun x => x ▸ (pick_some e).2⟩
  · exact ⟨fun x => absurd x (pick_none.1 e a ha), fun x => absurd (hn (x.trans e2)) e1⟩
theorem BackL.same (b : BackL h c L t lb rd u) (ag : ∀ a ∈ L, h' a = h a) (h0 : t none ∈ L) :
    dgList h' c t rd u = dgList h c t rd u := funext fun j => by
  by_cases hj : j ∈ w.base.committee
  · rcases b.pick hj with ⟨e1, e⟩ | ⟨e1, -, -⟩
    · rw [dgList, dgList, if_pos hj, if_pos hj, ag _ (pick_some e).1]
    · obtain ⟨a, e⟩ := Option.ne_none_iff_exists'.1 e1
      rw [dgList, dgList, if_pos hj, if_pos hj, e]; rfl
  · rw [dgList_out hj, dgList_out hj, ag _ h0]
theorem upList_stable (hc : Clear h L' J') (hL : L ⊆ L') (hJ : J ⊆ J')
    (hk : ∀ δ ∈ w.base.committee.image y, Known h L J δ) : upList h c L t lb y = upList h c L' t lb y :=
  upList_congr fun _ hj => ⟨rfl, pick_stable hc hL hJ (hk _ (mem_image_of_mem _ hj))⟩
theorem upList_same (ag : ∀ a ∈ L, h' a = h a) : upList h' c L t lb = upList h c L t lb :=
  funext fun _ => upList_congr fun _ _ => ⟨rfl, congrFun (pick_same ag) _⟩
end Lists

/-! ## From digests to objects and back -/
section Round
variable (h0 : (0 : F) ∉ w.base.committee)
include h0
theorem dg_upId : dgId h c (upId h c L δ) = δ := by
  have jk : dgId h c (junkId c 0 δ) = δ := by simp [dgId, junkId, c.read_label]
  unfold upId
  rcases e1 : pick h L .id δ with _ | a
  · exact jk
  rcases e2 : pick h L .run a.1 with _ | r
  · simpa [e2] using jk
  simp only [Option.bind_some, e2]
  split_ifs with hp
  · simp only [Option.getD_some, dgId, upList_zero h0, inId, dgD, dg_upList' c.read_label hp, (pick_some e2).2]
    exact (pick_some e1).2
  · exact jk
theorem dg_upCounted {a} (e : upCounted h c L δ = some a) : h (inCounted h c a) = δ ∧ a.2 0 = none := by
  obtain ⟨u, e1, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨r, e2, e⟩ := Option.bind_eq_some_iff.1 e
  obtain ⟨hp, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  refine ⟨Eq.trans ?_ (pick_some e1).2, congrArg (Option.map _) (hp 0 h0)⟩
  simp only [inCounted, (pick_some e2).2, Option.map_map, Function.comp_def, dg_upId h0, Option.map_id']
theorem dg_junk {i} : ((junk c i δ).2 0).map (dgId h c) = some δ := by simp [junk, dgId, junkId, c.read_label]
theorem dg_upRead : dgRead h c (upRead h c L δ) = δ := by
  have jk : dgRead h c (junk c 0 δ, fun _ => none) = δ := by rw [dgRead, dg_junk h0]; rfl
  unfold upRead
  rcases e1 : pick h L .read δ with _ | a
  · exact jk
  rcases e2 : upCounted h c L a.1 with _ | r
  · simpa [e2] using jk
  simp only [Option.bind_some, e2]
  split_ifs with hp
  · rw [Option.getD_some, dgRead, (dg_upCounted h0 e2).2, inRead, (dg_upCounted h0 e2).1]
    refine Eq.trans (congrArg (fun t => h (.read (a.1, t))) (funext fun j => ?_)) (pick_some e1).2
    dsimp only
    cases e : a.2 j with
    | none => rfl
    | some y => exact congrArg some (dg_upList' c.read_label' (hp j y e).2)
  · exact jk
theorem dg_upGo : dgGo h c (upGo h c L δ) = δ := by
  have jk : dgGo h c (junk c 0 δ, 0) = δ := by rw [dgGo, dg_junk h0]; rfl
  unfold upGo
  rcases e1 : pick h L .go δ with _ | a
  · exact jk
  rcases e2 : upCounted h c L a.1 with _ | r
  · simpa [e2] using jk
  simp only [Option.bind_some, e2, Option.map_some, Option.getD_some]
  rw [dgGo, (dg_upCounted h0 e2).2, inGo, (dg_upCounted h0 e2).1]
  exact (pick_some e1).2
theorem dg_upB {b : Body F (τ w.toCore Hs)} (hb : Parses h b) : dgB h c (upB h c L b) = b := by
  cases b with
  | deal d => simp only [upB, dgB, dgD, dg_upList' c.read_label hb]
  | state x => exact congrArg Body.state (funext fun i => by beta_reduce; cases x i <;> simp [Prod.map, dg_upId h0])
  | spread y => exact congrArg Body.spread (dg_upList' c.read_label' hb)
  | gather y => rcases y with _ | y <;> simp [upB, dgB, Prod.map, dg_upRead h0]
  | decide y => rcases y with _ | y <;> simp [upB, dgB, dg_upGo h0]
  | spreadKeys y =>
    rcases y with _ | y
    · rfl
    · exact congrArg (fun t => Body.spreadKeys (some t)) (dg_upList' c.read_label' hb)
  | _ => rfl
theorem dg_upCtx (u : Ctx (τ w.toCore Hs)) : dgCtx h c (upCtx h c L u) = u := by
  cases u with
  | run δ =>
    rw [upCtx]
    cases e : pick h L .run δ with
    | none => simp [dgCtx, junk, junkId, dgId, c.read_label]
    | some r => simp only [Option.map_some, Option.getD_some, dgCtx, (pick_some e).2]
  | counted δ =>
    rw [upCtx]
    cases e : upCounted h c L δ with
    | none => simp [dgCtx, junk, junkId, dgId, c.read_label]
    | some r => simp only [Option.getD_some, dgCtx, (dg_upCounted h0 e).1, (dg_upCounted h0 e).2]
  | go δ => simp only [upCtx, dgCtx, dg_upGo h0]
  | _ => rfl
theorem okC_up {u : Ctx (τ w.toCore Hs)} (hk : ∀ δ ∈ namesC u, Known h L J δ) : OkC h c L J (upCtx h c L u) := by
  unfold OkC BackC
  rw [dg_upCtx h0]
  exact ⟨rfl, hk⟩
theorem ok_up {b : Body F (τ w.toCore Hs)} (hb : Parses h b) (hk : ∀ δ ∈ names b, Known h L J δ) :
    OkB h c L J (upB h c L b) := by
  unfold OkB BackB
  rw [dg_upB h0 hb]
  exact ⟨rfl, hb, hk⟩

/-! ## Objects whose inputs were hashed -/
variable (hc : Set.InjOn h L)
include hc
theorem up_id {a : w.τ.Id} (h1 : .run a.1 ∈ L) (h2 : BackP h c L a.2.2.1) (h3 : inId h c a ∈ L) :
    upId h c L (dgId h c a) = a := by
  rw [dgId, h2.zero h0, Option.map_none, Option.getD_none, upId, inId, pick_eq hc (fun _ _ => In.id.inj) h3,
    Option.bind_some, pick_eq hc (fun _ _ => In.run.inj) h1, Option.bind_some,
    if_pos (show Parses h (.deal (dgD h c a.2.2)) from fun _ => dgList_out)]
  exact congrArg (fun t => (a.1, a.2.1, t, a.2.2.2)) h2
theorem up_counted {a} (h1 : Neat h c L a) (h2 : inCounted h c a ∈ L) :
    upCounted h c L (h (inCounted h c a)) = some a := by
  rw [upCounted, inCounted, pick_eq hc (fun _ _ => In.counted.inj) h2, Option.bind_some,
    pick_eq hc (fun _ _ => In.run.inj) h1.1, Option.bind_some, if_pos fun i hi => ?_]
  · refine congrArg (fun t => some (a.1, t)) (funext fun i => ?_)
    dsimp only
    cases e : a.2 i with
    | none => rfl
    | some y => exact congrArg some (up_id h0 hc (h1.2 i y e).2.1 (h1.2 i y e).2.2.1 (h1.2 i y e).2.2.2)
  · dsimp only
    cases e : a.2 i with
    | none => rfl
    | some y => exact absurd (h1.2 i y e).1 hi
omit hc in
theorem Neat.zero {a} (h1 : Neat h c L a) : a.2 0 = none := by
  cases e : a.2 0 with
  | none => rfl
  | some y => exact absurd (h1.2 0 y e).1 h0
theorem up_go {a : w.τ.Go} (h1 : Neat h c L a.1) (h2 : inCounted h c a.1 ∈ L) (h3 : inGo h c a ∈ L) :
    upGo h c L (dgGo h c a) = a := by
  rw [dgGo, h1.zero h0, Option.map_none, Option.getD_none, upGo, inGo, pick_eq hc (fun _ _ => In.go.inj) h3,
    Option.bind_some, up_counted h0 hc h1 h2]
  rfl
theorem up_read {a : w.τ.Read} (h1 : Neat h c L a.1) (h2 : inCounted h c a.1 ∈ L) (h3 : inRead h c a ∈ L)
    (h4 : ∀ j, ∀ y ∈ a.2 j, j ∈ w.base.committee ∧ BackS h c L y) : upRead h c L (dgRead h c a) = a := by
  rw [dgRead, h1.zero h0, Option.map_none, Option.getD_none, upRead, inRead, pick_eq hc (fun _ _ => In.read.inj) h3,
    Option.bind_some, up_counted h0 hc h1 h2, Option.bind_some, if_pos fun j y hy => ?_]
  · refine congrArg (fun t => (a.1, t)) (funext fun j => ?_)
    dsimp only
    cases e : a.2 j with
    | none => rfl
    | some y => exact congrArg some (h4 j y e).2
  · obtain ⟨u, e, rfl⟩ := Option.map_eq_some_iff.1 hy
    exact ⟨(h4 j u e).1, fun _ => dgList_out⟩
theorem Made.ok {u} (a : Made h c L u) : OkC h c L J u := by
  cases u with
  | run r => exact ⟨by simp only [BackC, dgCtx, upCtx, pick_eq hc (fun _ _ => In.run.inj) a]; rfl,
      fun δ m => .inr ⟨_, a, (mem_singleton.1 m).symm⟩⟩
  | counted t =>
    have e : dgCtx h c (.counted t) = .counted (h (inCounted h c t)) := by simp only [dgCtx, a.1.zero h0]
    exact ⟨by simp only [BackC, e, upCtx, up_counted h0 hc a.1 a.2]; rfl,
      fun δ m => .inr ⟨_, a.2, (mem_singleton.1 (e ▸ m :)).symm⟩⟩
  | go t => exact ⟨by simp only [BackC, dgCtx, upCtx, up_go h0 hc a.1 a.2.1 a.2.2], fun δ m => .inr ⟨_, a.2.2, by
      rw [mem_singleton.1 m, dgGo, a.1.zero h0]; rfl⟩⟩
  | _ => exact ⟨rfl, fun _ m => absurd m (notMem_empty _)⟩
end Round
theorem BackC.inj {u u'} (a : BackC h c L u) (a' : BackC h c L u') : dgCtx h c u = dgCtx h c u' ↔ u = u' :=
  ⟨fun e => a.symm.trans (e ▸ a'), fun e => e ▸ rfl⟩
theorem BackB.inj {b b'} (a : BackB h c L b) (a' : BackB h c L b') : dgB h c b = dgB h c b' ↔ b = b' :=
  ⟨fun e => a.symm.trans (e ▸ a'), fun e => e ▸ rfl⟩

end Seed.Phase.Real
