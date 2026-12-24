import Aggregate.Circuit.Statement.Fidelity.Calls
import Aggregate.Circuit.Statement.Fidelity.Small
import Aggregate.Outer.Proof.Decoder.Top
open Aggregate.Iop.Fidelity.Shown

open Classical Finset

namespace Aggregate.Iop.Fidelity.Built

open Aggregate.Iop.Oracle Aggregate.Iop.Fidelity.Transcript Aggregate.Iop.Fidelity.Shown Aggregate.Iop.Fidelity.PinsTie
open Aggregate.Iop.Fields (K E4)

attribute [local irreducible] System.whole

variable {X : Model K Q} {D : Compressed.DB (Cell sorts) sorts.Val} {β : Type}

theorem enter_length {cap : List K} (h : cap.length = 8) : ∀ r, (enter X cap r).length = 8
  | [] => h
  | _ :: _ => by simp [enter, capOut]

theorem iv_length (s : ℕ → K) (tag : K) : (ivFs X s tag).length = 8 := by simp [ivFs]

theorem cv_length {iv : List K} (h : iv.length = 8) : ∀ rs, (cv X iv rs).length = 8
  | [] => h
  | r :: older => enter_length (cv_length h older) r

theorem ofFn_getDP {l : List K} (h : l.length = 8) : List.ofFn (fun i : Fin 8 => l.getD i 0) = l :=
  List.ext_getElem (by simp [h]) fun i h1 h2 => by
    rw [List.getElem_ofFn]; exact List.getD_eq_getElem _ _ h2

theorem agrees_asked {A : List (Cell sorts)} {c} (h : c ∈ A) : Agrees X (asked X A) c := by
  refine ⟨value X c, if_pos h, ?_⟩
  cases c with
  | hash s l w => exact fun i => if_pos i.2
  | start st => exact ⟨ofFn_getDP (enter_length (iv_length _ _) _), fun _ => rfl⟩
  | step k m => exact ⟨ofFn_getDP (enter_length (by simp) _), fun _ => rfl⟩

def ShortLog (m : Mach K) : Prop :=
  (∀ r ∈ m.ended, r ≠ []) ∧ m.ended ≠ [] ∧ m.ended.length ≤ 1024 ∧ ∀ r ∈ m.ended, r.length < 2 ^ 16 ∧ ∀ b ∈ r, b.length ≤ 16
def ShortPath {α : Type} (row : List α) (kids : List (List α)) : Prop :=
  row.length < 2 ^ 24 ∧ kids.length ≤ 32 ∧ ∀ w ∈ kids, w.length < 2 ^ 24

theorem message_val {r : List (List K)} (h : r.length < 2 ^ 16 ∧ ∀ b ∈ r, b.length ≤ 16) :
    (message r).1 = r.map fill := by
  rw [message, dif_pos ⟨by simpa using h.1, fun b hb => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hb
    have := h.2 a ha
    simp only [fill, List.length_append, List.length_replicate]; omega⟩]

theorem lists_chainAt (s : sorts.Salt) (tag : K) : ∀ (older : List (List (List K))) (r),
    (∀ a ∈ r :: older, a.length < 2 ^ 16 ∧ ∀ b ∈ a, b.length ≤ 16) →
    Shown.Lists X s tag (chainAt X s tag r older) (r :: older)
  | [], r, h => .first _ r (message_val (h r List.mem_cons_self))
  | r' :: older, r, h => .next _ _ r
      (lists_chainAt s tag older r' fun a ha => h a (List.mem_cons_of_mem _ ha))
      (ofFn_getDP (cv_length (iv_length _ _) _)) (message_val (h r List.mem_cons_self))

theorem prefixes_chainAt (s : sorts.Salt) (tag : K) : ∀ (older : List (List (List K))) (r),
    (chainAt X s tag r older).prefixes.length = older.length + 1
  | [], _ => rfl
  | r' :: older, _ => by simp [chainAt, Chain.prefixes, prefixes_chainAt s tag older r']

theorem lists_chainOf (s : sorts.Salt) (tag : ℕ) {m : Mach K} (h : ShortLog m) :
    Shown.Lists X s (Fields.word tag) (chainOf X s tag m) m.ended ∧
      (chainOf X s tag m).prefixes.length ≤ 1024 := by
  obtain ⟨-, h1, h2, h3⟩ := h
  unfold chainOf
  cases e : m.ended with
  | nil => exact (h1 e).elim
  | cons r older =>
    rw [e] at h2 h3
    exact ⟨lists_chainAt s _ older r h3, (prefixes_chainAt s _ older r).trans_le h2⟩

structure Short (p : Play β) (l : InnerRows Q β) : Prop where
  leaf : p.y.whole.1.1[p.c]? = some l
  path : ShortPath l.hashed l.kids
  log : ShortLog (p.y.ran (Shown.unit p.u) p.σ l.left).last
  count : (p.y.ran (Shown.unit p.u) p.σ l.left).opened.length ≤ 512
  rows : ∀ o ∈ (p.y.ran (Shown.unit p.u) p.σ l.left).opened, ShortPath o.row o.kids
  fold : ShortLog (view (Shown.unit p.u) p.σ p.y.whole.1.2)

theorem chained_inner {p : Play β} {l} (h : p.y.whole.1.1[p.c]? = some l) : (chained p).inner =
    chainOf (Shown.unit p.u) p.call.salt p.y.kind.cls.tag (p.y.ran (Shown.unit p.u) p.σ l.left).last := by
  simp only [chained, h, Option.elim_some]

theorem cells_eq {p : Play β} {l} (h : p.y.whole.1.1[p.c]? = some l) : playCells p =
    (List.range p.y.pinned.k).map (fun j => Cell.hash p.call.salt (base doms).msgLab
      ((base doms).code (p.msgList j))) ++ (p.inner.prefixes ++ p.fold.prefixes).map Chain.last ++
    (cell p.call.salt 0 0x1d (l.hashed.map (vk p.σ)) ::
      l.kids.map (fun w => cell p.call.salt 0 0x1e (w.map (vk p.σ))) ++
    (p.y.ran (Shown.unit p.u) p.σ l.left).opened.flatMap fun o =>
      cell p.call.salt 1 (p.y.kind.cls.doms o.tree).1 o.row ::
        o.kids.map (cell p.call.salt 1 (p.y.kind.cls.doms o.tree).2)) := by
  simp only [playCells, h, Option.elim_some]

theorem recorded_of {p : Play β} {l} (h : Short p l)
    (hA : ∀ c ∈ playCells (chained p), Agrees (Shown.unit p.u) D c) : Recorded doms D (chained p) := by
  rw [cells_eq (p := chained p) h.leaf] at hA
  have a3 := fun c hc => hA c (List.mem_append_right _ hc)
  have a4 := fun c hc => a3 c (List.mem_append_right _ hc)
  refine ⟨l, h.leaf, ⟨by simpa using h.path.1, a3 _ (List.mem_append_left _ List.mem_cons_self)⟩,
    fun w hw => ⟨by simpa using h.path.2.2 w hw, a3 _ (List.mem_append_left _
      (List.mem_cons_of_mem _ (List.mem_map_of_mem hw)))⟩, ⟨?_, fun o ho => ⟨⟨(h.rows o ho).1,
      a4 _ (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_self⟩)⟩, fun w hw => ⟨(h.rows o ho).2.2 w hw,
      a4 _ (List.mem_flatMap.2 ⟨o, ho, List.mem_cons_of_mem _ (List.mem_map_of_mem hw)⟩)⟩⟩⟩,
    (lists_chainOf _ 65534 h.fold).1, fun ch hc =>
      hA _ (List.mem_append_left _ (List.mem_append_right _ (List.mem_map_of_mem hc)))⟩
  rw [chained_inner h.leaf]
  exact (lists_chainOf _ _ h.log).1

theorem length_flatMap_le {α γ : Type} (f : α → List γ) (n : ℕ) :
    ∀ l : List α, (∀ a ∈ l, (f a).length ≤ n) → (l.flatMap f).length ≤ n * l.length
  | [], _ => by simp
  | a :: l, h => by
    have := length_flatMap_le f n l fun b hb => h b (List.mem_cons_of_mem _ hb)
    have := h a List.mem_cons_self
    simp only [List.flatMap_cons, List.length_append, List.length_cons]; nlinarith

theorem playCells_length {p : Play β} {l} (h : Short p l) (hk : p.y.pinned.k ≤ 4) :
    (playCells (chained p)).length ≤ 2 ^ 20 := by
  rw [cells_eq (p := chained p) h.leaf]
  have a : (chained p).inner.prefixes.length ≤ 1024 := by
    rw [chained_inner h.leaf]; exact (lists_chainOf _ _ h.log).2
  have b : (chained p).fold.prefixes.length ≤ 1024 := (lists_chainOf _ 65534 h.fold).2
  have c := length_flatMap_le (fun o : Paths.Opening K =>
    cell p.call.salt 1 (p.y.kind.cls.doms o.tree).1 o.row ::
      o.kids.map (cell p.call.salt 1 (p.y.kind.cls.doms o.tree).2)) 33 _ fun o ho => by
    have := (h.rows o ho).2.1
    simp only [List.length_cons, List.length_map]; omega
  have d := h.count
  have e := h.path.2.1
  simp only [List.length_append, List.length_map, List.length_range, List.length_cons]
  change p.y.pinned.k + _ + (_ + (List.flatMap _ (p.y.ran (Shown.unit p.u) p.σ l.left).opened).length) ≤ _
  refine le_trans (Nat.add_le_add_left (Nat.add_le_add_left c _) _) ?_
  omega

theorem shortLog_view {σ : ℕ → K} {t : Tr Q} (h : shortLog t = true) : ShortLog (view X σ t) := by
  have e : (view X σ t).ended =
      (if t.drawn then t.log else t.log.tail).map (List.map (List.map (vk σ))) := by
    simp only [Mach.ended, view]
    by_cases hd : t.drawn = true <;> simp [hd]
  simp only [shortLog, Bool.and_eq_true, Bool.not_eq_true', List.isEmpty_eq_false_iff,
    decide_eq_true_eq, List.all_eq_true] at h
  rw [ShortLog, e]
  refine ⟨by simpa using h.1.1.1, by simpa using h.1.1.2, by simpa using h.1.2, fun r hr => ?_⟩
  obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hr
  refine ⟨by simpa using (h.2 a ha).1, fun b hb => ?_⟩
  obtain ⟨c, hc, rfl⟩ := List.mem_map.1 hb
  simpa using (h.2 a ha).2 c hc

theorem shortPath_iff {α : Type} {row : List α} {kids : List (List α)} (h : shortPath row kids = true) :
    ShortPath row kids := by
  simpa only [shortPath, ShortPath, Bool.and_eq_true, decide_eq_true_eq, List.all_eq_true, and_assoc]
    using h

theorem ShortPath.map {α γ : Type} (f : α → γ) {row : List α} {kids : List (List α)}
    (h : ShortPath row kids) : ShortPath (row.map f) (kids.map (List.map f)) :=
  ⟨by simpa using h.1, by simpa using h.2.1, fun w hw => by
    obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hw
    simpa using h.2.2 a ha⟩

end Aggregate.Iop.Fidelity.Built
