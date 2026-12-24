import Refine.GyreHelpedBatch.Proof.Circuit.Names
/-! # The model's circuit by rounds -/
noncomputable section
namespace Refine.GyreHelpedBatch.Attempt
open Aeneas Aeneas.Std Result Rust Classical Finset Common Refine.GyreHelped _root_.GyreHelped.Engine
open gyre_helped hiding Ext
open _root_.GyreHelped.Engine.Circuit hiding Natural Tables Prepares Counts Reads Degrees Live Draws
open _root_.GyreHelped.Ahead (BitPlace TritPlace)
open List (ofFn)

variable {κ : ℕ} {t : Fq} {A : Mat} {τ : ℕ → Fq} {an an' : Ans κ} {r : ℕ}
theorem lens (κ : ℕ) : (List.range 13).map (fun r => (keptCount κ r, (shown κ r).length)) = if κ = 1 then
    [(10240, 95574), (4608, 10240), (5684, 5684), (0, 2842), (0, 0), (0, 1536), (0, 0), (0, 1536), (0, 0), (0, 1536), (0, 0),
      (0, 1536), (0, 0)] else
    [(10240, 95574), (10292, 15924), (5684, 5684), (0, 2842), (4096, 4096), (0, 1536), (1536, 1536), (0, 1536), (1536, 1536),
      (0, 1536), (1536, 1536), (0, 1536), (1536, 1536)] := by
  have T {X : Type} (l : List X) (f : X → Kept) : (l.map fun x => (.inl (f x) : Nm)).countP (·.isLeft) = l.length := by
    rw [List.countP_map]; exact List.countP_eq_length.2 fun _ _ => rfl
  have F {X : Type} (l : List X) (f : X → Opn) : (l.map fun x => (.inr (f x) : Nm)).countP (·.isLeft) = 0 := by
    rw [List.countP_map]; exact List.countP_eq_zero.2 fun _ _ => by simp
  have h3 : l3.length = 5684 := length_pairs _ _
  have hK : lK.length = 1536 := List.length_finRange
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.map_cons, List.map_nil, keptCount,
    shown, names_one, names_two]
  simp only [names, shownOf_append]
  repeat first | rw [shown_keep _ _ fun _ => rfl] | rw [shown_drop _ _ fun _ => rfl]
  split_ifs <;> simp only [List.countP_append, T, F, List.length_append, List.length_map, List.length_nil, h3, hK, length_bitList,
    length_tritList, length_testList, length_cands, List.length_finRange]
theorem sched_filter : ∀ n r, sched κ n r =
    ((List.range' r n).map fun r => (keptCount κ r, (shown κ r).length)).filter (·.2 ≠ 0)
  | 0, _ => rfl
  | n + 1, r => by
    rw [sched, sched_filter n, List.range'_succ, List.map_cons, List.filter_cons]
    by_cases h : shown κ r = [] <;> simp [h]
theorem sched_eq (κ : ℕ) : sched κ 13 0 = if κ = 1 then
    [(10240, 95574), (4608, 10240), (5684, 5684), (0, 2842), (0, 1536), (0, 1536), (0, 1536), (0, 1536)] else
    [(10240, 95574), (10292, 15924), (5684, 5684), (0, 2842), (4096, 4096), (0, 1536), (1536, 1536), (0, 1536), (1536, 1536),
      (0, 1536), (1536, 1536), (0, 1536), (1536, 1536)] := by
  rw [sched_filter, ← List.range_eq_range', lens]; split_ifs <;> rfl

theorem step_eq {N : Type} [DecidableEq N] {l : List N} {sh : N → Show Fq} {e : N → Nm} {n : ℕ}
    {k : (N → Fin κ → Fq) → Circ κ Fq (Out κ Fq)} (hs : shown κ r = l.map e) (hm : ∀ x, msh t A τ an (e x) = sh x)
    (hk : ∀ o : List (Fin κ → Fq), k (fun x => o.getD (l.idxOf x) 0) = rest t A τ n (r + 1) (setA an r o)) :
    opens l sh >>= k = rest t A τ (n + 1) r an := by
  rw [rest, opens, hs, List.map_map, show msh t A τ an ∘ e = sh from funext hm]
  by_cases h : l = []
  · rw [if_pos h, if_pos (by simp [h]), ← hk]; rfl
  · rw [if_neg h, if_neg (by simpa using h)]
    exact congrArg (Circ.ask _) (funext hk)
theorem kept_eq (x y m : Fq) : (⟨(prodShow x y).pairs, (prodShow x y).lin - m⟩ : Show Fq) = prodKept x y m := by
  simp [Circuit.prodShow, prodKept]
attribute [local irreducible] bitList tritList testList cands l1 l2 l3 l5 lK lS List.finRange fresh mask At sumVal kept in
theorem prepare_eq : prepare (At κ t) A τ = rest t A τ 13 0 ⟨0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0⟩ := by
  rw [prepare, prepareBy_eq]
  refine step_eq shown0 (fun x => ?_) fun o1 => step_eq shown1 (fun x => ?_) fun o2 => step_eq shown2 (fun x => kept_eq ..) fun o3 =>
    step_eq shown3 (fun x => rfl) fun o4 => step_eq shown4 (fun x => ?_) fun o5 => step_eq shown5 (fun x => rfl) fun o6 =>
    step_eq shown6 (fun x => rfl) fun o7 => step_eq shown7 (fun x => rfl) fun o8 => step_eq shown8 (fun x => rfl) fun o9 =>
    step_eq shown9 (fun x => rfl) fun o10 => step_eq shown10 (fun x => rfl) fun o11 => step_eq shown11 (fun x => rfl) fun o12 =>
    step_eq shown12 (fun x => rfl) fun o13 => rfl
  · rcases x with p | p | g
    exacts [rfl, kept_eq .., kept_eq ..]
  · rcases x with p | ⟨c, h⟩ | g
    · rfl
    · rfl
    · refine (kept_eq ..).trans ?_
      simp only [sh2, map_smul, smul_eq_mul]; rfl
  · rcases x with p | p | g <;> rfl

theorem ans_set (hr : r < 13) (o : List (Fin κ → Fq)) (i : ℕ) (h : i < (shown κ r).length) :
    ans (setA an r o) (shown κ r)[i] = o.getD i 0 := by
  have key {N : Type} [DecidableEq N] {l : List N} {e : N → Nm} (hs : shown κ r = l.map e)
      (ha : ∀ x, ans (setA an r o) (e x) = o.getD (l.idxOf x) 0) : ans (setA an r o) (shown κ r)[i] = o.getD i 0 := by
    have nd : l.Nodup := (hs ▸ nodup_shown r : (l.map e).Nodup).of_map e
    simp only [hs, List.getElem_map, ha]
    rw [nd.idxOf_getElem]
  rcases r with _|_|_|_|_|_|_|_|_|_|_|_|_|r
  · exact key shown0 fun x => by rcases x with p | p | g <;> rfl
  · exact key shown1 fun x => by rcases x with p | p | g <;> rfl
  · exact key shown2 fun x => rfl
  · exact key shown3 fun x => rfl
  · exact key shown4 fun x => by rcases x with p | p | g <;> rfl
  exacts [key shown5 fun x => rfl, key shown6 fun x => rfl, key shown7 fun x => rfl, key shown8 fun x => rfl,
    key shown9 fun x => rfl, key shown10 fun x => rfl, key shown11 fun x => rfl, key shown12 fun x => rfl, by omega]

/-! ## Masks -/
/-- The kept names that round `r` shows. -/
def kl (κ r : ℕ) : List Kept := (shown κ r).filterMap Sum.getLeft?
theorem keptList_kl (κ : ℕ) : keptList κ = (List.range 13).flatMap (kl κ) := by
  have T {X : Type} (l : List X) (f : X → Kept) : (l.map fun x => (.inl (f x) : Nm)).filterMap Sum.getLeft? = l.map f := by
    rw [List.filterMap_map]; exact congrFun List.filterMap_eq_map l
  have F {X : Type} (l : List X) (f : X → Opn) : (l.map fun x => (.inr (f x) : Nm)).filterMap Sum.getLeft? = [] := by
    rw [List.filterMap_map]; exact List.filterMap_eq_nil_iff.2 fun _ _ => rfl
  simp only [List.range_succ, List.range_zero, List.nil_append, List.cons_append, List.flatMap_cons, List.flatMap_nil, kl,
    shown, names_one, names_two]
  simp only [names, shownOf_append]
  repeat first | rw [shown_keep _ _ fun _ => rfl] | rw [shown_drop _ _ fun _ => rfl]
  rw [keptList, keptRounds, pairs_eq fun x => Kept.sum x.1 x.2, pairs_eq fun x => Kept.times x.1 x.2]
  split_ifs <;> simp only [List.filterMap_append, T, F, List.map_nil, List.filterMap_nil, List.flatten_append, List.flatten_cons, List.flatten_nil,
    List.append_nil, List.nil_append, List.append_assoc, lK]
theorem count_left (a : List Nm) : (a.filterMap Sum.getLeft?).length = a.countP (·.isLeft) := by
  induction a with
  | nil => rfl
  | cons n a ih => cases n <;> simp [ih, List.countP_cons, List.filterMap_cons]
theorem mem_left {a : List Nm} {k : Kept} : k ∈ a.filterMap Sum.getLeft? ↔ .inl k ∈ a := by
  simp only [List.mem_filterMap]
  exact ⟨fun ⟨n, h, e⟩ => by cases n <;> simp at e; exact e ▸ h, fun h => ⟨_, h, rfl⟩⟩
theorem off_eq : ∀ r, off κ r = 98416 + ((List.range r).flatMap (kl κ)).length
  | 0 => rfl
  | r + 1 => by
    rw [off, off_eq r, List.range_succ, List.flatMap_append, List.length_append, List.flatMap_singleton, kl, count_left, keptCount]
    omega
theorem mask_pos (hr : r < 13) {a b : List Nm} {k : Kept} (h : shown κ r = a ++ .inl k :: b) :
    mask κ τ k = τ (off κ r + a.countP (·.isLeft)) := by
  have hk : rndK k = r := rnd_shown (κ := κ) (n := .inl k) (by simp [h])
  have nd := h ▸ nodup_shown (κ := κ) r
  obtain ⟨m, e⟩ : ∃ m, 13 = r + (1 + m) := ⟨12 - r, by omega⟩
  rw [mask, keptList_kl, e, List.range_add, List.flatMap_append, List.idxOf_append_of_notMem, List.range_add, List.map_append,
    List.flatMap_append, List.range_one, List.map_singleton, List.flatMap_singleton, Nat.add_zero, kl, h, List.filterMap_append,
    List.append_assoc, List.idxOf_append_of_notMem, off_eq, length_freshList, count_left]
  · simp [add_assoc]
  · exact fun m => (List.disjoint_of_nodup_append nd) (mem_left.1 m) (by simp)
  · intro m
    obtain ⟨r', h1, h2⟩ := List.mem_flatMap.1 m
    have := rnd_shown (mem_left.1 h2)
    have := List.mem_range.1 h1
    simp only [Sum.elim_inl] at *; omega
/-- The mask of a name. -/
def maskOf (κ : ℕ) (τ : ℕ → Fq) : Nm → Fq := Sum.elim (mask κ τ) fun _ => 0
theorem masks_eq {v : List shows.Show} {l : List Nm} (h : List.Forall₂ (fun s n => s.kind = .Keep ↔ n.isLeft = true) v l) :
    ∀ i, (∀ a k b, l = a ++ .inl k :: b → mask κ τ k = τ (i + a.countP (·.isLeft))) →
      masks τ i v = l.map (maskOf κ τ) ∧ keptIn v = l.countP (·.isLeft) := by
  induction h with
  | nil => exact fun _ _ => ⟨rfl, rfl⟩
  | @cons s n v l e _ ih =>
    intro i hi
    rcases n with k | o
    · have e : s.kind = .Keep := e.2 rfl
      obtain ⟨h1, h2⟩ := ih (i + 1) fun a k' b q => by rw [hi (.inl k :: a) k' b (by simp [q])]; simp [List.countP_cons, add_assoc, add_comm]
      have := hi [] k l rfl
      simp only [keptIn] at h2
      simp [masks, keptIn, e, h1, h2, maskOf, this, List.countP_cons]
    · have e : s.kind ≠ .Keep := fun q => by simpa using e.1 q
      obtain ⟨h1, h2⟩ := ih i fun a k' b q => by rw [hi (.inr o :: a) k' b (by simp [q])]; simp
      simp only [keptIn] at h2
      simp [masks, keptIn, e, h1, h2, maskOf]
theorem masks_built {v ds} (hr : r < 13) (h : Built t A τ an v ds (shown κ r)) :
    masks τ (off κ r) v = (shown κ r).map (maskOf κ τ) ∧ keptIn v = keptCount κ r :=
  masks_eq (h.shows.imp fun _ _ x => x.2.2) _ fun _ _ _ e => mask_pos hr e
theorem asks_of_built {v ds} (hr : r < 13) (h : Built t A τ an v ds (shown κ r)) :
    keptIn v = keptCount κ r ∧ Asks τ (off κ r) v ((shown κ r).map (msh t A τ an)) := by
  refine ⟨(masks_built hr h).2, ?_⟩
  rw [Asks, (masks_built hr h).1]
  have := h.shows
  clear h
  generalize shown κ r = l at this
  induction this with
  | nil => exact .nil
  | @cons s n v l e _ ih =>
    refine .cons ?_ ih
    cases n <;> simpa [msh, maskOf] using ⟨e.1, e.2.1⟩
theorem back_of_answers {v ds o outs} (h : Built t A τ an v ds (shown κ r)) (ha : Answers (At κ t) τ (off κ r) v o outs)
    (ho : o.length = (shown κ r).length) (hr : r < 13) (hg : Agree (r + 1) (setA an r o) an') : Back t τ an' (shown κ r) outs := by
  rw [Answers, (masks_built hr h).1] at ha
  have eo : o = (shown κ r).map (ans an') := List.ext_getElem (by simpa using ho) fun i h1 h2 => by
    rw [List.length_map] at h2
    rw [List.getElem_map, ← hg _ (by rw [rnd_shown (List.getElem_mem h2)]; omega), ans_set hr o i h2, List.getD_eq_getElem _ _ h1]
  rw [eo] at ha
  have := h.shows
  clear h eo ho
  unfold Back
  generalize shown κ r = l at this ha
  induction this generalizing outs with
  | nil => cases ha; exact .nil
  | @cons s n v l e _ ih =>
    simp only [List.map_cons, List.zip_cons_cons, List.forall₂_cons_left_iff] at ha
    obtain ⟨out, outs, h1, h2, rfl⟩ := ha
    refine .cons ?_ (ih h2)
    rcases n with k | o
    · rw [if_pos (e.2.2.2 rfl)] at h1; exact h1
    · rw [if_neg fun q => by simpa using e.2.2.1 q] at h1
      obtain ⟨w, p, h1, h3, -⟩ := h1; exact ⟨w, p, h1, h3⟩
end Refine.GyreHelpedBatch.Attempt
