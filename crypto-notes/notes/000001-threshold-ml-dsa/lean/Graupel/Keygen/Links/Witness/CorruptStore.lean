import Graupel.Keygen.Links.Witness.CorruptSpec
import Graupel.Keygen.Links.Witness.Plants
import Graupel.Keygen.Links.Proof.SplitSeat
/-! # One table of answers for honest parties and for the seats of the coordinator

A step of a party runs in the same way over its own key store and over the store with no corrupt party, if the table of the second
holds the streams of the named key and the tapes of the coordinator. -/
noncomputable section
namespace Graupel.Keygen.Links.Corrupt
open Classical Finset Function Common Common.Threshold Whole Relay
open Common.Channels (Only)
open Graupel.Control (Sure sure_bind sure_map sure_all)
open Split (only_among only_prim only_each only_ite)
open _root_.Graupel.Keygen.Links.Control (full)
variable {Λ : Tools} {T N : ℕ} {loads : Table → Prop} {i : Party} {p : Seat Λ}

/-! ## The calls of a step -/
/-- A call of party i, which links the key 0 alone. -/
def Mine (i : Party) : (Oracle ⊕ Stream) ⊕ Prim Λ → Prop
  | .inr (.link _ _ keys) => keys = 0
  | .inr (.pad k ..) | .inr (.tag k ..) | .inr (.test k ..) | .inr (.point k ..) | .inr (.encrypt k ..) | .inr (.decrypt k ..)
  | .inr (.stored k ..) | .inr (.masks k _) | .inr (.errors k _) | .inr (.coinKey k ..) | .inr (.vow k ..) => k = i
  | _ => True
def Plain : Order Λ → Prop | .begin _ _ _ keys => keys = 0 | _ => True
theorem mine_tags (e) : Only (Mine p.me) (p.tagsTo N e) := only_among fun _ _ => only_prim rfl
theorem mine_tested (e t) : Only (Mine p.me) (p.tested N e t) :=
  .map _ (only_each fun _ => only_ite (fun _ => .map _ (only_prim rfl)) fun _ => trivial)
theorem mine_hear (t x) : Only (Mine p.me) (p.hear N t x) := by
  cases x with
  | digits => exact mine_tested ..
  | vows => exact .map _ (mine_tested ..)
  | openings =>
    refine (mine_tested ..).bind fun _ => .bind (only_each fun _ => ?_) fun _ => trivial
    exact only_ite (fun _ => .map _ (only_prim trivial)) fun _ => trivial
  | _ => trivial
theorem mine_gather : Only (Mine p.me) (p.gather T N) :=
  .map _ (only_among fun _ _ => only_ite (fun _ => only_prim rfl) fun _ => only_prim rfl)
theorem mine_speak (ι) : Only (Mine p.me) (p.speak T N ι) := by
  have pad (x) : Only (Mine p.me) (used ι <$> prim (.pad p.me ι p.hist x)) := .map _ (only_prim rfl)
  have tags (e) : Only (Mine p.me) (Seat.tagsTo N { p with round := ι } e) := mine_tags (p := { p with round := ι }) e
  unfold Seat.speak
  dsimp only
  split
  · refine only_ite (fun _ => .bind ?_ fun _ => .bind (only_among fun _ _ => ?_) fun _ => .bind (only_among fun _ _ => ?_)
      fun _ => .pure _) fun _ => trivial
    all_goals exact only_prim rfl
  · exact (pad _).bind fun _ => trivial
  · exact (pad _).bind fun _ => (tags _).bind fun _ => trivial
  · exact (pad _).bind fun _ => trivial
  · exact .bind (only_prim (by rfl)) fun _ => (tags _).bind fun _ => trivial
  · exact (only_prim trivial).bind fun _ => (tags _).bind fun _ => trivial
  · exact (pad _).bind fun _ => trivial
theorem mine_store : Only (Mine p.me) (p.store T N) := by
  refine .bind (only_among fun _ q => ?_) fun _ => .bind (only_prim ?_) fun _ => .bind (mine_tags _) fun _ => trivial
  exacts [only_prim rfl, rfl]
theorem mine_step {o : Order Λ} (h : Plain o) : Only (Mine p.me) (p.step T N loads o) := by
  cases o with
  | begin name past names keys =>
    by_cases r : p.round = 22
    · rw [Split.step_begin r]
      exact (only_prim h).bind fun _ => .bind (only_ite (fun _ => .map _ (only_prim rfl)) fun _ => trivial) fun _ => .map _ (only_prim rfl)
    · rw [Split.begin_idle r]; trivial
  | reply x sealed tags =>
    simp only [Seat.step]
    split
    · trivial
    refine (mine_hear ..).bind fun _ => only_ite (fun _ => trivial) fun _ => only_ite
      (fun e => .bind mine_gather fun y => ?_) fun _ => .bind (.pure _) fun y => ?_
    all_goals
      refine .bind (Only.via (fun _ _ => by exact ⟨trivial, fun _ => trivial⟩) (.all _)) fun v => only_ite (fun _ => trivial) fun _ => ?_
      exact only_ite (fun _ => .map _ (mine_store (p := Seat.after { p with points := y } (x.cut N) sealed v))) fun _ =>
        .map _ (mine_speak (p := Seat.after { p with points := y } (x.cut N) sealed v) _)

/-! ## Two tables -/
section
variable {Z Z' Q α β σ : Type} {V : Z → Type} {V' : Z' → Type} {R : Q → Type} {g : (z : Z) → V z} {g' : (z : Z') → V' z}
variable (g g') in
/-- Each result of q under g is a result of q' under g'. -/
structure Alike (q' : Prog Z' V' α) (q : Prog Z V α) : Prop where run (P) : Sure g' q' P → Sure g q P
theorem alike_pure (a : α) : Alike g g' (pure a) (pure a) := ⟨fun _ => id⟩
variable {q' : Prog Z' V' α} {q : Prog Z V α}
theorem Alike.bind {f' : α → Prog Z' V' β} {f : α → Prog Z V β} (h : Alike g g' q' q) (k : ∀ a, Alike g g' (f' a) (f a)) :
    Alike g g' (q' >>= f') (q >>= f) := ⟨fun P s => sure_bind.2 ((h.run _ (sure_bind.1 s)).mono fun a => (k a).run P)⟩
theorem Alike.map (f : α → β) (h : Alike g g' q' q) : Alike g g' (f <$> q') (f <$> q) := h.bind fun _ => alike_pure _
theorem alike_each {n : ℕ} {f' : Fin n → Prog Z' V' α} {f : Fin n → Prog Z V α} (h : ∀ k, Alike g g' (f' k) (f k)) :
    Alike g g' (each n f') (each n f) := by
  induction n with
  | zero => exact alike_pure _
  | succ n ih => exact (h 0).bind fun _ => (ih fun k => h k.succ).bind fun _ => alike_pure _
theorem alike_serve {G : Q → Prop} {I : σ → Prop} {h' : (x : Q) → σ → Prog Z' V' (R x × σ)} {h : (x : Q) → σ → Prog Z V (R x × σ)}
    (step : ∀ x s, G x → I s → Alike g g' (h' x s) (h x s) ∧ Sure g (h x s) fun r => I r.2) {c : Prog Q R α} (only : Only G c) {s} (hs : I s)
    {P} (run : Sure g' (c.serve h' s) P) : Sure g (c.serve h s) fun r => P r ∧ I r.2 := by
  induction c generalizing s with
  | ret a => exact ⟨run, hs⟩
  | draw d k ih => exact fun b m => ih b (only b) hs (run b m)
  | ask x k ih =>
    obtain ⟨a, b⟩ := step x s only.1 hs
    exact sure_bind.2 (((a.run _ (sure_bind.1 run)).and b).mono fun r e => ih _ (only.2 _) e.2 e.1)
end
def owner {D : Type} : Λ.Drawn D → Party | .masks _ i | .errors _ i _ | .opening _ i .. | .coinKey i .. => i
/-- The table g, with the streams of the key 0 on pairs with a party of C, and with the full tapes for the parties of C. -/
def mixed (C : Finset Party) (g : (z : Spots Λ) → z.Ans) : (z : Spots Λ) → z.Ans
  | .inl z => g (.inl z)
  | .inr (.inl y) => if y.1.2.1 ∈ C ∨ y.1.2.2 ∈ C then Λ.pair 0 (Λ.hashed y.2) else g (.inr (.inl y))
  | .inr (.inr y) => if owner y ∈ C then full else g (.inr (.inr y))
/-- Party i gets the same answers from g, with named keys for the parties of D, as from g'. -/
structure Feeds (i : Party) (D : Finset Party) (g g' : (z : Spots Λ) → z.Ans) : Prop where
  pub : ∀ z, g (.inl z) = g' (.inl z)
  pair : ∀ n j x, let z : Spots Λ := .inr (.inl ((n, min i j, max i j), x)); (if j ∈ D then Λ.pair 0 (Λ.hashed x) else g z) = g' z
  coins : ∀ y, owner y = i → g (.inr (.inr y)) = g' (.inr (.inr y))
variable {C D : Finset Party} {g g' : (z : Spots Λ) → z.Ans} {w : Ring Λ}
theorem ends_mem (j : Party) : min i j ∈ C ∨ max i j ∈ C ↔ i ∈ C ∨ j ∈ C := by
  rcases le_total i j with l | l
  · rw [min_eq_left l, max_eq_right l]
  · rw [min_eq_right l, max_eq_left l, or_comm]
theorem feeds_honest (h : i ∉ C) : Feeds i C g (mixed C g) :=
  ⟨fun _ => rfl, fun _ j _ => if_congr ((ends_mem j).trans (or_iff_right h)).symm rfl rfl, fun _ e => (if_neg (e ▸ h)).symm⟩
/-- The answers that the key store of the coordinator gets. -/
def inner (g : (z : Spots Λ) → z.Ans) : (z : Spots Λ) → z.Ans | .inl z => g (.inl z) | .inr (.inl _) => 0 | .inr (.inr _) => full
theorem feeds_corrupt (h : i ∈ C) : Feeds i univ (inner g) (mixed C g) :=
  ⟨fun _ => rfl, fun _ j _ => (if_pos (mem_univ j)).trans (if_pos ((ends_mem j).2 (.inl h))).symm, fun _ e => (if_pos (e ▸ h)).symm⟩
theorem Feeds.stream (h : Feeds i D g g') (hw : w.keys = 0) (j x) : Alike g g' (w.stream ∅ i j x) (w.stream D i j x) := ⟨fun P s => by
  rw [Ring.stream, if_neg (notMem_empty j)] at s
  replace s := (congrArg P (h.pair (w.names i j) j x)).mpr s
  rw [Ring.stream, hw]
  split_ifs at s ⊢ <;> exact s⟩
theorem Feeds.zero (h : Feeds i D g g') (hw : w.keys = 0) (ι d) : Alike g g' (w.zeroShare N ∅ i ι d) (w.zeroShare N D i ι d) := by
  refine .map _ (alike_each fun j => ?_)
  split_ifs
  exacts [(h.stream hw ..).map _, alike_pure _]
theorem Feeds.draw (h : Feeds i D g g') (y) (e : owner y = i) : Alike g g' (Ring.coins y) (Ring.coins y) :=
  ⟨fun P => (congrArg P (h.coins y e)).mpr⟩
theorem Feeds.hash (h : Feeds i D g g') (x) : Alike g g' (Ring.hash x) (Ring.hash x) := ⟨fun P => (congrArg P (h.pub (.inr x))).mpr⟩
theorem Feeds.call (h : Feeds i D g g') (x w) (mine : Mine i x) (hw : w.keys = 0) :
    Alike g g' (below Λ N ∅ x w) (below Λ N D x w) ∧ Sure g (below Λ N D x w) fun r => r.2.keys = 0 := by
  rcases x with z | x
  · exact ⟨⟨fun P => (congrArg (fun a => P (a, w)) (h.pub (.inl z))).mpr⟩, hw⟩
  cases x with
  | link k names keys => exact ⟨alike_pure _, show update w.keys k keys = 0 by rw [hw, show keys = 0 from mine]; exact update_eq_self ..⟩
  | reveal => exact ⟨alike_pure _, hw⟩
  | G => exact ⟨(h.hash _).map _, hw⟩
  | masks | errors | coinKey => exact ⟨(h.draw _ (by exact mine)).map _, hw⟩
  | pad => cases mine; exact ⟨(h.zero hw ..).map _, sure_map.2 (sure_all _ fun _ => hw)⟩
  | vow =>
    cases mine
    simp only [below, Ring.answer]
    split
    · exact ⟨alike_pure _, hw⟩
    · exact ⟨(h.zero hw ..).bind fun _ => (h.draw _ (by rfl)).bind fun _ => (h.hash _).bind fun _ => alike_pure _, sure_bind.2 (sure_all _ fun _ => hw)⟩
  | _ => cases mine; exact ⟨(h.stream hw ..).map _, sure_map.2 (sure_all _ fun _ => hw)⟩
/-- **A step over the store with no corrupt party is a step over the store with named keys.** -/
theorem Feeds.step (h : Feeds p.me D g g') {o : Order Λ} (plain : Plain o) (hw : w.keys = 0) {P}
    (run : Sure g' ((p.step T N loads o).serve (below Λ N ∅) w) P) :
    Sure g ((p.step T N loads o).serve (below Λ N D) w) fun r => P r ∧ r.2.keys = 0 :=
  alike_serve (I := fun w : Ring Λ => w.keys = 0) h.call (mine_step plain) hw run
end Graupel.Keygen.Links.Corrupt
