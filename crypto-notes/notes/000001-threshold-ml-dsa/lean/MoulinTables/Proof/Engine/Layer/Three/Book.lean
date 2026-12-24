import MoulinTables.Proof.Engine.Layer.Three.Defs

/-! # Who holds items, and the calls of a move -/
set_option linter.unusedSectionVars false
noncomputable section
namespace MoulinTables.Run.Keyed
open Common Common.KeyOnly Finset Function Classical SeedEngine SeedEngine.Setting Wire Opened Layer Common.Prog
open _root_.MoulinTables.Run.Frame Layers
open Local (leaves_bind leaves_true leaves_seq leaves_map leaves_map' leaves_ite leaves_via)
variable {p : Profile} {C D : Finset p.Party} {N : ℕ} {α β : Type}
theorem leaves_mono {Q : Type} {R : Q → Type} {J J' : α → Prop} {x : Prog Q R α} (h : Leaves J x) (i : ∀ a, J a → J' a) : Leaves J' x := by
  simpa using leaves_map' (f := id) h i
theorem leaves_and {Q : Type} {R : Q → Type} {J J' : α → Prop} {x : Prog Q R α} (h : Leaves J x) (h' : Leaves J' x) : Leaves (fun a => J a ∧ J' a) x := by
  induction x with
  | ret a => exact ⟨h, h'⟩
  | draw l k ih => exact fun b => ih b (h b) (h' b)
  | ask c k ih => exact fun r => ih r (h r) (h' r)

/-- The party holds no item and no list. -/
def Idle (B : Book p) (j : p.Party) : Prop := (∀ y, B.mark j y = none) ∧ ∀ n, B.lists j n = none
/-- Only `j` changes. -/
def Besides (j : p.Party) (B B' : Book p) : Prop := ∀ l, l ≠ j → B'.mark l = B.mark l ∧ B'.lists l = B.lists l
theorem Besides.idle {j} {B B' : Book p} (h : Besides j B B') (e : Idle B j → Idle B' j) (l) (i : Idle B l) : Idle B' l := by
  by_cases d : l = j
  · subst d; exact e i
  · exact ⟨fun y => (congrFun (h l d).1 y).trans (i.1 y), fun n => (congrFun (h l d).2 n).trans (i.2 n)⟩
theorem idle_leave (B : Book p) (j n keep l) (i : Idle B l) : Idle (B.leave j n keep) l :=
  Besides.idle (j := j) (fun l d => ⟨update_of_ne d .., update_of_ne d ..⟩) (fun i => ⟨fun y => by simp [Book.leave, Book.setMarks, Book.In, i.1], fun m => by
    by_cases d : m = n <;> simp [Book.leave, Book.setMarks, d, i.2]⟩) l i
theorem idle_busy {B B' : Book p} {j} (h : Besides j B B') (b : ¬ Idle B j) (l) (i : Idle B l) : Idle B' l := h.idle (fun e => (b e).elim) l i
/-- What a step leaves: idle parties stay idle, and a party that sends was not idle. -/
def Calm (B : Book p) (x : MoulinTables.Call p) (o : x.Reply × Book p) : Prop := (∀ l, Idle B l → Idle o.2 l) ∧
  ∀ (R : Rings p) (W : Desk R) named j l c, (W.note named o.2 x o.1).2 = some (j, l, c) → sender x = some j ∧ ¬ Idle B j
theorem step_calm {x : MoulinTables.Call p} (hx : Frame.Late x ∨ ∃ j n i, x = .reclaim j n i) (B : Book p) : Leaves (Calm B x) (Book.step C D N x B) := by
  have plain {x : MoulinTables.Call p} {r : x.Reply} {B' : Book p} (i : ∀ l, Idle B l → Idle B' l)
      (e : ∀ (R : Rings p) (W : Desk R) named, (W.note named B' x r).2 = none := by exact fun _ _ _ => rfl) : Calm B x (r, B') :=
    ⟨i, fun R W named j l c h => by rw [e] at h; cases h⟩
  have same (l) (i : Idle B l) := i
  unfold Book.step
  split
  rotate_left
  · rcases hx with hx | ⟨j, n, i, rfl⟩
    · cases x <;> first | exact hx.elim | exact plain same
    · exact plain same
  cases x with
  | key | nonce | kit | coin | commit | hold | ask => rcases hx with hx | ⟨_, _, _, hx⟩ <;> cases hx
  | plus => exact leaves_map _ fun _ => plain same
  | take j a w =>
    refine plain ?_
    split_ifs with g
    · exact idle_busy (j := j) (fun l d => ⟨update_of_ne d .., rfl⟩) fun i => by simp [i.1] at g
    · exact same
  | list j l =>
    simp only [Book.act]
    split_ifs with g g'
    · have b : ¬ Idle B j := fun i => by simp [i.1] at g
      exact leaves_map _ fun _ => ⟨idle_busy (j := j) (fun l d => ⟨update_of_ne d .., update_of_ne d ..⟩) b, fun _ _ _ _ _ _ h => by cases h; exact ⟨rfl, b⟩⟩
    · have b : ¬ Idle B j := fun i => by simp [i.1] at g
      exact ⟨idle_busy (j := j) (fun l d => ⟨update_of_ne d .., update_of_ne d ..⟩) b, fun _ _ _ _ _ _ h => by cases h; exact ⟨rfl, b⟩⟩
    · exact plain same
  | step j n toss reply more =>
    simp only [Book.act]
    rcases e : B.lists j n with _ | o
    · exact plain same
    have b : ¬ Idle B j := fun i => by simp [i.2] at e
    have sent {r} {B' : Book p} (h : Besides j B B') : Calm B (.step j n toss reply more) (some r, B') :=
      ⟨idle_busy h b, fun _ _ _ _ _ _ h => by obtain ⟨_, -, h⟩ := Option.map_eq_some_iff.1 h; cases h; exact ⟨rfl, b⟩⟩
    simp only [Option.elim_some]
    refine leaves_ite (leaves_seq _ fun picks => ?_) (plain same)
    by_cases g : none ∈ picks
    · rw [if_pos g]; exact plain (idle_leave B j n _)
    · rw [if_neg g]
      show Leaves _ (Option.elim (B.records n) _ _)
      cases B.records n with
      | none => exact sent fun l d => ⟨update_of_ne d .., update_of_ne d ..⟩
      | some r =>
        refine leaves_ite (leaves_seq _ fun _ => ?_) ?_ <;> exact sent fun l d => ⟨update_of_ne d .., update_of_ne d ..⟩
  | reclaim j n i =>
    refine plain ?_
    split
    · split_ifs; exacts [idle_leave B j n _, same]
    · exact same
  | close j n => exact plain (idle_leave B j n _)
  | spend j y =>
    refine plain ?_
    split
    · exact idle_leave B j _ _
    · exact idle_leave B j _ _
    · rename_i e; exact idle_busy (j := j) (fun l d => ⟨update_of_ne d .., rfl⟩) fun i => by simp [i.1] at e
    · exact same
  | restart j => exact plain (Besides.idle (j := j) (fun l d => ⟨update_of_ne d .., update_of_ne d ..⟩) fun i =>
      ⟨fun y => by simp [Book.setMarks, i.1], fun _ => by simp⟩)
theorem still_leaves {P : Book p → Prop} {B : Book p} {x : MoulinTables.Call p} (h : Leaves (fun o => P o.2) (Book.step C D N x B)) (b : P B) : P (still C D N B x) := by
  unfold still
  split
  · rename_i e; rw [e] at h; exact h
  · exact b
theorem hold_idle (B : Book p) (j y l) (d : l ∉ p.preparers \ C) (i : Idle B l) : Idle (still C D N B (.hold j y)) l := by
  refine still_leaves (P := (Idle · l)) ?_ i
  unfold Book.step
  split
  · show Idle (if _ then _ else _) l
    split_ifs with g
    · have : l ≠ j := fun e => d (e ▸ g.1)
      exact ⟨fun z => (congrFun (update_of_ne this ..) z).trans (i.1 z), i.2⟩
    · exact i
  · exact i
theorem fold_idle (j l) (d : l ∉ p.preparers \ C) (ys : List Item) (B : Book p) (i : Idle B l) :
    Idle (ys.foldl (fun B y => still C D N B (.hold j y)) B) l := by
  induction ys generalizing B with
  | nil => exact i
  | cons y ys ih => exact ih _ (hold_idle B j y l d i)
theorem note_committed {R : Rings p} (W : Desk R) (named) (B : Book p) (x : MoulinTables.Call p) (r) :
    (W.note named B x r).1.committed = W.committed ∧ (W.note named B x r).1.book = B := by
  cases x <;> first | exact ⟨rfl, rfl⟩ | (cases r <;> exact ⟨rfl, rfl⟩)
theorem leaves_first {Q Q' σ : Type} {R : Q → Type} {R' : Q' → Type} {P : α → Prop} {x : Prog Q R α} (h : Leaves P x)
    (g : (c : Q) → σ → Prog Q' R' (R c × σ)) (s : σ) : Leaves (fun r => P r.1) (x.serve g s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw l k ih => exact fun b => ih b (h b) s
  | ask c k ih => exact leaves_seq _ fun r => ih r.1 (h r.1) r.2

variable {F : Frame p} {C' : Sets p.Party p.f} {Q Z γ : Type} {A : Q → Type} {Y : Z → Type} (E : Ports F C C' Q A Z γ Y) (key : Key) (υ : F.Dg → F.Rounds)
/-- The moves that send no message after a pass. -/
def Plain : F.Turn C C' Z → Prop | .fix _ | .read _ | .commit .. | .late _ => False | _ => True
theorem port_spent {w : (Q ⊕ Bytes) ⊕ Table F.R → ℕ} {x : Prog Q A α} {m} (h : x.Spent (fun q => w (.inl (.inl q))) m) : (port (F := F) x).Spent w m :=
  Spend.via (fun _ => Spend.call le_rfl) h
theorem turn_spent {w : (Q ⊕ Bytes) ⊕ Table F.R → ℕ} (wt : ∀ z, w (.inr (.hash z)) = 0) {m : ℕ} (x : F.Turn C C' Z) (hx : Plain x) (s : F.Home)
    (store : ∀ l v y, (E.store l v y).Spent (fun q => w (.inl (.inl q))) 0) (result : ∀ j n, (E.result j n).Spent (fun q => w (.inl (.inl q))) 0)
    (draw : ∀ j, x = .draw j → (E.draw j).Spent (fun q => w (.inl (.inl q))) m)
    (start : ∀ j y, x = .start j y → (E.start j y).Spent (fun q => w (.inl (.inl q))) m)
    (pass : ∀ z, x = .engine z → (E.pass z).Spent (fun q => w (.inl (.inl q))) m) : (Frame.turn N E key υ x s).Spent w m := by
  cases x <;> first | exact hx.elim | simp only [Frame.turn]
  · exact Spend.map (Spend.call (by simp [wt]))
  · split_ifs <;> first | trivial | exact Spend.zero (Spend.forM (fun _ => port_spent (store ..)) _) fun _ => trivial
  · exact Spend.ite trivial (Spend.map (port_spent (draw _ rfl)))
  · exact Spend.ite (Spend.map (port_spent (start _ _ rfl))) trivial
  · rename_i j n
    cases s.runs j n
    exacts [trivial, Spend.mono (Spend.map (port_spent (result ..))) (Nat.zero_le _)]
  · trivial
  · exact Spend.map (port_spent (pass _ rfl))
/-- What a plain move leaves of the desk. -/
theorem turn_desk (x : F.Turn C C' Z) (hx : Plain x) (s : F.Home) : Leaves (fun r => r.2.desk.committed = s.desk.committed ∧
    (∀ l ∉ p.preparers \ C, Idle s.desk.book l → Idle r.2.desk.book l) ∧ ((∀ j n, x ≠ .collect j n) → ∀ l, Idle s.desk.book l → Idle r.2.desk.book l))
    (Frame.turn N E key υ x s) := by
  have same : s.desk.committed = s.desk.committed ∧ (∀ l ∉ p.preparers \ C, Idle s.desk.book l → Idle s.desk.book l) ∧
      ((∀ j n, x ≠ .collect j n) → ∀ l, Idle s.desk.book l → Idle s.desk.book l) := ⟨rfl, fun _ _ i => i, fun _ _ i => i⟩
  cases x <;> first | exact hx.elim | simp only [Frame.turn]
  · exact leaves_map _ fun _ => same
  · split_ifs <;> first | exact same | exact leaves_seq _ fun _ => same
  · exact leaves_ite same (leaves_map _ fun _ => by dsimp only; split_ifs <;> exact same)
  · exact leaves_ite (leaves_map _ fun _ => by dsimp only; split <;> exact same) same
  · rename_i j n
    cases s.runs j n
    · exact same
    · refine leaves_map _ fun o => ?_
      cases o
      exacts [same, ⟨rfl, fun l d i => fold_idle j l d _ _ i, fun h => (h j n rfl).elim⟩]
  · rename_i j n i k
    show _ ∧ _
    split_ifs
    · have (l) (h : Idle s.desk.book l) : Idle (still C univ N s.desk.book (.reclaim j n i)) l :=
        still_leaves (P := (Idle · l)) (leaves_mono (step_calm (.inr ⟨j, n, i, rfl⟩) _) fun _ c => c.1 l h) h
      exact ⟨rfl, fun l _ => this l, fun _ => this⟩
    · exact same
  · exact leaves_map _ fun _ => same
theorem booking_spent {w : (Q ⊕ Bytes) ⊕ Table F.R → ℕ} (wh : ∀ z, w (.inl (.inr z)) = 0) (x s) :
    (booking N key C C' x s : Frame.Code F Q A _).Spent w 0 := by
  refine Spend.serve (w := fun _ => 0) ?_ (Spend.none _ (fun _ => rfl) 0) _
  rintro (z | z) W
  exacts [Spend.map (Spend.call (wh z).le), Spend.ite (Spend.sample _ _) trivial]
theorem covers_spent {w : Q ⊕ Table F.R → ℕ} (wt : ∀ z, w (.inr (.hash z)) = 0) (m : Mine F.R) (j chals l) :
    (m.covers j chals l : With F.R Q A _).Spent w 0 := by
  cases l <;> first | trivial | skip
  exact Spend.zero (Spend.each (a := 0) fun _ => Spend.ite (Spend.map (Spend.call (wt _).le)) trivial) fun _ =>
    Spend.zero (Spend.each (a := 0) fun _ => Spend.ite (Spend.call (wt _).le) trivial) fun _ => trivial
theorem last_spent {w : (Q ⊕ Bytes) ⊕ Table F.R → ℕ} (wh : ∀ z, w (.inl (.inr z)) = 0) (m B) : (last key m B : Frame.Code F Q A _).Spent w 0 := by
  have : (accepts (hashed : Bytes → Frame.Code F Q A Out) 55 key.pub.pk m.1 m.2).Calls (fun c => decide (w c ≠ 0)) (4 * 0) :=
    Calls.accepts (fun z => Calls.call_zero (by simp [wh]) 0) ..
  have zero {δ : Type} {x : Frame.Code F Q A δ} (h : x.Calls (fun c => decide (w c ≠ 0)) 0) : x.Spent w 0 := by
    induction x with
    | ret a => trivial
    | draw l k ih => exact fun b => ih b (h b)
    | ask c k ih =>
      have e : w c = 0 := by simpa using h.1
      exact ⟨e.le, fun r => by simpa [e] using ih r (by simpa [e] using h.2 r)⟩
  exact Spend.zero (zero this) fun _ => trivial

end MoulinTables.Run.Keyed
