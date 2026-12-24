import RobustTables.Proof.Ahead.Bare.Defs

/-! # The caller keeps the rule of use -/
noncomputable section
namespace RobustTables.Bare
open Common Common.KeyOnly MoulinTables Function Classical
variable {p : Profile} {α β : Type}

/-! ## Rules for paths -/
theorem Ruled.bind {mid : α → Log → Prop} {post : β → Log → Prop} {c : Ops p α} {f : α → Ops p β} {d : Log} (h : Ruled mid c d)
    (h' : ∀ a d, mid a d → Ruled post (f a) d) : Ruled post (c >>= f) d := by
  induction c generalizing d with
  | ret a => exact h' a d h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Ruled.serve {Z σ : Type} {Y : Z → Type} {h : (x : Z) → σ → Ops p (Y x × σ)} {Inv : σ → Log → Prop}
    (step : ∀ x s d, Inv s d → Ruled (fun r d => Inv r.2 d) (h x s) d) (A : Prog Z Y α) {s d} (i : Inv s d) :
    Ruled (fun r d => Inv r.2 d) (A.serve h s) d := by
  induction A generalizing s d with
  | ret a => exact i
  | draw l k ih => exact fun b => ih b i
  | ask x k ih => exact (step x s d i).bind fun r d i => ih r.1 i
/-- All calls meet `P`, and all ends meet `post`. -/
def Safe (P : Bytes ⊕ Ask p → Prop) (post : α → Prop) : Code p α → Prop
  | .ret a => post a
  | .draw _ k => ∀ b, Safe P post (k b)
  | .ask x k => P x ∧ ∀ r, Safe P post (k r)
section
variable {P : Bytes ⊕ Ask p → Prop}
theorem Safe.bind {mid : α → Prop} {post : β → Prop} {c : Code p α} {f : α → Code p β} (h : Safe P mid c) (h' : ∀ a, mid a → Safe P post (f a)) :
    Safe P post (c >>= f) := by
  induction c with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask x k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Safe.pure {post : α → Prop} {a : α} (h : post a) : Safe P post (pure a : Code p α) := h
theorem Safe.vault {post : β → Prop} {x : Ask p} {f : x.Reply → β} (h : P (.inr x)) (h' : ∀ r, post (f r)) : Safe P post (f <$> vault x) := ⟨h, h'⟩
theorem Safe.ite {post : α → Prop} {c : Prop} {_ : Decidable c} {a b : Code p α} (h : c → Safe P post a) (h' : ¬ c → Safe P post b) :
    Safe P post (if c then a else b) := by split_ifs with e; exacts [h e, h' e]
theorem Safe.elim {post : α → Prop} {o : Option β} {a : Code p α} {b : β → Code p α} (h : o = none → Safe P post a)
    (h' : ∀ y, o = some y → Safe P post (b y)) : Safe P post (o.elim a b) := by cases o; exacts [h rfl, h' _ rfl]
theorem Safe.mapM {f : β → Code p α} {l : List β} (h : ∀ b ∈ l, Safe P (fun _ => True) (f b)) : Safe P (fun _ => True) (l.mapM f) := by
  induction l with
  | nil => exact trivial
  | cons b l ih =>
    rw [List.mapM_cons]
    exact (h b (by simp)).bind fun _ _ => (ih fun c hc => h c (by simp [hc])).bind fun _ _ => trivial
theorem Safe.each {n : ℕ} {f : Fin n → Code p α} (h : ∀ i, Safe P (fun _ => True) (f i)) : Safe P (fun _ => True) (each n f) := by
  induction n with
  | zero => exact trivial
  | succ n ih => exact (h 0).bind fun _ _ => (ih fun i => h i.succ).bind fun _ _ => trivial
theorem Safe.hashes (h : ∀ z, P (.inl z)) (c : Common.P α) : Safe P (fun _ => True) (c.via MoulinTables.hash) := by
  induction c with
  | ret a => trivial
  | draw l k ih => exact ih
  | ask x k ih => exact ⟨h x, ih⟩
end

/-- The call makes no nonce and no kit, and reads items of `S` alone. -/
def Quiet (S : Set Item) : Bytes ⊕ Ask p → Prop
  | .inr (.nonce ..) | .inr (.kit ..) => False
  | .inr (.commit a ..) => .attempt a ∈ S
  | .inr (.mask a κ _) | .inr (.verdict a κ ..) => .attempt a ∈ S ∧ .kit κ ∈ S
  | _ => True
/-- The log of the store beside the record of the game and the items that were made. -/
structure Fits (U : Spare) (M : Set Item) (d : Log) : Prop where
  made : ∀ y, (∀ n, y ≠ .coin n) → (y ∈ d.made ↔ y ∈ M)
  used : d.used ⊆ U.used
  shown : d.shown ⊆ U.shown
  apart : ∀ y ∈ U.used, y ∉ U.shown
theorem Safe.ruled {U : Spare} {M : Set Item} {post : α → Prop} {c : Code p α} (h : Safe (Quiet (M ∩ U.used)) post c) {d : Log} (f : Fits U M d) :
    Ruled (fun a d => post a ∧ Fits U M d) (emb c) d := by
  induction c generalizing d with
  | ret a => exact ⟨h, f⟩
  | draw l k ih => exact fun b => ih b (h b) f
  | ask x k ih =>
    have one {y : Item} (n : ∀ n, y ≠ .coin n) (m : y ∈ M ∩ U.used) : y ∈ d.made ∧ y ∉ d.shown :=
      ⟨(f.made y n).2 m.1, fun s => f.apart y m.2 (f.shown s)⟩
    suffices d.Allows (.low x) ∧ Fits U M (d.note (.low x)) from ⟨this.1, fun r => ih r (h.2 r) this.2⟩
    have q := h.1
    rcases x with z | x
    · exact ⟨trivial, f⟩
    cases x with
    | nonce | kit => exact q.elim
    | commit => exact ⟨one nofun q, f.made, Set.insert_subset q.2 f.used, f.shown, f.apart⟩
    | mask | verdict => exact ⟨⟨one nofun q.1, one nofun q.2⟩, f.made, Set.insert_subset q.2.2 (Set.insert_subset q.1.2 f.used), f.shown, f.apart⟩
    | _ => exact ⟨trivial, f⟩

/-! ## The book names items of one set alone -/
structure Within (S : Set Item) (B : Book p) : Prop where
  marks : ∀ j y, B.mark j y ≠ none → y ∈ S
  lists : ∀ j n o, B.lists j n = some o → ∀ y ∈ o.view.list.items, y ∈ S
  records : ∀ n r, B.records n = some r → ∀ y ∈ r.list.items, y ∈ S
namespace Within
variable {S S' : Set Item} {B : Book p} (h : Within S B)
include h
theorem mono (e : S ⊆ S') : Within S' B :=
  ⟨fun j y m => e (h.marks j y m), fun j n o m y hy => e (h.lists j n o m y hy), fun n r m y hy => e (h.records n r m y hy)⟩
theorem setMarks (j) {f : Item → Option Mark} (e : ∀ y, f y ≠ none → y ∈ S) : Within S (B.setMarks j f) :=
  ⟨fun l y m => by
    by_cases c : l = j
    · subst c; exact e y (by simpa [Book.setMarks] using m)
    · exact h.marks l y (by simpa [Book.setMarks, update_of_ne c] using m), h.lists, h.records⟩
theorem setLists (j n) {o : Option (Open p)} (e : ∀ u, o = some u → ∀ y ∈ u.view.list.items, y ∈ S) :
    ∀ l m u, update B.lists j (update (B.lists j) n o) l m = some u → ∀ y ∈ u.view.list.items, y ∈ S := fun l m u a => by
  by_cases c : l = j
  · subst c
    by_cases c : m = n
    · subst c; exact e u (by simpa using a)
    · exact h.lists l m u (by simpa [update_of_ne c] using a)
  · exact h.lists l m u (by simpa [update_of_ne c] using a)
theorem leave (j n keep) : Within S (B.leave j n keep) :=
  ⟨(h.setMarks j fun y m => h.marks j y fun e => by
    by_cases c : B.In j n y
    · rcases c with c | c <;> rw [e] at c <;> cases c
    · exact m (by rw [if_neg c, e])).marks, h.setLists j n nofun, h.records⟩
theorem send (j n) {o : Open p} (e : ∀ y ∈ o.view.list.items, y ∈ S) : Within S (B.send j n o) :=
  ⟨h.marks, h.setLists j n fun u a => by cases a; exact e, h.records⟩
theorem note (n) {r : Record p} (e : ∀ y ∈ r.list.items, y ∈ S) : Within S (B.note n r) :=
  ⟨h.marks, h.lists, fun m u a => by
    by_cases c : m = n
    · subst c; obtain rfl : r = u := by simpa [Book.note] using a
      exact e
    · exact h.records m u (by simpa [Book.note, update_of_ne c] using a)⟩
theorem one (j) {y : Item} (e : y ∈ S) (m) : Within S (B.setMarks j (update (B.mark j) y m)) := h.setMarks j fun z a => by
  by_cases c : z = y
  · exact c ▸ e
  · exact h.marks j z (by rwa [update_of_ne c] at a)
end Within
theorem mem_items {l : Listing p} {x : Position} (h : x ∈ l.positions) : .attempt x.attempt ∈ l.items ∧ .kit x.kit ∈ l.items :=
  ⟨List.mem_flatMap.2 ⟨x, h, by simp⟩, List.mem_flatMap.2 ⟨x, h, by simp⟩⟩
theorem safe_pick (S : Set Item) (k : Public) (l : Listing p) (toss i) : Safe (Quiet S) (fun _ => True) (pick k l toss i) := by
  have one (z) : Safe (Quiet (p := p) S) (fun _ => True) (MoulinTables.hash z) := ⟨trivial, fun _ => trivial⟩
  unfold pick
  split
  · trivial
  · refine Safe.bind (mid := fun _ => True) ⟨trivial, fun _ => trivial⟩ fun y _ => Safe.bind (mid := fun _ => True) ?_ fun mu _ =>
      Safe.bind (Safe.each fun j => Safe.bind (mid := fun _ => True) ?_ fun _ _ => trivial) fun _ _ => trivial
    · exact (one _).bind fun _ _ => (one _).bind fun _ _ => trivial
    · exact (one _).bind fun _ _ => (one _).bind fun _ _ => trivial

/-- The items that a call names for use. -/
def Names (S M : Set Item) : Call p → Prop
  | .hold _ y => y ∈ M → y ∈ S | .commit a _ => .attempt a ∈ M → .attempt a ∈ S | .nonce .. | .kit .. => False | _ => True
/-- After a call that makes no nonce and no kit. -/
def After (S : Set Item) (B B' : Book p) : Prop := Within S B' ∧ B.made ⊆ B'.made ∧ ∀ y, (∀ n, y ≠ .coin n) → y ∈ B'.made → y ∈ B.made
variable (C C' : Finset p.Party) (Q : ℕ)
theorem safe_act {S : Set Item} {B : Book p} (h : Within S B) (k : Public) (x : Call p) (n : Names S B.made x) :
    Safe (Quiet S) (fun r => After S B r.2) (B.act C C' Q k x) := by
  have same {B' : Book p} (w : Within S B') (e : B'.made = B.made := by rfl) : After S B B' := ⟨w, e ▸ fun _ a => a, fun _ _ a => e ▸ a⟩
  cases x with
  | key => exact same h
  | nonce | kit => exact n.elim
  | coin c =>
    simp only [Book.act]; split_ifs
    · exact same h
    · exact Safe.vault trivial fun _ => ⟨⟨h.marks, h.lists, h.records⟩, Set.subset_insert .., fun y a b => b.resolve_left (a c)⟩
  | commit a s =>
    simp only [Book.act]; split_ifs with e
    · exact Safe.vault (n e.1) fun _ => same ⟨h.marks, h.lists, h.records⟩
    · exact same h
  | plus => exact Safe.vault trivial fun _ => same h
  | hold j y =>
    refine Safe.pure ?_
    dsimp only; split_ifs with e
    · exact same (h.one j (n e.2.1) _)
    · exact same h
  | take j a w =>
    refine Safe.pure ?_
    dsimp only; split_ifs with e
    · have := h.one j (h.marks j (.attempt a) (by rw [e.1]; nofun)) (some .free)
      exact same ⟨this.marks, this.lists, this.records⟩
    · exact same h
  | list j l =>
    refine Safe.ite (fun e => ?_) fun _ => same h
    have i : ∀ y ∈ l.items, y ∈ S := fun y hy => h.marks j y (by rw [e.2.2.2.2.2.2.2.1 y hy]; nofun)
    have w := (h.setMarks j (f := fun y => if y = .coin l.coin then some .spent else if y ∈ l.items then some (.listed l.coin) else B.mark j y)
      fun y m => by
        split_ifs at m with a b
        exacts [h.marks j y (by rw [a, e.2.2.2.2.2.2.1]; nofun), i y b, h.marks j y m]).send j l.coin (o := { view := { list := l } }) i
    refine Safe.ite (fun _ => Safe.vault trivial fun κ => ?_) fun _ => same w
    have := w.note l.coin (r := { list := l, toss := κ }) i
    exact same ⟨this.marks, this.lists, this.records⟩
  | step j c toss reply more =>
    refine Safe.elim (fun _ => same h) fun o e => ?_
    have i := h.lists j c o e
    have new {x : Position} (m : x ∈ (o.view.list.positions.drop o.chals.length).take more) : .attempt x.attempt ∈ S ∧ .kit x.kit ∈ S :=
      (mem_items (List.mem_of_mem_drop (List.mem_of_mem_take m))).imp (i _) (i _)
    refine Safe.ite (fun _ => (Safe.mapM fun _ _ => safe_pick ..).bind fun picks _ => Safe.ite (fun _ => same (h.leave ..)) fun _ => ?_) fun _ => same h
    have w (v : Open p) (hv : v.view.list = o.view.list) := (h.setMarks j (f := fun y =>
      if ∃ x ∈ (o.view.list.positions.drop o.chals.length).take more, y = .kit x.kit then some (.masked c) else B.mark j y) fun y m => by
        split_ifs at m with a
        · obtain ⟨x, hx, rfl⟩ := a; exact (new hx).2
        · exact h.marks j y m).send j c (o := v) (hv ▸ i)
    refine Safe.elim (fun _ => same (w _ rfl)) fun r e' => Safe.ite (fun _ => ?_) fun _ => same (w _ rfl)
    refine Safe.bind (Safe.mapM fun x hx => ?_) fun D _ => same (Within.note (w _ ?_) c ?_)
    · exact ⟨new (List.of_mem_zip hx).1, fun _ => trivial⟩
    · rfl
    · exact h.records c r e'
  | ask c =>
    simp only [Book.act]
    rcases e : B.records c with _ | r
    · exact same h
    simp only [Option.elim_some]
    split
    · rename_i x y hx hy
      split_ifs
      · exact Safe.vault ((mem_items (List.mem_of_getElem? hx)).imp (h.records c r e _) (h.records c r e _)) fun _ => same (h.note c (h.records c r e))
      · exact same h
    · exact same h
  | reclaim j c i =>
    refine Safe.pure ?_
    dsimp only; split
    · split_ifs; exacts [same (h.leave ..), same h]
    · exact same h
  | close => exact same (h.leave ..)
  | spend j y =>
    refine Safe.pure ?_
    dsimp only; split
    · exact same (h.leave ..)
    · exact same (h.leave ..)
    · rename_i e; exact same (h.one j (h.marks j y (by rw [e]; nofun)) _)
    · exact same h
  | restart j =>
    have := h.setMarks j (f := fun y => (B.mark j y).map fun _ => .spent) fun y m => h.marks j y fun e => m (by rw [e]; rfl)
    refine same ⟨this.marks, fun l c o e => ?_, this.records⟩
    by_cases q : l = j
    · subst q; simp at e
    · exact h.lists l c o (by simpa [update_of_ne q] using e)
theorem safe_step {S : Set Item} {B : Book p} (h : Within S B) (x : Call p) (n : Names S B.made x) :
    Safe (Quiet S) (fun r => After S B r.2) (Book.step C C' Q x B) := by
  unfold Book.step
  split
  · exact safe_act C C' Q h _ x n
  · split
    · split_ifs
      · exact ⟨h, fun _ a => a, fun _ _ a => a⟩
      · exact Safe.vault trivial fun _ => ⟨⟨h.marks, h.lists, h.records⟩, fun _ a => a, fun _ _ a => a⟩
    · exact ⟨h, fun _ a => a, fun _ _ a => a⟩

/-! ## The caller -/
def Good (s : Kept × Book p) (d : Log) : Prop := Fits s.1.1 s.2.made d ∧ Within (s.2.made ∩ s.1.1.used) s.2
theorem Good.make {U : Spare} {said said'} {B : Book p} {d : Log} (g : Good ((U, said), B) d) (y : Item) :
    Good ((U, said'), { B with made := insert y B.made }) { d with made := insert y d.made } :=
  have w := g.2.mono (S' := insert y B.made ∩ U.used) fun _ m => ⟨.inr m.1, m.2⟩
  ⟨⟨fun z n => or_congr_right (g.1.made z n), g.1.used, g.1.shown, g.1.apart⟩, w.marks, w.lists, w.records⟩
theorem front_good (x : Bytes ⊕ Base p) (s : Kept × Book p) (d : Log) (g : Good s d) : Ruled (fun r d => Good r.2 d) (front C C' Q x s) d := by
  obtain ⟨⟨U, said⟩, B⟩ := s
  rcases x with z | x | y | n
  · exact ⟨trivial, fun _ => g⟩
  · simp only [front]; split_ifs with e
    swap
    · exact g
    have quiet (f : Fits (U.after x) B.made d) (u : U.used ⊆ (U.after x).used) (n : Names (B.made ∩ (U.after x).used) B.made x) :
        Ruled (fun r d => Good r.2 d) ((fun r => (r.1, (U.after x, recorded said x r.1), r.2)) <$> emb (Book.step C C' Q x B)) d :=
      ((safe_step C C' Q (g.2.mono (S' := B.made ∩ (U.after x).used) fun _ m => ⟨m.1, u m.2⟩) x n).ruled f).bind fun r d ⟨⟨w, a, b⟩, f⟩ =>
        show Good (_, r.2) d from ⟨⟨fun y n => (f.made y n).trans ⟨fun m => a m, b y n⟩, f.used, f.shown, f.apart⟩, w.mono fun _ m => ⟨a m.1, m.2⟩⟩
    have grow {y : Item} (e : y ∉ U.shown) : Fits { U with used := insert y U.used } B.made d :=
      ⟨g.1.made, g.1.used.trans (Set.subset_insert ..), g.1.shown, fun z m => m.elim (fun c => c ▸ e) (g.1.apart z)⟩
    cases x with
    | hold j y => exact quiet (grow e) (Set.subset_insert ..) fun m => ⟨m, .inl rfl⟩
    | commit a s => exact quiet (grow e) (Set.subset_insert ..) fun m => ⟨m, .inl rfl⟩
    | nonce a known =>
      unfold Book.step; split
      · simp only [Book.act]; split_ifs with m
        · exact g
        · exact ⟨fun c => m ((g.1.made _ fun _ e => by cases e).1 c), fun _ => g.make _⟩
      · exact g
    | kit κ known =>
      unfold Book.step; split
      · simp only [Book.act]; split_ifs with m
        · exact g
        · exact ⟨fun c => m ((g.1.made _ fun _ e => by cases e).1 c), fun _ => g.make _⟩
      · exact g
    | _ => exact quiet g.1 (fun _ m => m) trivial
  · simp only [front]; split_ifs with e
    · exact ⟨⟨(g.1.made y e.2.2).2 e.1, fun m => e.2.1 (g.1.used m)⟩, fun _ => ⟨⟨g.1.made, g.1.used, Set.insert_subset_insert g.1.shown,
        fun z m c => c.elim (fun c => e.2.1 (c ▸ m)) (g.1.apart z m)⟩, g.2⟩⟩
    · exact ⟨trivial, fun _ => g⟩
  · exact g

theorem keeps : Keeps := fun p C C' Q key A => by
  refine (Ruled.serve (front_good C C' Q) A (s := (({}, fun _ => none), {})) (d := {})
    ⟨⟨fun _ _ => Iff.rfl, fun _ m => m, fun _ m => m, fun _ m => False.elim m⟩, ?_⟩).bind fun r d g => ?_
  · exact ⟨fun _ _ m => absurd rfl m, nofun, nofun⟩
  · have := (Safe.hashes (P := Quiet (p := p) (r.2.2.made ∩ r.2.1.1.used)) (fun _ => trivial) (Firm.forged key r.2.2 r.1)).ruled g.1
    rw [← bind_pure (emb _)]
    exact this.bind fun _ _ _ => trivial

end RobustTables.Bare
