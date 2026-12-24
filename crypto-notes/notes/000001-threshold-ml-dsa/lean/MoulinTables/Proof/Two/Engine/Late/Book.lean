import MoulinTables.Proof.Two.Engine.Late.Sends

/-! # A late call of the book reads neither the made items nor the vault, but for the shifts, and keeps lists and marks -/
noncomputable section
namespace MoulinTables.Two.Run.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Wire.Ends Over Book
open MoulinCores (Chal)
variable {p : Profile} {α β : Type}

def Fine : Bytes ⊕ Ask p → Prop | .inr y => Stays y → ∃ κ l i, y = .plus κ l i | _ => True
/-- The code calls the hash, `H₊` and the steps that messages replace. -/
def Lite : Two.Code p α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Lite (k b)
  | .ask z k => Fine z ∧ ∀ r, Lite (k r)
theorem Lite.bind {c : Two.Code p α} {f : α → Two.Code p β} (h : Lite c) (h' : ∀ a, Lite (f a)) : Lite (c >>= f) := by
  induction c with
  | ret a => exact h' a
  | draw _ k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Lite.map {c : Two.Code p α} (f : α → β) (h : Lite c) : Lite (f <$> c) := by rw [map_eq_pure_bind]; exact h.bind fun _ => trivial
theorem lite_mapM {f : α → Two.Code p β} (h : ∀ a, Lite (f a)) (l : List α) : Lite (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem lite_each {n : ℕ} {f : Fin n → Two.Code p β} (h : ∀ a, Lite (f a)) : Lite (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each]; exact (h _).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem lite_hash (z : Bytes) : Lite (Two.hash (p := p) z) := ⟨trivial, fun _ => trivial⟩
theorem lite_vault {z : Ask p} (h : Stays z = false) : Lite (vault z) := ⟨fun e => (by simp [h] at e), fun _ => trivial⟩
theorem lite_pick (k : Public) (l : Listing p) (κ i) : Lite (pick k l κ i) := by
  unfold pick
  split
  · trivial
  · refine Lite.bind ⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => trivial⟩ fun y => Lite.bind ?_ fun mu => Lite.map _ (lite_each fun j => Lite.map _ ?_)
    · exact by first | exact (lite_hash _).bind fun _ => (lite_hash _).bind fun _ => trivial | exact (lite_hash _).bind fun _ => (lite_hash _).map _
    · exact by first | exact (lite_hash _).bind fun _ => (lite_hash _).bind fun _ => trivial | exact (lite_hash _).bind fun _ => (lite_hash _).map _
/-- The calls after Commit, and Reclaim. -/
def After (x : Call p) : Prop := Frame.Late x ∨ ∃ j n i, x = .reclaim j n i
variable (C D : Finset p.Party) (N : ℕ)
theorem lite_step {x : Call p} (h : After x) (B : Book p) : Lite (Book.step C D N x B) := by
  unfold Book.step
  cases B.key with
  | none => cases x <;> first | trivial | exact (h.elim id fun ⟨_, _, _, e⟩ => nomatch e).elim
  | some k =>
    cases x with
    | plus κ l i => exact Lite.map _ ⟨fun _ => ⟨_, _, _, rfl⟩, fun _ => trivial⟩
    | list j l =>
      simp only [Book.act]; split_ifs
      exacts [Lite.map _ ⟨fun e => (nomatch e), fun _ => trivial⟩, trivial, trivial]
    | step j n toss more =>
      simp only [Book.act]
      cases B.lists j n with
      | none => trivial
      | some o =>
        rw [Option.elim]
        refine iteInduction (motive := Lite) (fun _ => (lite_mapM (lite_pick _ _ _) _).bind fun picks => ?_) fun _ => trivial
        exact iteInduction (motive := Lite) (fun _ => trivial) fun _ => trivial
    | take | reclaim | close | spend | restart => trivial
    | _ => exact (h.elim id fun ⟨_, _, _, e⟩ => nomatch e).elim
theorem lite_picks {R : Rings p} (W : Desk R) (l : Label p) : Lite (W.picks l) := by
  cases l with
  | step v =>
    rw [Desk.picks]
    cases W.book.key with
    | none => trivial
    | some k => exact lite_mapM (fun i => (lite_pick ..).map _) _
  | _ => trivial
theorem lite_law (g : Bytes → Out) (key : Key) {c : Two.Code p α} (h : Lite c) (U V : Vault p) (e : V.shifts = U.shifts) :
    lawWith (Ends.beside g (half key)) c V = (lawWith (Ends.beside g (half key)) c U).map fun r => (r.1, { V with shifts := r.2.shifts }) := by
  induction c generalizing U V with
  | ret a => rw [lawWith, lawWith, PMF.pure_map, ← e]
  | draw μ k ih => simp only [lawWith, PMF.map_bind]; exact congrArg _ (funext fun b => ih b (h b) U V e)
  | ask z k ih =>
    simp only [lawWith, PMF.map_bind]
    rcases z with z | z
    · simp only [Ends.beside, PMF.pure_bind]; exact ih _ (h.2 _) U V e
    · by_cases s : Stays z
      · obtain ⟨κ, l, i, rfl⟩ := h.1 s
        simp only [Ends.beside, half, if_pos s, Vault.answer, e, Functor.map, PMF.bind_bind, comp_apply, PMF.pure_bind]
        exact congrArg _ (funext fun r => ih r.1 (h.2 _) { U with shifts := r.2 } { V with shifts := r.2 } rfl)
      · simp only [Ends.beside, half, if_neg s, PMF.pure_bind]; exact ih _ (h.2 _) U V e

/-- The book with other made items. -/
abbrev remade (M : Set Item) (B : Book p) : Book p := { B with made := M }
theorem step_made {x : Call p} (h : After x) (B : Book p) (M : Set Item) :
    Book.step C D N x (remade M B) = (fun r => (r.1, remade M r.2)) <$> Book.step C D N x B := by
  unfold Book.step
  cases hk : B.key with
  | none => cases x <;> first | (simp only [hk]; rfl) | exact (h.elim id fun ⟨_, _, _, e⟩ => nomatch e).elim
  | some k =>
    simp only [hk]
    cases x with
    | plus κ l i => simp only [Book.act, Functor.map_map, hk]
    | take j a w => simp only [Book.act, map_pure, apply_ite (remade M)]; rfl
    | list j l =>
      simp only [Book.act, apply_ite (Functor.map (fun r : Option (Option Toss) × Book p => (r.1, remade M r.2)) : Two.Code p _ → Two.Code p _),
        Functor.map_map, map_pure]
      rfl
    | step j n toss more =>
      simp only [Book.act]
      cases B.lists j n with
      | none => rfl
      | some o =>
        rw [Option.elim, Option.elim, apply_ite (Functor.map _)]
        refine if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => rfl
        rw [_root_.map_bind]
        refine bind_congr fun picks => ?_
        rw [apply_ite (Functor.map _)]
        refine if_ctx_congr Iff.rfl (fun _ => rfl) fun _ => ?_
        rw [map_pure]
        refine congrArg (fun B => pure (some (), B)) ?_
        show (B.records n).elim _ _ = remade M ((B.records n).elim _ _)
        cases B.records n with
        | none => rfl
        | some r => rw [Option.elim, Option.elim, apply_ite (remade M)]; rfl
    | reclaim j n i =>
      simp only [Book.act, map_pure]
      cases B.lists j n with
      | none => rfl
      | some o => simp only [apply_ite (remade M)]; rfl
    | close j n => rfl
    | spend j y =>
      simp only [Book.act, map_pure]
      rcases B.mark j y with _ | _ | _ | _ | _ | _ <;> rfl
    | restart j => rfl
    | _ => exact (h.elim id fun ⟨_, _, _, e⟩ => nomatch e).elim

/-- An attempt is free or listed only after the Commit of its holder. -/
def Taken (S : Set (p.Party × Name)) (B : Book p) : Prop :=
  ∀ j a, (B.mark j (.attempt a) = some .free ∨ ∃ n, B.mark j (.attempt a) = some (.listed n)) → (j, a) ∈ S
variable {R : Rings p}
/-- What a late call keeps. -/
structure Keeps (W : Desk R) (B : Book p) : Prop where
  (key : B.key = W.book.key) (keyed : B.keyed = W.book.keyed) (made : B.made = W.book.made) (marks : ∀ j y, B.mark j y ≠ none ↔ W.book.mark j y ≠ none)
  taken : Taken W.committed B
  lists : ∀ j n o, B.lists j n = some o → o.view.list.coin = n ∧ B.mark j (.coin n) ≠ none ∧
    (∀ x ∈ o.view.list.positions, (j, x.attempt) ∈ W.committed) ∧ o.view.list.positions.length ≤ 16 ∧ o.sent ≤ o.view.list.positions.length ∧
    o.sent = o.view.steps.sum
variable {W : Desk R} (h : Keeps W W.book)
include h
theorem Keeps.fade {B : Book p} (e : B.key = W.book.key ∧ B.keyed = W.book.keyed ∧ B.made = W.book.made)
    (m : ∀ j y, B.mark j y ≠ none ↔ W.book.mark j y ≠ none) (t : Taken W.committed B)
    (l : ∀ j n o, B.lists j n = some o → W.book.lists j n = some o) : Keeps W B := ⟨e.1, e.2.1, e.2.2, m, t, fun j n o e => by
  obtain ⟨a, b, c⟩ := h.lists j n o (l j n o e)
  exact ⟨a, (m _ _).2 b, c⟩⟩
omit h in
theorem Keeps.send {B : Book p} (h : Keeps W B) {j n} {o : Open p} (a : o.view.list.coin = n ∧ B.mark j (.coin n) ≠ none ∧
    (∀ x ∈ o.view.list.positions, (j, x.attempt) ∈ W.committed) ∧ o.view.list.positions.length ≤ 16 ∧ o.sent ≤ o.view.list.positions.length ∧
    o.sent = o.view.steps.sum) : Keeps W (B.send j n o) := ⟨h.key, h.keyed, h.made, h.marks, h.taken, fun k m u e => by
  by_cases c : k = j ∧ m = n
  · obtain ⟨rfl, rfl⟩ := c
    obtain rfl : o = u := by simpa [Book.send] using e
    exact a
  · refine h.lists k m u ?_
    simp only [Book.send, update_apply] at e
    grind⟩
theorem Keeps.leave (j n keep) : Keeps W (W.book.leave j n keep) :=
  h.fade ⟨rfl, rfl, rfl⟩ (leave_marks _ j n keep) (fun k a e => h.taken k a (by rw [leave_mark] at e; grind)) fun _ _ _ => leave_lists _
variable {C D N}
theorem keeps_goes {g key ans} {B : Book p} {V V' x r} (a : After x) (ad : ∀ j a w, x = .take j a w → (j, a) ∈ W.committed)
    (e : Goes g key ans C D N W.book V x r B V') : Keeps W B := by
  have listed {j l} (u : Ends.Lists W.book j l) : Keeps W (W.book.listing j l) := by
    have m (k y) : (W.book.listing j l).mark k y ≠ none ↔ W.book.mark k y ≠ none := by
      rw [listing_mark]
      split_ifs with w₁ w₂ w₃
      · subst w₁ w₂; simp [u.2.2.2.1]
      · obtain ⟨_, hx, rfl⟩ := w₃
        obtain ⟨x, hm, rfl⟩ := List.mem_map.1 hx
        subst w₁; simp [(u.2.2.2.2 x hm).1]
      · rw [w₁]
      · rfl
    have c (x) (hx : x ∈ l.positions) : (j, x.attempt) ∈ W.committed := h.taken _ _ (.inl (u.2.2.2.2 x hx).1)
    have t : Taken W.committed (W.book.listing j l) := fun k b e => by
      rw [listing_mark] at e
      split_ifs at e with w₁ w₂ w₃
      · cases w₂
      · obtain ⟨_, hx, z⟩ := w₃
        obtain ⟨x, hm, rfl⟩ := List.mem_map.1 hx
        cases z; exact w₁ ▸ c x hm
      · exact h.taken _ _ (w₁ ▸ e)
      · exact h.taken _ _ e
    exact (h.fade (B := W.book.setMarks j _) ⟨rfl, rfl, rfl⟩ m t fun _ _ _ e => e).send
      ⟨rfl, (m _ _).2 (by simp [u.2.2.2.1]), c, u.1.short, Nat.zero_le _, rfl⟩
  have stepped {j n o toss more} (u : W.book.lists j n = some o) (s : Steps o more) : Keeps W (answered W.book j n o toss more) := by
    obtain ⟨a₁, a₂, a₃, a₄, -, a₆⟩ := h.lists j n o u
    exact h.send ⟨a₁, a₂, a₃, a₄, s.1, by rw [total_next, a₆]⟩
  have one {j y} (m) (u : W.book.mark j y ≠ none) (v : ∀ a, y = .attempt a → m = .spent ∨ (j, a) ∈ W.committed) :
      Keeps W (W.book.setMarks j (update (W.book.mark j) y (some m))) :=
    h.fade ⟨rfl, rfl, rfl⟩ (one_marks _ m u) (fun k b e => by
      have := h.taken k b; have := v b
      rw [setMarks_mark] at e
      simp only [ite_apply, update_apply] at e
      grind) fun _ _ _ e => e
  cases e with
  | refused | plus => exact h
  | take u => have := one .free (by rw [u]; simp) fun _ e => .inr (by cases e; exact ad _ _ _ rfl); exact ⟨rfl, rfl, rfl, this.4, this.5, this.6⟩
  | list u => exact listed u
  | complete u => have := listed u; exact ⟨rfl, rfl, rfl, this.4, this.5, this.6⟩
  | shut | reclaim | close | spendIn => exact h.leave _ _ _
  | step u s => exact stepped u s
  | ready u s => have := stepped (toss := by assumption) u s; exact ⟨rfl, rfl, rfl, this.4, this.5, this.6⟩
  | spend u => exact one _ u fun _ _ => .inl rfl
  | @restart j =>
    refine h.fade ⟨rfl, rfl, rfl⟩ (fun k y => ?_) (fun k b e => h.taken k b ?_) fun k n o e => by simp only [update_apply] at e; split_ifs at e; exact e
    · simp only [Book.setMarks, update_apply]; split_ifs with w <;> simp [*]
    · simp only [Book.setMarks, update_apply] at e
      split_ifs at e with w
      · rcases z : W.book.mark j (.attempt b) <;> simp [z] at e
      · exact e
  | _ => exact (a.elim id fun ⟨_, _, _, e⟩ => nomatch e).elim

end MoulinTables.Two.Run.Late
