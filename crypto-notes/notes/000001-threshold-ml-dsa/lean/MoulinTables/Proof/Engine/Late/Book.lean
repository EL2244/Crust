import MoulinTables.Proof.Engine.Late.Sends

/-! # A late call of the book reads neither the made items nor the vault, but for the shifts, and keeps lists and marks -/
noncomputable section
namespace MoulinTables.Run.Late
open Common Common.KeyOnly Finset Function Classical SeedEngine Wire Wire.Ends Frame Over Book
open MoulinCores (Chal)
variable {p : Profile} {α β : Type}

def Fine : Bytes ⊕ Ask p → Prop | .inr y => Stays y → ∃ κ l i, y = .plus κ l i | _ => True
/-- The code calls the hash, `H₊` and the steps that messages replace. -/
def Lite : Code p α → Prop
  | .ret _ => True
  | .draw _ k => ∀ b, Lite (k b)
  | .ask z k => Fine z ∧ ∀ r, Lite (k r)
theorem Lite.bind {c : Code p α} {f : α → Code p β} (h : Lite c) (h' : ∀ a, Lite (f a)) : Lite (c >>= f) := by
  induction c with
  | ret a => exact h' a
  | draw _ k ih => exact fun b => ih b (h b)
  | ask z k ih => exact ⟨h.1, fun r => ih r (h.2 r)⟩
theorem Lite.map {c : Code p α} (f : α → β) (h : Lite c) : Lite (f <$> c) := by rw [map_eq_pure_bind]; exact h.bind fun _ => trivial
theorem lite_mapM {f : α → Code p β} (h : ∀ a, Lite (f a)) (l : List α) : Lite (l.mapM f) := by
  induction l with
  | nil => trivial
  | cons a l ih => rw [List.mapM_cons]; exact (h a).bind fun _ => ih.bind fun _ => trivial
theorem lite_each {n : ℕ} {f : Fin n → Code p β} (h : ∀ a, Lite (f a)) : Lite (each n f) := by
  induction n with
  | zero => trivial
  | succ n ih => rw [each]; exact (h _).bind fun _ => (ih fun i => h i.succ).bind fun _ => trivial
theorem lite_hash (z : Bytes) : Lite (MoulinTables.hash (p := p) z) := ⟨trivial, fun _ => trivial⟩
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
    | step j n toss reply more =>
      simp only [Book.act]
      cases B.lists j n with
      | none => trivial
      | some o =>
        rw [Option.elim]
        refine iteInduction (motive := Lite) (fun _ => (lite_mapM (lite_pick _ _ _) _).bind fun picks => ?_) fun _ => trivial
        refine iteInduction (motive := Lite) (fun _ => trivial) fun _ => ?_
        generalize Book.records _ n = r
        cases r with
        | none => trivial
        | some r =>
          exact iteInduction (motive := Lite) (fun _ => (lite_mapM (fun x : Position × Chal => lite_vault (z := .mask x.1.attempt x.1.kit x.2) rfl) _).bind fun _ => trivial) fun _ => trivial
    | take | reclaim | close | spend | restart => trivial
    | _ => exact (h.elim id fun ⟨_, _, _, e⟩ => nomatch e).elim
theorem lite_law (g : Bytes → Out) (key : Key) {c : Code p α} (h : Lite c) (U V : Vault p) (e : V.shifts = U.shifts) :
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
      simp only [Book.act, apply_ite (Functor.map (fun r : Option (Option Toss) × Book p => (r.1, remade M r.2)) : Code p _ → Code p _),
        Functor.map_map, map_pure]
      rfl
    | step j n toss reply more =>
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
        have rc (E : Book p) (f m) : ((E.setMarks j f).send j n m).records n = E.records n := rfl
        rw [rc, rc]
        show (B.records n).elim _ _ = _
        cases B.records n with
        | none => rfl
        | some r =>
          rw [Option.elim, Option.elim, apply_ite (Functor.map _)]
          refine if_ctx_congr Iff.rfl (fun _ => ?_) fun _ => rfl
          rw [_root_.map_bind]; rfl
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

/-- What a late call keeps. -/
structure Keeps (B B' : Book p) : Prop where
  (key : B'.key = B.key) (keyed : B'.keyed = B.keyed) (made : B'.made = B.made) (marks : ∀ j y, B'.mark j y ≠ none ↔ B.mark j y ≠ none)
  lists : Over.Lists B'
theorem lists_fade {B B' : Book p} (h : Over.Lists B) (m : ∀ j y, B'.mark j y ≠ none ↔ B.mark j y ≠ none)
    (l : ∀ j n o, B'.lists j n = some o → B.lists j n = some o) : Over.Lists B' := fun j n o e => by
  obtain ⟨a, b, c, d⟩ := h j n o (l j n o e)
  exact ⟨a, (m _ _).2 b, fun y hy => (m _ _).2 (c y hy), d⟩
theorem lists_send {B : Book p} (h : Over.Lists B) {j n} {o : Open p} (a : o.view.list.coin = n ∧ B.mark j (.coin n) ≠ none ∧
    (∀ y ∈ o.view.list.items, B.mark j y ≠ none) ∧ o.view.list.positions.length ≤ 16 ∧ o.chals.length ≤ o.view.list.positions.length ∧
    o.chals.length = (o.view.steps.map (·.2)).sum ∧ o.sent = done o.view) : Over.Lists (B.send j n o) := fun k m u e => by
  by_cases c : k = j ∧ m = n
  · obtain ⟨rfl, rfl⟩ := c
    obtain rfl : o = u := by simpa [Book.send] using e
    exact a
  · refine h k m u ?_
    simp only [Book.send, update_apply] at e
    grind
theorem lists_sent {B : Book p} (h : Over.Lists B) {j n f} {o : Open p} (m : ∀ k y, (B.setMarks j f).mark k y ≠ none ↔ B.mark k y ≠ none)
    (a : o.view.list.coin = n ∧ B.mark j (.coin n) ≠ none ∧
    (∀ y ∈ o.view.list.items, B.mark j y ≠ none) ∧ o.view.list.positions.length ≤ 16 ∧ o.chals.length ≤ o.view.list.positions.length ∧
    o.chals.length = (o.view.steps.map (·.2)).sum ∧ o.sent = done o.view) : Over.Lists ((B.setMarks j f).send j n o) :=
  lists_send (lists_fade h m fun _ _ _ e => e) ⟨a.1, (m _ _).2 a.2.1, fun y hy => (m _ _).2 (a.2.2.1 y hy), a.2.2.2⟩
theorem keeps_leave {B : Book p} (h : Over.Lists B) (j n keep) : Keeps B (B.leave j n keep) :=
  ⟨rfl, rfl, rfl, leave_marks B j n keep, lists_fade h (leave_marks B j n keep) fun k m o e => by
    simp only [Book.leave, Book.setMarks, update_apply] at e; grind⟩
variable {C D N}
theorem keeps_goes {g key ans} {B B' : Book p} {V V' x r} (h : Over.Lists B) (a : After x) (e : Goes g key ans C D N B V x r B' V') : Keeps B B' := by
  have listed {j l} (u : B.Lists j l) : Keeps B (B.listed j l) := by
    have m (k y) : (B.listed j l).mark k y ≠ none ↔ B.mark k y ≠ none := by
      have a := u.coin; have b := u.items y
      rw [listed_mark]
      split_ifs with w₁ w₂ w₃
      · subst w₁ w₂; simp [a]
      · subst w₁; simp [b w₃]
      · rw [w₁]
      · rfl
    exact ⟨rfl, rfl, rfl, m, lists_sent h m ⟨rfl, by simp [u.coin], fun y hy => by simp [u.items y hy], u.valid.2.2.2.1, by simp, rfl, rfl⟩⟩
  have stepped {j n o toss reply more} {chals : List Chal} (u : B.lists j n = some o) (s : Steps o reply more) (c : chals.length = more) :
      Keeps B (B.stepped j n o toss reply more chals) := by
    obtain ⟨a₁, a₂, a₃, a₄, a₅, a₆, a₇⟩ := h j n o u
    have m (k y) : (B.stepped j n o toss reply more chals).mark k y ≠ none ↔ B.mark k y ≠ none := by
      rw [stepped_mark]
      split_ifs with w
      · obtain ⟨rfl, x, hx, rfl⟩ := w
        refine iff_of_true (by simp) (a₃ _ (List.mem_flatMap.2 ⟨x, List.mem_of_mem_drop (List.mem_of_mem_take hx), by simp⟩))
      · rfl
    refine ⟨rfl, rfl, rfl, m, lists_sent h m ⟨a₁, a₂, a₃, a₄, ?_, ?_, ?_⟩⟩
    · simpa [c] using s.2.1
    · simp [c, a₆]
    · rw [done_next]; exact a₆
  have one {j y} (m) (u : B.mark j y ≠ none) : Keeps B (B.setMarks j (update (B.mark j) y (some m))) :=
    ⟨rfl, rfl, rfl, one_marks B m u, lists_fade h (one_marks B m u) fun _ _ _ e => e⟩
  cases e with
  | refused | plus => exact ⟨rfl, rfl, rfl, fun _ _ => .rfl, h⟩
  | take u => have := one .free (by rw [u]; simp); exact ⟨rfl, rfl, rfl, this.4, this.5⟩
  | list u => exact listed u
  | complete u => have := listed u; exact ⟨rfl, rfl, rfl, this.4, this.5⟩
  | shut | reclaim | close | spendIn => exact keeps_leave h _ _ _
  | step u s _ c => exact stepped u s c
  | masks u s _ c => have := stepped (toss := by assumption) u s c; exact ⟨rfl, rfl, rfl, this.4, this.5⟩
  | spend u => exact one _ u
  | @restart j =>
    have m (k y) : (B.setMarks j fun y => (B.mark j y).map fun _ => .spent).mark k y ≠ none ↔ B.mark k y ≠ none := by
      simp only [Book.setMarks, update_apply]; split_ifs with w <;> simp [*]
    exact ⟨rfl, rfl, rfl, m, lists_fade h m fun k n o e => by simp only [update_apply] at e; split_ifs at e; exact e⟩
  | _ => exact (a.elim id fun ⟨_, _, _, e⟩ => nomatch e).elim

end MoulinTables.Run.Late
