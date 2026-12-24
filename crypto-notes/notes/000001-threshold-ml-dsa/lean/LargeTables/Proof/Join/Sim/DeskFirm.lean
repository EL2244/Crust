import LargeTables.Proof.Join.Sim.DeskBook

/-! # What the steps of the book leave in place -/
noncomputable section
namespace LargeTables.Run.Sim
open Common Common.KeyOnly Finset Function Classical Over
open LargeTables.Wire (still)
open MoulinTables (Name Item)

section Tools
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type}
theorem leaves_bind {P : α → Prop} {P' : β → Prop} {x : Prog Q R α} {f : α → Prog Q R β} (h : Leaves P x) (h' : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (x >>= f) := by
  induction x with
  | ret a => exact h' a h
  | draw l k ih => exact fun b => ih b (h b)
  | ask z k ih => exact fun b => ih b (h b)
theorem leaves_map {P : β → Prop} {x : Prog Q R α} {f : α → β} (h : Leaves (fun a => P (f a)) x) : Leaves P (f <$> x) := by
  rw [map_eq_pure_bind]; exact leaves_bind h fun _ e => e
theorem leaves_all {P : α → Prop} (x : Prog Q R α) (h : ∀ a, P a) : Leaves P x := by
  induction x with
  | ret a => exact h a
  | draw l k ih => exact ih
  | ask z k ih => exact ih
theorem leaves_serve {P : α → Prop} {x : Prog Q R α} (h : Leaves P x) (k : (z : Q) → σ → Prog Q' R' (R z × σ)) (s : σ) :
    Leaves (fun r => P r.1) (x.serve k s) := by
  induction x generalizing s with
  | ret a => exact h
  | draw l f ih => exact fun b => ih b (h b) s
  | ask z f ih => exact leaves_bind (leaves_all (P := fun _ => True) _ fun _ => trivial) fun r _ => ih r.1 (h r.1) r.2
theorem bind_leaves {P : α → Prop} {x : Prog Q R α} {f g : α → Prog Q R β} (h : Leaves P x) (e : ∀ a, P a → f a = g a) : x >>= f = x >>= g := by
  induction x with
  | ret a => exact e a h
  | draw l k ih => exact congrArg (Prog.draw l) (funext fun b => ih b (h b))
  | ask z k ih => exact congrArg (Prog.ask z) (funext fun b => ih b (h b))
theorem leaves_after {P : β → Prop} (x : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (x >>= f) :=
  leaves_bind (leaves_all (P := fun _ => True) x fun _ => trivial) fun a _ => h a
end Tools
variable {p : Profile} (C : Finset p.Party) (Q : ℕ)

structure Firm (B B' : Book p) : Prop where
  key : B'.key = B.key
  made : B'.made = B.made
  mark : ∀ j y, B'.mark j y = none ↔ B.mark j y = none
  listed : Listed B'
namespace Firm
variable {B B' B'' : Book p}
theorem refl (h : Listed B) : Firm B B := ⟨rfl, rfl, fun _ _ => .rfl, h⟩
theorem trans (a : Firm B B') (b : Firm B' B'') : Firm B B'' := ⟨b.key.trans a.key, b.made.trans a.made, fun j y => (b.mark j y).trans (a.mark j y), b.listed⟩
/-- New marks and lists of one party. -/
theorem one (h : Listed B) (j : p.Party) (k : B'.key = B.key) (m : B'.made = B.made) {f g} (e : B'.mark = update B.mark j f) (e' : B'.lists = update B.lists j g)
    (hf : ∀ y, f y = none ↔ B.mark j y = none) (hg : ∀ n o, g n = some o → o.view.list.positions ≠ [] ∧ ∀ y ∈ o.view.list.all, B.mark j y ≠ none) : Firm B B' := by
  have mk : ∀ i y, B'.mark i y = none ↔ B.mark i y = none := fun i y => by
    rw [e]; by_cases hi : i = j
    · subst hi; rw [update_self]; exact hf y
    · rw [update_of_ne hi]
  refine ⟨k, m, mk, fun i n o ho => ?_⟩
  simp only [ne_eq, mk]
  rw [e'] at ho; by_cases hi : i = j
  · subst hi; rw [update_self] at ho; exact hg n o ho
  · rw [update_of_ne hi] at ho; exact h i n o ho
theorem leave (h : Listed B) (j n keep) : Firm B (B.leave j n keep) := one h j rfl rfl rfl rfl
  (fun y => by split_ifs with e <;> simp [*]) fun n' o ho => by
    by_cases hn : n' = n
    · subst hn; simp at ho
    · rw [update_of_ne hn] at ho; exact h j n' o ho
theorem send (h : Listed B) (j n) {o : Open p} (ho : o.view.list.positions ≠ [] ∧ ∀ y ∈ o.view.list.all, B.mark j y ≠ none) : Firm B (B.send j n o) :=
  one h j rfl rfl (update_eq_self ..).symm rfl (fun _ => .rfl) fun n' o' ho' => by
    by_cases hn : n' = n
    · subst hn; rw [update_self] at ho'; cases ho'; exact ho
    · rw [update_of_ne hn] at ho'; exact h j n' o' ho'
theorem marks (h : Listed B) (j) {f} (hf : ∀ y, f y = none ↔ B.mark j y = none) : Firm B (B.setMarks j f) :=
  one h j rfl rfl rfl (update_eq_self ..).symm hf (h j)
theorem of_eq (a : Firm B B') (k : B''.key = B'.key) (m : B''.made = B'.made) (e : B''.mark = B'.mark) (e' : B''.lists = B'.lists) : Firm B B'' :=
  ⟨k.trans a.key, m.trans a.made, fun j y => e ▸ a.mark j y, fun j n o ho => e ▸ a.listed j n o (e' ▸ ho)⟩
end Firm

theorem next_some {B : Book p} {j n D c o} (h : B.next j n D c = some o) :
    ∃ o₀, B.lists j n = some o₀ ∧ o.view.list = o₀.view.list ∧ o.view.sent ≤ o.view.list.positions.length := by
  obtain ⟨o₀, h₀, e⟩ := Option.bind_eq_some_iff.1 h
  dsimp only at e
  obtain ⟨hc, e⟩ := Option.ite_none_right_eq_some.1 e
  cases e
  exact ⟨o₀, h₀, rfl, by simpa [View.sent] using hc.2.2.2⟩

theorem firm_act {B : Book p} (h : Listed B) (k : Public) {x : Call p} (hx : Late x) : Leaves (fun r => Firm B r.2) (B.act C Q k x) := by
  cases x with
  | plus κ l i => exact leaves_map (leaves_all _ fun _ => .refl h)
  | list j l =>
    simp only [Book.act]
    split_ifs with hc hd
    all_goals first | exact .refl h | skip
    all_goals
      have a : Firm B (B.setMarks j fun y => if y ∈ l.all then some (.listed l.coin) else B.mark j y) := .marks h j fun y => by
        split_ifs with hy
        · simp [hc.2.2.2.2.2.1 y hy]
        · rfl
      have b := a.trans (Firm.send a.listed j l.coin (o := { view := { list := l } }) ⟨hc.2.2.1, fun y hy => by simp [Book.setMarks, hy]⟩)
    · exact leaves_map (leaves_all _ fun _ => b.of_eq rfl rfl rfl rfl)
    · exact b
  | number j n toss =>
    simp only [Book.act]
    rcases e : B.lists j n with _ | o
    · exact .refl h
    · simp only [Option.elim]
      have b (chals) := Firm.send h j n (o := ⟨{ list := o.view.list, toss := some toss }, chals⟩) (h j n o e)
      split_ifs
      · refine leaves_after _ fun picks => ?_
        split_ifs
        · exact .leave h ..
        · rcases (B.send j n _).records n with _ | r
          · exact b _
          · exact leaves_after _ fun _ => (b _).of_eq rfl rfl rfl rfl
        · rcases (B.send j n _).records n with _ | r <;> exact b _
      · exact .refl h
  | release j n D c =>
    simp only [Book.act]
    rcases e : B.next j n D c with _ | o
    · exact .refl h
    · obtain ⟨o₀, h₀, e₀, -⟩ := next_some e
      have b := Firm.send h j n (o := o) (e₀ ▸ h j n o₀ h₀)
      have c (B' : Book p) (b' : Firm B B') : Firm B (if p.chain then B' else B'.leave j n fun _ => False) := by
        split_ifs
        · exact b'
        · exact b'.trans (.leave b'.listed ..)
      refine c _ ?_
      rcases (B.send j n o).records n with _ | r
      · exact b
      · simp only [Option.elim]; split_ifs
        · exact b.of_eq rfl rfl rfl rfl
        · exact b
  | take j a w =>
    simp only [Book.act]
    show Firm B (ite _ _ _)
    split_ifs with hc
    · refine (Firm.marks h j (f := update (B.mark j) (.attempt a) (some .free)) fun y => ?_).of_eq rfl rfl rfl rfl
      by_cases hy : y = .attempt a
      · subst hy; simp [hc.1]
      · rw [update_of_ne hy]
    · exact .refl h
  | close j n => exact .leave h ..
  | spend j y =>
    simp only [Book.act]
    have m (a) (e : B.mark j y = some a) : Firm B (B.setMarks j (update (B.mark j) y (some .spent))) := .marks h j fun z => by
      by_cases hz : z = y
      · subst hz; simp [e]
      · rw [update_of_ne hz]
    rcases e : B.mark j y with _ | _ | _ | _ | _
    exacts [.refl h, m _ e, m _ e, .leave h .., m _ e]
  | restart j => exact Firm.one h j rfl rfl rfl rfl (fun y => by simp) fun _ _ e => by simp at e
  | _ => exact hx.elim
theorem late_ne {x : Call p} (hx : Late x) : x ≠ .key := by rintro rfl; exact hx
theorem firm_step {B : Book p} (h : Listed B) {x : Call p} (hx : Late x) : Leaves (fun r => Firm B r.2) (Book.step C Q x B) := by
  rcases e : B.key with _ | k
  · rw [step_none C Q e (late_ne hx)]; exact .refl h
  · rw [step_some C Q e]; exact firm_act C Q h k hx
theorem firm_still {B : Book p} (h : Listed B) {x : Call p} (hx : Late x) : Firm B (still C Q B x) := by
  have := firm_step C Q h hx
  rw [still]; revert this
  rcases Book.step C Q x B with _ | _ | _ <;> intro this
  exacts [this, .refl h, .refl h]
/-- A list that is sent has marked items. -/
theorem list_sent (B : Book p) (k : Public) (j l) :
    Leaves (fun r => r.1.isSome → ∀ y ∈ Listing.all l, B.mark j y ≠ none) (B.act C Q k (.list j l)) := by
  simp only [Book.act]
  split_ifs with hc hd
  · exact leaves_all _ fun _ _ y hy => by simp [hc.2.2.2.2.2.1 y hy]
  · exact fun _ y hy => by simp [hc.2.2.2.2.2.1 y hy]
  · exact fun e => by simp at e
theorem number_sent (B : Book p) (k : Public) (j n toss) :
    Leaves (fun r => ∀ o ∈ r.1, ∃ o₀, B.lists j n = some o₀ ∧ o.1.view.list = o₀.view.list) (B.act C Q k (.number j n toss)) := by
  simp only [Book.act]
  rcases e : B.lists j n with _ | o
  · exact fun _ e => by simp at e
  · simp only [Option.elim]
    split_ifs
    · refine leaves_after _ fun picks => ?_
      split_ifs
      · exact fun _ e => by simp at e
      · rcases (B.send j n _).records n with _ | r
        · rintro _ ⟨⟩; exact ⟨o, rfl, rfl⟩
        · exact leaves_after _ fun _ => by rintro _ ⟨⟩; exact ⟨o, rfl, rfl⟩
      · rcases (B.send j n _).records n with _ | r <;> (rintro _ ⟨⟩; exact ⟨o, rfl, rfl⟩)
    · exact fun _ e => by simp at e

end LargeTables.Run.Sim
