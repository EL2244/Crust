import MoulinTables.Statement.Two.Wire.Translator
import MoulinTables.Proof.Two.Calls

/-! # The calls of the translator in two rounds -/
noncomputable section
namespace MoulinTables.Two.Wire
open Common Common.KeyOnly Function Classical
open Finset (univ)
open MoulinCores (Costs costs_iff)
variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (Q : ℕ)

namespace Calls
/-- Lists at parties have at most 16 positions, and no more were asked for. -/
def Brief (B : Book p) : Prop := B.Short ∧ ∀ j n o, B.lists j n = some o → o.view.steps.sum = o.sent ∧ o.sent ≤ o.view.list.positions.length
theorem leaves_via {X X' : Type} {Y : X → Type} {Y' : X' → Type} {P : α → Prop} (g : (x : X) → Prog X' Y' (Y x)) {d : Prog X Y α}
    (h : Leaves P d) : Leaves P (d.via g) := by
  induction d with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Counted.after _ fun r => ih r (h r)
theorem leaves_bind {X β : Type} {Y : X → Type} {P : α → Prop} {P' : β → Prop} {d : Prog X Y α} {f : α → Prog X Y β} (h : Leaves P d)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (d >>= f) := by
  induction d with
  | ret a => exact hf a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
theorem leaves_and {X : Type} {Y : X → Type} {P P' : α → Prop} {d : Prog X Y α} (h : Leaves P d) (h' : Leaves P' d) :
    Leaves (fun a => P a ∧ P' a) d := by
  induction d with
  | ret a => exact ⟨h, h'⟩
  | draw q k ih => exact fun b => ih b (h b) (h' b)
  | ask x k ih => exact fun r => ih r (h r) (h' r)
theorem costs_foldlM {X β : Type} {Y : X → Type} {c : X → ℕ} {f : β → α → Prog X Y β} {a : ℕ} (hf : ∀ b x, Costs c (f b x) a) (l : List α) (b : β) :
    Costs c (l.foldlM f b) (l.length * a) := by
  induction l generalizing b with
  | nil => trivial
  | cons x l ih => rw [List.foldlM_cons]; exact (hf b x).bind ih (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem costs_aside {X : Type} {Y : X → Type} {c : X → ℕ} {d : With R X Y α} {n}
    (h : Costs (Sum.elim c fun _ => 0) d n) : Costs c (aside Table.law d) n := by
  refine Costs.map (Costs.serve ?_ h _)
  rintro (z | z) T
  · exact (Costs.call le_rfl).map
  · simp only [keeps]; split
    · trivial
    · exact (Costs.sample _ _).map

/-! ## The lists of the book -/
/-- The steps of a view sum to the positions that were sent. -/
def Summed (B : Book p) : Prop := ∀ j n o, B.lists j n = some o → o.view.steps.sum = o.sent ∧ o.sent ≤ o.view.list.positions.length
theorem Summed.leave {B : Book p} (h : Summed B) (j n keep) : Summed (B.leave j n keep) := fun l m o e => by
  simp only [Book.leave, Book.setMarks, update_apply] at e
  split_ifs at e with a
  · subst a; rw [update_apply] at e; split_ifs at e; exact h _ _ _ e
  · exact h _ _ _ e
theorem Summed.send {B : Book p} (h : Summed B) (j n) {o : Open p} (ho : o.view.steps.sum = o.sent ∧ o.sent ≤ o.view.list.positions.length) :
    Summed (B.send j n o) := fun l m o' e => by
  simp only [Book.send, update_apply] at e
  split_ifs at e with a
  · subst a; rw [update_apply] at e; split_ifs at e
    · exact Option.some.inj e ▸ ho
    · exact h _ _ _ e
  · exact h _ _ _ e
theorem counted_act {B : Book p} (h : Summed B) (k : Public) (x : Call p) : Leaves (Summed ·.2) (B.act C C' Q k x) := by
  cases x with
  | key => exact h
  | attempt | coin =>
    simp only [Book.act]
    split
    exacts [h, Counted.mapped _ fun _ => h]
  | commit =>
    simp only [Book.act]
    split
    exacts [Counted.mapped _ fun _ => h, h]
  | plus => exact Counted.mapped _ fun _ => h
  | hold | take =>
    show Summed _
    split <;> exact h
  | list i l =>
    simp only [Book.act]
    have h' (f) : Summed ((B.setMarks i f).send i l.coin { view := { list := l } }) :=
      Summed.send (B := B.setMarks i f) h _ _ ⟨rfl, Nat.zero_le _⟩
    split
    · split
      exacts [Counted.mapped _ fun _ => h' _, h' _]
    · exact h
  | step i m toss more =>
    simp only [Book.act]
    cases e : B.lists i m with
    | none => exact h
    | some o =>
      have s := h _ _ _ e
      simp only [Option.elim]
      split
      · rename_i g
        refine Counted.after _ fun picks => ?_
        split
        · exact h.leave _ _ _
        · generalize (if o.view.steps = [] then toss else o.view.toss) = κ
          have h' : Summed (B.send i m ⟨⟨o.view.list, κ, o.view.steps ++ [more]⟩, o.sent + more⟩) := h.send _ _ ⟨by simp [s.1], g.1⟩
          show Summed _
          dsimp only
          split
          · dsimp only; split <;> exact h'
          · exact h'
      · exact h
  | ask m =>
    simp only [Book.act]
    cases B.records m with
    | none => exact h
    | some r =>
      simp only [Option.elim]
      split
      · split
        exacts [h, Counted.mapped _ fun _ => h]
      · exact h
  | reclaim =>
    show Summed _
    split
    · split
      exacts [h.leave _ _ _, h]
    · exact h
  | close => exact h.leave _ _ _
  | spend =>
    show Summed _
    split
    exacts [h.leave _ _ _, h, h]
  | restart i =>
    refine fun l m o e => ?_
    simp only [update_apply] at e
    split_ifs at e
    exact h _ _ _ e
theorem costs_step {c : Bytes ⊕ Ask p → ℕ} {j u : ℕ} (hash : ∀ x, c (.inl x) ≤ j) (one : ∀ x, c (.inr x) ≤ u) {B : Book p} (h : Brief B) (x : Call p) :
    Costs c (Book.step C C' Q x B) (16 * (34 * j + u)) ∧ Leaves (Brief ·.2) (Book.step C C' Q x B) := by
  simp only [Book.step]
  split
  · have a := costs_act C C' Q hash (fun _ _ _ => one _) le_rfl (fun x _ => (one x).trans (by omega)) h.1 ‹_› x
    exact ⟨a.1, leaves_and a.2 (counted_act C C' Q h.2 _ x)⟩
  · split
    · split
      · exact ⟨trivial, h⟩
      · exact ⟨(Costs.call ((one _).trans (by omega))).map, Counted.mapped _ fun _ => h⟩
    · exact ⟨trivial, h⟩

/-! ## Code that calls its own oracles alone -/
section Own
variable {X : Type} {Y : X → Type} {c : X → ℕ}
theorem each0 {n : ℕ} {c : X → ℕ} {f : Fin n → Prog X Y α} (h : ∀ i, Costs c (f i) 0) : Costs c (each n f) 0 := (Counted.each h).le (by simp)
theorem bind0 {β : Type} {c : X → ℕ} {d : Prog X Y α} {f : α → Prog X Y β} (h : Costs c d 0) (hf : ∀ a, Costs c (f a) 0) : Costs c (d >>= f) 0 :=
  h.bind hf le_rfl
theorem costs_look (z : Table R) : Costs (Sum.elim c fun _ => 0) (look (A := Y) z) 0 := Costs.call le_rfl
theorem costs_all {ι β : Type} [Fintype ι] {f : ι → With R X Y β} (h : ∀ i, Costs (Sum.elim c fun _ => 0) (f i) 0) :
    Costs (Sum.elim c fun _ => 0) (all f) 0 := (each0 fun _ => h _).map
theorem costs_hidden (a : Name) : Costs (Sum.elim c fun _ => 0) (hidden (R := R) (A := Y) a) 0 :=
  bind0 (costs_look _) fun _ => bind0 (costs_look _) fun _ => by trivial
theorem costs_secrets (l : Label p) : Costs (Sum.elim c fun _ => 0) (secretsOf (R := R) (A := Y) l) 0 := by
  cases l with
  | commit a => exact (costs_hidden a).map
  | list l => trivial
  | step v => exact bind0 (costs_look _) fun _ => bind0 (each0 fun _ => costs_hidden _) fun _ => by trivial
theorem costs_bare (σ : Setting R) (o s j l) : Costs (Sum.elim c fun _ => 0) (bare (A := Y) C C' σ o s j l) 0 := by
  cases l with
  | commit a =>
    exact Costs.ite (Costs.map (bind0 (costs_all fun _ => (costs_look _).map) fun _ => bind0 (costs_all fun _ => (costs_look _).map) fun _ =>
      bind0 (costs_all fun _ => (costs_look _).map) fun _ => by trivial)) trivial
  | list l => trivial
  | step v => exact Costs.map (each0 fun _ => Costs.ite (costs_look _).map trivial)
theorem costs_streams (σ : Setting R) (s j l) : Costs (Sum.elim c fun _ => 0) (streams (A := Y) C C' σ s j l) 0 := by
  cases l with
  | commit a => exact Costs.ite (Costs.map (costs_all fun _ => costs_look _)) trivial
  | list l => trivial
  | step v => exact Costs.map (each0 fun _ => Costs.ite (costs_look _) trivial)
theorem costs_cover (σ : Setting R) (s j z l m) : Costs (Sum.elim c fun _ => 0) (cover (A := Y) C C' σ s j z l m) 0 := by
  cases l with
  | commit a =>
    refine bind0 (costs_look _) fun _ => bind0 (Costs.ite ?_ (costs_streams C C' σ s j _)) fun _ => bind0 (Costs.ite (costs_look _).map ?_) fun _ => ?_ <;>
      trivial
  | list l => trivial
  | step v => exact (costs_streams C C' σ s j _).map
theorem costs_fake (σ : Setting R) (M j l) : Costs (Sum.elim c fun _ => 0) (fake (A := Y) C C' σ M j l) 0 := by
  refine bind0 (costs_secrets l) fun s => bind0 (Costs.sample _ 0) fun u => bind0 (Costs.sample _ 0) fun w => ?_
  have tail {β : Type} (z m) (f : _ → β) : Costs (Sum.elim c fun _ => 0) (cover (A := Y) C C' σ s j z l m >>= fun b => pure (f b)) 0 :=
    bind0 (costs_cover C C' σ s j z l m) fun _ => by trivial
  exact Costs.ite (bind0 (costs_bare C C' ..) fun _ => tail ..) (tail ..)
theorem costs_unlock (σ : Setting R) (v i x z M) : Costs (Sum.elim c fun _ => 0) (unlock (A := Y) C C' σ v i x z M) 0 :=
  bind0 (costs_secrets _) fun _ => bind0 (costs_all fun _ => costs_look _) fun _ => bind0 (costs_all fun _ => costs_look _) fun _ => by trivial
theorem costs_unlockAll (σ : Setting R) (M l) : Costs (Sum.elim c fun _ => 0) (unlockAll (A := Y) C C' σ M l) 0 := by
  cases l with
  | step v =>
    refine (costs_foldlM (a := 0) (fun M i => ?_) _ _).le (by simp)
    cases M.answers v i with
    | none => trivial
    | some z => exact costs_unlock C C' ..
  | _ => trivial
end Own

variable {c : Bytes ⊕ Call p → ℕ} {u w : ℕ} (hu : ∀ z, c (.inl z) ≤ u) (hw : ∀ x, c (.inr x) ≤ w)
include hu hw
theorem costs_copy (k : Option Public) {d : Code p α} {n} (h : Costs (Sum.elim (fun _ => u) fun _ => w) d n) :
    Costs (Sum.elim c fun _ => 0) (copy (R := R) k d) n := by
  refine Costs.via ?_ h
  rintro (z | z)
  · exact Costs.call (hu z)
  · cases z <;> first | trivial | exact Costs.call (hw _)
theorem costs_book (k : Option Public) (F : Finset p.Party) (x) {B : Book p} (h : Brief B) :
    Costs (Sum.elim c fun _ => 0) (copy (R := R) k (Book.step C F Q x B)) (16 * (34 * u + w)) ∧
      Leaves (Brief ·.2) (copy (R := R) k (Book.step C F Q x B)) :=
  have a := costs_step C F Q (c := Sum.elim (fun _ => u) fun _ => w) (fun _ => le_rfl) (fun _ => le_rfl) h x
  ⟨costs_copy hu hw k a.1, leaves_via _ a.2⟩
theorem costs_picks (W : Desk R) (l : Label p) (h : ∀ v, l = .step v → v.steps.sum ≤ 16) :
    Costs (Sum.elim c fun _ => 0) (copy (R := R) none (W.picks l)) (16 * (34 * u + w)) := by
  refine costs_copy hu hw none ?_
  cases l with
  | step v =>
    simp only [Desk.picks]
    cases W.book.key with
    | none => trivial
    | some k =>
      refine (Counted.mapM (fun _ => (costs_pick (c := Sum.elim (fun _ => u) fun _ => w) (fun _ => le_rfl) (fun _ _ _ => le_rfl) ..).map) _).le ?_
      rw [List.length_range]; exact Nat.mul_le_mul_right _ (h v rfl)
  | _ => trivial
attribute [local irreducible] fake unlockAll in
/-- A move costs one call of the game, a copy of the book, the picks and 16 more calls of the game. -/
theorem costs_relay (x : Move R) (hx : ∀ z, x ≠ .hash z) (s : Desk R × Notes R) (h : Brief s.1.book) :
    Costs (Sum.elim c fun _ => 0) (relay C C' Q x s) (1088 * u + 49 * w) ∧ Leaves (Brief ·.2.1.book) (relay C C' Q x s) := by
  obtain ⟨W, M⟩ := s
  replace h : Brief W.book := h
  have ps (x) : Costs (Sum.elim c fun _ => 0) (pass (R := R) (.inr x)) w := Costs.call (hw x)
  have cp (k F x) := costs_book (R := R) C Q hu hw k F x h
  cases x with
  | hash z => exact (hx z rfl).elim
  | commit j a =>
    simp only [relay]
    split
    · refine ⟨Costs.bind (a := w) (b := 16 * (34 * u + w)) (ps _) (fun e => Costs.bind (b := 0) (cp none C' (.commit a _)).1 (fun o => ?_) le_rfl)
        (by omega), Counted.after _ fun e => leaves_bind (P := fun x => Brief x.2) (cp none C' (.commit a _)).2 fun o ho => ?_⟩
      · refine Costs.ite (Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun _ => ?_) le_rfl) ?_ <;> trivial
      · split
        · exact Counted.after _ fun _ => ho
        · exact h
    · exact ⟨trivial, h⟩
  | «show» j n i k =>
    simp only [relay]
    cases W.sentAt j n i with
    | none => exact ⟨trivial, h⟩
    | some κ =>
      refine ⟨Costs.bind (a := 0) (b := 1088 * u + 49 * w) (costs_hidden _) (fun _ => Costs.ite (Costs.bind (a := w) (b := 16 * (34 * u + w)) (ps _)
        (fun _ => (cp none univ (.reclaim j n i)).1.map) (by omega)) ?_) (by omega), Counted.after _ fun _ => ?_⟩
      · trivial
      · split
        · exact Counted.after _ fun _ => leaves_bind (P := fun x => Brief x.2) (f := fun r => pure _) (cp none univ (.reclaim j n i)).2
            fun o ho => show Brief o.2 from ho
        · exact h
  | call x named =>
    simp only [relay]
    split
    · have short (B : Book p) (hB : Brief B) (r : x.Reply) (j l) (e : (W.note named B x r).2 = some (j, l)) (v) (hv : l = .step v) :
          v.steps.sum ≤ 16 := by
        subst hv
        cases x with
        | step i n toss more =>
          cases r with
          | none => cases e
          | some r =>
            simp only [Desk.note, Option.map_eq_some_iff, Prod.mk.injEq, Label.step.injEq] at e
            obtain ⟨o, ho, -, rfl⟩ := e
            have := hB.2 _ _ _ ho; have := hB.1 _ _ _ ho; omega
        | list i l => cases r <;> simp [Desk.note] at e
        | _ => simp [Desk.note] at e
      have kept (B : Book p) (hB : Brief B) (r : x.Reply) : Brief (W.note named B x r).1.book := by
        cases x <;> first | exact hB | (cases r <;> exact hB)
      refine ⟨Costs.bind (a := w) (b := 16 * (34 * u + w) + (16 * (34 * u + w) + 16 * w)) (ps _) (fun e => Counted.bind (P := fun x => Brief x.2)
        (b := 16 * (34 * u + w) + 16 * w) (cp _ C' x).1 (cp _ C' x).2 (fun o ho => ?_) le_rfl)
        (by omega), Counted.after _ fun e => leaves_bind (P := fun x => Brief x.2) (cp _ C' x).2 fun o ho => ?_⟩
      · split
        · next j l hs =>
          refine Costs.bind (b := 16 * w) (costs_picks hu hw _ l (short _ ho _ j l hs)) (fun chals => ?_) le_rfl
          cases l with
          | step v =>
            refine Costs.bind (a := 16 * w) (b := 0) ((costs_foldlM (a := w) (fun M i => Costs.ite (ps _).map ?_) _ _).le (by simp))
              (fun _ => bind0 (costs_fake C C' ..) fun _ => bind0 (costs_unlockAll C C' _ _ (.step v)) fun _ => ?_) le_rfl <;> trivial
          | commit a =>
            refine Costs.le (a := 0) (bind0 (Costs.pure _ 0) fun _ => bind0 (costs_fake C C' ..) fun _ =>
              bind0 (costs_unlockAll C C' _ _ (.commit a)) fun _ => ?_) (Nat.zero_le _)
            trivial
          | list l =>
            refine Costs.le (a := 0) (bind0 (Costs.pure _ 0) fun _ => bind0 (costs_fake C C' ..) fun _ =>
              bind0 (costs_unlockAll C C' _ _ (.list l)) fun _ => ?_) (Nat.zero_le _)
            trivial
        · trivial
      · split
        · next j l _ =>
          refine Counted.after _ fun _ => ?_
          cases l <;> exact Counted.after _ fun _ => Counted.after _ fun _ => Counted.after _ fun _ => kept _ ho _
        · exact kept _ ho _
    · exact ⟨trivial, h⟩
theorem costs_translate {c' : Bytes ⊕ Move R → ℕ} (h₁ : ∀ z, u ≤ c' (.inl z)) (h₂ : ∀ x, (∀ z, x ≠ .hash z) → 1088 * u + 49 * w ≤ c' (.inr x))
    {A : Player R α} {n} (hA : Costs c' A n) : Costs c (translate C C' Q A) n := by
  refine Costs.map (costs_aside (Counted.serve (I := fun s : Desk R × Notes R => Brief s.1.book) ?_ hA _ ⟨nofun, nofun⟩))
  rintro (z | x) s h
  · exact ⟨Costs.map (Costs.call ((hu z).trans (h₁ z))), Counted.mapped _ fun _ => h⟩
  · by_cases hx : ∀ z, x ≠ .hash z
    · exact ⟨(costs_relay C C' Q hu hw x hx s h).1.le (h₂ x hx), (costs_relay C C' Q hu hw x hx s h).2⟩
    · obtain ⟨z, rfl⟩ : ∃ z, x = .hash z := by simpa using hx
      refine ⟨Costs.map ?_, Counted.mapped _ fun _ => h⟩
      cases s.2.set z with
      | none => exact (costs_look _).le (Nat.zero_le _)
      | some v => trivial
end Calls

theorem translatorCalls : TranslatorCalls := fun _ _ C C' Q _ A h h' m hA => by
  refine ⟨costs_iff.1 (Calls.costs_translate C C' Q (u := 1) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_
      ((costs_iff.2 hA.1).add ((costs_iff.2 hA.2.2).times 1088))),
    costs_iff.1 (Calls.costs_translate C C' Q (u := 0) (w := 1) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ ((costs_iff.2 hA.2.2).times 49))⟩
  · intros; simp
  · intro x hx; cases x <;> first | exact (hx _ rfl).elim | simp
  · intros; simp
  · intro x hx; cases x <;> first | exact (hx _ rfl).elim | simp

end MoulinTables.Two.Wire
