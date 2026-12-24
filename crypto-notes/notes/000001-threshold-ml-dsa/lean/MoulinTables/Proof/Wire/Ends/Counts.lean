import MoulinTables.Proof.Wire.Ends.Defs
import MoulinCores.Proof.Many

/-! # Counts of calls: the book, the caller of the board and the translator -/
noncomputable section
namespace MoulinTables.Wire.Ends
open Common Common.KeyOnly Function Classical
open Finset (univ)
open MoulinCores (Costs costs_iff)
namespace Tally
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ}
theorem after {P : β → Prop} (p : Prog Q R α) {f : α → Prog Q R β} (h : ∀ a, Leaves P (f a)) : Leaves P (p >>= f) := by
  induction p with
  | ret a => exact h a
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem mapped {P : β → Prop} (p : Prog Q R α) {f : α → β} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := after p (f := fun a => pure (f a)) h
theorem bind {P : α → Prop} {p : Prog Q R α} {f : α → Prog Q R β} {a b n : ℕ} (hp : Costs c p a) (hl : Leaves P p)
    (hf : ∀ x, P x → Costs c (f x) b) (l : a + b ≤ n) : Costs c (p >>= f) n := by
  induction p generalizing a n with
  | ret x => exact (hf x hl).le (by omega)
  | draw q k ih => exact fun x hx => ih x (hp x hx) (hl x) l
  | ask x k ih =>
    have := hp.1
    exact ⟨by omega, fun r => ih r (hp.2 r) (hl r) (by omega)⟩
/-- A host whose costs hold on states that it keeps. -/
theorem serve {I : σ → Prop} {h : (x : Q) → σ → Prog Q' R' (R x × σ)} (hh : ∀ x s, I s → Costs c' (h x s) (c x) ∧ Leaves (I ·.2) (h x s))
    {p : Prog Q R α} {n : ℕ} (hp : Costs c p n) (s : σ) (hs : I s) : Costs c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s hs
  | ask x k ih => exact bind (hh x s hs).1 (hh x s hs).2 (fun r hr => ih r.1 (hp.2 r.1) r.2 hr) (by have := hp.1; omega)
theorem mapM {f : α → Prog Q R β} {a : ℕ} (hf : ∀ x, Costs c (f x) a) (l : List α) : Costs c (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (hf x).bind (fun _ => ih.bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem each {n : ℕ} {f : Fin n → Prog Q R α} {a : ℕ} (hf : ∀ i, Costs c (f i) a) : Costs c (Common.each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (hf 0).bind (fun _ => (ih fun i => hf i.succ).bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
end Tally

variable {p : Profile} {R : Rings p} {α : Type} (C C' : Finset p.Party) (Q : ℕ)

/-- Lists at parties have at most 16 positions. -/
def Brief (B : Book p) : Prop := ∀ j n o, B.lists j n = some o → o.view.list.positions.length ≤ 16
theorem Brief.leave {B : Book p} (h : Brief B) (j n keep) : Brief (B.leave j n keep) := fun l m o e => by
  simp only [Book.leave, Book.setMarks, update_apply] at e
  split_ifs at e with a
  · subst a; rw [update_apply] at e; split_ifs at e; exact h _ _ _ e
  · exact h _ _ _ e
theorem Brief.send {B : Book p} (h : Brief B) (j n) {o : Open p} (ho : o.view.list.positions.length ≤ 16) : Brief (B.send j n o) :=
  fun l m o' e => by
    simp only [Book.send, update_apply] at e
    split_ifs at e with a
    · subst a; rw [update_apply] at e; split_ifs at e
      · exact Option.some.inj e ▸ ho
      · exact h _ _ _ e
    · exact h _ _ _ e

section Book
variable {c : Bytes ⊕ Ask p → ℕ} {j u : ℕ} (hash : ∀ x, c (.inl x) ≤ j) (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ u)
  (rest : ∀ x, (∀ κ l i, x ≠ .plus κ l i) → c (.inr x) = 0)
include hash plus
theorem costs_pick (k : Public) (l : Listing p) (toss i) : Costs c (pick k l toss i) (34 * j + u) := by
  have H (x) : Costs c (MoulinTables.hash (p := p) x) j := Costs.call (hash x)
  unfold pick
  split
  · trivial
  · refine Costs.bind (a := u) (b := 34 * j) (Costs.call (plus ..)) (fun y => ?_) (by omega)
    refine Costs.bind (a := j + j) (b := 16 * (j + j)) ((H _).bind (fun _ => (H _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl)
      (fun mu => Costs.map (Tally.each fun i => Costs.map ?_)) (by omega)
    exact (H _).bind (fun _ => (H _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
include rest
/-- A call makes up to 16 picks. -/
theorem costs_act {B : Book p} (h : Brief B) (k : Public) (x : Call p) :
    Costs c (B.act C C' Q k x) (16 * (34 * j + u)) ∧ Leaves (Brief ·.2) (B.act C C' Q k x) := by
  have v (y : Ask p) (hy) (n) : Costs c (vault y) n := Costs.call ((rest y hy).trans_le (Nat.zero_le _))
  cases x with
  | key => exact ⟨trivial, h⟩
  | nonce | kit | coin =>
    simp only [Book.act]
    split
    · exact ⟨trivial, h⟩
    · exact ⟨(v _ (fun _ _ _ e => by cases e) _).map, Tally.mapped _ fun _ => h⟩
  | commit =>
    simp only [Book.act]
    split
    · exact ⟨(v _ (fun _ _ _ e => by cases e) _).map, Tally.mapped _ fun _ => h⟩
    · exact ⟨trivial, h⟩
  | plus => exact ⟨(Costs.call ((plus ..).trans (by omega))).map, Tally.mapped _ fun _ => h⟩
  | hold | take =>
    refine ⟨trivial, ?_⟩
    show Brief _
    split <;> exact h
  | list i l =>
    simp only [Book.act]
    split
    · rename_i g
      have s : l.positions.length ≤ 16 := by simpa using g.2.2.2.2.1
      have h' (f) : Brief ((B.setMarks i f).send i l.coin { view := { list := l } }) := Brief.send (B := B.setMarks i f) h _ _ s
      split
      · exact ⟨(v _ (fun _ _ _ e => by cases e) _).map, Tally.mapped _ fun _ => h' _⟩
      · exact ⟨trivial, h' _⟩
    · exact ⟨trivial, h⟩
  | step i m toss reply more =>
    simp only [Book.act]
    cases e : B.lists i m with
    | none => exact ⟨trivial, h⟩
    | some o =>
      have s := h _ _ _ e
      have h' (f κ a b d) : Brief ((B.setMarks i f).send i m ⟨⟨o.view.list, κ, a⟩, b, d⟩) := Brief.send (B := B.setMarks i f) h _ _ s
      simp only [Option.elim]
      split
      · rename_i g
        refine ⟨Costs.bind (b := 0) (Tally.mapM (fun _ => costs_pick hash plus ..) _) (fun _ => Costs.ite trivial ?_) ?_,
          Tally.after _ fun picks => ?_⟩
        · have w (l : List (Position × MoulinCores.Chal)) : Costs c (l.mapM fun x => vault (p := p) (.mask x.1.attempt x.1.kit x.2)) 0 :=
            (Tally.mapM (a := 0) (fun x : Position × MoulinCores.Chal => v (.mask x.1.attempt x.1.kit x.2) (fun _ _ _ e => by cases e) _) l).le (by simp)
          split
          · exact Costs.ite (Costs.bind (b := 0) (w _) (fun _ => trivial) le_rfl) trivial
          · trivial
        · rw [List.length_range', add_zero]; exact Nat.mul_le_mul_right _ (by omega)
        · split
          · exact h.leave _ _ _
          · generalize (if o.view.steps = [] then toss else o.view.toss) = κ
            split
            · dsimp only
              split
              · exact Tally.after _ fun _ => h' _ _ _ _ _
              · exact h' _ _ _ _ _
            · exact h' _ _ _ _ _
      · exact ⟨trivial, h⟩
  | ask m =>
    simp only [Book.act]
    cases B.records m with
    | none => exact ⟨trivial, h⟩
    | some r =>
      simp only [Option.elim]
      split
      · split
        · exact ⟨(v _ (fun _ _ _ e => by cases e) _).map, Tally.mapped _ fun _ => h⟩
        · exact ⟨trivial, h⟩
      · exact ⟨trivial, h⟩
  | reclaim =>
    refine ⟨trivial, ?_⟩
    show Brief _
    split
    · split
      · exact h.leave _ _ _
      · exact h
    · exact h
  | close => exact ⟨trivial, h.leave _ _ _⟩
  | spend =>
    refine ⟨trivial, ?_⟩
    show Brief _
    split
    · exact h.leave _ _ _
    · exact h.leave _ _ _
    · exact h
    · exact h
  | restart i =>
    refine ⟨trivial, fun l m o e => ?_⟩
    simp only [update_apply] at e
    split_ifs at e
    exact h _ _ _ e
theorem costs_step {B : Book p} (h : Brief B) (x : Call p) :
    Costs c (Book.step C C' Q x B) (16 * (34 * j + u)) ∧ Leaves (Brief ·.2) (Book.step C C' Q x B) := by
  simp only [Book.step]
  split
  · exact costs_act C C' Q hash plus rest h ..
  · split
    · split
      · exact ⟨trivial, h⟩
      · exact ⟨(Costs.call ((rest _ fun _ _ _ e => by cases e).trans_le (Nat.zero_le _))).map, Tally.mapped _ fun _ => h⟩
    · exact ⟨trivial, h⟩
end Book

/-! ## The caller of the board -/
theorem costs_early {X : Type} {Y : X → Type} {c : X → ℕ} {g : Bytes → Prog X Y Out} (hg : ∀ z, Costs c (g z) 0) (key : Key) (d : Code p α)
    (V : Vault p) : Costs c (d.serve (early g key) V) 0 := by
  refine Costs.serve (c := fun _ => 0) ?_ (Costs.zero d 0) V
  rintro (z | z) V
  · exact (hg z).map
  · exact Costs.ite (Costs.sample _ _) trivial
theorem outer_eq (A : Player R (Bytes × Sig)) : outer C C' Q A = sample (ideal Stock.key) >>= fun key => A.serve (outerHost C C' Q key) {} >>= fun r =>
    (fun b => b ∧ r.2.desk.book.key ≠ none ∧ r.1.1 ∉ r.2.desk.book.signed) <$> (accepts call 55 key.pub.pk r.1.1 r.1.2 : P Prop).via
      fun z => post (.inl z) := by
  rw [outer]
  refine congrArg _ (funext fun key => congrArg _ (funext fun r => ?_))
  rw [via_accepts', ← bind_pure_comp]; simp only [via_call]
theorem costs_outer {c : Bytes ⊕ Post R → ℕ} {c' : Bytes ⊕ Move R → ℕ} (h₀ : ∀ z, c (.inl z) = 0) (h₁ : ∀ j l J, c (.inr (.send j l J)) = 0)
    (h₂ : ∀ z, c (.inr (.hash z)) ≤ c' (.inr (.hash z))) (h₃ : ∀ j v i k n i', c (.inr (.show j v i k)) ≤ c' (.inr (.show j n i' k)))
    {A : Player R (Bytes × Sig)} {n} (hA : Costs c' A n) : Costs c (outer C C' Q A) n := by
  have hz (z) : Costs c (post (R := R) (.inl z)) 0 := Costs.call (h₀ z).le
  have hs (j l J) : Costs c (post (R := R) (.inr (.send j l J))) 0 := Costs.call (h₁ ..).le
  rw [outer_eq]
  refine (Costs.sample _ 0).bind (fun key => Costs.bind (Costs.serve ?_ hA _)
    (fun r => (Costs.via (c := fun _ => 0) hz (Costs.zero _ 0)).map) (b := 0) le_rfl) (by omega)
  rintro (z | z | ⟨j, a⟩ | ⟨j, n, i, k⟩ | ⟨x, named⟩) s
  · exact (hz z).map.le (Nat.zero_le _)
  · exact (Costs.call (h₂ z)).map
  · refine Costs.le (a := 0) (Costs.ite ((costs_early hz key _ _).bind (b := 0) (fun o => Costs.ite ?_ trivial) le_rfl) trivial) (Nat.zero_le _)
    have tail (y : Name → p.Party → Pair) (f : _ → (Move.commit (R := R) j a).Reply × State R) :
        Costs c (post (R := R) (.inr (.send j (.commit a) (commitJob s.desk s.vault (y a) a))) >>= fun u => pure (f u)) 0 :=
      (hs ..).bind (b := 0) (fun _ => trivial) le_rfl
    exact Costs.ite (tail ..) ((Costs.sample _ 0).map.bind (b := 0) (fun _ => tail ..) le_rfl)
  · simp only [outerHost, outerMove]
    cases s.desk.kitAt j n i with
    | none => trivial
    | some κ =>
      cases s.body j n i with
      | none => trivial
      | some v => exact (Costs.call (h₃ ..)).bind (b := 0) (fun _ => Costs.ite (costs_early hz key _ _).map trivial) le_rfl
  · refine Costs.le (a := 0) (Costs.ite ((costs_early hz key _ _).bind (b := 0) (fun o => ?_) le_rfl) trivial) (Nat.zero_le _)
    dsimp only
    cases (s.desk.note named o.1.2 x o.1.1).2 with
    | none => trivial
    | some m => exact (hs ..).map
theorem partCounts : PartCounts := fun _ _ C C' Q A h h' m hA => by
  refine ⟨costs_iff.1 (costs_outer C C' Q ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.1)), costs_iff.1 (costs_outer C C' Q ?_ ?_ ?_ ?_ (costs_iff.2 hA.2.2))⟩
  all_goals intros; first | rfl | exact Nat.zero_le _

/-! ## The translator -/
theorem leaves_via {X X' : Type} {Y : X → Type} {Y' : X' → Type} {P : α → Prop} (g : (x : X) → Prog X' Y' (Y x)) {d : Prog X Y α}
    (h : Leaves P d) : Leaves P (d.via g) := by
  induction d with
  | ret a => exact h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact Tally.after _ fun r => ih r (h r)
theorem leaves_bind {X β : Type} {Y : X → Type} {P : α → Prop} {P' : β → Prop} {d : Prog X Y α} {f : α → Prog X Y β} (h : Leaves P d)
    (hf : ∀ a, P a → Leaves P' (f a)) : Leaves P' (d >>= f) := by
  induction d with
  | ret a => exact hf a h
  | draw q k ih => exact fun b => ih b (h b)
  | ask x k ih => exact fun r => ih r (h r)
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
section Own
variable {X : Type} {Y : X → Type} {c : X → ℕ}
theorem each0 {n : ℕ} {c : X → ℕ} {f : Fin n → Prog X Y α} (h : ∀ i, Costs c (f i) 0) : Costs c (each n f) 0 := (Tally.each h).le (by simp)
theorem costs_look (z : Table R) : Costs (Sum.elim c fun _ => 0) (look (A := Y) z) 0 := Costs.call le_rfl
theorem costs_secrets (l : Label p) : Costs (Sum.elim c fun _ => 0) (secretsOf (R := R) (A := Y) l) 0 := by
  cases l with
  | step v =>
    refine Costs.bind (a := 0) (b := 0) (costs_look _) (fun _ => Costs.bind (a := 0) (b := 0) (each0 fun _ => costs_look _) (fun _ => ?_) le_rfl) le_rfl
    trivial
  | _ => trivial
theorem costs_locked (σ : Setting R) (o s j l) : Costs (Sum.elim c fun _ => 0) (locked (A := Y) C' σ o s j l) 0 := by
  cases l with
  | step v => exact Tally.each (a := 0) fun _ => Costs.ite (costs_look _).map trivial
  | _ => trivial
theorem costs_streams (σ : Setting R) (s j l) : Costs (Sum.elim c fun _ => 0) (streams (A := Y) C' σ s j l) 0 := by
  cases l with
  | step v => exact Costs.map (Tally.each (a := 0) fun _ => Costs.ite (costs_look _) trivial)
  | _ => trivial
theorem costs_fake (σ : Setting R) (M j l) : Costs (Sum.elim c fun _ => 0) (fake (A := Y) C C' σ M j l) 0 := by
  refine (costs_secrets l).bind (b := 0) (fun s => (Costs.sample _ 0).bind (b := 0) (fun u => (Costs.sample _ 0).bind (b := 0) (fun w => ?_) le_rfl)
    le_rfl) le_rfl
  have tail {β : Type} (f : _ → β) : Costs (Sum.elim c fun _ => 0) (streams (A := Y) C' σ s j l >>= fun b => pure (f b)) 0 :=
    (costs_streams C' σ s j l).bind (b := 0) (fun _ => by trivial) le_rfl
  cases l with
  | step v => exact Costs.ite ((costs_locked C' ..).bind (b := 0) (fun _ => tail _) le_rfl) (tail _)
  | _ => trivial
theorem costs_unlock (σ : Setting R) (v i z M) : Costs (Sum.elim c fun _ => 0) (unlock (A := Y) C C' σ v i z M) 0 :=
  (costs_secrets _).bind (b := 0) (fun _ => Costs.bind (b := 0) ((costs_foldlM (a := 0)
    (fun _ _ => (costs_look _).bind (b := 0) (fun _ => by trivial) le_rfl) _ _).le (by simp)) (fun _ => by trivial) le_rfl) le_rfl
end Own

variable {c : Bytes ⊕ Call p → ℕ} {u w : ℕ} (hu : ∀ z, c (.inl z) ≤ u) (hw : ∀ x, c (.inr x) ≤ w)
include hu hw
theorem costs_copy (F : Finset p.Party) (x r) {B : Book p} (h : Brief B) :
    Costs (Sum.elim c fun _ => 0) (copy (R := R) C Q F x r B) (16 * (34 * u + w)) ∧ Leaves (Brief ·.2) (copy (R := R) C Q F x r B) := by
  obtain ⟨a, b⟩ := costs_step C F Q (c := fun | .inl _ => u | .inr (.plus ..) => w | _ => 0) (fun _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun y hy => by cases y <;> first | rfl | exact (hy _ _ _ rfl).elim) h x
  refine ⟨Costs.via ?_ a, leaves_via _ b⟩
  rintro (z | z)
  · exact Costs.call (hu z)
  · cases z <;> cases x <;> first | trivial | exact Costs.call (hw _)
/-- A move costs one call of the game, a copy of the book and 16 more calls of the game. -/
theorem costs_relay (x : Move R) (hx : ∀ z, x ≠ .hash z) (s : Desk R × Notes R) (h : Brief s.1.book) :
    Costs (Sum.elim c fun _ => 0) (relay C C' Q x s) (544 * u + 33 * w) ∧ Leaves (Brief ·.2.1.book) (relay C C' Q x s) := by
  obtain ⟨W, M⟩ := s
  replace h : Brief W.book := h
  have ps (x) : Costs (Sum.elim c fun _ => 0) (pass (R := R) (.inr x)) w := Costs.call (hw x)
  have cp (F x r) := costs_copy (R := R) C Q hu hw F x r h
  cases x with
  | hash z => exact (hx z rfl).elim
  | commit j a =>
    simp only [relay]
    split
    · refine ⟨Costs.bind (a := w) (b := 16 * (34 * u + w)) (ps _) (fun e => Costs.bind (b := 0) (cp C' (.commit a _) e).1 (fun o => ?_) le_rfl)
        (by omega), Tally.after _ fun e => leaves_bind (P := fun x => Brief x.2) (cp C' (.commit a _) e).2 fun o ho => ?_⟩
      · refine Costs.ite (Costs.bind (a := 0) (b := 0) (costs_fake C C' ..) (fun _ => ?_) le_rfl) ?_ <;> trivial
      · split
        · exact Tally.after _ fun _ => ho
        · exact h
    · exact ⟨trivial, h⟩
  | «show» j n i k =>
    simp only [relay]
    cases W.kitAt j n i with
    | none => exact ⟨trivial, h⟩
    | some κ =>
      refine ⟨Costs.bind (a := 0) (b := 544 * u + 33 * w) (costs_look _) (fun _ => Costs.ite (Costs.bind (a := w) (b := 16 * (34 * u + w)) (ps _)
        (fun _ => (cp univ (.reclaim j n i) ()).1.map) (by omega)) ?_) (by omega), Tally.after _ fun _ => ?_⟩
      · trivial
      · split
        · exact Tally.after _ fun _ => leaves_bind (P := fun x => Brief x.2) (f := fun r => pure _) (cp univ (.reclaim j n i) ()).2 fun o ho => show Brief o.2 from ho
        · exact h
  | call x named =>
    simp only [relay]
    split
    · refine ⟨Costs.bind (a := w) (b := 16 * (34 * u + w) + 16 * w) (ps _) (fun e => Costs.bind (b := 16 * w) (cp C' x e).1 (fun o => ?_) le_rfl)
        (by omega), Tally.after _ fun e => leaves_bind (P := fun x => Brief x.2) (cp C' x e).2 fun o ho => ?_⟩
      · split
        · next j l chals _ =>
          refine Costs.bind (a := 0) (b := 16 * w) (costs_fake C C' ..) (fun o => ?_) (by omega)
          cases l with
          | step v =>
            refine Costs.bind (a := 16 * w) (b := 0) ((costs_foldlM (a := w) (fun M i => Costs.ite
              (Costs.bind (a := w) (b := 0) (ps _) (fun z => ?_) le_rfl) ?_) _ _).le (by simp)) (fun _ => ?_) le_rfl
            · cases z with
              | none => trivial
              | some z => exact costs_unlock C C' ..
            · trivial
            · trivial
          | _ => trivial
        · trivial
      · have hb : Brief (W.note named o.2 x (if Late x then o.1 else e)).1.book := by
          generalize (if Late x then o.1 else e) = r
          cases x <;> first | exact ho | (cases r <;> exact ho)
        split
        · next j l chals _ => exact Tally.after _ fun _ => by cases l <;> first | exact hb | exact Tally.after _ fun _ => hb
        · exact hb
    · exact ⟨trivial, h⟩
theorem costs_translate {c' : Bytes ⊕ Move R → ℕ} (h₁ : ∀ z, u ≤ c' (.inl z)) (h₂ : ∀ x, (∀ z, x ≠ .hash z) → 544 * u + 33 * w ≤ c' (.inr x))
    {A : Player R α} {n} (hA : Costs c' A n) : Costs c (translate C C' Q A) n := by
  refine Costs.map (costs_aside (Tally.serve (I := fun s : Desk R × Notes R => Brief s.1.book) ?_ hA _ nofun))
  rintro (z | x) s h
  · exact ⟨Costs.map (Costs.call ((hu z).trans (h₁ z))), Tally.mapped _ fun _ => h⟩
  · by_cases hx : ∀ z, x ≠ .hash z
    · exact ⟨(costs_relay C C' Q hu hw x hx s h).1.le (h₂ x hx), (costs_relay C C' Q hu hw x hx s h).2⟩
    · obtain ⟨z, rfl⟩ : ∃ z, x = .hash z := by simpa using hx
      refine ⟨Costs.map ?_, Tally.mapped _ fun _ => h⟩
      cases s.2.set z with
      | none => exact (costs_look _).le (Nat.zero_le _)
      | some v => trivial
omit hu hw
theorem _root_.MoulinTables.Wire.translatorCalls : TranslatorCalls := fun _ _ C C' Q _ A h h' m hA => by
  refine ⟨costs_iff.1 (costs_translate C C' Q (u := 1) (w := 0) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_
      ((costs_iff.2 hA.1).add ((costs_iff.2 hA.2.2).times 544))),
    costs_iff.1 (costs_translate C C' Q (u := 0) (w := 1) (fun _ => le_rfl) (fun _ => le_rfl) ?_ ?_ ((costs_iff.2 hA.2.2).times 33))⟩
  · intros; simp
  · intro x hx; cases x <;> first | exact (hx _ rfl).elim | simp
  · intros; simp
  · intro x hx; cases x <;> first | exact (hx _ rfl).elim | simp

end MoulinTables.Wire.Ends
