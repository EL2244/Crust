import LargeTables.Proof.Signer.Large
import MoulinCores.Proof.Many

/-! # Counts of calls around the adversary, and the calls of the forger -/
noncomputable section
namespace LargeTables.Signer
open Common Common.KeyOnly Function Classical MoulinTables
open MoulinCores (Costs costs_iff costs_read costs_host)

namespace Counting
section General
variable {Q Q' α β σ : Type} {R : Q → Type} {R' : Q' → Type} {c : Q → ℕ} {c' : Q' → ℕ}
theorem bind_leaves {p : Prog Q R α} {f : α → Prog Q R β} {P : α → Prop} {a b n : ℕ} (hp : Costs c p a) (l : Leaves P p)
    (hf : ∀ x, P x → Costs c (f x) b) (le : a + b ≤ n) : Costs c (p >>= f) n := by
  induction p generalizing a n with
  | ret x => exact (hf x l).le (by omega)
  | draw q k ih => exact fun x hx => ih x (hp x hx) (l x) le
  | ask x k ih =>
    have := hp.1
    exact ⟨by omega, fun r => ih r (hp.2 r) (l r) (by omega)⟩
theorem serve_kept {h : (x : Q) → σ → Prog Q' R' (R x × σ)} {I : σ → Prop} (hh : ∀ x s, I s → Costs c' (h x s) (c x) ∧ Leaves (I ·.2) (h x s))
    {p : Prog Q R α} {n : ℕ} (hp : Costs c p n) (s : σ) (i : I s) : Costs c' (p.serve h s) n := by
  induction p generalizing n s with
  | ret a => trivial
  | draw q k ih => exact fun b hb => ih b (hp b hb) s i
  | ask x k ih => exact bind_leaves (hh x s i).1 (hh x s i).2 (fun r j => ih r.1 (hp.2 r.1) r.2 j) (by have := hp.1; omega)
theorem costs_each {n a : ℕ} {f : Fin n → Prog Q R α} (h : ∀ i, Costs c (f i) a) : Costs c (each n f) (n * a) := by
  induction n with
  | zero => trivial
  | succ n ih => exact (h 0).bind (fun _ => (ih fun i => h i.succ).bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [Nat.succ_mul]; omega)
theorem costs_mapM {γ : Type} {a : ℕ} {f : γ → Prog Q R α} (h : ∀ i, Costs c (f i) a) (l : List γ) : Costs c (l.mapM f) (l.length * a) := by
  induction l with
  | nil => trivial
  | cons x l ih =>
    rw [List.mapM_cons]
    exact (h x).bind (fun _ => ih.bind (fun _ => Costs.pure _ 0) le_rfl) (by rw [List.length_cons, Nat.succ_mul]; omega)
theorem leaves_map {p : Prog Q R α} {f : α → β} {P : β → Prop} (h : ∀ a, P (f a)) : Leaves P (f <$> p) := leaves_bind p h
theorem leaves_two {γ : Type} (p : Prog Q R α) (f : α → Prog Q R γ) (g : α → γ → Prog Q R β) {P : β → Prop} (h : ∀ a b, Leaves P (g a b)) :
    Leaves P (p >>= fun a => f a >>= g a) := leaves_bind _ fun a => leaves_bind _ (h a)
theorem leaves_pure (P : β → Prop) (a : β) : Leaves P (pure a : Prog Q R β) ↔ P a := Iff.rfl
theorem elim_of {γ : Type*} {P : γ → Prop} {o : Option α} {x : γ} {f : α → γ} (hx : P x) (hf : ∀ a, P (f a)) : P (o.elim x f) := by
  cases o; exacts [hx, hf _]
theorem ite_of {γ : Type*} {P : γ → Prop} {g : Prop} {_ : Decidable g} {x y : γ} (hx : P x) (hy : P y) : P (if g then x else y) := by
  split <;> assumption
end General

variable {p : Profile} {α : Type} (C : Finset p.Party) (Q : ℕ) {c : Bytes ⊕ Ask p → ℕ} {n j a b : ℕ}
/-- Each list that a party holds has at most 16 positions. -/
def Short (B : Book p) : Prop := ∀ l n o, B.lists l n = some o → o.view.list.positions.length ≤ 16
variable {C Q}
theorem Short.leave {B : Book p} (h : Short B) (l n keep) : Short (B.leave l n keep) := fun l' n' o e => by
  simp only [Book.leave, update_apply] at e
  split_ifs at e with x
  · subst x; rw [update_apply] at e; split_ifs at e; exact h _ _ _ e
  · exact h _ _ _ e
theorem Short.send {B : Book p} (h : Short B) (l n) {o : Open p} (ho : o.view.list.positions.length ≤ 16) : Short (B.send l n o) := fun l' n' o' e => by
  simp only [Book.send, update_apply] at e
  split_ifs at e with x
  · subst x; rw [update_apply] at e; split_ifs at e
    · cases e; exact ho
    · exact h _ _ _ e
  · exact h _ _ _ e

theorem costs_pick (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ a) (k l κ i) : Costs c (pick (p := p) k l κ i) (a + 34 * j) := by
  have hh (x) : Costs c (hash (p := p) x) j := Costs.call (four x)
  unfold pick
  split
  · trivial
  · refine (Costs.call (plus _ _ _)).bind (fun y => Costs.bind (a := j + j) (b := 16 * (j + j)) ?_ (fun mu => Costs.map (costs_each fun _ => Costs.map ?_))
      (by omega)) le_rfl
    · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl
    · exact (hh _).bind (fun _ => (hh _).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl

theorem act_kept (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ a) (mask : ∀ x κ y, c (.inr (.number x κ y)) ≤ b)
    (one : ∀ x, c (.inr x) ≤ n) (hn : 16 * (a + 34 * j) + 16 * b ≤ n) (k : Public) (x : Call p) {B : Book p} (h : Short B) :
    Costs c (B.act C Q k x) n ∧ Leaves (Short ·.2) (B.act C Q k x) := by
  have v (y : Ask p) : Costs c (vault y) n := Costs.call (one y)
  cases x with
  | key => exact ⟨trivial, h⟩
  | nonce | kit | coin => simp only [Book.act]; split_ifs; exacts [⟨trivial, h⟩, ⟨(v _).map, leaves_map fun _ => h⟩]
  | commit => simp only [Book.act]; split_ifs; exacts [⟨(v _).map, leaves_map fun _ => h⟩, ⟨trivial, h⟩]
  | plus => exact ⟨(v _).map, leaves_map fun _ => h⟩
  | hold | take => refine ⟨trivial, ?_⟩; simp only [Book.act]; split_ifs <;> exact h
  | list l L =>
    have most : p.most ≤ 16 := by unfold Profile.most; split_ifs <;> omega
    simp only [Book.act]
    split_ifs with g g'
    · exact ⟨(v _).map, leaves_map fun _ => Short.send (B := B.setMarks _ _) h _ _ (g.2.2.2.1.trans most)⟩
    · exact ⟨trivial, Short.send (B := B.setMarks _ _) h _ _ (g.2.2.2.1.trans most)⟩
    · exact ⟨trivial, h⟩
  | number l m toss =>
    simp only [Book.act]
    cases e : B.lists l m with
    | none => exact ⟨trivial, h⟩
    | some o =>
      have ho := h _ _ _ e
      simp only [Option.elim_some]
      by_cases g : o.view.toss = none
      · rw [if_pos g]
        have s (o' : Open p) (e : o'.view.list = o.view.list) : Short (B.send l m o') := h.send _ _ (e ▸ ho)
        refine ⟨(costs_mapM (costs_pick four plus k _ _) _).bind (b := 16 * b) (fun picks => Costs.ite trivial (elim_of (P := (Costs c · (16 * b))) trivial fun r => ?_)) ?_,
          leaves_bind _ fun picks => ite_of (P := Leaves _) (h.leave _ _ _) (elim_of (P := Leaves _) (s _ rfl) fun r => ite_of (P := Leaves _) (leaves_bind _ fun _ => s _ rfl) (s _ rfl))⟩
        · refine Costs.ite ((costs_mapM (f := fun x : Position × MoulinCores.Chal => vault (.number x.1.attempt x.1.kit x.2))
            (fun _ => Costs.call (mask _ _ _)) _).bind (fun _ => Costs.pure _ 0) ?_) trivial
          refine Nat.mul_le_mul_right _ ?_
          simp only [List.length_zip]; omega
        · rw [List.length_range]; have : o.view.list.positions.length * (a + 34 * j) ≤ 16 * (a + 34 * j) := Nat.mul_le_mul_right _ ho; omega
      · rw [if_neg g]; exact ⟨trivial, h⟩
  | release l m numbers count =>
    refine ⟨trivial, ?_⟩
    simp only [Book.act]
    show Short _
    cases e : B.next l m numbers count with
    | none => exact h
    | some o =>
      have ho : o.view.list.positions.length ≤ 16 := by
        unfold Book.next at e
        obtain ⟨o', e₁, e₂⟩ := Option.bind_eq_some_iff.1 e
        dsimp only at e₂
        split_ifs at e₂ <;> cases e₂ <;> exact h _ _ o' e₁
      have s := h.send l m ho
      have s' : Short (((B.send l m o).records m).elim (B.send l m o) fun r => if (B.send l m o).Agreed C o.view ∧ r.true ∧ o.view.numbers = r.numbers.map (·.2) then
          (B.send l m o).note m { r with ready := o.view.sent } else B.send l m o) := elim_of s fun r => ite_of s s
      simp only [Option.elim_some]
      split_ifs
      exacts [s', s'.leave _ _ _]
  | ask m =>
    simp only [Book.act]
    cases B.records m with
    | none => exact ⟨trivial, h⟩
    | some r =>
      simp only [Option.elim]
      split
      · split_ifs; exacts [⟨(v _).map, leaves_map fun _ => h⟩, ⟨trivial, h⟩]
      · exact ⟨trivial, h⟩
  | reclaim l m i =>
    refine ⟨trivial, ?_⟩
    simp only [Book.act]
    show Short _
    split_ifs; exacts [h.leave _ _ _, h]
  | close => exact ⟨trivial, h.leave _ _ _⟩
  | spend l y =>
    refine ⟨trivial, ?_⟩
    show Short _
    split
    exacts [h.leave _ _ _, h, h]
  | restart l =>
    refine ⟨trivial, fun l' m o e => ?_⟩
    have e : update B.lists l (fun _ => none) l' m = some o := e
    rw [update_apply] at e
    split_ifs at e
    exact h _ _ _ e

variable (C Q)
theorem costs_around (four : ∀ x, c (.inl x) ≤ j) (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ a) (mask : ∀ x κ y, c (.inr (.number x κ y)) ≤ b)
    (one : ∀ x, c (.inr x) ≤ n) (hn : 16 * (a + 34 * j) + 16 * b ≤ n) {A : Adversary p α} {h m g : ℕ} (hA : A.Calls h m g) :
    Costs c (around C Q A) (j * h + n * m) := by
  refine serve_kept (I := Short) ?_ (Costs.two hA.1 hA.2.1 j n) _ fun _ _ _ e => nomatch e
  rintro (x | x) B i
  · exact ⟨(Costs.call (four x)).map, leaves_map fun _ => i⟩
  · show Costs c (Book.step C Q x B) n ∧ Leaves (Short ·.2) (Book.step C Q x B)
    unfold Book.step
    split
    · exact act_kept four plus mask one hn _ x i
    · split
      · split_ifs; exacts [⟨trivial, i⟩, ⟨(Costs.call (one _)).map, leaves_map fun _ => i⟩]
      · exact ⟨trivial, i⟩

/-- The calls of the hash that the simulator's host makes for one call. -/
def price : Bytes ⊕ Ask p → ℕ | .inl _ => 1 | .inr (.commit ..) => 16 | .inr (.complete _) => 32 | .inr _ => 0
/-- The program makes no call, and each result that can occur meets `P`. -/
def Draws {Q β : Type} {R : Q → Type} (P : β → Prop) : Prog Q R β → Prop
  | .ret a => P a
  | .draw q k => ∀ b ∈ q.support, Draws P (k b)
  | .ask .. => False
theorem costs_quiet {β σ : Type} (pk : PK) {x : Prog Seed (fun _ => Out) ((β × Writes) × σ)} {b : ℕ}
    (l : Draws (·.1.2.length ≤ b) x) (s : List Bytes × Table) :
    Costs (fun _ => 1) (do
      let r ← x.via fun ct => (call (List.ofFn ct) : P Out)
      pure (r.1.1, r.2, ← record pk r.1.2 s)) (2 * b) := by
  induction x with
  | ret r =>
    show Costs _ (record pk r.1.2 s >>= fun t => pure (r.1.1, r.2, t)) _
    exact Costs.bind (MoulinCores.costs_record pk r.1.2 s) (fun _ => Costs.pure _ 0) (by have : r.1.2.length ≤ b := l; omega)
  | draw q k ih => exact fun c hc => ih c (l c hc)
  | ask y k ih => exact l.elim
attribute [local irreducible] each Leaves in
theorem commit_leaves (k : Public) (a C v) (s : Sim p) : Leaves (·.1.2.length ≤ 0) (simulate k (.commit a C v) s) := by
  rw [simulate]
  refine leaves_two _ _ _ fun o c => leaves_two _ _ _ fun e z => leaves_bind _ fun Ω => ?_
  exact (leaves_pure _ _).2 le_rfl
attribute [local irreducible] Leaves in
theorem costs_simHost (k : Public) (x : Bytes ⊕ Ask p) (s) : Costs (fun _ => 1) (simHost (bare p) k x s) (price x) := by
  rcases x with x | x
  · exact (costs_read _ _).map
  · cases x with
    | commit a C v =>
      refine costs_host (x := simulate k (.commit a C v) s.1) (a := 16) (b := 0) k.pk ?_ ?_ s.2
      · rw [simulate]
        have one (y : Seed) : Costs (fun _ => 1) (sampleInBall <$> (call y : Prog Seed (fun _ => Out) Out)) 1 := Costs.map (Costs.call le_rfl)
        refine (Costs.sample _ 0).bind (b := 16) (fun _ => (costs_each fun _ => one _).bind (b := 0) (fun _ => ?_) le_rfl) le_rfl
        exact (Costs.sample _ 0).bind (fun _ => (Costs.sample _ 0).bind (fun _ => (Costs.sample _ 0).bind (fun _ => Costs.pure _ 0) le_rfl) le_rfl)
          le_rfl
      · exact commit_leaves k a C v s.1
    | complete l =>
      refine costs_quiet (x := simulate k (.complete l) s.1) (b := 16) k.pk ?_ s.2
      rw [simulate]
      intro κ _ w hw
      exact List.length_take_le ..
    | key => exact costs_quiet (x := simulate k .key s.1) (b := 0) k.pk (by rw [simulate]; exact le_rfl) s.2
    | coin n => exact costs_quiet (x := simulate k (.coin n) s.1) (b := 0) k.pk (by rw [simulate]; exact le_rfl) s.2
    | verdict a κ c D => exact costs_quiet (x := simulate k (.verdict a κ c D) s.1) (b := 0) k.pk (by rw [simulate]; exact le_rfl) s.2
    | nonce a => exact costs_quiet (x := simulate k (.nonce a) s.1) (b := 0) k.pk (by rw [simulate]; exact le_rfl) s.2
    | kit a => exact costs_quiet (x := simulate k (.kit a) s.1) (b := 0) k.pk (by rw [simulate]; exact le_rfl) s.2
    | plus κ l i => exact costs_quiet (x := simulate k (.plus κ l i) s.1) (b := 0) k.pk (by rw [simulate]; exact fun _ _ => le_rfl) s.2
    | number a κ c => exact costs_quiet (x := simulate k (.number a κ c) s.1) (b := 0) k.pk (by rw [simulate]; exact fun _ _ => le_rfl) s.2
end Counting
open Counting

theorem stepCounts : StepCounts := fun p C Q α A h m g hA =>
  ⟨costs_iff.1 ((costs_around C Q (j := 1) (a := 0) (b := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ => Nat.zero_le _) le_rfl hA).le (by omega)),
  costs_iff.1 ((costs_around C Q (j := 0) (a := 1) (b := 1) (n := 32) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
    (fun _ => by simp) le_rfl hA).le (by omega))⟩
theorem forgerCalls : ForgerCalls := by
  intro p C Q A h m g k hA
  have one : Costs price (around C Q A) (1 * h + 544 * m) :=
    costs_around C Q (j := 1) (a := 0) (b := 0) (n := 544) (fun _ => le_rfl) (fun _ _ _ => le_rfl) (fun _ _ _ => le_rfl)
      (fun x => by cases x <;> simp [price]) le_rfl hA
  exact costs_iff.1 ((Costs.serve (costs_simHost k) one.map _).map.le (by omega))

end LargeTables.Signer
