import MoulinTables.Statement.Keys
import MoulinTables.Proof.Counts
import MoulinTables.Proof.Two.Calls
import MoulinCores.Proof.Profiles

/-! # One key in either form: hosts, short lists and counts -/
noncomputable section
namespace MoulinTables.Keys
open Common Common.KeyOnly Function Classical
open MoulinCores (Costs costs_iff costs_read)

section General
variable {Q Q' X α β σ : Type} {R : Q → Type} {R' : Q' → Type} {Y : X → Type}
theorem bind_congr_leaves {P : α → Prop} {p : Prog Q R α} {f g : α → Prog Q R β} (l : Leaves P p) (h : ∀ a, P a → f a = g a) :
    p.bind f = p.bind g := by
  induction p with
  | ret a => exact h a l
  | draw q k ih => exact congrArg (Prog.draw q) (funext fun b => ih b (l b))
  | ask x k ih => exact congrArg (Prog.ask x) (funext fun r => ih r (l r))
theorem leaves_then {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → Prog Q R β} (l : Leaves P p) (h : ∀ a, P a → Leaves P' (f a)) :
    Leaves P' (p.bind f) := by
  induction p with
  | ret a => exact h a l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact fun r => ih r (l r)
theorem leaves_any (p : Prog Q R α) : Leaves (fun _ => True) p := by
  induction p with
  | ret a => trivial
  | draw q k ih => exact ih
  | ask x k ih => exact ih
theorem leaves_mapped {P : α → Prop} {P' : β → Prop} {p : Prog Q R α} {f : α → β} (l : Leaves P p) (h : ∀ a, P a → P' (f a)) :
    Leaves P' (f <$> p) := leaves_then (f := fun a => .ret (f a)) l h
theorem leaves_serve {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (h : (x : Q) → σ → Prog Q' R' (R x × σ)) (s : σ) :
    Leaves (P ·.1) (p.serve h s) := by
  induction p generalizing s with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b) s
  | ask x k ih => exact leaves_then (leaves_any _) fun r _ => ih r.1 (l r.1) r.2
theorem leaves_via {P : α → Prop} {p : Prog Q R α} (l : Leaves P p) (h : (x : Q) → Prog Q' R' (R x)) : Leaves P (p.via h) := by
  induction p with
  | ret a => exact l
  | draw q k ih => exact fun b => ih b (l b)
  | ask x k ih => exact leaves_then (leaves_any _) fun r _ => ih r (l r)
/-- A host that refuses all calls but those of the hash in a state outside `I`. -/
def cap (I : σ → Prop) (no : (x : X) → Y x) (h : (x : Bytes ⊕ X) → σ → Prog Q' R' (Two (fun _ => Out) Y x × σ)) :
    (x : Bytes ⊕ X) → σ → Prog Q' R' (Two (fun _ => Out) Y x × σ)
  | .inl x, s => h (.inl x) s
  | .inr x, s => if I s then h (.inr x) s else pure (no x, s)
variable {I : σ → Prop} {no : (x : X) → Y x} {h : (x : Bytes ⊕ X) → σ → Prog Q' R' (Two (fun _ => Out) Y x × σ)}
theorem serve_cap (keep : ∀ x s, I s → Leaves (I ·.2) (h x s)) (A : Prog (Bytes ⊕ X) (Two (fun _ => Out) Y) α) (s : σ) (i : I s) :
    A.serve h s = A.serve (cap I no h) s := by
  induction A generalizing s with
  | ret a => rfl
  | draw q k ih => exact congrArg _ (funext fun b => ih b s i)
  | ask x k ih =>
    have e : cap I no h x s = h x s := by
      cases x with
      | inl x => rfl
      | inr x => exact if_pos i
    rw [Prog.serve, Prog.serve, e]
    exact bind_congr_leaves (keep x s i) fun r j => ih r.1 r.2 j
theorem costs_cap {c : Q' → ℕ} {n : ℕ} (hc : ∀ x s, I s → Costs c (h (.inr x) s) n) (x s) : Costs c (cap I no h (.inr x) s) n := by
  rw [cap]; split
  exacts [hc x s ‹_›, trivial]
end General

section Steps
theorem step_three {p : Profile} (C C' : Finset p.Party) (Q : ℕ) {c : Bytes ⊕ Ask p → ℕ} {n j a b : ℕ} (four : ∀ x, c (.inl x) ≤ j)
    (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ a) (mask : ∀ x κ y, c (.inr (.mask x κ y)) ≤ b) (one : ∀ x, c (.inr x) ≤ n)
    (hn : 16 * (a + 34 * j) + 16 * b ≤ n) (x : Call p) {B : Book p} (i : Counted.Short B) :
    Costs c (Book.step C C' Q x B) n ∧ Leaves (Counted.Short ·.2) (Book.step C C' Q x B) := by
  unfold Book.step
  split
  · exact Counted.act_kept four plus mask one hn _ x i
  · split
    · split_ifs; exacts [⟨trivial, i⟩, ⟨(Costs.call (one _)).map, Counted.leaves_map fun _ => i⟩]
    · exact ⟨trivial, i⟩
theorem step_two {p : Two.Profile} (C C' : Finset p.Party) (Q : ℕ) {c : Bytes ⊕ Two.Ask p → ℕ} {n j u : ℕ} (four : ∀ x, c (.inl x) ≤ j)
    (plus : ∀ κ l i, c (.inr (.plus κ l i)) ≤ u) (hn : 16 * (34 * j + u) ≤ n) (one : ∀ x, c (.inr x) ≤ n) (x : Two.Call p) {B : Two.Book p}
    (i : B.Short) : Costs c (Two.Book.step C C' Q x B) n ∧ Leaves (·.2.Short) (Two.Book.step C C' Q x B) := by
  simp only [Two.Book.step]
  split
  · exact Two.costs_act C C' Q four plus hn (fun x _ => one x) i ..
  · split
    · split
      · exact ⟨trivial, i⟩
      · exact ⟨(Costs.call (one _)).map, Counted.leaves_map fun _ => i⟩
    · exact ⟨trivial, i⟩
end Steps

/-- Each list that a party holds has at most 16 positions. -/
def Short : (s : Setup) → s.State → Prop | .three .., t => Counted.Short t.1 | .two .., t => t.1.Short
def refuse : (s : Setup) → (x : s.Call) → s.Reply x | .three .., x => Call.refuse x | .two .., x => Two.Call.refuse x
theorem short_start : ∀ s : Setup, Short s s.start
  | .three .. => fun _ _ _ e => nomatch e
  | .two .. => fun _ _ _ e => nomatch e
theorem whole_kept (key : Key) (j : ℕ) : ∀ (s : Setup) (x : s.Call) (t : s.State), Short s t →
    Costs (fun _ => j) (s.whole key x t) (544 * j) ∧ Leaves (Short s ·.2) (s.whole key x t)
  | .three p C C' Q, x, t, i => by
    have := step_three C C' Q (c := fun y => j * (Sum.isLeft y).toNat) (j := j) (a := 0) (b := 0) (n := 544 * j) (fun _ => by simp)
      (fun _ _ _ => by simp) (fun _ _ _ => by simp) (fun _ => by simp) (by omega) x i
    refine ⟨(Costs.serve ?_ this.1 _).map, leaves_mapped (leaves_serve this.2 _ _) fun _ h => h⟩
    rintro (y | y) V
    · exact (Costs.call (by simp)).map
    · exact Costs.sample _ _
  | .two p C C' Q, x, t, i => by
    have := step_two C C' Q (c := fun y => j * (Sum.isLeft y).toNat) (j := j) (u := 0) (n := 544 * j) (fun _ => by simp)
      (fun _ _ _ => by simp) (by omega) (fun _ => by simp) x i
    refine ⟨(Costs.serve ?_ this.1 _).map, leaves_mapped (leaves_serve this.2 _ _) fun _ h => h⟩
    rintro (y | y) V
    · exact (Costs.call (by simp)).map
    · exact Costs.sample _ _

/-- One key, with the hash beside it. -/
def oneHost (s : Setup) (key : Key) : (x : Bytes ⊕ s.Call) → s.State → P (Two (fun _ => Out) s.Reply x × s.State)
  | .inl x, t => (·, t) <$> call x
  | .inr x, t => s.whole key x t
/-- The win. -/
def won (s : Setup) (key : Key) (a : Bytes × Sig) (t : s.State) : P Prop := do pure ((← accepts call 55 key.pub.pk a.1 a.2) ∧ s.New t a.1)
theorem game_whole : ∀ (s : Setup) (A : s.Adversary), s.game A = (do
    let key ← sample (ideal Stock.key); let r ← A.serve (oneHost s key) s.start; won s key r.1 r.2)
  | .three p C C' Q, A => by
    show game C C' Q A = _
    unfold game around
    refine congrArg _ (funext fun key => ?_)
    rw [serve_serve_pair, bind_map_left]
    congr 2
    funext x u
    rcases x with x | x <;> rfl
  | .two p C C' Q, A => by
    show Two.game C C' Q A = _
    unfold Two.game Two.around
    refine congrArg _ (funext fun key => ?_)
    rw [serve_serve_pair, bind_map_left]
    congr 2
    funext x u
    rcases x with x | x <;> rfl
theorem oneHost_keeps (s : Setup) (key : Key) (x t) (i : Short s t) : Leaves (Short s ·.2) (oneHost s key x t) := by
  rcases x with x | x
  exacts [fun _ => i, (whole_kept key 0 s x t i).2]
theorem passes {α : Type} (s : Setup) (k : Key) (x : P α) (t) :
    (x.via fun y => call (R := Two (fun _ => Out) s.Reply) (.inl y)).serve (oneHost s k) t = (·, t) <$> x := by
  induction x with
  | ret a => rfl
  | draw x f ih => exact congrArg _ (funext ih)
  | ask x f ih => exact congrArg _ (funext ih)

end MoulinTables.Keys
