import Sylvanite.TCB.Traces.Hidden
import Meta.Hide
import Meta.Instrument
import Sylvanite.Spec.Lemmas.Traced.SeqLogic
import Sylvanite.Proof.Impl.HashInst
import Sylvanite.Spec.Math.Protocol.Bytes.EncodeInj
import Sylvanite.Proof.Math.Sampler.Uniform
import Sylvanite.Proof.Math.Ring.Params
import Sylvanite.Proof.Math.Pack
/-! Traces that hash strings of given kinds only, and facts about values that are returned. -/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak
open Cost Seq Hash

/-- Every string hashed has a kind in `A`. -/
def Only (A : ℕ → Prop) (t : Trace) : Prop := ∀ b ∈ asked t, A (kindOf b)

def Ret {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ a, m = ok a → P a

/-- The kind in a tag. -/
def kd (w : U64) : ℕ := w.val / 2 ^ 32 % 256

namespace Only
variable {α β : Type} {A : ℕ → Prop} {t s : Trace}

theorem nil : Only A [] := nofun
theorem append (h : Only A t) (h' : Only A s) : Only A (t ++ s) := fun b hb =>
  (List.mem_append.1 (asked_append .. ▸ hb)).elim (h b) (h' b)
theorem cons {e : Ev} (he : blur e = e) (h : Only A t) : Only A (e :: t) := by
  cases e <;> first | exact h | cases he
theorem still (h : Hd t t) : Only A t := by
  induction t with
  | nil => exact nil
  | cons e t ih => have := List.cons.inj h; exact cons this.1 (ih this.2)
theorem ops (k : ℕ) : Only A (Prim.ops k) := still (Hd.ops k)
theorem pre (h : Only A t) (h' : Only A s) : Only A (Tr.pre t s) := h.append h'
theorem arm {i : ℕ} (h : Only A t) : Only A (Tr.arm i t) := h
theorem call (h : Only A t) : Only A (Tr.call t) := (h.append (s := [.ret]) nil :)
theorem seq {m : Result α} {u : α → Trace} (h : Only A t) (h' : ∀ a, m = ok a → Only A (u a)) :
    Only A (Tr.seq t m u) := h.append (by
  unfold Tr.after; split
  exacts [h' _ (Result.match.isOk.1 ‹_›), nil])
theorem ite {c : Prop} [Decidable c] (h : c → Only A t) (h' : ¬ c → Only A s) : Only A (ite c t s) := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem flatMap {f : α → Trace} {l : List α} (h : ∀ a ∈ l, Only A (f a)) : Only A (l.flatMap f) := by
  induction l with
  | nil => exact nil
  | cons a l ih => exact (h a (by simp)).append (ih fun b hb => h b (by simp [hb]))
theorem each {f : α → Trace} {l : List α} (h : ∀ a, Only A (f a)) : Only A (l.flatMap f) := flatMap fun a _ => h a
theorem ask {k m} (h : A (kindOf m)) : Only A (ask k m) := (ops k).append fun b hb =>
  (List.mem_cons.1 hb).elim (· ▸ h) (ops 17 b)
theorem kind_hashIn (w : U64) (m) : kindOf (hashIn w.bv m) = kd w := by
  rw [kindOf, hashIn, wordAt_bytes]; rfl
theorem tagged {k m} {w : U64} (h : A (kd w)) : Only A (Cost.ask k (hashIn w.bv m)) := ask (kind_hashIn .. ▸ h)
end Only

/-- At most `n` strings have a kind outside `A`. -/
def Most (A : ℕ → Prop) (n : ℕ) (t : Trace) : Prop :=
  ∀ w : List Byte → ℕ, (∀ b, w b ≤ 1) → (∀ b, A (kindOf b) → w b = 0) → ((asked t).map w).sum ≤ n

namespace Most
variable {α : Type} {A : ℕ → Prop} {t s : Trace} {n k : ℕ}

theorem of (h : Only A t) : Most A n t := fun _ _ z =>
  (List.sum_eq_zero (by simpa using fun b hb => z b (h b hb))).trans_le (Nat.zero_le _)
theorem length (h : (asked t).length ≤ n) : Most A n t := fun _ o _ =>
  (List.sum_le_card_nsmul _ 1 (by simpa using fun b _ => o b)).trans (by simpa)
theorem mono (h : Most A n t) (l : n ≤ k) : Most A k t := fun w o z => (h w o z).trans l
theorem append (h : Most A n t) (h' : Most A k s) : Most A (n + k) (t ++ s) := fun w o z => by
  rw [asked_append, List.map_append, List.sum_append]; exact add_le_add (h w o z) (h' w o z)
theorem pre (h : Only A t) (h' : Most A n s) : Most A n (Tr.pre t s) :=
  ((of (n := 0) h).append h').mono (zero_add _).le
theorem arm {i : ℕ} (h : Most A n t) : Most A n (Tr.arm i t) := h
theorem call (h : Most A n t) : Most A n (Tr.call t) := (h.append (s := [.ret]) (k := 0) (of .nil) :)
theorem seq {m : Result α} {u : α → Trace} (h : Most A n t) (h' : ∀ a, m = ok a → Most A k (u a)) :
    Most A (n + k) (Tr.seq t m u) := h.append (by
  unfold Tr.after; split
  exacts [h' _ (Result.match.isOk.1 ‹_›), of .nil])
theorem seqL {m : Result α} {u : α → Trace} (h : Most A n t) (h' : ∀ a, m = ok a → Only A (u a)) :
    Most A n (Tr.seq t m u) := seq (k := 0) h fun a e => of (h' a e)
theorem seqR {m : Result α} {u : α → Trace} (h : Only A t) (h' : ∀ a, m = ok a → Most A n (u a)) :
    Most A n (Tr.seq t m u) := (seq (of (n := 0) h) h').mono (zero_add _).le
theorem ite {c : Prop} [Decidable c] (h : c → Most A n t) (h' : ¬ c → Most A n s) : Most A n (ite c t s) := by
  split
  exacts [h ‹_›, h' ‹_›]
end Most

def After {α β : Type} (I : α → Prop) (P : β → Prop) : ControlFlow α β → Prop
  | .cont y => I y
  | .done y => P y

theorem Iter.keeps {α β : Type} {body : α → Result (ControlFlow α β)} {I P x xs y} (i : Iter body x xs y)
    (h : ∀ a, I a → Ret (body a) (After I P)) (h₀ : I x) : (∀ a ∈ xs, I a) ∧ P y := by
  induction i with
  | done e => exact ⟨by simpa using h₀, h _ h₀ _ e⟩
  | cont e _ ih => have := ih (h _ h₀ _ e); exact ⟨by simpa using ⟨h₀, this.1⟩, this.2⟩

theorem Only.loop {α β : Type} {A} (I : α → Prop) {body : α → Result (ControlFlow α β)} {bt : α → Trace} {x : α}
    (h₀ : I x) (h : ∀ a, I a → Only A (bt a)) (h' : ∀ a, I a → Ret (body a) (After I fun _ => True)) :
    Only A (Tr.loop body bt x) := by
  by_cases e : ∃ y, Std.loop body x = ok y
  · obtain ⟨xs, i⟩ := Iter.of_ok e.choose_spec
    rw [i.tr]; exact .flatMap fun a ha => h a ((i.keeps h' h₀).1 a ha)
  · rw [Tr.loop_nil _ e]; exact .nil

theorem Only.loop₀ {α β : Type} {A} {body : α → Result (ControlFlow α β)} {bt : α → Trace} {x : α}
    (h : ∀ a, Only A (bt a)) : Only A (Tr.loop body bt x) :=
  .loop (fun _ => True) trivial (fun a _ => h a) fun _ _ r _ => by cases r <;> trivial

namespace Ret
variable {α β : Type} {P : β → Prop}
theorem pure {a : β} (h : P a) : Ret (ok a) P := fun _ e => Result.ok_injective e ▸ h
theorem fail {e} : Ret (fail e) P := fun _ e => by simp at e
theorem bind {m : Result α} {k : α → Result β} (h : ∀ a, m = ok a → Ret (k a) P) : Ret (m >>= k) P := fun _ e =>
  have ⟨a, x, y⟩ := bind_eq_ok e; h a x _ y
theorem last {m : Result β} (h : ∀ a, m = ok a → P a) : Ret m P := h
theorem ite {c : Prop} [Decidable c] {m m' : Result β} (h : c → Ret m P) (h' : ¬ c → Ret m' P) :
    Ret (ite c m m') P := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem bindIte {c : Prop} [Decidable c] {m m' : Result α} {k : α → Result β} (h : c → Ret (m >>= k) P)
    (h' : ¬ c → Ret (m' >>= k) P) : Ret (_root_.ite c m m' >>= k) P := by
  split
  exacts [h ‹_›, h' ‹_›]
theorem iteThen {c : Prop} [Decidable c] {m m' : Result β} (h : c → Ret m P) (h' : ¬ c → Ret m' P) :
    ∀ a, _root_.ite c m m' = ok a → P a := ite h h'
theorem loop (I : α → Prop) {body : α → Result (ControlFlow α β)} {x} (h₀ : I x)
    (h : ∀ a, I a → Ret (body a) (After I P)) : Ret (Std.loop body x) P := fun _ e =>
  have ⟨_, i⟩ := Iter.of_ok e; (i.keeps h h₀).2
end Ret
end Sylvanite.Leak
