import Sponge.Spend
import Sponge.FiveStmt
/-! Rules for the count of calls of the permutation. -/
namespace Threshold.Sponge.Five
open Skel Skel.Dist Skel.Prog
open E2E (Y bytesOf)
variable {α β : Type} {fit : XQ → Prop} {O : XQ → Y} {l l' : List XQ} {n m : Nat}

theorem Covered.nil (n : Nat) : Covered [] n := ⟨[], nofun, Nat.zero_le _⟩
theorem Covered.le (h : Covered l n) (hn : n ≤ m) : Covered l m := h.imp fun _ c => ⟨c.1, Nat.le_trans c.2 hn⟩
theorem Covered.sub (h : Covered l n) (hl : ∀ p ∈ l', p ∈ l) : Covered l' n := h.imp fun _ c => ⟨fun p hp => c.1 p (hl p hp), c.2⟩
theorem Covered.append (h : Covered l n) (h' : Covered l' m) : Covered (l ++ l') (n + m) := by
  obtain ⟨C, a, b⟩ := h
  obtain ⟨C', a', b'⟩ := h'
  refine ⟨C ++ C', fun p hp => ?_, by rw [List.map_append, List.sum_append]; omega⟩
  rcases List.mem_append.1 hp with k | k
  · exact (a p k).imp fun _ x => ⟨x.1, List.mem_append_left _ x.2⟩
  · exact (a' p k).imp fun _ x => ⟨x.1, List.mem_append_right _ x.2⟩
variable {P P' : α → Prop} {Q : β → Prop} {T : Orc α}
/-- The general rule: what holds at the ends. -/
theorem Spends.imp {k k' : List XQ} (h : Spends fit O P T k n)
    (e : ∀ a u, Covered (u ++ k) n → P a → Covered (u ++ k') m ∧ P' a) : Spends fit O P' T k' m := by
  induction T generalizing k k' with
  | ret a => exact e a [] h.1 h.2
  | ask p f ih => exact ⟨h.1, ih _ h.2 fun a u => by simpa using e a (u ++ [p])⟩
  | coin d f ih => exact fun b hb => ih b (h b hb) e
theorem Spends.mono (h : Spends fit O P T l n) (hn : n ≤ m) (hP : ∀ a, P a → P' a) : Spends fit O P' T l m :=
  h.imp fun a _ c p => ⟨c.le hn, hP a p⟩
theorem Spends.grow (h : Spends fit O P T l n) (h' : Covered l' m) : Spends fit O P T (l ++ l') (n + m) :=
  h.imp fun _ _ c p => ⟨List.append_assoc .. ▸ c.append h', p⟩
theorem Spends.bind' {f : α → Orc β} {N : Nat} (h : Spends fit O P T l n) (hf : ∀ a u, P a → Covered u n → Spends fit O Q (f a) u N) :
    Spends fit O Q (T.bind f) l N := by
  induction T generalizing l with
  | ret a => exact hf a l h.2 h.1
  | ask p g ih => exact ⟨h.1, ih _ h.2⟩
  | coin d g ih => exact fun b hb => ih b (h b hb)
/-- Costs add. -/
theorem Spends.bind {f : α → Orc β} (h : Spends fit O P T l n) (hf : ∀ a, P a → Spends fit O Q (f a) [] m) : Spends fit O Q (T.bind f) l (n + m) :=
  h.bind' fun a _ p c => Nat.add_comm m n ▸ (hf a p).grow c
theorem Spends.ret {a : α} (h : P a) (n : Nat) : Spends fit O P (.ret a) [] n := ⟨.nil n, h⟩
theorem Spends.map {f : α → β} (h : Spends fit O (fun a => Q (f a)) T l n) : Spends fit O Q (T.map f) l n :=
  h.bind (m := 0) fun _ p => .ret p 0
theorem Spends.coin {γ : Type} {d : Dist γ} {k : γ → Orc α} (h : ∀ b, d.Supp b → Spends fit O P (k b) l n) : Spends fit O P (.coin d k) l n := h
/-- On short inputs, and for SHAKE256 and cSHAKE256, the calls are those of the three functions. -/
theorem calls_plain {d : Dom} {x : Bytes} (h : d = .shake128 → x.length < 168) (j : Nat) : calls (d, x, j) = Sponge.calls (d, x, j) := by
  have c : ¬(d = .shake128 ∧ 168 ≤ x.length) := fun k => Nat.not_le.2 (h k.1) k.2
  simp only [calls, Sponge.calls, rate, padded, if_neg c]
theorem fit_of {p : XQ} (h : Short p) : Fit p := ⟨h.1, fun e => .inl (h.2 e)⟩
theorem covered_short {l : List XQ} (hl : ∀ p ∈ l, Short p) (h : Sponge.Covered l n) : Covered l n := by
  obtain ⟨C, a, b⟩ := h
  refine ⟨C.filter fun c => c.1 = .shake128 → c.2.1.length < 168, fun p hp => (a p hp).imp fun j x =>
    ⟨x.1, List.mem_filter.2 ⟨x.2, decide_eq_true (hl p hp).2⟩⟩, Nat.le_trans ?_ b⟩
  clear a b
  induction C with
  | nil => exact Nat.le_refl _
  | cons c C ih =>
    rw [List.filter_cons, List.map_cons, List.sum_cons]
    split
    · rename_i k
      rw [List.map_cons, List.sum_cons, show calls c = Sponge.calls c from calls_plain (of_decide_eq_true k) _]
      omega
    · omega
/-- What is spent on the three functions is spent on the five. -/
theorem spends_of_short (h : Sponge.Spends Short O P T l n) (hl : ∀ p ∈ l, Short p) : Spends Fit O P T l n := by
  induction T generalizing l with
  | ret a => exact ⟨covered_short hl h.1, h.2⟩
  | ask p k ih => exact ⟨fit_of h.1, ih _ h.2 (List.forall_mem_cons.2 ⟨h.1, hl⟩)⟩
  | coin d k ih => exact fun b hb => ih b (h b hb) hl
end Threshold.Sponge.Five
