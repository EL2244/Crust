import Sponge.Stmt
import Oracle.Under
/-! Rules for the count of calls of the permutation. -/
namespace Threshold.Sponge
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
/-- All chunks up to j of one stream. -/
theorem Covered.one {d x j} (h : ∀ p ∈ l, p.1 = d ∧ p.2.1 = x ∧ p.2.2 ≤ j) : Covered l (calls (d, x, j)) :=
  ⟨[(d, x, j)], fun p hp => ⟨j, (h p hp).2.2, by rw [(h p hp).1, (h p hp).2.1]; exact List.mem_cons_self⟩, by simp⟩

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
/-- With the value of T known. -/
theorem Spends.gives {a : α} (g : Gives O T a) (h : Spends fit O P T l n) (ha : P' a) : Spends fit O P' T l n := by
  induction T generalizing l with
  | ret b => cases g; exact ⟨h.1, ha⟩
  | ask p k ih => exact ⟨h.1, ih _ g h.2⟩
  | coin d k ih => exact g.elim
theorem Spends.mapM {f : α → Orc β} {R : α → β → Prop} {c : α → Nat} (u : List α) (h : ∀ a ∈ u, Spends fit O (R a) (f a) [] (c a)) :
    Spends fit O (fun v => v.length = u.length ∧ ∀ b ∈ v, ∃ a ∈ u, R a b) (u.mapM f) [] (u.map c).sum := by
  induction u with
  | nil => exact .ret ⟨rfl, nofun⟩ _
  | cons a u ih =>
    rw [Orc.mapM_cons', List.map_cons, List.sum_cons]
    refine (h a List.mem_cons_self).bind fun b hb => .map ((ih fun x hx => h x (List.mem_cons_of_mem _ hx)).mono (Nat.le_refl _)
      fun v hv => ⟨congrArg (· + 1) hv.1, List.forall_mem_cons.2 ⟨⟨a, List.mem_cons_self, hb⟩, fun y hy => ?_⟩⟩)
    exact (hv.2 y hy).imp fun _ x => ⟨List.mem_cons_of_mem _ x.1, x.2⟩
theorem Spends.mapM_le {f : α → Orc β} {c : Nat} (u : List α) (h : ∀ a ∈ u, Spends fit O Q (f a) [] c) :
    Spends fit O (fun v => v.length = u.length ∧ ∀ b ∈ v, Q b) (u.mapM f) [] (u.length * c) :=
  (Spends.mapM (R := fun _ => Q) (c := fun _ => c) u h).mono (by simp [List.map_const', List.sum_replicate_nat]) fun _ hv => ⟨hv.1, fun b hb => (hv.2 b hb).elim fun _ x => x.2⟩
theorem spends_askAll (u : List XQ) (hu : ∀ p ∈ u, fit p) (h : Covered (u.reverse ++ l) n) :
    Spends fit O (fun _ => True) (Vecs.askAll u) l n := by
  induction u generalizing l with
  | nil => exact ⟨h, trivial⟩
  | cons p u ih =>
    refine ⟨hu p List.mem_cons_self, Spends.map (ih (fun x hx => hu x (List.mem_cons_of_mem _ hx)) ?_)⟩
    simpa using h

/-- The calls for n bytes of output of d on an input of len bytes. -/
def hashCost (d : Dom) (len n : Nat) : Nat :=
  (len + if d = .cshake then 136 else 0) / rate d + 1 + (64 * ((n + 63) / 64) - 1) / rate d
theorem spend_pad {r : Nat} (hr : 0 < r) {s : Nat} (hs : 0 < s ∧ s < 128) (M : Bytes) : (Keccak.pad r s M).length / r = M.length / r + 1 := by
  have hm := Nat.mod_lt M.length hr
  have hdm := Nat.div_add_mod M.length r
  have e : (Keccak.pad r s M).length = (M.length / r + 1) * r := by
    rw [Nat.succ_mul, Nat.mul_comm]; rw [Keccak.pad_eq hr hs]; simp only [List.length_append]; split <;> simp <;> omega
  rw [e, Nat.mul_div_cancel _ hr]
theorem spend_prefix : Keccak.cshakePrefix.length = 136 := Keccak.prefix_length
theorem calls_eq (d : Dom) (x : Bytes) (j : Nat) :
    calls (d, x, j) = (x.length + if d = .cshake then 136 else 0) / rate d + 1 + (64 * j + 63) / rate d := by
  cases d
  · show (Keccak.pad 136 0x1F x).length / 136 + _ = _; rw [spend_pad (s := _) (by decide) (by decide)]; rfl
  · show (Keccak.pad 168 0x1F x).length / 168 + _ = _; rw [spend_pad (s := _) (by decide) (by decide)]; rfl
  · show (Keccak.pad 136 0x04 _).length / 136 + _ = _
    rw [spend_pad (s := _) (by decide) (by decide), List.length_append, spend_prefix, Nat.add_comm 136]; rfl
theorem hashCost_mono (d : Dom) {a a' b b' : Nat} (h : a ≤ a') (h' : b ≤ b') : hashCost d a b ≤ hashCost d a' b' := by
  cases d <;> simp [hashCost, rate] <;> omega
theorem hashCost_add (d : Dom) (a k b : Nat) : hashCost d (a + k) b ≤ hashCost d a b + 1 + k / 136 := by
  cases d <;> simp [hashCost, rate] <;> omega
theorem covered_pts (d : Dom) (x : Bytes) (k : Nat) (u : List XQ) (hu : ∀ p ∈ u, p ∈ Orc.pts d x ((k + 63) / 64)) :
    Covered u (hashCost d x.length k) := by
  have c : Covered u (calls (d, x, (k + 63) / 64 - 1)) := .one fun p hp => by
    have := Orc.mem_pts.1 (hu p hp); exact ⟨this.1, this.2.1, by omega⟩
  by_cases z : k = 0
  · subst z
    exact (Covered.nil _).sub fun p hp => by have := (Orc.mem_pts.1 (hu p hp)).2.2; omega
  · rwa [calls_eq, show 64 * ((k + 63) / 64 - 1) + 63 = 64 * ((k + 63) / 64) - 1 by omega] at c
/-- A call of a function. -/
theorem spends_hash (O : XQ → Y) (d : Dom) {x : Bytes} (hx : ∀ j, fit (d, x, j)) (k : Nat) :
    Spends fit O (fun y => y = Lang.stream O d x k) (hash d x k) [] (hashCost d x.length k) := by
  refine Spends.gives (P := fun _ => True) (Lang.hash_gives O d x k) ?_ rfl
  rw [Orc.hash_eq]
  refine .map (spends_askAll _ (fun ⟨a, b, j⟩ hp => ?_) (covered_pts d x k _ (by simp)))
  obtain ⟨rfl, rfl, -⟩ : a = d ∧ b = x ∧ _ := Orc.mem_pts.1 hp
  exact hx j
theorem spends_hash' (O : XQ → Y) (d : Dom) {x : Bytes} (hx : ∀ j, fit (d, x, j)) (k : Nat) {len : Nat} (h : x.length ≤ len) :
    Spends fit O (fun y => y.length = k ∧ IsBytes y) (hash d x k) [] (hashCost d len k) :=
  (spends_hash O d hx k).mono (hashCost_mono d h (Nat.le_refl _)) fun _ e => e ▸ ⟨Lang.length_stream .., Lang.stream_lt _ _ _ _⟩
theorem short_of {d : Dom} {x : Bytes} (hx : IsBytes x) (h : d = .shake128 → x.length < 168) (j : Nat) : Short (d, x, j) := ⟨hx, h⟩
theorem spends_short (O : XQ → Y) (d : Dom) {x : Bytes} (hx : IsBytes x) (k : Nat) {len : Nat} (h : x.length ≤ len)
    (h' : d = .shake128 → len < 168) : Spends Short O (fun y => y.length = k ∧ IsBytes y) (hash d x k) [] (hashCost d len k) :=
  spends_hash' O d (short_of hx fun e => Nat.lt_of_le_of_lt h (h' e)) k h
end Threshold.Sponge
