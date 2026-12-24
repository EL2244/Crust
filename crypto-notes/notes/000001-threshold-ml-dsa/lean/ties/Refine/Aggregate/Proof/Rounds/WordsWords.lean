import Aggregate.Outer.Proof.Reader.RefWalk
open Aggregate.Iop.WordReading

namespace Aggregate.Reader
open Classical Finset Aggregate.Iop Aggregate.Iop.Compile Aggregate.Iop.CompileOuter Aggregate.Iop.WordReading
open Aggregate.Iop.Fields (K E2 E4)

def _root_.Refine.Aggregate.rd {C : Type} (d : Decode C) (f : ℕ → Word) : C := d.run fun i => f i

section Readings
variable {A B : Type} (f : ℕ → Word)

theorem _root_.Refine.Aggregate.rd_congr (d : Decode A) {f f' : ℕ → Word} (h : ∀ i < d.w, f i = f' i) : Refine.Aggregate.rd d f = Refine.Aggregate.rd d f' :=
  congrArg d.run (funext fun i => h i i.2)

theorem _root_.Refine.Aggregate.rd_elem : Refine.Aggregate.rd (Decode.elem e2) f = e2 (f 0, f 1) := rfl
theorem _root_.Refine.Aggregate.rd_pair (a : Decode A) (b : Decode B) : Refine.Aggregate.rd (a.pair b) f = (Refine.Aggregate.rd a f, Refine.Aggregate.rd b fun i => f (a.w + i)) := rfl
theorem _root_.Refine.Aggregate.rd_map (a : Decode A) (h : A → B) : Refine.Aggregate.rd (WordReading.map a h) f = h (Refine.Aggregate.rd a f) := rfl
theorem _root_.Refine.Aggregate.rd_quad (j : Fin 4) : Refine.Aggregate.rd quad f j = f j := congrArg f (by simp [Decode.word])
theorem _root_.Refine.Aggregate.rd_reads (n : ℕ) (i : Fin n) : Refine.Aggregate.rd (reads e2 n) f i = e2 (f (2 * i), f (2 * i + 1)) := by
  rw [Nat.mul_comm]; rfl
theorem _root_.Refine.Aggregate.rd_list (n : ℕ) (i : Fin n) : Refine.Aggregate.rd (list e2 n) f i = e2 (f i, f (n + i)) := rfl
theorem _root_.Refine.Aggregate.rd_two : Refine.Aggregate.rd (two e2) f = (e2 (f 0, f 1), e2 (f 2, f 3)) := rfl
theorem _root_.Refine.Aggregate.rd_three : Refine.Aggregate.rd (three e2) f = (e2 (f 0, f 1), e2 (f 2, f 3), e2 (f 4, f 5)) := rfl
theorem _root_.Refine.Aggregate.rd_four : Refine.Aggregate.rd (four e2) f = (e2 (f 0, f 1), e2 (f 2, f 3), e2 (f 4, f 5), e2 (f 6, f 7)) := rfl
theorem _root_.Refine.Aggregate.rd_points (n : ℕ) (s : Fin n) :
    Refine.Aggregate.rd (Decode.points e2 n) f s = (e2 (f (4 * s), f (4 * s + 1)), e2 (f (4 * s + 2), f (4 * s + 3))) := by
  rw [Nat.mul_comm]; rfl
theorem _root_.Refine.Aggregate.w_word : Decode.word.w = 1 := rfl
theorem _root_.Refine.Aggregate.w_elem : (Decode.elem e2).w = 2 := rfl
theorem _root_.Refine.Aggregate.w_pair (a : Decode A) (b : Decode B) : (a.pair b).w = a.w + b.w := rfl
theorem _root_.Refine.Aggregate.w_pi (m : ℕ) (a : Decode A) : (Decode.pi m a).w = m * a.w := rfl
theorem _root_.Refine.Aggregate.w_map (a : Decode A) (h : A → B) : (WordReading.map a h).w = a.w := rfl
theorem _root_.Refine.Aggregate.w_reads (n : ℕ) : (reads e2 n).w = 2 * n := Nat.mul_comm _ _
theorem _root_.Refine.Aggregate.w_list (n : ℕ) : (list e2 n).w = 2 * n := (Nat.two_mul n).symm
theorem _root_.Refine.Aggregate.w_points (n : ℕ) : (Decode.points e2 n).w = 4 * n := Nat.mul_comm _ _
theorem _root_.Refine.Aggregate.w_rows (t depth : ℕ) : (Decode.rows t depth).w = (t + 1) / 2 := rfl

end Readings

theorem _root_.Refine.Aggregate.pt_append_left {E : Type} [Zero E] (x y : List E) {i : ℕ} (h : i < x.length) : pt (x ++ y) i = pt x i :=
  List.getD_append _ _ _ _ h
theorem _root_.Refine.Aggregate.pt_append_right {E : Type} [Zero E] (x y : List E) (i : ℕ) : pt (x ++ y) (x.length + i) = pt y i := by
  rw [pt, List.getD_append_right _ _ _ _ (Nat.le_add_right _ _), Nat.add_sub_cancel_left]; rfl
theorem _root_.Refine.Aggregate.pt_take {E : Type} [Zero E] (x : List E) {n i : ℕ} (h : i < n) : pt (x.take n) i = pt x i := by
  simp [pt, List.getD_eq_getElem?_getD, h]

theorem _root_.Refine.Aggregate.pt_ofFn {n : ℕ} (v : Fin n → E2) : pt (List.ofFn v) = pt0 v := funext fun i => by
  by_cases h : i < n <;> simp [pt, pt0, List.getD_eq_getElem?_getD, h]
theorem _root_.Refine.Aggregate.ofFn_pt {E : Type} [Zero E] {l : List E} {n : ℕ} (h : l.length = n) : (List.ofFn fun i : Fin n => pt l i) = l := by
  subst h
  simp [pt, List.getD_eq_getElem?_getD]
theorem _root_.Refine.Aggregate.pt0_pt {l : List E2} {n : ℕ} (h : l.length = n) : pt0 (fun i : Fin n => pt l i) = pt l := by
  rw [← Refine.Aggregate.pt_ofFn, Refine.Aggregate.ofFn_pt h]

theorem _root_.Refine.Aggregate.bind_of_ret {A B : Type} {a : Act A} {t t' : Tx} {x : A} (h : a t = .ret (some (x, t'))) (k : A → Act B) :
    (a >>= k) t = k x t' := by rw [Act.bind_apply, h]; rfl
theorem _root_.Refine.Aggregate.bind_of_none {A B : Type} {a : Act A} {t : Tx} (h : a t = .ret none) (k : A → Act B) :
    (a >>= k) t = .ret none := by rw [Act.bind_apply, h]; rfl
theorem _root_.Refine.Aggregate.bind_of_call {A B : Type} {a : Act A} {t : Tx} {c : Cell Srt} {f : Val → A × Tx}
    (h : a t = .call c fun u => .ret (some (f u))) (k : A → Act B) :
    (a >>= k) t = .call c fun u => k (f u).1 (f u).2 := by rw [Act.bind_apply, h]; rfl

def _root_.Refine.Aggregate.times {A : Type} (a : Act A) : ℕ → Act (List A)
  | 0 => pure []
  | n + 1 => do
    let l ← times a n
    let x ← a
    pure (l ++ [x])

theorem _root_.Refine.Aggregate.times_one {A : Type} (a : Act A) : Refine.Aggregate.times a 1 = a >>= fun x => pure [x] := by simp [Refine.Aggregate.times]

theorem _root_.Refine.Aggregate.times_add {A : Type} (a : Act A) (m : ℕ) :
    ∀ n, Refine.Aggregate.times a (m + n) = Refine.Aggregate.times a m >>= fun x => Refine.Aggregate.times a n >>= fun y => pure (x ++ y)
  | 0 => by simp [Refine.Aggregate.times]
  | n + 1 => by
      rw [← Nat.add_assoc, Refine.Aggregate.times, times_add a m n]
      simp only [Refine.Aggregate.times, bind_assoc, pure_bind, List.append_assoc]

theorem _root_.Refine.Aggregate.times_congr {A : Type} (a : Act A) : ∀ (n : ℕ) {B : Type} {k k' : List A → Act B},
    (∀ l, l.length = n → k l = k' l) → Refine.Aggregate.times a n >>= k = Refine.Aggregate.times a n >>= k'
  | 0, _, _, _, h => by simp only [Refine.Aggregate.times, pure_bind, h [] rfl]
  | n + 1, _, _, _, h => by
      simp only [Refine.Aggregate.times, bind_assoc, pure_bind]
      exact times_congr a n fun l hl => congrArg _ (funext fun x => h _ (by simp [hl]))

structure _root_.Refine.Aggregate.Source (s : ℕ → Act (List Word)) : Prop where
  zero : s 0 = pure []
  add : ∀ a b, s (a + b) = s a >>= fun x => s b >>= fun y => pure (x ++ y)
  len : ∀ (n : ℕ) {B : Type} {k k' : List Word → Act B}, (∀ l, l.length = n → k l = k' l) → s n >>= k = s n >>= k'

def _root_.Refine.Aggregate.via {C : Type} (s : ℕ → Act (List Word)) (d : Decode C) : Act C := s d.w >>= fun w => pure (Refine.Aggregate.rd d (pt w))

section Via
variable {s : ℕ → Act (List Word)} (hs : Refine.Aggregate.Source s) {A B : Type}
include hs

theorem _root_.Refine.Aggregate.via_pair (a : Decode A) (b : Decode B) :
    Refine.Aggregate.via s (a.pair b) = Refine.Aggregate.via s a >>= fun x => Refine.Aggregate.via s b >>= fun y => pure (x, y) := by
  simp only [Refine.Aggregate.via, Refine.Aggregate.w_pair, hs.add, bind_assoc, pure_bind]
  refine hs.len _ fun x hx => congrArg _ (funext fun y => ?_)
  rw [Refine.Aggregate.rd_pair, Refine.Aggregate.rd_congr a fun i hi => Refine.Aggregate.pt_append_left x y (hx ▸ hi),
    Refine.Aggregate.rd_congr b fun i _ => hx ▸ Refine.Aggregate.pt_append_right x y i]

omit hs in
theorem _root_.Refine.Aggregate.via_map (a : Decode A) (h : A → B) : Refine.Aggregate.via s (WordReading.map a h) = Refine.Aggregate.via s a >>= fun x => pure (h x) := by
  simp only [Refine.Aggregate.via, bind_assoc, pure_bind, Refine.Aggregate.w_map, Refine.Aggregate.rd_map]

theorem _root_.Refine.Aggregate.via_pi_list (a : Decode A) :
    ∀ m, (Refine.Aggregate.via s (Decode.pi m a) >>= fun v => pure (List.ofFn v)) = Refine.Aggregate.times (Refine.Aggregate.via s a) m
  | 0 => by simp [Refine.Aggregate.via, Refine.Aggregate.w_pi, hs.zero, Refine.Aggregate.times]
  | m + 1 => by
      rw [Refine.Aggregate.times, ← via_pi_list a m]
      simp only [Refine.Aggregate.via, Refine.Aggregate.w_pi, Nat.succ_mul, hs.add, bind_assoc, pure_bind]
      refine hs.len _ fun x hx => congrArg _ (funext fun y => congrArg _ ?_)
      rw [List.ofFn_succ', List.concat_eq_append]
      refine congrArg₂ _ (congrArg _ (funext fun i => ?_)) (congrArg (fun z => [z]) ?_)
      · refine Refine.Aggregate.rd_congr a fun j hj => Refine.Aggregate.pt_append_left x y ?_
        have := Nat.mul_le_mul_right a.w (Nat.succ_le_of_lt i.2)
        rw [Nat.succ_mul] at this
        show i.val * a.w + j < _
        omega
      · show (Refine.Aggregate.rd a fun j => pt (x ++ y) (m * a.w + j)) = _
        exact Refine.Aggregate.rd_congr a fun j _ => by rw [← hx, Refine.Aggregate.pt_append_right]

theorem _root_.Refine.Aggregate.via_pi (m : ℕ) (a : Decode A) (z : A) :
    Refine.Aggregate.via s (Decode.pi m a) = Refine.Aggregate.times (Refine.Aggregate.via s a) m >>= fun l => pure fun i : Fin m => l.getD i z := by
  rw [← Refine.Aggregate.via_pi_list hs, bind_assoc]
  simp [List.getD_eq_getElem?_getD]

end Via

def Tx.took (t : Tx) (n : ℕ) : Tx := { t with rest := t.rest.drop n, link.msg := t.link.msg ++ t.rest.take n }

def Ref.words (n : ℕ) : Act (List Word) := do
  let w ← hint n
  absorb w
  pure w

theorem _root_.Refine.Aggregate.words_apply (n : ℕ) (t : Tx) :
    Ref.words n t = .ret (if n ≤ t.rest.length then some (t.rest.take n, t.took n) else none) := by
  rw [Ref.words, Act.bind_apply, hint]
  split <;> rfl

theorem _root_.Refine.Aggregate.words_bind {B : Type} (n : ℕ) (k : List Word → Act B) (t : Tx) :
    (Ref.words n >>= k) t = if n ≤ t.rest.length then k (t.rest.take n) (t.took n) else .ret none := by
  rw [Act.bind_apply, Refine.Aggregate.words_apply]
  split <;> rfl

theorem _root_.Refine.Aggregate.source_words : Refine.Aggregate.Source Ref.words where
  zero := funext fun t => by
    rw [Refine.Aggregate.words_apply, if_pos (Nat.zero_le _), Tx.took]
    simp only [List.take_zero, List.drop_zero, List.append_nil]
    rfl
  add a b := funext fun t => by
    rw [Refine.Aggregate.words_apply, Refine.Aggregate.words_bind]
    by_cases ha : a ≤ t.rest.length
    · have e : (t.took a).rest.length = t.rest.length - a := List.length_drop
      rw [if_pos ha, Refine.Aggregate.words_bind, e]
      by_cases hb : a + b ≤ t.rest.length
      · rw [if_pos hb, if_pos (by omega)]
        simp only [Tx.took, List.take_add, List.drop_drop, List.append_assoc]
        rfl
      · rw [if_neg hb, if_neg (by omega)]
    · rw [if_neg ha, if_neg (by omega)]
  len n _ _ _ h := funext fun t => by
    rw [Refine.Aggregate.words_bind, Refine.Aggregate.words_bind]
    split
    · rw [h _ (List.length_take_of_le ‹_›)]
    · rfl

theorem _root_.Refine.Aggregate.recv_eq {M : Type} (d : Decode M) : recv d = Refine.Aggregate.via Ref.words d := by
  simp only [recv, Refine.Aggregate.via, Ref.words, bind_assoc, pure_bind]
  rfl

theorem _root_.Refine.Aggregate.on_hint (n : ℕ) (g) (t : Tx) : (hint n).on g t =
    if n ≤ t.rest.length then some (t.rest.take n, { t with rest := t.rest.drop n }) else none := rfl
theorem _root_.Refine.Aggregate.on_words (n : ℕ) (g) (t : Tx) :
    (Ref.words n).on g t = if n ≤ t.rest.length then some (t.rest.take n, t.took n) else none := by
  rw [Act.on, Refine.Aggregate.words_apply]; rfl
theorem _root_.Refine.Aggregate.recv_apply {M : Type} (d : Decode M) (t : Tx) :
    recv d t = .ret (if d.w ≤ t.rest.length then some (Refine.Aggregate.rd d (pt t.rest), t.took d.w) else none) := by
  rw [Refine.Aggregate.recv_eq, Refine.Aggregate.via, Refine.Aggregate.words_bind]
  split
  · rw [Refine.Aggregate.rd_congr d fun i hi => Refine.Aggregate.pt_take t.rest hi]; rfl
  · rfl
theorem _root_.Refine.Aggregate.on_recv {M : Type} (d : Decode M) (g) (t : Tx) :
    (recv d).on g t = if d.w ≤ t.rest.length then some (Refine.Aggregate.rd d (pt t.rest), t.took d.w) else none := by
  rw [Act.on, Refine.Aggregate.recv_apply]; rfl

noncomputable def Ref.read : Act E2 := recv (Decode.elem e2)

theorem _root_.Refine.Aggregate.recv_pair {A B : Type} (a : Decode A) (b : Decode B) :
    recv (a.pair b) = recv a >>= fun x => recv b >>= fun y => pure (x, y) := by
  simp only [Refine.Aggregate.recv_eq, Refine.Aggregate.via_pair Refine.Aggregate.source_words]
theorem _root_.Refine.Aggregate.recv_map {A B : Type} (a : Decode A) (h : A → B) : recv (WordReading.map a h) = recv a >>= fun x => pure (h x) := by
  simp only [Refine.Aggregate.recv_eq, Refine.Aggregate.via_map]
theorem _root_.Refine.Aggregate.recv_pi {A : Type} (m : ℕ) (a : Decode A) (z : A) :
    recv (Decode.pi m a) = Refine.Aggregate.times (recv a) m >>= fun l => pure fun i : Fin m => l.getD i z := by
  simp only [Refine.Aggregate.recv_eq, Refine.Aggregate.via_pi Refine.Aggregate.source_words m a z]
theorem _root_.Refine.Aggregate.recv_reads (n : ℕ) : recv (reads e2 n) = Refine.Aggregate.times Ref.read n >>= fun l => pure fun i : Fin n => pt l i :=
  Refine.Aggregate.recv_pi n _ 0
theorem _root_.Refine.Aggregate.recv_two : recv (two e2) = Ref.read >>= fun a => Ref.read >>= fun b => pure (a, b) := Refine.Aggregate.recv_pair _ _
theorem _root_.Refine.Aggregate.recv_three :
    recv (three e2) = Ref.read >>= fun a => Ref.read >>= fun b => Ref.read >>= fun c => pure (a, b, c) := by
  simp only [three, Refine.Aggregate.recv_pair, Refine.Aggregate.recv_two, bind_assoc, pure_bind, Ref.read]
theorem _root_.Refine.Aggregate.hint_add (a b : ℕ) : hint (a + b) = hint a >>= fun x => hint b >>= fun y => pure (x ++ y) :=
  funext fun t => by
    simp only [Act.bind_apply, hint]
    by_cases ha : a ≤ t.rest.length
    · rw [if_pos ha]
      by_cases hb : a + b ≤ t.rest.length
      · have : b ≤ t.rest.length - a := by omega
        simp [Calls.bind, hb, this, List.take_add, pure]
      · have : ¬ b ≤ t.rest.length - a := by omega
        simp [Calls.bind, hb, this]
    · rw [if_neg ha, if_neg (by omega)]; rfl

def Link.fresh (l : Link) : Prop := l.msg ≠ [] ∨ l.past = none
def _root_.Refine.Aggregate.valAt (u : Val) (i : ℕ) : Word := if h : i < 110 then u ⟨i, h⟩ else 0
def Tx.drew (t : Tx) (u : Val) (n : ℕ) : Tx := { t with link := t.link.closed u (8 + n) }
def Tx.more (t : Tx) (n : ℕ) : Tx := { t with link.read := t.link.read + n }

noncomputable def Ref.word : Act Word := fun t =>
  if t.link.fresh then .call t.link.next.last fun u => .ret (some (Refine.Aggregate.valAt u 8, t.drew u 1))
  else .ret (if t.link.read < 110 then some (Refine.Aggregate.valAt t.link.val t.link.read, t.more 1) else none)

noncomputable def _root_.Refine.Aggregate.pull {C : Type} (d : Decode C) : Act C := Refine.Aggregate.via (Refine.Aggregate.times Ref.word) d
noncomputable def Ref.chal : Act E2 := do
  let a ← Ref.word
  let b ← Ref.word
  pure (e2 (a, b))
noncomputable def Ref.chals (n : ℕ) : Act (List E2) := Refine.Aggregate.times Ref.chal n
noncomputable def Ref.grind (gv : ℕ) : Act Unit := do
  nonce gv
  let w ← Ref.word
  need (passes gv w)

theorem _root_.Refine.Aggregate.source_draws : Refine.Aggregate.Source (Refine.Aggregate.times Ref.word) := ⟨rfl, Refine.Aggregate.times_add _, Refine.Aggregate.times_congr _⟩

theorem _root_.Refine.Aggregate.pull_pair {A B : Type} (a : Decode A) (b : Decode B) :
    Refine.Aggregate.pull (a.pair b) = Refine.Aggregate.pull a >>= fun x => Refine.Aggregate.pull b >>= fun y => pure (x, y) := Refine.Aggregate.via_pair Refine.Aggregate.source_draws a b
theorem _root_.Refine.Aggregate.pull_pi {A : Type} (m : ℕ) (a : Decode A) (z : A) :
    Refine.Aggregate.pull (Decode.pi m a) = Refine.Aggregate.times (Refine.Aggregate.pull a) m >>= fun l => pure fun i : Fin m => l.getD i z := Refine.Aggregate.via_pi Refine.Aggregate.source_draws m a z
theorem _root_.Refine.Aggregate.pull_word : Refine.Aggregate.pull Decode.word = Ref.word := by
  simp only [Refine.Aggregate.pull, Refine.Aggregate.via, Refine.Aggregate.w_word, Refine.Aggregate.times_one, bind_assoc, pure_bind]
  exact bind_pure _
theorem _root_.Refine.Aggregate.pull_elem : Refine.Aggregate.pull (Decode.elem e2) = Ref.chal := by
  simp only [Refine.Aggregate.pull, Refine.Aggregate.via, Refine.Aggregate.w_elem, Refine.Aggregate.times, Ref.chal, bind_assoc, pure_bind]
  rfl
theorem _root_.Refine.Aggregate.pull_elems (n : ℕ) :
    Refine.Aggregate.pull (Decode.pi n (Decode.elem e2)) = Ref.chals n >>= fun l => pure fun i : Fin n => pt l i := by
  rw [Refine.Aggregate.pull_pi n _ 0, Refine.Aggregate.pull_elem]; rfl
theorem _root_.Refine.Aggregate.pull_reads (n : ℕ) : Refine.Aggregate.pull (reads e2 n) = Ref.chals n >>= fun l => pure fun i : Fin n => pt l i :=
  Refine.Aggregate.pull_elems n
theorem _root_.Refine.Aggregate.pull_rows (t depth : ℕ) : Refine.Aggregate.pull (Decode.rows t depth) =
    Refine.Aggregate.times Ref.word ((t + 1) / 2) >>= fun l => pure (Refine.Aggregate.rd (Decode.rows t depth) (pt l)) := rfl

theorem _root_.Refine.Aggregate.not_fresh_drew (t : Tx) (u : Val) (n : ℕ) : ¬ (t.drew u n).link.fresh := by
  simp [Link.fresh, Tx.drew, Link.closed]
theorem _root_.Refine.Aggregate.fresh_took {t : Tx} {n : ℕ} (h1 : 1 ≤ n) (h : n ≤ t.rest.length) : (t.took n).link.fresh :=
  .inl fun e => by
    have := congrArg List.length e
    simp only [Tx.took, List.length_append, List.length_take, List.length_nil] at this
    omega
theorem _root_.Refine.Aggregate.drew_more (t : Tx) (u : Val) (n m : ℕ) : (t.drew u n).more m = t.drew u (n + m) := by
  simp only [Tx.more, Tx.drew, Link.closed, Nat.add_assoc]
theorem _root_.Refine.Aggregate.more_more (t : Tx) (n m : ℕ) : (t.more n).more m = t.more (n + m) := by
  simp only [Tx.more, Nat.add_assoc]

theorem _root_.Refine.Aggregate.word_fresh {t : Tx} (h : t.link.fresh) :
    Ref.word t = .call t.link.next.last fun u => .ret (some (Refine.Aggregate.valAt u 8, t.drew u 1)) := if_pos h
theorem _root_.Refine.Aggregate.word_open {t : Tx} (h : ¬ t.link.fresh) (hr : t.link.read < 110) :
    Ref.word t = .ret (some (Refine.Aggregate.valAt t.link.val t.link.read, t.more 1)) := by
  rw [Ref.word, if_neg h, if_pos hr]
theorem _root_.Refine.Aggregate.on_word_fresh {t : Tx} (h : t.link.fresh) (g) :
    Ref.word.on g t = some (Refine.Aggregate.valAt (g t.link.next.last) 8, t.drew (g t.link.next.last) 1) := by
  rw [Act.on, Refine.Aggregate.word_fresh h]; rfl
theorem _root_.Refine.Aggregate.on_word_open {t : Tx} (h : ¬ t.link.fresh) (hr : t.link.read < 110) (g) :
    Ref.word.on g t = some (Refine.Aggregate.valAt t.link.val t.link.read, t.more 1) := by
  rw [Act.on, Refine.Aggregate.word_open h hr]; rfl

theorem _root_.Refine.Aggregate.times_word_open {t : Tx} (h : ¬ t.link.fresh) : ∀ n, t.link.read + n ≤ 110 → Refine.Aggregate.times Ref.word n t =
    .ret (some ((List.range n).map fun i => Refine.Aggregate.valAt t.link.val (t.link.read + i), t.more n))
  | 0, _ => rfl
  | n + 1, hn => by
      rw [Refine.Aggregate.times, Refine.Aggregate.bind_of_ret (times_word_open h n (by omega)),
        Refine.Aggregate.bind_of_ret (Refine.Aggregate.word_open (t := t.more n) h (show t.link.read + n < 110 by omega)), Refine.Aggregate.more_more,
        List.range_succ, List.map_append]
      rfl

theorem _root_.Refine.Aggregate.pt_range {n i : ℕ} (f : ℕ → Word) (h : i < n) : pt ((List.range n).map f) i = f i := by
  simp [pt, List.getD_eq_getElem?_getD, h]

theorem _root_.Refine.Aggregate.pull_open {C : Type} (d : Decode C) {t : Tx} (h : ¬ t.link.fresh) (hr : t.link.read + d.w ≤ 110) :
    Refine.Aggregate.pull d t = .ret (some (Refine.Aggregate.rd d fun i => Refine.Aggregate.valAt t.link.val (t.link.read + i), t.more d.w)) := by
  rw [Refine.Aggregate.pull, Refine.Aggregate.via, Refine.Aggregate.bind_of_ret (Refine.Aggregate.times_word_open h _ hr), Refine.Aggregate.rd_congr d fun i hi => Refine.Aggregate.pt_range _ hi]
  rfl

theorem _root_.Refine.Aggregate.pull_fresh {C : Type} (d : Decode C) {t : Tx} (h : t.link.fresh) (h1 : 1 ≤ d.w) (hr : d.w ≤ 102) :
    Refine.Aggregate.pull d t = .call t.link.next.last fun u => .ret (some (Refine.Aggregate.rd d fun i => Refine.Aggregate.valAt u (8 + i), t.drew u d.w)) := by
  obtain ⟨n, hn⟩ : ∃ n, d.w = 1 + n := ⟨d.w - 1, by omega⟩
  rw [Refine.Aggregate.pull, Refine.Aggregate.via, hn, Refine.Aggregate.times_add, Refine.Aggregate.times_one]
  simp only [bind_assoc, pure_bind]
  rw [Refine.Aggregate.bind_of_call (Refine.Aggregate.word_fresh h)]
  refine congrArg (Calls.call _) (funext fun u => ?_)
  rw [Refine.Aggregate.bind_of_ret (Refine.Aggregate.times_word_open (Refine.Aggregate.not_fresh_drew t u 1) n (show 8 + 1 + n ≤ 110 by omega)), Refine.Aggregate.drew_more]
  refine congrArg (fun x => Calls.ret (some (x, _))) (Refine.Aggregate.rd_congr d fun i hi => ?_)
  rcases i with _ | i
  · rfl
  · exact (Refine.Aggregate.pt_range _ (show i < n by omega)).trans (congrArg (Refine.Aggregate.valAt u) (show 8 + 1 + i = _ by omega))

theorem _root_.Refine.Aggregate.on_pull_open {C : Type} (d : Decode C) {t : Tx} (h : ¬ t.link.fresh) (hr : t.link.read + d.w ≤ 110) (g) :
    (Refine.Aggregate.pull d).on g t = some (Refine.Aggregate.rd d fun i => Refine.Aggregate.valAt t.link.val (t.link.read + i), t.more d.w) := by
  rw [Act.on, Refine.Aggregate.pull_open d h hr]; rfl

theorem _root_.Refine.Aggregate.chals_eq (n : ℕ) : Ref.chals n = Refine.Aggregate.pull (reads e2 n) >>= fun v => pure (List.ofFn v) := by
  rw [Ref.chals, ← Refine.Aggregate.pull_elem]
  exact (Refine.Aggregate.via_pi_list Refine.Aggregate.source_draws _ n).symm

theorem _root_.Refine.Aggregate.on_pull_fresh {C : Type} (d : Decode C) {t : Tx} (h : t.link.fresh) (h1 : 1 ≤ d.w) (hr : d.w ≤ 102) (g) :
    (Refine.Aggregate.pull d).on g t =
      some (Refine.Aggregate.rd d fun i => Refine.Aggregate.valAt (g t.link.next.last) (8 + i), t.drew (g t.link.next.last) d.w) := by
  rw [Act.on, Refine.Aggregate.pull_fresh d h h1 hr]; rfl

theorem _root_.Refine.Aggregate.on_chal_open {t : Tx} (h : ¬ t.link.fresh) (hr : t.link.read + 2 ≤ 110) (g) : Ref.chal.on g t =
    some (e2 (Refine.Aggregate.valAt t.link.val t.link.read, Refine.Aggregate.valAt t.link.val (t.link.read + 1)), t.more 2) := by
  rw [← Refine.Aggregate.pull_elem, Refine.Aggregate.on_pull_open _ h hr]; rfl

def Tx.nonceWord (t : Tx) (gv : ℕ) : Word :=
  Fin.ofNat _ (Nat.ofDigits (2 ^ 64) (t.block.map Fin.val) / 2 ^ t.taken % 2 ^ width gv)
def Tx.nonced (t : Tx) (gv : ℕ) : Tx :=
  { t with
    taken := t.taken + width gv
    link.msg := t.link.msg ++ if gv = 0 then [] else [t.nonceWord gv] }

def Tx.short (t : Tx) (gv : ℕ) : Prop := gv ≠ 0 ∧ 64 * t.block.length < t.taken + width gv

theorem _root_.Refine.Aggregate.nonce_short {gv : ℕ} {t : Tx} (h : t.short gv) : nonce gv t = .ret none := if_pos h
theorem _root_.Refine.Aggregate.nonce_fits {gv : ℕ} {t : Tx} (h : ¬ t.short gv) : nonce gv t = .ret (some ((), t.nonced gv)) := if_neg h
theorem _root_.Refine.Aggregate.nonced_zero (t : Tx) : t.nonced 0 = t := by simp [Tx.nonced, width]
theorem _root_.Refine.Aggregate.not_short_zero (t : Tx) : ¬ t.short 0 := fun h => h.1 rfl
theorem _root_.Refine.Aggregate.fresh_nonced {gv : ℕ} (h : gv ≠ 0) (t : Tx) : (t.nonced gv).link.fresh := .inl (by simp [Tx.nonced, h])
theorem _root_.Refine.Aggregate.powG_ne_zero (deg : ℕ) : powG deg ≠ 0 := by unfold powG; omega

theorem _root_.Refine.Aggregate.draws_short {C : Type} {gv : ℕ} (d : Decode C) {t : Tx} (h : t.short gv) : draws gv d t = .ret none :=
  Refine.Aggregate.bind_of_none (Refine.Aggregate.nonce_short h) _
theorem _root_.Refine.Aggregate.draws_fits {C : Type} {gv : ℕ} {d : Decode C} {t : Tx} (hs : ¬ t.short gv) (h : d.w ≤ 102) : draws gv d t =
    .call (t.nonced gv).link.next.last fun u =>
      .ret (some (Refine.Aggregate.rd d fun i => Refine.Aggregate.valAt u (8 + i), (t.nonced gv).drew u d.w)) := by
  refine (Refine.Aggregate.bind_of_ret (Refine.Aggregate.nonce_fits hs) _).trans ((dif_pos h).trans (congrArg (Calls.call _) (funext fun u => ?_)))
  refine congrArg (fun x => Calls.ret (some (x, _))) (congrArg d.run (funext fun i => ?_))
  have hi : 8 + i.val < 110 := by have := i.2; omega
  show _ = Refine.Aggregate.valAt u (8 + i.val)
  rw [Refine.Aggregate.valAt, dif_pos hi]
  rfl

theorem _root_.Refine.Aggregate.draws_zero {C : Type} (d : Decode C) {t : Tx} (h : t.link.fresh) (h1 : 1 ≤ d.w) (hr : d.w ≤ 102) :
    draws 0 d t = Refine.Aggregate.pull d t := by
  rw [Refine.Aggregate.draws_fits (Refine.Aggregate.not_short_zero t) hr, Refine.Aggregate.nonced_zero, Refine.Aggregate.pull_fresh d h h1 hr]

theorem _root_.Refine.Aggregate.points_eq {t : Tx} (h : t.link.fresh) :
    Ref.points t = (Refine.Aggregate.pull (Decode.points e2 5) >>= fun pt => need (Distinct pt) >>= fun _ => pure pt) t := by
  rw [Ref.points, Act.bind_apply, Act.bind_apply, Refine.Aggregate.draws_zero _ h (by decide) (by decide)]

theorem _root_.Refine.Aggregate.need_bind {B : Type} (p : Prop) (k : Unit → Act B) (t : Tx) :
    (need p >>= k) t = if p then k () t else .ret none := by
  unfold need
  split <;> rfl

theorem _root_.Refine.Aggregate.grind_bind {B : Type} {gv : ℕ} (h : gv ≠ 0) (k : Unit → Act B) (t : Tx) : (Ref.grind gv >>= k) t =
    if t.short gv then .ret none else .call (t.nonced gv).link.next.last fun u =>
      if passes gv (Refine.Aggregate.valAt u 8) then k () ((t.nonced gv).drew u 1) else .ret none := by
  simp only [Ref.grind, bind_assoc]
  split
  · exact Refine.Aggregate.bind_of_none (Refine.Aggregate.nonce_short ‹_›) _
  · rw [Refine.Aggregate.bind_of_ret (Refine.Aggregate.nonce_fits ‹_›), Refine.Aggregate.bind_of_call (Refine.Aggregate.word_fresh (Refine.Aggregate.fresh_nonced h t))]
    exact congrArg (Calls.call _) (funext fun u => Refine.Aggregate.need_bind _ _ _)

theorem _root_.Refine.Aggregate.on_grind {gv : ℕ} (h : gv ≠ 0) (g) (t : Tx) : (Ref.grind gv).on g t =
    if ¬ t.short gv ∧ passes gv (Refine.Aggregate.valAt (g (t.nonced gv).link.next.last) 8) then
      some ((), (t.nonced gv).drew (g (t.nonced gv).link.next.last) 1) else none := by
  rw [← bind_pure (Ref.grind gv), Act.on, Refine.Aggregate.grind_bind h]
  by_cases hs : t.short gv
  · rw [if_pos hs, if_neg fun x => x.1 hs]; rfl
  · rw [if_neg hs, Calls.on]
    by_cases hp : passes gv (Refine.Aggregate.valAt (g (t.nonced gv).link.next.last) 8)
    · rw [if_pos hp, if_pos ⟨hs, hp⟩]; rfl
    · rw [if_neg hp, if_neg fun x => hp x.2]; rfl

theorem _root_.Refine.Aggregate.ground_eq {C : Type} {gv : ℕ} (h : gv ≠ 0) (d : Decode C) (hd : 1 + d.w ≤ 102) :
    Ref.ground gv d = Ref.grind gv >>= fun _ => Refine.Aggregate.pull d := funext fun t => by
  rw [Refine.Aggregate.grind_bind h, Ref.ground]
  split
  · exact Refine.Aggregate.bind_of_none (Refine.Aggregate.draws_short _ ‹_›) _
  rw [Refine.Aggregate.bind_of_call (Refine.Aggregate.draws_fits ‹_› (show (Decode.word.pair d).w ≤ 102 from hd))]
  refine congrArg (Calls.call _) (funext fun u => ?_)
  rw [Refine.Aggregate.pull_open d (Refine.Aggregate.not_fresh_drew _ u 1) (show 8 + 1 + d.w ≤ 110 by omega), Refine.Aggregate.drew_more, Refine.Aggregate.need_bind]
  refine if_congr Iff.rfl ?_ rfl
  exact congrArg (fun x => Calls.ret (some (x, _)))
    (Refine.Aggregate.rd_congr d fun i _ => congrArg (Refine.Aggregate.valAt u) (Nat.add_assoc 8 1 i).symm)

theorem _root_.Refine.Aggregate.round_eq {M : Type} (d : Decode M) (deg : ℕ) : Ref.round d deg =
    recv d >>= fun m => Ref.grind (powG deg) >>= fun _ => Ref.chal >>= fun r => pure (m, r) := by
  simp only [Ref.round, Refine.Aggregate.ground_eq (Refine.Aggregate.powG_ne_zero deg) (Decode.elem e2) (by decide), Refine.Aggregate.pull_elem, bind_assoc]

def Link.count (l : Link) : ℕ := l.past.elim 0 fun ch => ch.num.val + 1

end Aggregate.Reader
