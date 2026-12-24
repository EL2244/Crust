import Aggregate.Kernel.Proof.Dump
import Aggregate.Kernel.Proof.Product
import Refine.Aggregate.Statement.Packed.Decoder
/-! # Loops, sorts and tables for the kernel's run of the decoder

Tests use continuations, so that the kernel computes each number once. Tables are untrusted functions. -/

namespace Refine.Aggregate.Unpack

open Packed Packed.Dec Aggregate.Kernel Aggregate.Iop.Fidelity.Kernel Aggregate.Iop.Fidelity.Kernel.Files

local notation:10 "force_as " T " or_else " z " case_on " n " giving " k => @Nat.rec (fun _ => T) z (fun m _ => k m) (Nat.succ n)
local notation:10 "bool_as " T " case_on " c " if_yes " a " if_no " b => @Bool.rec (fun _ => T) b a c
local notation:35 a " and_then " b:34 => @Bool.rec (fun _ => Bool) false b a

theorem blt_of {a b : Nat} (h : a < b) : Nat.blt a b = true := Nat.blt_eq ▸ h
theorem of_blt {a b : Nat} (h : Nat.blt a b = true) : a < b := Nat.blt_eq ▸ h

theorem iter_add {τ : Type} (f : Nat → τ → τ) : ∀ a b i t, iter f (a + b) i t = iter f b (i + a) (iter f a i t)
  | 0, b, i, t => by rw [Nat.zero_add]; rfl
  | a + 1, b, i, t => by rw [Nat.add_right_comm, iter, iter_add f a b, iter, Nat.add_assoc, Nat.add_comm 1]

/-! ## Loops -/

section
variable {ω τ : Type}

noncomputable def loopK (item : Nat → ω → (ω → Bool) → Bool) (n : Nat) : Nat → ω → (ω → Bool) → Bool :=
  @Nat.rec (fun _ => Nat → ω → (ω → Bool) → Bool) (fun _ w κ => κ w) (fun _ ih k w κ =>
    item k w fun w' => force_as Bool or_else false case_on Nat.succ k giving fun k' => ih k' w' κ) n

/-- The test `item` follows the step, from states that are related to states that are related. -/
def Follows (item : Nat → ω → (ω → Bool) → Bool) (step : Nat → τ → τ) (Rel : Nat → ω → τ → Prop) : Prop :=
  ∀ k w t κ, Rel k w t → item k w κ = true → ∃ w', Rel (k + 1) w' (step k t) ∧ κ w' = true

variable {item : Nat → ω → (ω → Bool) → Bool} {step : Nat → τ → τ} {Rel : Nat → ω → τ → Prop}

theorem loop_sim (h : Follows item step Rel) : ∀ n k w t κ, Rel k w t → loopK item n k w κ = true →
    ∃ w', Rel (k + n) w' (iter step n k t) ∧ κ w' = true
  | 0, _, w, _, _, r, e => ⟨w, r, e⟩
  | n + 1, k, w, t, κ, r, e => by
    obtain ⟨w', r', e'⟩ := h k w t _ r e
    obtain ⟨w'', r'', e''⟩ := loop_sim h n (k + 1) w' _ κ r' e'
    exact ⟨w'', by rwa [Nat.add_assoc, Nat.add_comm 1] at r'', e''⟩

/-- After k steps from t the state is related to w. -/
def Reach (step : Nat → τ → τ) (Rel : Nat → ω → τ → Prop) (t : τ) (k : Nat) (w : ω) : Prop := Rel k w (iter step k 0 t)

theorem Reach.next {eq : ω → ω → Bool} (h : Follows item step Rel) (he : ∀ a b, eq a b = true → a = b) {t k w n w'} (k' : Nat)
    (r : Reach step Rel t k w) (e : loopK item n k w (eq w') = true) (hk : Nat.beq k' (k + n) = true) : Reach step Rel t k' w' := by
  obtain ⟨w'', r', e'⟩ := loop_sim h n k w _ _ r e
  rw [Nat.eq_of_beq_eq_true hk, Reach, iter_add, Nat.zero_add, he _ _ e']
  exact r'
end

/-- The value b, which a kernel computes in a call of its own. This keeps each run of steps under the limit that con-leche sets. -/
noncomputable def nest (b : Bool) : Bool := bool_as Bool case_on b if_yes true if_no false

theorem nest_eq (b : Bool) : nest b = b := by cases b <;> rfl

noncomputable def allK (f : Nat → Bool) (n : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun _ => true) (fun _ ih k =>
    f k and_then (force_as Bool or_else false case_on Nat.succ k giving ih)) n

def Upto (f : Nat → Bool) (k : Nat) : Prop := ∀ j < k, f j = true

theorem Upto.zero {f} : Upto f 0 := nofun

theorem allK_elim {f : Nat → Bool} : ∀ {n k}, allK f n k = true → ∀ j, k ≤ j → j < k + n → f j = true
  | 0, _, _, _, a, b => absurd a (Nat.not_le.2 b)
  | n + 1, k, h, j, a, b => by
    obtain ⟨h₁, h₂⟩ := and_then_iff.1 h
    rcases Nat.eq_or_lt_of_le a with rfl | c
    · exact h₁
    · exact allK_elim (n := n) (k := k + 1) h₂ j c (by omega)

theorem Upto.next {f k n} (k' : Nat) (u : Upto f k) (h : allK f n k = true) (hk : Nat.beq k' (k + n) = true) : Upto f k' := fun j hj => by
  rw [Nat.eq_of_beq_eq_true hk] at hj
  by_cases c : j < k
  · exact u j c
  · exact allK_elim h j (by omega) hj

/-! ## Arrays from tables -/

def tab {α : Type} (φ : Nat → α) (n : Nat) : Array α := ((List.range n).map φ).toArray

theorem tab_push {α : Type} (φ : Nat → α) (n : Nat) : (tab φ n).push (φ n) = tab φ (n + 1) := by simp [tab, List.range_succ]
theorem tab_size {α : Type} (φ : Nat → α) (n : Nat) : (tab φ n).size = n := by simp [tab]
theorem tab_getD {α : Type} (φ : Nat → α) (n i : Nat) (d : α) : (tab φ n).getD i d = cond (Nat.blt i n) (φ i) d := by
  by_cases h : i < n
  · rw [show Nat.blt i n = true from blt_of h]; simp [tab, h]
  · rw [show Nat.blt i n = false from Bool.eq_false_iff.2 fun c => h (of_blt c)]; simp [tab, h]

/-! ## Sorts -/

def eqL : List Nat → List Nat → Bool
  | [], [] => true
  | a :: x, b :: y => Nat.beq a b && eqL x y
  | _, _ => false

theorem eqL_eq : ∀ {x y}, eqL x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: x, b :: y, h => by
    rw [eqL, Bool.and_eq_true] at h
    rw [Nat.eq_of_beq_eq_true h.1, eqL_eq h.2]

def eqBy {α : Type} (eq : α → α → Bool) : List α → List α → Bool
  | [], [] => true
  | a :: x, b :: y => eq a b && eqBy eq x y
  | _, _ => false

theorem eqBy_eq {α : Type} {eq : α → α → Bool} (he : ∀ a b, eq a b = true → a = b) : ∀ {x y}, eqBy eq x y = true → x = y
  | [], [], _ => rfl
  | [], _ :: _, h => nomatch h
  | _ :: _, [], h => nomatch h
  | a :: x, b :: y, h => by
    rw [eqBy, Bool.and_eq_true] at h
    rw [he _ _ h.1, eqBy_eq he h.2]

/-- The order in which the decoder sorts keys. -/
abbrev Le (x y : List Nat) : Prop := @LE.le _ List.instLE x y

def leL : List Nat → List Nat → Bool
  | [], _ => true
  | _ :: _, [] => false
  | a :: x, b :: y => cond (Nat.blt a b) true (Nat.beq a b && leL x y)

theorem leL_le : ∀ {x y : List Nat}, leL x y = true → Le x y
  | [], _, _ => List.nil_le _
  | _ :: _, [], h => nomatch h
  | a :: x, b :: y, h => by
    rw [Le, List.cons_le_cons_iff]
    rw [leL] at h
    cases c : Nat.blt a b <;> rw [c] at h
    · rw [cond_false, Bool.and_eq_true] at h
      exact .inr ⟨Nat.eq_of_beq_eq_true h.1, leL_le h.2⟩
    · exact .inl (of_blt c)

section
variable {α : Type} (le : α → α → Bool)

def ins (a : α) : List α → List α
  | [] => [a]
  | b :: l => cond (le a b) (a :: b :: l) (b :: ins a l)

def isort : List α → List α
  | [] => []
  | a :: l => ins le a (isort l)

def chain : List α → Bool
  | a :: b :: l => le a b && chain (b :: l)
  | _ => true

theorem ins_perm (a : α) : ∀ l, (ins le a l).Perm (a :: l)
  | [] => .refl _
  | b :: l => by
    rw [ins]; cases le a b
    · exact ((ins_perm a l).cons b).trans (.swap _ _ _)
    · exact .refl _

theorem isort_perm : ∀ l, (isort le l).Perm l
  | [] => .refl _
  | a :: l => (ins_perm le a _).trans ((isort_perm l).cons a)

theorem chain_pairwise {f : α → List Nat} (h : ∀ a b, le a b = true → Le (f a) (f b)) :
    ∀ l, chain le l = true → (l.map f).Pairwise Le
  | [], _ => .nil
  | [_], _ => List.pairwise_singleton _ _
  | a :: b :: l, c => by
    rw [chain, Bool.and_eq_true] at c
    have p := chain_pairwise h (b :: l) c.2
    refine .cons (fun x hx => ?_) p
    rcases List.mem_cons.1 hx with rfl | hx
    · exact h _ _ c.1
    · exact List.le_trans (h _ _ c.1) (List.rel_of_pairwise_cons p hx)
end

theorem sortKeys_eq {u t : List (List Nat)} (p : u.Perm t) (s : t.Pairwise Le) : sortKeys u.toArray = t.toArray := by
  refine congrArg List.toArray (List.Perm.eq_of_pairwise (le := Le) (fun x y _ _ => List.le_antisymm) ?_ s
    ((List.mergeSort_perm _ _).trans p))
  refine (List.pairwise_mergeSort (le := fun x y : List Nat => decide (Le x y)) (fun a b c x y => ?_) (fun a b => ?_) u).imp of_decide_eq_true
  · exact decide_eq_true (List.le_trans (of_decide_eq_true x) (of_decide_eq_true y))
  · rcases List.le_total a b with h | h
    · rw [decide_eq_true h]; rfl
    · rw [decide_eq_true h, Bool.or_true]

theorem pairwise_range {f : Nat → List Nat} {n : Nat} (h : ∀ p < n - 1, Le (f p) (f (p + 1))) :
    ((List.range n).map f).Pairwise Le := by
  have up : ∀ d i, i + d < n → Le (f i) (f (i + d)) := fun d => by
    induction d with
    | zero => exact fun i _ => List.le_refl _
    | succ d ih => exact fun i c => List.le_trans (ih i (by omega)) (h (i + d) (by omega))
  refine List.pairwise_map.2 (List.pairwise_lt_range.imp_of_mem fun {a b} _ hb c => ?_)
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le c.le
  exact up d a (List.mem_range.1 hb)

theorem perm_range {ord back : Nat → Nat} {n : Nat} (h : ∀ q < n, ord q < n ∧ back (ord q) = q) :
    ((List.range n).map ord).Perm (List.range n) := by
  have nd : ((List.range n).map ord).Nodup := List.Nodup.map_on (fun a ha b hb e => by
    rw [← (h a (List.mem_range.1 ha)).2, e, (h b (List.mem_range.1 hb)).2]) List.nodup_range
  refine (List.subperm_of_subset nd fun p hp => ?_).perm_of_length_le (by simp)
  obtain ⟨q, hq, rfl⟩ := List.mem_map.1 hp
  exact List.mem_range.2 (h q (List.mem_range.1 hq)).1

/-! ## The bytes of a dump as a table -/

noncomputable section

def byteLineK (f : Nat → Nat) (i k : Nat) : Nat → Bool :=
  @Nat.rec (fun _ => Nat → Bool) (fun n => Nat.beq n (nat_lit 1)) (fun j ih n =>
    force_as Bool or_else false case_on Nat.add i j giving fun x =>
    Nat.beq (f x) (Nat.mod n (nat_lit 256)) and_then (force_as Bool or_else false case_on Nat.div n (nat_lit 256) giving ih)) k

/-- Line a holds w bytes, or what is left of n bytes, and they are the values of f from a w on. -/
def byteRowK (f : Nat → Nat) (lines : List Nat) (w n a : Nat) : Bool :=
  force_as Bool or_else false case_on Nat.mul a w giving fun i => byteLineK f i (min w (n - i)) (lines.getD a 0)

end

theorem byteLineK_elim {f : Nat → Nat} {i : Nat} : ∀ {k n}, byteLineK f i k n = true →
    n / 256 ^ k = 1 ∧ low 256 k n = (List.range' i k).map f
  | 0, n, h => ⟨by simpa using Nat.eq_of_beq_eq_true h, rfl⟩
  | k + 1, n, h => by
    obtain ⟨h₁, h₂⟩ := and_then_iff.1 h
    have h₁ : f (i + k) = n % 256 := Nat.eq_of_beq_eq_true h₁
    have h₂ : byteLineK f i k (n / 256) = true := h₂
    obtain ⟨e₁, e₂⟩ := byteLineK_elim h₂
    refine ⟨by rwa [pow_succ', ← Nat.div_div_eq_div_mul], ?_⟩
    rw [low, e₂, List.range'_concat, List.map_append, ← h₁, Nat.one_mul]; rfl

theorem spell_rows {f : Nat → Nat} {w n : Nat} : ∀ (l : List Nat) (a : Nat),
    (∀ j < l.length, byteLineK f ((a + j) * w) (min w (n - (a + j) * w)) (l.getD j 0) = true) → n ≤ (a + l.length) * w →
    spell 256 l = (List.range' (a * w) (n - a * w)).map f
  | [], a, _, c => by rw [List.length_nil, Nat.add_zero] at c; rw [Nat.sub_eq_zero_of_le c]; rfl
  | x :: l, a, h, c => by
    obtain ⟨e₁, e₂⟩ := byteLineK_elim (h 0 (Nat.succ_pos _))
    rw [Nat.add_zero, List.getD_cons_zero] at e₁ e₂
    rw [spell_cons (by decide) e₁, e₂, spell_rows l (a + 1) (fun j hj => by simpa [Nat.add_assoc, Nat.add_comm 1] using h (j + 1) (Nat.succ_lt_succ hj))
      (by rwa [List.length_cons, Nat.add_comm l.length, ← Nat.add_assoc] at c), ← List.map_append, Nat.succ_mul]
    by_cases d : w ≤ n - a * w
    · rw [Nat.min_eq_left d, List.range'_append_1]; congr 2; omega
    · rw [Nat.min_eq_right (by omega), show n - (a * w + w) = 0 by omega]; simp

/-- If each line passes, the bytes of the file are the values of the table. -/
theorem list_tab {f : Nat → Nat} {d : Dump} {id w n c : Nat} (u : Upto (byteRowK f (d.trw id) w n) c)
    (h : (Nat.beq (d.trw id).length c && Nat.ble n (c * w)) = true) : d.list id = (List.range n).map fun i => UInt8.ofNat (f i) := by
  rw [Bool.and_eq_true, Nat.beq_eq, Nat.ble_eq] at h
  rw [Dump.list, spell_rows (f := f) (w := w) (n := n) _ 0 (fun j hj => by rw [Nat.zero_add]; exact u j (h.1 ▸ hj)) (by rw [Nat.zero_add, h.1]; exact h.2),
    Nat.zero_mul, Nat.sub_zero, List.range_eq_range', List.map_map]
  rfl

theorem bytes_tab {f : Nat → Nat} {l : List UInt8} {n : Nat} (h : l = (List.range n).map fun i => UInt8.ofNat (f i)) (lt : ∀ i, f i < 256) :
    (l.map UInt8.toNat).toArray = tab f n := by
  rw [h, tab, List.map_map]
  exact congrArg List.toArray (List.map_congr_left fun i _ => by simp [UInt8.toNat_ofNat', Nat.mod_eq_of_lt (lt i)])

end Refine.Aggregate.Unpack
