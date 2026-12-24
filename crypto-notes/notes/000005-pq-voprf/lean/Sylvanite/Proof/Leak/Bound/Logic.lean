import Sylvanite.Spec.Traced.Bound.Logic
import Sylvanite.TCB.Model.Select
/-! Bounds on a run that returns: steps, largest allocation, hash calls and hashed bytes. -/
open Aeneas Aeneas.Std Result

namespace Sylvanite.Leak.Bound
open core.slice.index
set_option linter.dupNamespace false

/-- Events other than hash calls and declassified values. -/
inductive Plain : Ev → Prop
  | op : Plain .op | arm i : Plain (.arm i) | see v : Plain (.see v) | alloc n : Plain (.alloc n)
  | call : Plain .call | ret : Plain .ret

/-- What an event counts for: steps, hash calls, hashed bytes. -/
class Wt where
  (w hc hb : Ev → ℕ)
  w_le : ∀ e, w e ≤ words e
  plain : ∀ e, Plain e → hc e = 0 ∧ hb e = 0
  pub : ∀ v, hc (.pub v) = 0 ∧ hb (.pub v) = 0

structure Cost where (s a h b : ℕ)

namespace Cost
def add (c d : Cost) : Cost := ⟨c.s + d.s, Nat.max c.a d.a, c.h + d.h, c.b + d.b⟩
def max (c d : Cost) : Cost := ⟨Nat.max c.s d.s, Nat.max c.a d.a, Nat.max c.h d.h, Nat.max c.b d.b⟩
def smul (n : ℕ) (c : Cost) : Cost := ⟨n * c.s, c.a, n * c.h, n * c.b⟩
def Le (c d : Cost) : Prop := c.s ≤ d.s ∧ c.a ≤ d.a ∧ c.h ≤ d.h ∧ c.b ≤ d.b
def ble (c d : Cost) : Bool := Nat.ble c.s d.s && Nat.ble c.a d.a && Nat.ble c.h d.h && Nat.ble c.b d.b
theorem le_of_ble {c d : Cost} (h : c.ble d = true) : c.Le d := by
  simpa only [ble, Bool.and_eq_true, Nat.ble_eq, Le, and_assoc] using h
end Cost

variable [Wt]

def W (t : Trace) (c : Cost) : Prop :=
  (t.map Wt.w).sum ≤ c.s ∧ (∀ e ∈ t, (∀ n, e = .alloc n → n ≤ c.a) ∧ Wt.hb e ≤ c.a) ∧ (t.map Wt.hc).sum ≤ c.h ∧ (t.map Wt.hb).sum ≤ c.b

def B {α : Type} (m : Result α) (t : Trace) (P : α → Prop) (c : Cost) : Prop := ∀ a, m = ok a → P a ∧ W t c
def V {α : Type} (m : Result α) (P : α → Prop) : Prop := ∀ a, m = ok a → P a
def All {α : Type} (R : α → Prop) (l : List α) : Prop := ∀ x ∈ l, R x
def one : Cost := ⟨1, 0, 0, 0⟩

theorem W.le {t c d} (h : W t c) (l : c.Le d) : W t d := ⟨h.1.trans l.1, fun e he => ⟨fun n hn => ((h.2.1 e he).1 n hn).trans l.2.1, (h.2.1 e he).2.trans l.2.1⟩, h.2.2.1.trans l.2.2.1, h.2.2.2.trans l.2.2.2⟩
theorem W.nil (c) : W [] c := by simp [W]
theorem W.append {t u c d} (h : W t c) (k : W u d) : W (t ++ u) (c.add d) := by
  obtain ⟨h1, h2, h3, h4⟩ := h; obtain ⟨k1, k2, k3, k4⟩ := k
  simp only [W, List.map_append, List.sum_append, List.mem_append, Cost.add]
  refine ⟨by omega, ?_, by omega, by omega⟩
  rintro n (hn | hn)
  · exact ⟨fun m hm => ((h2 n hn).1 m hm).trans (Nat.le_max_left ..), (h2 n hn).2.trans (Nat.le_max_left ..)⟩
  · exact ⟨fun m hm => ((k2 n hn).1 m hm).trans (Nat.le_max_right ..), (k2 n hn).2.trans (Nat.le_max_right ..)⟩
theorem W.single {e k} (p : Plain e) (h : ∀ n, e = .alloc n → n ≤ k) : W [e] ⟨1, k, 0, 0⟩ := by
  have := Wt.plain e p; have : Wt.w e ≤ 1 := by cases p <;> exact Wt.w_le _
  simp only [W, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_singleton]
  exact ⟨by omega, fun e' he => by subst he; exact ⟨h, by omega⟩, by omega, by omega⟩
theorem W.flatMap {α : Type} {l : List α} {f : α → Trace} {c n} (h : ∀ x ∈ l, W (f x) c) (hn : l.length ≤ n) :
    W (l.flatMap f) (c.smul n) := by
  have : W (l.flatMap f) (c.smul l.length) := by
    clear hn
    induction l with
    | nil => exact W.nil _
    | cons a l ih =>
      refine ((h a (by simp)).append (ih fun x hx => h x (by simp [hx]))).le ?_
      simp only [Cost.Le, Cost.add, Cost.smul, List.length_cons, Nat.succ_mul]
      refine ⟨by omega, by simp, by omega, by omega⟩
  exact this.le ⟨Nat.mul_le_mul_right _ hn, le_rfl, Nat.mul_le_mul_right _ hn, Nat.mul_le_mul_right _ hn⟩
theorem W.op : W [.op] one := W.single .op (by simp)
theorem W.see (v) : W [.see v] one := W.single (.see v) (by simp)
theorem W.pubs {v k} (h : v.length ≤ k) : W [.pub v] ⟨k + 1, 0, 0, 0⟩ := by
  have := Wt.pub v; have : Wt.w (.pub v) ≤ max 1 v.length := Wt.w_le _
  simp only [W, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_singleton]
  exact ⟨by omega, fun e' he => by subst he; exact ⟨nofun, by omega⟩, by omega, by omega⟩
theorem W.pub (x) : W [.pub [x]] one := by
  have := Wt.pub [x]; have : Wt.w (.pub [x]) ≤ 1 := Wt.w_le _
  simp only [W, one, List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, List.mem_singleton]
  exact ⟨by omega, fun e' he => by subst he; exact ⟨nofun, by omega⟩, by omega, by omega⟩
theorem W.pubMap {α : Type} (f : α → ℕ) {l : List α} {k} (h : l.length ≤ k) : W [.pub (l.map f)] ⟨k + 1, 0, 0, 0⟩ :=
  W.pubs (by simpa)
theorem W.alloc {n k} (h : n ≤ k) : W [.alloc n] ⟨1, k, 0, 0⟩ := W.single (.alloc n) (by rintro _ ⟨⟩; exact h)
theorem W.ops {n k} (h : n ≤ k) : W (Prim.ops n) ⟨k, 0, 0, 0⟩ := by
  have : Prim.ops n = (List.replicate n ()).flatMap fun _ => [.op] := by
    simp only [Prim.ops]; induction n with
    | zero => rfl
    | succ n => simp [List.replicate_succ, List.flatMap_replicate]
  rw [this]
  exact (W.flatMap (n := k) (fun _ _ => W.op) (by simpa)).le (by simp [Cost.Le, Cost.smul, one])

section rules
variable {α β : Type} {P : α → Prop} {Q : β → Prop}
theorem B.cost {m t c d} (h : B m t P c) (l : c.Le d) : B m t P d := fun a e => ⟨(h a e).1, (h a e).2.le l⟩
theorem B.mono {P' : α → Prop} {m t c} (h : B m t P c) (l : ∀ a, P a → P' a) : B m t P' c := fun a e => ⟨l a (h a e).1, (h a e).2⟩
theorem B.ofV {m t c} (v : V m P) (w : W t c) : B m t P c := fun a e => ⟨v a e, w⟩
theorem B.any (m : Result α) {t c} (w : W t c) : B m t (fun _ => True) c := fun _ _ => ⟨trivial, w⟩
theorem B.ok {a t c} (h : P a) (w : W t c) : B (ok a) t P c := fun _ e => ⟨Result.ok_injective e ▸ h, w⟩
theorem B.lift {a t c} (h : P a) (w : W t c) : B (lift a) t P c := B.ok h w
theorem B.fail (e t) : B (fail e) t P ⟨0, 0, 0, 0⟩ := fun _ h => absurd h fail_not_ok
theorem B.dead (m t) (h : False) : B m t P ⟨0, 0, 0, 0⟩ := h.elim
theorem B.pre {p m t c d} (w : W p c) (h : B m t P d) : B m (Tr.pre p t) P (c.add d) := fun a e => ⟨(h a e).1, w.append (h a e).2⟩
theorem B.arm (i) {m t c} (h : B m t P c) : B m (Tr.arm i t) P (one.add c) := B.pre (p := [.arm i]) (W.single (.arm i) (by simp)) h
theorem B.call {m t c} (h : B m t P c) : B m (Tr.call t) P (Cost.add ⟨2, 0, 0, 0⟩ c) := fun a e =>
  ⟨(h a e).1, ((W.single (k := 0) .call (by simp)).append ((h a e).2.append (W.single (k := 0) .ret (by simp)))).le
    (by simp only [Cost.Le, Cost.add]; refine ⟨by omega, by simp, by omega, by omega⟩)⟩
theorem B.bind {m t c d} {k : α → Result β} {u : α → Trace} (h : B m t P c)
    (hk : ∀ a, P a → B (k a) (u a) Q d) : B (m >>= k) (Tr.seq t m u) Q (c.add d) := by
  intro b e
  obtain ⟨a, ha, hb⟩ := bind_eq_ok e
  have := hk a (h a ha).1 b hb
  refine ⟨this.1, ?_⟩
  rw [Tr.seq, ha, Tr.after_ok]
  exact (h a ha).2.append this.2
/-- The value itself is passed on. -/
theorem B.bindLift {v : α} {t c d} {k : α → Result β} {u : α → Trace} (w : W t c)
    (hk : B (k v) (u v) Q d) : B (Std.lift v >>= k) (Tr.seq t (Std.lift v) u) Q (c.add d) := B.bind (P := (· = v)) (B.lift rfl w) fun _ e => e ▸ hk
theorem B.ite {p : Prop} [Decidable p] {a b : Result α} {ta tb c d} (ha : p → B a ta P c)
    (hb : ¬ p → B b tb P d) : B (ite p a b) (ite p ta tb) P (c.max d) := by
  by_cases hp : p
  · simp only [hp, if_true]
    exact (ha hp).cost ⟨Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left .., Nat.le_max_left ..⟩
  · simp only [hp, if_false]
    exact (hb hp).cost ⟨Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right .., Nat.le_max_right ..⟩
def Next (I : α → Prop) (μ : α → ℕ) (Q : β → Prop) (x : α) : ControlFlow α β → Prop
  | .cont y => I y ∧ μ y < μ x
  | .done z => Q z
theorem B.loop {body : α → Result (ControlFlow α β)} {bt} (I : α → Prop) (μ : α → ℕ) {c x n}
    (h : ∀ x, I x → B (body x) (bt x) (Next I μ Q x) c) (h0 : I x) (hn : μ x + 1 ≤ n) :
    B (loop body x) (Tr.loop body bt x) Q (c.smul n) := by
  intro y e
  obtain ⟨xs, i⟩ := Iter.of_ok e
  rw [i.tr]
  have : Q y ∧ xs.length ≤ μ x + 1 ∧ ∀ z ∈ xs, W (bt z) c := by
    clear hn e
    induction i with
    | done hb => have := h _ h0 _ hb; exact ⟨this.1, by simp, by simpa using this.2⟩
    | cont hb _ ih =>
      have := h _ h0 _ hb
      obtain ⟨q, l, w⟩ := ih this.1.1
      have := this.1.2
      exact ⟨q, by simp; omega, by simpa using ⟨‹_ ∧ _›.2, w⟩⟩
  exact ⟨this.1, W.flatMap this.2.2 (this.2.1.trans hn)⟩
def Step (P : α → Prop) (Q : β → Prop) : ControlFlow α β → Prop
  | .cont y => P y
  | .done z => Q z
theorem B.unroll {body : α → Result (ControlFlow α β)} {bt x c d}
    (h : B (body x) (bt x) (Step P Q) c) (hk : ∀ y, P y → B (Std.loop body y) (Tr.loop body bt y) Q d) :
    B (Std.loop body x) (Tr.loop body bt x) Q (c.add d) := by
  intro y e
  obtain ⟨xs, i⟩ := Iter.of_ok e
  rw [i.tr]
  cases i with
  | done hb =>
    have := h _ hb
    exact ⟨this.1, by simpa using this.2.append (W.nil d)⟩
  | cont hb i =>
    have := h _ hb
    have k := hk _ this.1 _ i.loop
    rw [i.tr] at k
    exact ⟨k.1, by simpa using this.2.append k.2⟩
end rules

omit [Wt]
theorem All.mono {α : Type} {R S : α → Prop} {l} (h : All R l) (f : ∀ a, R a → S a) : All S l := fun x hx => f x (h x hx)
theorem All.nil {α : Type} (R : α → Prop) : All R [] := by simp [All]
theorem All.cons {α : Type} {R : α → Prop} {a l} (h : R a) (t : All R l) : All R (a :: l) := by
  intro x hx; rcases List.mem_cons.1 hx with rfl | hx; exacts [h, t x hx]
theorem All.top {α : Type} (l : List α) : All (fun _ => True) l := fun _ _ => trivial
theorem All.ofLen {α : Type} (R : α → Prop) {l : List α} (h : l.length = 0) : All R l := by
  rw [List.eq_nil_of_length_eq_zero h]; exact All.nil R
theorem All.append {α : Type} {R : α → Prop} {a l} (h : All R a) (t : All R l) : All R (a ++ l) :=
  fun x hx => (List.mem_append.1 hx).elim (h x) (t x)
theorem All.take {α : Type} {R : α → Prop} {l} (h : All R l) (n) : All R (l.take n) := fun x hx => h x (List.mem_of_mem_take hx)
theorem All.drop {α : Type} {R : α → Prop} {l} (h : All R l) (n) : All R (l.drop n) := fun x hx => h x (List.mem_of_mem_drop hx)
theorem All.slice {α : Type} {R : α → Prop} {l : List α} (h : All R l) (i j) : All R (l.slice i j) := (h.drop _).take _
theorem All.set {α : Type} {R : α → Prop} {l : List α} (h : All R l) (i) {x} (r : R x) : All R (l.set i x) :=
  fun y hy => (List.mem_or_eq_of_mem_set hy).elim (h y) (· ▸ r)
theorem All.setSlice {α : Type} {R : α → Prop} {l s : List α} (h : All R l) (i) (r : All R s) :
    All R (l.setSlice! i s) := ((h.take _).append (r.take _)).append (h.drop _)
theorem All.replicate {α : Type} {R : α → Prop} (n) {x} (r : R x) : All R (List.replicate n x) :=
  fun _ hy => List.eq_of_mem_replicate hy ▸ r

/-! Arithmetic -/
/-- A value that the type holds on every target. -/
def safeMax : UScalarTy → ℕ
  | .U8 => 255 | .U16 => 65535 | .U32 => 4294967295 | .Usize => 4294967295
  | .U64 => 18446744073709551615 | .U128 => 340282366920938463463374607431768211455
def tyMax : UScalarTy → ℕ
  | .Usize => 18446744073709551615 | t => safeMax t
theorem usize_le : Usize.max ≤ 18446744073709551615 := by
  rw [Usize.max, Usize.numBits]; rcases System.Platform.numBits_eq with h | h <;> simp [h]
theorem safe_lt (t : UScalarTy) : safeMax t < 2 ^ t.numBits := by
  cases t <;> simp [safeMax]
  rcases System.Platform.numBits_eq with h | h <;> simp [h]
theorem val_le {t} (x : UScalar t) : x.val ≤ tyMax t := by
  have := x.hBounds
  cases t <;> simp [tyMax, safeMax] at * <;> try omega
  rcases System.Platform.numBits_eq with h | h <;> simp [h] at this <;> omega
theorem slice_le {α : Type} (x : Slice α) : x.val.length ≤ 18446744073709551615 := x.property.trans usize_le
theorem vec_le {α : Type} (x : alloc.vec.Vec α) : x.val.length ≤ 18446744073709551615 := x.property.trans usize_le
theorem arr_len {α : Type} {n} (x : Array α n) : x.val.length = n.val := x.property
theorem to_slice_val {α : Type} {n} (x : Array α n) : x.to_slice.val = x.val := by simp [Std.Array.to_slice]
theorem mul_c {a b k : ℕ} (h : b = k) : a * b = a * k := by rw [h]
theorem c_mul {a b k : ℕ} (h : a = k) : a * b = k * b := by rw [h]
theorem mul_in (a : ℕ) {b l h : ℕ} (h1 : l ≤ b) (h2 : b ≤ h) : a * l ≤ a * b ∧ a * b ≤ a * h := ⟨Nat.mul_le_mul_left _ h1, Nat.mul_le_mul_left _ h2⟩
theorem in_mul {a l h : ℕ} (b : ℕ) (h1 : l ≤ a) (h2 : a ≤ h) : b * l ≤ a * b ∧ a * b ≤ b * h := by
  rw [Nat.mul_comm a]; exact mul_in b h1 h2
theorem div_c {a b k : ℕ} (h : b = k) : a / b = a / k := by rw [h]
theorem div_in (a : ℕ) {b l h : ℕ} (h0 : 0 < l) (h1 : l ≤ b) (h2 : b ≤ h) : a / h ≤ a / b ∧ a / b ≤ a / l := ⟨Nat.div_le_div_left h2 (by omega), Nat.div_le_div_left h1 h0⟩
theorem mod_c {a b k : ℕ} (h : b = k) : a % b = a % k := by rw [h]
theorem pow_c {b k : ℕ} (h : b = k) : 2 ^ b = 2 ^ k := by rw [h]
theorem pow_in {b l h : ℕ} (h1 : l ≤ b) (h2 : b ≤ h) : 2 ^ l ≤ 2 ^ b ∧ 2 ^ b ≤ 2 ^ h := ⟨Nat.pow_le_pow_right (by omega) h1, Nat.pow_le_pow_right (by omega) h2⟩
theorem bin_c (f : ℕ → ℕ → ℕ) {a b k l : ℕ} (h : a = k) (h' : b = l) : f a b = f k l := by rw [h, h']
theorem and_le (a b : ℕ) : a &&& b ≤ a ∧ a &&& b ≤ b := ⟨Nat.and_le_left, Nat.and_le_right⟩
theorem or_le (a b : ℕ) : a ||| b ≤ a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit x a ih =>
    induction b using Nat.bitCasesOn with
    | bit y b => have := ih b; rw [Nat.lor_bit]; cases x <;> cases y <;> simp [Nat.bit] <;> omega
theorem xor_le (a b : ℕ) : a ^^^ b ≤ a + b := by
  induction a using Nat.binaryRec generalizing b with
  | zero => simp
  | bit x a ih =>
    induction b using Nat.bitCasesOn with
    | bit y b => have := ih b; rw [Nat.xor_bit]; cases x <;> cases y <;> simp [Nat.bit] <;> omega
theorem eq_val {t} {a b : UScalar t} (h : a = b) : a.val = b.val := by rw [h]
theorem ne_val {t} {a b : UScalar t} (h : ¬ a = b) : ¬ a.val = b.val := fun e => h (UScalar.eq_of_val_eq e)
theorem bne_val {t} {a b : UScalar t} (h : (a != b) = true) : ¬ a.val = b.val := ne_val (by simpa using h)
theorem nbne_val {t} {a b : UScalar t} (h : ¬ (a != b) = true) : a.val = b.val := by simpa using h
theorem dec_true {p : Prop} [Decidable p] (h : p) : decide p = true := by simpa
theorem dec_false {p : Prop} [Decidable p] (h : ¬ p) : decide p = false := by simpa
theorem bool_absurd {b : Bool} (h : b = true) (h' : b = false) : False := by simp_all
theorem bool_absurd' {b : Bool} (h : ¬ b = true) (h' : b = true) : False := h h'
theorem bool_false {b : Bool} (h : ¬ b = true) : b = false := by simpa using h

/-! Facts about terms without effects. A premise is used if the analysis can prove it. -/
namespace PV
variable {t s : UScalarTy} {α : Type} {R : α → Prop}
theorem UScalar.cast (a : UScalar s) : (Std.UScalar.cast t a).val ≤ a.val ∧ (a.val ≤ safeMax t → (Std.UScalar.cast t a).val = a.val) := by
  rw [Std.UScalar.cast_val_eq]
  exact ⟨Nat.mod_le .., fun h => Nat.mod_eq_of_lt (h.trans_lt (safe_lt t))⟩
theorem HAnd.hAnd (a b : UScalar t) : (a &&& b).val = a.val &&& b.val := by simp
theorem HOr.hOr (a b : UScalar t) : (a ||| b).val = a.val ||| b.val := by simp
theorem alloc.vec.Vec.new : (Std.alloc.vec.Vec.new α).val.length = 0 := by simp
theorem alloc.vec.Vec.with_capacity (n) : (Std.alloc.vec.Vec.with_capacity α n).val.length = 0 := by simp [Std.alloc.vec.Vec.with_capacity]
end PV

/-- A function that ends a mutable borrow: what it needs of its argument, and the entries and
length of its result. -/
def Back {α β γ : Type} (R : α → Prop) (F : (α → Prop) → β → Prop) (val : γ → List α) (len : β → ℕ)
    (f : β → γ) : Prop :=
  ∀ S : α → Prop, (∀ a, R a → S a) → ∀ y, F S y → All S (val (f y)) ∧ (val (f y)).length = len y
def FId {α : Type} (S : α → Prop) (y : α) : Prop := S y
def FS {α : Type} (S : α → Prop) (y : Slice α) : Prop := All S y.val
def FS2 {α : Type} (S : α → Prop) (y : Slice α × Slice α) : Prop := All S y.1.val ∧ All S y.2.val

/-! Library functions in `Result`. -/
namespace LV
section scalars
variable {t s : UScalarTy} {i : IScalarTy}
theorem HAdd.hAdd (a b : UScalar t) : V (a + b) fun r => r.val = a.val + b.val := fun r e => by
  have := UScalar.add_equiv a b; rw [e] at this; exact this.2.1
theorem HSub.hSub (a b : UScalar t) : V (a - b) fun r => r.val = a.val - b.val ∧ b.val ≤ a.val := fun r e => by
  have := UScalar.sub_equiv a b; rw [e] at this; simp only [Result.match.ok] at this; omega
theorem HMul.hMul (a b : UScalar t) : V (a * b) fun r => r.val = a.val * b.val := fun r e => by
  have := UScalar.mul_equiv a b; rw [show UScalar.mul a b = ok r from e] at this; exact this.2.1
theorem HDiv.hDiv (a b : UScalar t) : V (a / b) fun r => r.val = a.val / b.val := fun r e => by
  have e : UScalar.div a b = ok r := e
  simp only [UScalar.div] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e; simp [UScalar.val, -UScalar.bv_toNat]
theorem HMod.hMod (a b : UScalar t) : V (a % b) fun r => r.val = a.val % b.val ∧ r.val + 1 ≤ b.val ∧ r.val ≤ a.val := fun r e => by
  have e : UScalar.rem a b = ok r := e
  simp only [UScalar.rem] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  rename_i h
  have h : 0 < b.val := Nat.pos_of_ne_zero (by simpa using h)
  have : r.val = a.val % b.val := by subst e; simp [UScalar.val, -UScalar.bv_toNat]
  exact ⟨this, this ▸ Nat.mod_lt _ h, this ▸ Nat.mod_le ..⟩
theorem shl (a : UScalar t) (b : ℕ) : V (a.shiftLeft b) fun r =>
    r.val ≤ a.val * 2 ^ b ∧ (a.val * 2 ^ b ≤ safeMax t → r.val = a.val * 2 ^ b) := fun r e => by
  simp only [UScalar.shiftLeft] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  have : r.val = a.val * 2 ^ b % 2 ^ t.numBits := by subst e; simp [UScalar.val, -UScalar.bv_toNat, Nat.shiftLeft_eq]
  rw [this]
  exact ⟨Nat.mod_le .., fun h => Nat.mod_eq_of_lt (h.trans_lt (safe_lt t))⟩
theorem shr (a : UScalar t) (b : ℕ) : V (a.shiftRight b) fun r => r.val = a.val / 2 ^ b := fun r e => by
  simp only [UScalar.shiftRight] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e; simp [UScalar.val, -UScalar.bv_toNat, Nat.shiftRight_eq_div_pow]
theorem HShiftLeft.hShiftLeft.u (a : UScalar t) (b : UScalar s) : V (a <<< b) fun r =>
    r.val ≤ a.val * 2 ^ b.val ∧ (a.val * 2 ^ b.val ≤ safeMax t → r.val = a.val * 2 ^ b.val) := shl a b.val
theorem HShiftLeft.hShiftLeft.int (a : UScalar t) (b : IScalar i) : V (a <<< b) fun r =>
    r.val ≤ a.val * 2 ^ b.toNat ∧ (a.val * 2 ^ b.toNat ≤ safeMax t → r.val = a.val * 2 ^ b.toNat) := fun r e => by
  have e : UScalar.shiftLeft_IScalar a b = ok r := e
  simp only [UScalar.shiftLeft_IScalar] at e
  split at e
  exacts [shl a _ r e, absurd e fail_not_ok]
theorem HShiftRight.hShiftRight.u (a : UScalar t) (b : UScalar s) : V (a >>> b) fun r => r.val = a.val / 2 ^ b.val := shr a b.val
theorem HShiftRight.hShiftRight.int (a : UScalar t) (b : IScalar i) : V (a >>> b) fun r => r.val = a.val / 2 ^ b.toNat := fun r e => by
  have e : UScalar.shiftRight_IScalar a b = ok r := e
  simp only [UScalar.shiftRight_IScalar] at e
  split at e
  exacts [shr a _ r e, absurd e fail_not_ok]
theorem sylvanite_ct.public64 (x) : V (_root_.sylvanite_ct.public64 x) fun r => r.val = x.val := fun _ e => by rw [← Result.ok_injective e]
theorem sylvanite_ct.public_bool (x) : V (_root_.sylvanite_ct.public_bool x) fun r => r = x := fun _ e => (Result.ok_injective e).symm
end scalars

variable {α : Type} {R : α → Prop} {n : Usize}
theorem Slice.index_usize {a : Slice α} (i) (h : All R a.val) : V (a.index_usize i) fun r => R r := fun r e => by
  simp only [Std.Slice.index_usize] at e
  split at e <;> simp at e
  subst e; exact h _ (List.mem_of_getElem? ‹_›)
theorem Array.index_usize {a : Array α n} (i) (h : All R a.val) : V (a.index_usize i) fun r => R r := fun r e => by
  simp only [Std.Array.index_usize] at e
  split at e <;> simp at e
  subst e; exact h _ (List.mem_of_getElem? ‹_›)
theorem Slice.update {a : Slice α} (i) {x} (h : All R a.val) (r : R x) :
    V (a.update i x) fun r => All R r.val ∧ r.val.length = a.val.length := fun p e => by
  simp only [Std.Slice.update] at e
  split at e <;> simp at e
  subst e; simpa using h.set _ r
theorem Array.update {a : Array α n} (i) {x} (h : All R a.val) (r : R x) : V (a.update i x) fun r => All R r.val := fun p e => by
  simp only [Std.Array.update] at e
  split at e <;> simp at e
  subst e; simpa using h.set _ r
theorem Slice.index_mut_usize {a : Slice α} (i) (h : All R a.val) :
    V (a.index_mut_usize i) fun r => R r.1 ∧ Back R FId Slice.val (fun _ => a.val.length) r.2 := fun p e => by
  obtain ⟨x, h1, h2⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective h2
  refine ⟨Slice.index_usize i h _ h1, fun S hS u hu => ?_⟩
  simpa [Std.Slice.set, Std.Slice.setAtNat] using (h.mono hS).set _ hu
theorem Array.index_mut_usize {a : Array α n} (i) (h : All R a.val) :
    V (a.index_mut_usize i) fun r => R r.1 ∧ Back R FId Array.val (fun _ => a.val.length) r.2 := fun p e => by
  obtain ⟨x, h1, h2⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective h2
  refine ⟨Array.index_usize i h _ h1, fun S hS u hu => ?_⟩
  simpa [Std.Array.set] using (h.mono hS).set _ hu
theorem core.slice.Slice.split_at_mut {a : Slice α} (i) (h : All R a.val) :
    V (Std.core.slice.Slice.split_at_mut a i) fun r => All R r.1.1.val ∧ All R r.1.2.val ∧ r.1.1.val.length = i.val ∧
      r.1.2.val.length = a.val.length - i.val ∧ i.val ≤ a.val.length ∧ Back R FS2 Slice.val (fun _ => a.val.length) r.2 := fun p e => by
  simp only [Std.core.slice.Slice.split_at_mut] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e
  rename_i hi
  have hi : i.val ≤ a.val.length := by simpa using hi
  refine ⟨by simpa using h.take _, by simpa using h.drop _, by simpa, by simp, hi, fun S hS u ⟨r1, r2⟩ => ?_⟩
  dsimp only
  split
  · rename_i hl
    refine ⟨by simpa using r1.append r2, ?_⟩
    simp at hl ⊢; omega
  · exact ⟨h.mono hS, rfl⟩
theorem core.slice.Slice.copy_from_slice (c) (a : Slice α) {s : Slice α} (h : All R s.val) :
    V (Std.core.slice.Slice.copy_from_slice c a s) fun r => All R r.val ∧ r.val.length = a.val.length := fun p e => by
  simp only [Std.core.slice.Slice.copy_from_slice] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e; rename_i hl
  exact ⟨h, (congrArg UScalar.val hl).symm⟩
theorem alloc.vec.Vec.push {a : alloc.vec.Vec α} {x} (h : All R a.val) (r : R x) :
    V (a.push x) fun r => All R r.val ∧ r.val.length = a.val.length + 1 := fun p e => by
  simp only [Std.alloc.vec.Vec.push] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e
  exact ⟨by simpa using h.append (All.cons r (All.nil R)), by simp⟩
theorem lift.deref_mut {a : alloc.vec.Vec α} (h : All R a.val) : V (Std.lift a.deref_mut) fun r =>
    All R r.1.val ∧ r.1.val.length = a.val.length ∧
      Back (fun _ => False) FS Std.alloc.vec.Vec.val (fun y => y.val.length) r.2 := fun p e => by
  obtain rfl := Result.ok_injective e
  exact ⟨h, rfl, fun _ _ _ r => ⟨r, rfl⟩⟩
theorem lift.to_slice_mut {a : Array α n} (h : All R a.val) : V (Std.lift a.to_slice_mut) fun r =>
    All R r.1.val ∧ r.1.val.length = a.val.length ∧ Back R FS Array.val (fun _ => a.val.length) r.2 := fun p e => by
  obtain rfl := Result.ok_injective e
  refine ⟨by simpa [Std.Array.to_slice_mut, Std.Array.to_slice] using h, by simp [Std.Array.to_slice_mut], fun S hS y r => ?_⟩
  refine ⟨?_, by simp⟩
  simp only [Std.Array.to_slice_mut, Std.Array.from_slice]
  split
  · simpa [FS] using r
  · exact h.mono hS
theorem core.slice.index.Slice.index.usize {a : Slice α} (i) (h : All R a.val) :
    V (Std.core.slice.index.Slice.index (SliceIndexUsizeSlice α) a i) fun r => R r := Slice.index_usize i h
theorem core.slice.index.Slice.index_mut.usize {a : Slice α} (i) (h : All R a.val) :
    V (Std.core.slice.index.Slice.index_mut (SliceIndexUsizeSlice α) a i) fun r => R r.1 ∧ Back R FId Slice.val (fun _ => a.val.length) r.2 := Slice.index_mut_usize i h
theorem core.slice.index.Slice.index.range {a : Slice α} (i) (h : All R a.val) :
    V (Std.core.slice.index.Slice.index (SliceIndexRangeUsizeSlice α) a i) fun r => All R r.val ∧ r.val.length = i.end.val - i.start.val ∧ i.start.val ≤ i.end.val ∧ i.end.val ≤ a.val.length := fun p e => by
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeUsizeSlice.index] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e; rename_i hi
  refine ⟨by simpa using h.slice _ _, ?_⟩
  simp [List.slice] at hi ⊢; omega
theorem core.slice.index.Slice.index_mut.range {a : Slice α} (i) (h : All R a.val) :
    V (Std.core.slice.index.Slice.index_mut (SliceIndexRangeUsizeSlice α) a i) fun r => All R r.1.val ∧ r.1.val.length = i.end.val - i.start.val ∧ i.start.val ≤ i.end.val ∧ i.end.val ≤ a.val.length ∧
      Back R FS Slice.val (fun _ => a.val.length) r.2 := fun p e => by
  simp only [Std.core.slice.index.Slice.index_mut, SliceIndexRangeUsizeSlice.index_mut] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e; rename_i hi
  have b : Back R FS Slice.val (fun _ => a.val.length) fun s' : Slice α =>
      Slice.from (a.val.setSlice! i.start s'.val) (by simp) :=
    fun S hS u hu => ⟨by simpa using (h.mono hS).setSlice _ hu, by simp⟩
  refine ⟨by simpa using h.slice _ _, ?_⟩
  simp only [← and_assoc]
  refine ⟨?_, b⟩
  simp [List.slice] at hi ⊢; omega
theorem core.slice.index.Slice.index.rangeTo {a : Slice α} (i) (h : All R a.val) :
    V (Std.core.slice.index.Slice.index (SliceIndexRangeToUsizeSlice α) a i) fun r => All R r.val ∧ r.val.length = i.end.val ∧ i.end.val ≤ a.val.length := fun p e => by
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeToUsizeSlice.index] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e; rename_i hi
  refine ⟨by simpa using h.take _, ?_⟩
  simp [List.slice] at hi ⊢; omega
theorem core.slice.index.Slice.index_mut.rangeTo {a : Slice α} (i) (h : All R a.val) :
    V (Std.core.slice.index.Slice.index_mut (SliceIndexRangeToUsizeSlice α) a i) fun r => All R r.1.val ∧ r.1.val.length = i.end.val ∧ i.end.val ≤ a.val.length ∧
      Back R FS Slice.val (fun _ => a.val.length) r.2 := fun p e => by
  simp only [Std.core.slice.index.Slice.index_mut, SliceIndexRangeToUsizeSlice.index_mut] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e; rename_i hi
  have b : Back R FS Slice.val (fun _ => a.val.length) fun s' : Slice α =>
      Slice.from (a.val.setSlice! 0 s'.val) (by simp) :=
    fun S hS u hu => ⟨by simpa using (h.mono hS).setSlice _ hu, by simp⟩
  refine ⟨by simpa using h.take _, ?_⟩
  simp only [← and_assoc]
  refine ⟨?_, b⟩
  simp [List.slice] at hi ⊢; omega
theorem core.slice.index.Slice.index.rangeFrom {a : Slice α} (i) (h : All R a.val) :
    V (Std.core.slice.index.Slice.index (SliceIndexRangeFromUsizeSlice α) a i) fun r => All R r.val ∧ r.val.length = a.val.length - i.start.val ∧ i.start.val ≤ a.val.length := fun p e => by
  simp only [Std.core.slice.index.Slice.index, SliceIndexRangeFromUsizeSlice.index] at e
  split at e <;> simp only [Result.ok.injEq, fail_not_ok] at e
  subst e; rename_i hi
  refine ⟨by simpa using h.drop _, ?_⟩
  simp at hi ⊢; omega
theorem vec_index_mut {I O : Type} {inst : SliceIndex I (Slice α) O} {F} {P : O → Prop} {a : alloc.vec.Vec α} {i : I}
    (h : V (inst.index_mut i a.slice) fun r => P r.1 ∧ Back R F Slice.val (fun _ => a.val.length) r.2) :
    V (Std.alloc.vec.Vec.index_mut inst a i) fun r => P r.1 ∧ Back R F Std.alloc.vec.Vec.val (fun _ => a.val.length) r.2 := by
  intro p hp
  obtain ⟨⟨o, f⟩, h1, h2⟩ := bind_eq_ok hp
  obtain ⟨r1, r2⟩ := h _ h1
  obtain rfl := Result.ok_injective h2
  exact ⟨r1, r2⟩
theorem alloc.vec.Vec.index.usize {a : alloc.vec.Vec α} (i) (h : All R a.val) :
    V (Std.alloc.vec.Vec.index (SliceIndexUsizeSlice α) a i) fun r => R r := core.slice.index.Slice.index.usize (a := a.slice) i h
theorem alloc.vec.Vec.index_mut.usize {a : alloc.vec.Vec α} (i) (h : All R a.val) :
    V (Std.alloc.vec.Vec.index_mut (SliceIndexUsizeSlice α) a i) fun r => R r.1 ∧ Back R FId Std.alloc.vec.Vec.val (fun _ => a.val.length) r.2 := vec_index_mut (core.slice.index.Slice.index_mut.usize (a := a.slice) i h)
theorem alloc.vec.Vec.index.range {a : alloc.vec.Vec α} (i) (h : All R a.val) :
    V (Std.alloc.vec.Vec.index (SliceIndexRangeUsizeSlice α) a i) fun r => All R r.val ∧ r.val.length = i.end.val - i.start.val ∧ i.start.val ≤ i.end.val ∧ i.end.val ≤ a.val.length := core.slice.index.Slice.index.range (a := a.slice) i h
theorem alloc.vec.Vec.index_mut.range {a : alloc.vec.Vec α} (i) (h : All R a.val) :
    V (Std.alloc.vec.Vec.index_mut (SliceIndexRangeUsizeSlice α) a i) fun r => All R r.1.val ∧ r.1.val.length = i.end.val - i.start.val ∧ i.start.val ≤ i.end.val ∧ i.end.val ≤ a.val.length ∧
      Back R FS Std.alloc.vec.Vec.val (fun _ => a.val.length) r.2 := fun p hp => by
  obtain ⟨⟨o, f⟩, h1, h2⟩ := bind_eq_ok hp
  have := core.slice.index.Slice.index_mut.range (a := a.slice) i h _ h1
  obtain rfl := Result.ok_injective h2
  exact this
theorem alloc.vec.Vec.index.rangeTo {a : alloc.vec.Vec α} (i) (h : All R a.val) :
    V (Std.alloc.vec.Vec.index (SliceIndexRangeToUsizeSlice α) a i) fun r => All R r.val ∧ r.val.length = i.end.val ∧ i.end.val ≤ a.val.length := core.slice.index.Slice.index.rangeTo (a := a.slice) i h
theorem core.array.Array.index.range {a : Array α n} (i) (h : All R a.val) :
    V (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeUsizeSlice α)) a i) fun r => All R r.val ∧ r.val.length = i.end.val - i.start.val ∧ i.start.val ≤ i.end.val ∧ i.end.val ≤ a.val.length := fun p e => by
  simpa only [to_slice_val] using core.slice.index.Slice.index.range (R := R) (a := a.to_slice) i (by rwa [to_slice_val]) p e
theorem core.array.Array.index.rangeTo {a : Array α n} (i) (h : All R a.val) :
    V (Std.core.array.Array.index (core.ops.index.IndexSlice (SliceIndexRangeToUsizeSlice α)) a i) fun r => All R r.val ∧ r.val.length = i.end.val ∧ i.end.val ≤ a.val.length := fun p e => by
  simpa only [to_slice_val] using core.slice.index.Slice.index.rangeTo (R := R) (a := a.to_slice) i (by rwa [to_slice_val]) p e
end LV

/-! Functions that clone. Here k bounds one clone, m the number of clones and z the allocation. -/
namespace LB
variable [Wt] {α : Type} {R S : α → Prop} {c : core.clone.Clone α} {cl : α → Trace} {sz m z : ℕ} {k : Cost}
  (hc : ∀ a, R a → B (c.clone a) (cl a) S k)
include hc
theorem list_clone {l : List α} (h : All R l) {o} (e : List.clone c.clone l = ok o) :
    All S o.val ∧ ∀ x ∈ l, W (cl x) k := by
  induction l with
  | nil => obtain ⟨o, ho⟩ := o; obtain rfl := List.eq_nil_of_length_eq_zero ho; exact ⟨All.nil _, by simp⟩
  | cons a l ih =>
    simp only [List.clone, List.mapM_with_length] at e
    obtain ⟨⟨t, ht⟩, e1, e2⟩ := bind_eq_ok e
    obtain ⟨x, e3, e4⟩ := bind_eq_ok e2
    obtain rfl := Result.ok_injective e4
    have := ih (fun x hx => h x (by simp [hx])) e1
    have b := hc a (h a (by simp)) _ e3
    exact ⟨All.cons b.1 this.1, by simpa using ⟨b.2, this.2⟩⟩
theorem slice_clone {s o : Slice α} (h : All R s.val) (hm : s.val.length ≤ m) (e : Slice.clone c.clone s = ok o) :
    (All S o.val ∧ o.val.length = s.val.length) ∧ W (s.val.flatMap cl) (k.smul m) := by
  have l := Slice.clone_length e
  obtain ⟨t, e1, e2⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective e2
  have := list_clone hc h e1
  exact ⟨⟨by simpa using this.1, l⟩, W.flatMap this.2 hm⟩
theorem core.array.CloneArray.clone {n} {a : Array α n} (h : All R a.val) (hm : a.val.length ≤ m) :
    B (Std.core.array.CloneArray.clone c a) (Prim.core.array.CloneArray.clone c cl a) (fun r => All S r.val) (k.smul m) := fun o e => by
  obtain ⟨t, e1, e2⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective e2
  have := list_clone hc h e1
  exact ⟨by simpa using this.1, W.flatMap this.2 hm⟩
theorem alloc.vec.from_elem [Filler α] {x : α} {n : Usize} (h : R x) (hm : n.val ≤ m) (hz : n.val * sz ≤ z) :
    B (Std.alloc.vec.from_elem c x n) (Prim.alloc.vec.from_elem sz c cl x n)
      (fun r => All S r.val ∧ r.val.length = n.val) (Cost.add ⟨2, z, 0, 0⟩ (k.smul m)) := fun o e => by
  obtain ⟨t, e1, e2⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective e2
  have := list_clone hc (All.replicate _ h) e1
  exact ⟨⟨by simpa using this.1, by simpa using t.property⟩,
    ((W.see _).append ((W.alloc hz).append (W.flatMap this.2 (by simpa)))).le
      (by simp only [Cost.Le, Cost.add, one]; refine ⟨by omega, by simp, by omega, by omega⟩)⟩
theorem alloc.vec.Vec.extend_from_slice {a : alloc.vec.Vec α} {s : Slice α} (h : All R s.val) (h' : All S a.val)
    (hm : s.val.length ≤ m) (hz : (a.val.length + s.val.length) * sz ≤ z) :
    B (Std.alloc.vec.Vec.extend_from_slice c a s) (Prim.alloc.vec.Vec.extend_from_slice sz c cl a s)
      (fun r => All S r.val ∧ r.val.length = a.val.length + s.val.length) (Cost.add ⟨1, z, 0, 0⟩ (k.smul m)) := fun o e => by
  simp only [Std.alloc.vec.Vec.extend_from_slice] at e
  split at e <;> try simp only [fail_not_ok] at e
  split at e <;> simp only [Result.ok.injEq, vis_not_ok, div_not_ok] at e
  subst e
  rename_i t ht
  have := slice_clone hc h hm (o := t) (by simpa using ht)
  exact ⟨⟨by simpa using h'.append this.1.1, by simp [this.1.2]⟩, (W.alloc hz).append this.2⟩
theorem alloc.slice.Slice.to_vec {s : Slice α} (h : All R s.val) (hm : s.val.length ≤ m) (hz : s.val.length * sz ≤ z) :
    B (Std.alloc.slice.Slice.to_vec c s) (Prim.alloc.slice.Slice.to_vec sz c cl s)
      (fun r => All S r.val ∧ r.val.length = s.val.length) (Cost.add ⟨1, z, 0, 0⟩ (k.smul m)) := fun o e => by
  obtain ⟨t, e1, e2⟩ := bind_eq_ok e
  obtain rfl := Result.ok_injective e2
  have := slice_clone hc h hm e1
  exact ⟨this.1, (W.alloc hz).append this.2⟩
theorem alloc.vec.CloneVec.clone {s : alloc.vec.Vec α} (h : All R s.val) (hm : s.val.length ≤ m) (hz : s.val.length * sz ≤ z) :
    B (Std.alloc.vec.CloneVec.clone c s) (Prim.alloc.vec.CloneVec.clone sz c cl s)
      (fun r => All S r.val ∧ r.val.length = s.val.length) (Cost.add ⟨1, z, 0, 0⟩ (k.smul m)) := alloc.slice.Slice.to_vec hc (s := s.slice) h hm hz
theorem alloc.vec.Vec.resize {a : alloc.vec.Vec α} {n : Usize} {x : α} (h : R x) (h' : All S a.val)
    (hm : n.val ≤ m) (hz : n.val * sz ≤ z) :
    B (Std.alloc.vec.Vec.resize c a n x) (Prim.alloc.vec.Vec.resize sz c cl a n x)
      (fun r => All S r.val ∧ r.val.length = n.val) (Cost.add ⟨2, z, 0, 0⟩ (k.smul m)) := fun o e => by
  have two : ∀ {l t}, W t (k.smul m) → W (.see l :: .alloc (n.val * sz) :: t) (Cost.add ⟨2, z, 0, 0⟩ (k.smul m)) := fun w =>
    ((W.see _).append ((W.alloc hz).append w)).le
      (by simp only [Cost.Le, Cost.add, one]; refine ⟨by omega, by simp, by omega, by omega⟩)
  simp only [Std.alloc.vec.Vec.resize] at e
  split at e
  · rename_i hl
    have hl : n.val < a.val.length := hl
    obtain rfl := Result.ok_injective e
    have z0 : n.val - a.val.length = 0 := by omega
    refine ⟨⟨?_, by simp⟩, two (by rw [z0]; exact W.nil _)⟩
    simpa [List.resize, z0] using h'.take _
  · obtain ⟨y, e1, e2⟩ := bind_eq_ok e
    obtain rfl := Result.ok_injective e2
    have b := hc x h _ e1
    refine ⟨⟨?_, by simp⟩, two (W.flatMap (fun _ hy => List.eq_of_mem_replicate hy ▸ b.2) (by simp; omega))⟩
    simpa [List.resize] using (h'.take _).append (All.replicate _ b.1)
end LB
end Sylvanite.Leak.Bound
