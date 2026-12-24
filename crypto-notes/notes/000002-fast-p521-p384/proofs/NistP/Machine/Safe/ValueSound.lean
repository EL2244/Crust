import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Linarith
import NistP.Machine.Safe.Value
import Isa.Sym.ValueSound
/-! # Soundness of the abstract values -/
namespace Isa.Safe
open Isa.Core X86 Sym

def Off.val (γ : Nat → W) : Off → W
  | .k c => c
  | .g i => γ i

def Off.In (n : Nat) : Off → Prop
  | .k _ => True
  | .g i => i < n

def Cond.Holds (γ : Nat → W) : Cond → Prop
  | .z a => a.val γ = 0
  | .nz a => a.val γ ≠ 0
  | .lt a b => (a.val γ).toNat < (b.val γ).toNat
  | .ge a b => (b.val γ).toNat ≤ (a.val γ).toNat

def Cond.In (n : Nat) : Cond → Prop
  | .z a | .nz a => a.In n
  | .lt a b | .ge a b => a.In n ∧ b.In n

/-- The addresses, and the measure of the current loop. -/
structure Cx where
  env : Env
  β : Nat → W
  M : Nat

/-- The abstract value uses names below `n` and describes the word. -/
def AV.Is (cx : Cx) (γ : Nat → W) (n : Nat) : AV → W → Prop
  | .top, _ => True
  | .w o, x => o.In n ∧ x = o.val γ
  | .p b o, x => o.In n ∧ x = cx.β b + o.val γ
  | .code i, x => x = cx.env.sym (.code i)
  | .cond c, x => c.In n ∧ (c.Holds γ → x = 1) ∧ (¬ c.Holds γ → x = 0)
  | .q a e b o, x => (a.In n ∧ o.In n) ∧ ((a.val γ).toNat = e → x = 0) ∧ (e < (a.val γ).toNat → x = cx.β b + o.val γ ∧ x ≠ 0)
  | .pair a b, x => (a.In n ∧ b.In n) ∧ W.ext x 0 32 = W.ext (a.val γ) 0 32 ∧ W.ext x 32 32 = W.ext (b.val γ) 0 32

structure Fact.Holds (M : Nat) (γ : Nat → W) (n : Nat) (f : Fact) (x : W) : Prop where
  lo : f.lo ≤ x.toNat
  hi : x.toNat ≤ f.hi
  res : x.toNat ≡ f.r [MOD f.m]
  le : 1 ≤ f.rel → x.toNat ≤ M
  lt : 2 ≤ f.rel → x.toNat < M
  zeq : ∀ a b, f.zeq = some (a, b) → a.In n ∧ b.In n ∧ (x = 0 ↔ a.val γ = b.val γ)
  full : ∀ a b, f.zeq = some (a, b) → f.full = true → x = a.val γ - b.val γ
  plus : ∀ a c, f.plus = some (a, c) → a.In n ∧ a.val γ = x + c
  bits : x.toNat ||| f.bits = f.bits

def AV.In (n : Nat) : AV → Prop
  | .w o | .p _ o => o.In n
  | .cond c => c.In n
  | .q a _ _ b | .pair a b => a.In n ∧ b.In n
  | _ => True

structure Names.Ok (cx : Cx) (γ : Nat → W) (N : Names) : Prop where
  facts : ∀ i f, N.facts.get i = some f → i < N.next ∧ f.Holds cx.M γ N.next (γ i)
  memo : ∀ e ∈ N.memo, ∀ x y z, e.2.1.Is cx γ N.next x → e.2.2.1.Is cx γ N.next y → e.2.2.2.1.Is cx γ N.next z →
    e.2.2.2.2.Is cx γ N.next (e.1.eval x y z)
  memoIn : ∀ e ∈ N.memo, e.2.1.In N.next ∧ e.2.2.1.In N.next ∧ e.2.2.2.1.In N.next

/-- More names, with the old ones unchanged. -/
def Ext (γ : Nat → W) (n : Nat) (γ' : Nat → W) (n' : Nat) : Prop := n ≤ n' ∧ ∀ i, i < n → γ' i = γ i

theorem Ext.refl (γ n) : Ext γ n γ n := ⟨Nat.le_refl _, fun _ _ => rfl⟩
theorem Ext.trans {γ n γ' n' γ'' n''} (a : Ext γ n γ' n') (b : Ext γ' n' γ'' n'') : Ext γ n γ'' n'' :=
  ⟨a.1.trans b.1, fun i h => (b.2 i (Nat.lt_of_lt_of_le h a.1)).trans (a.2 i h)⟩

variable {cx : Cx} {γ γ' : Nat → W} {n n' : Nat} {N : Names}

theorem Off.In.mono {o : Off} (h : o.In n) (e : n ≤ n') : o.In n' := by
  cases o
  · trivial
  · exact Nat.lt_of_lt_of_le h e

theorem Off.val_ext {o : Off} (h : o.In n) (e : Ext γ n γ' n') : o.val γ' = o.val γ := by
  cases o
  · rfl
  · exact e.2 _ h

theorem Cond.In.mono {c : Cond} (h : c.In n) (e : n ≤ n') : c.In n' := by
  cases c <;> first | exact Off.In.mono h e | exact ⟨h.1.mono e, h.2.mono e⟩

theorem Cond.holds_ext {c : Cond} (h : c.In n) (e : Ext γ n γ' n') : c.Holds γ' ↔ c.Holds γ := by
  cases c <;> simp only [Cond.Holds]
  · rw [Off.val_ext h e]
  · rw [Off.val_ext h e]
  · rw [Off.val_ext h.1 e, Off.val_ext h.2 e]
  · rw [Off.val_ext h.1 e, Off.val_ext h.2 e]

theorem AV.Is.ext {v : AV} {x : W} (h : v.Is cx γ n x) (e : Ext γ n γ' n') : v.Is cx γ' n' x := by
  cases v with
  | top => trivial
  | w o => exact ⟨h.1.mono e.1, by rw [Off.val_ext h.1 e]; exact h.2⟩
  | p b o => exact ⟨h.1.mono e.1, by rw [Off.val_ext h.1 e]; exact h.2⟩
  | code i => exact h
  | cond c => exact ⟨h.1.mono e.1, by rw [Cond.holds_ext h.1 e]; exact h.2⟩
  | q a _ _ b | pair a b => exact ⟨⟨h.1.1.mono e.1, h.1.2.mono e.1⟩, by rw [Off.val_ext h.1.1 e, Off.val_ext h.1.2 e]; exact h.2⟩

theorem AV.Is.back {v : AV} {x : W} (h : v.Is cx γ' n' x) (i : v.In n) (e : Ext γ n γ' n') : v.Is cx γ n x := by
  cases v with
  | top => trivial
  | w o => exact ⟨i, by rw [← Off.val_ext i e]; exact h.2⟩
  | p b o => exact ⟨i, by rw [← Off.val_ext i e]; exact h.2⟩
  | code i => exact h
  | cond c => exact ⟨i, by rw [← Cond.holds_ext i e]; exact h.2⟩
  | q a _ _ b | pair a b => exact ⟨i, by rw [← Off.val_ext i.1 e, ← Off.val_ext i.2 e]; exact h.2⟩

theorem AV.Is.in_ {v : AV} {x : W} (h : v.Is cx γ n x) : v.In n := by
  cases v <;> first | trivial | exact h.1

theorem AV.In.mono {v : AV} (h : v.In n) (e : n ≤ n') : v.In n' := by
  cases v <;> first | trivial | exact Off.In.mono h e | exact Cond.In.mono h e | exact ⟨h.1.mono e, h.2.mono e⟩

theorem Fact.Holds.ext {M f x} (h : Fact.Holds M γ n f x) (e : Ext γ n γ' n') : Fact.Holds M γ' n' f x :=
  ⟨h.lo, h.hi, h.res, h.le, h.lt,
   fun a b z => let ⟨i, j, k⟩ := h.zeq a b z
     ⟨i.mono e.1, j.mono e.1, by rw [Off.val_ext i e, Off.val_ext j e]; exact k⟩,
   fun a b z t => let ⟨i, j, _⟩ := h.zeq a b z
     by rw [Off.val_ext i e, Off.val_ext j e]; exact h.full a b z t,
   fun a c z => let ⟨i, k⟩ := h.plus a c z; ⟨i.mono e.1, by rw [Off.val_ext i e]; exact k⟩, h.bits⟩

theorem bits_all (x : W) : x.toNat ||| (2 ^ 64 - 1) = 2 ^ 64 - 1 := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or, Nat.testBit_two_pow_sub_one]
  by_cases h : i < 64
  · simp [h]
  · simp [h, Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le x.isLt (Nat.pow_le_pow_right (by decide) (Nat.le_of_not_lt h)))]

theorem le_of_bits {a b : Nat} (h : a ||| b = b) : a ≤ b := h ▸ Nat.left_le_or

theorem bits_of {a b : Nat} (h : ∀ i, a.testBit i = true → b.testBit i = true) : a ||| b = b := by
  apply Nat.eq_of_testBit_eq
  intro i
  rw [Nat.testBit_or]
  cases e : a.testBit i
  · simp
  · simp [h i e]

theorem bit_of {a b : Nat} (h : a ||| b = b) {i : Nat} (t : a.testBit i = true) : b.testBit i = true := by
  rw [← h, Nat.testBit_or, t]; rfl

/-- A fact without relations to other words. -/
theorem Fact.plain {M} {f : Fact} {x : W} (lo : f.lo ≤ x.toNat) (hi : x.toNat ≤ f.hi) (res : x.toNat ≡ f.r [MOD f.m])
    (rel : f.rel = 0) (z : f.zeq = none) (p : f.plus = none) (b : x.toNat ||| f.bits = f.bits := by exact bits_all _) :
    f.Holds M γ n x :=
  ⟨lo, hi, res, by omega, by omega, by simp [z], by simp [z], by simp [p], b⟩

theorem Names.Ok.fact (h : N.Ok cx γ) (o : Off) : (N.fact o).Holds cx.M γ N.next (o.val γ) := by
  cases o with
  | k c => exact Fact.plain (Nat.le_refl _) (Nat.le_refl _) (Nat.ModEq.refl _) rfl rfl rfl (Nat.or_self _)
  | g i =>
    simp only [Names.fact]
    cases e : N.facts.get i with
    | some f => exact (h.facts i f e).2
    | none =>
      have := (γ i).isLt
      exact Fact.plain (Nat.zero_le _) (by simp only [Option.getD, Off.val]; omega) (Nat.modEq_one) rfl rfl rfl

theorem Names.Ok.exact (h : N.Ok cx γ) {o : Off} {v : Nat} (e : N.exact o = some v) : (o.val γ).toNat = v := by
  have := h.fact o
  simp only [Names.exact] at e
  split at e
  · cases e; have a := this.lo; have b := this.hi; omega
  · cases e

/-- The result describes `x`, under more names. -/
def Res (cx : Cx) (γ : Nat → W) (N : Names) (r : AV × Names) (x : W) : Prop :=
  ∃ γ', Ext γ N.next γ' r.2.next ∧ r.2.Ok cx γ' ∧ r.1.Is cx γ' r.2.next x

theorem Res.same {v x} (h : N.Ok cx γ) (i : AV.Is cx γ N.next v x) : Res cx γ N (v, N) x := ⟨γ, Ext.refl _ _, h, i⟩

theorem Names.Ok.grow (h : N.Ok cx γ) (x : W) (t : Trie Fact)
    (ht : ∀ i f, t.get i = some f → N.facts.get i = some f ∨ (i = N.next ∧ f.Holds cx.M γ N.next x)) :
    Ext γ N.next (fun i => if i = N.next then x else γ i) (N.next + 1) ∧
    Names.Ok cx (fun i => if i = N.next then x else γ i) { N with facts := t, next := N.next + 1 } := by
  have e : Ext γ N.next (fun i => if i = N.next then x else γ i) (N.next + 1) :=
    ⟨Nat.le_succ _, fun i hi => ite_eq_right (by omega)⟩
  refine ⟨e, fun i f hf => ?_, fun m hm x y z a b c => ?_, fun m hm => ?_⟩
  · rcases ht i f hf with o | ⟨rfl, o⟩
    · have := h.facts i f o
      exact ⟨Nat.lt_succ_of_lt this.1, by have k := this.2.ext e; rw [← e.2 i this.1] at k; exact k⟩
    · exact ⟨Nat.lt_succ_self _, by simpa using o.ext e⟩
  · have i := h.memoIn m hm
    exact (h.memo m hm x y z (a.back i.1 e) (b.back i.2.1 e) (c.back i.2.2 e)).ext e
  · have i := h.memoIn m hm
    exact ⟨i.1.mono e.1, i.2.1.mono e.1, i.2.2.mono e.1⟩

theorem res_fresh (h : N.Ok cx γ) {f : Fact} {x : W} (hf : f.Holds cx.M γ N.next x) :
    Res cx γ N (.w (N.fresh f).1, (N.fresh f).2) x := by
  obtain ⟨e, o⟩ := h.grow x (N.facts.set N.next f) fun i f' hi => by
    rw [Trie.get_set] at hi
    split at hi
    · cases hi; exact Or.inr ⟨‹_›, hf⟩
    · exact Or.inl hi
  exact ⟨_, e, o, Nat.lt_succ_self _, by simp [Names.fresh, Off.val]⟩

theorem res_any (h : N.Ok cx γ) (x : W) : Res cx γ N N.any x := by
  obtain ⟨e, o⟩ := h.grow x N.facts fun i f' hi => Or.inl hi
  exact ⟨_, e, o, Nat.lt_succ_self _, by simp [Off.val]⟩

theorem res_top (h : N.Ok cx γ) (x : W) : Res cx γ N (.top, N) x := Res.same h trivial

theorem res_range (h : N.Ok cx γ) {f : Fact} {x : W} (hf : f.Holds cx.M γ N.next x) : Res cx γ N (N.range f) x := by
  unfold Names.range
  split
  · rename_i e
    refine Res.same h ⟨trivial, ?_⟩
    have := hf.lo; have := hf.hi
    apply BitVec.eq_of_toNat_eq
    simp only [Off.val, BitVec.toNat_ofNat]
    have := x.isLt
    rw [Nat.mod_eq_of_lt (by omega)]; omega
  · exact res_fresh h hf

theorem res_bits (h : N.Ok cx γ) {x : W} {k b : Nat} (hx : x.toNat ≤ k) (hb : x.toNat ||| b = b) :
    Res cx γ N (N.range { hi := k, bits := b }) x :=
  res_range h (Fact.plain (Nat.zero_le _) hx Nat.modEq_one rfl rfl rfl hb)

theorem res_hi (h : N.Ok cx γ) {x : W} {k : Nat} (hx : x.toNat ≤ k) : Res cx γ N (N.range { hi := k }) x :=
  res_range h (Fact.plain (Nat.zero_le _) hx Nat.modEq_one rfl rfl rfl)

/-- A refinement keeps the names. -/
def Keeps (cx : Cx) (γ : Nat → W) (N : Names) (r : Option Names) : Prop :=
  ∃ N', r = some N' ∧ N'.Ok cx γ ∧ N'.next = N.next

theorem Keeps.bind {r : Option Names} {f : Names → Option Names} (h : Keeps cx γ N r)
    (k : ∀ N', N'.Ok cx γ → N'.next = N.next → Keeps cx γ N' (f N')) : Keeps cx γ N (r.bind f) := by
  obtain ⟨N', rfl, o, e⟩ := h
  obtain ⟨N'', a, b, c⟩ := k N' o e
  exact ⟨N'', a, b, c.trans e⟩

theorem keeps_self (h : N.Ok cx γ) : Keeps cx γ N (some N) := ⟨N, rfl, h, rfl⟩

theorem up_le {f : Fact} {x v : Nat} (r : x ≡ f.r [MOD f.m]) (h : v ≤ x) : f.up v ≤ x := by
  unfold Fact.up
  split
  · rename_i m
    have a := Nat.mod_lt v (show 0 < f.m by omega)
    have k : f.r % f.m + f.m - v % f.m ≡ x - v [MOD f.m] := by
      apply Nat.ModEq.add_right_cancel (Nat.mod_modEq v f.m)
      rw [Nat.sub_add_cancel (by omega), Nat.sub_add_cancel h]
      exact Eq.trans (by simp) r.symm
    have := Nat.mod_le (x - v) f.m
    rw [k]; omega
  · exact h

theorem narrow_keeps (h : N.Ok cx γ) {o : Off} (i : o.In N.next) {lo hi : Nat}
    (l : lo ≤ (o.val γ).toNat) (u : (o.val γ).toNat ≤ hi) : Keeps cx γ N (N.narrow o lo hi) := by
  have f := h.fact o
  have := f.lo; have := f.hi
  simp only [Names.narrow]
  rw [ite_eq_left (by omega)]
  cases o with
  | k c => exact keeps_self h
  | g j =>
    refine ⟨_, rfl, ⟨fun a g ha => ?_, h.memo, h.memoIn⟩, rfl⟩
    simp only [Trie.get_set] at ha
    split at ha
    · cases ha; subst a
      simp only [Off.val] at *
      exact ⟨i, up_le f.res (by omega), by simp only; omega, f.res, f.le, f.lt, f.zeq, f.full, f.plus, f.bits⟩
    · exact h.facts a g ha

theorem avoid_keeps (h : N.Ok cx γ) {o : Off} (i : o.In N.next) {v : Nat} (d : (o.val γ).toNat ≠ v) :
    Keeps cx γ N (N.avoid o v) := by
  have f := h.fact o
  have := f.lo; have := f.hi
  simp only [Names.avoid]
  split
  · refine narrow_keeps h i ?_ (by omega)
    split
    · rename_i e
      have d := (Nat.modEq_iff_dvd' (show v ≤ (o.val γ).toNat by omega)).1 (Eq.trans e f.res.symm)
      have := Nat.le_of_dvd (by omega) d
      omega
    · omega
  · split
    · exact narrow_keeps h i (by omega) (by omega)
    · exact keeps_self h

theorem differ_keeps (h : N.Ok cx γ) {a b : Off} (i : a.In N.next) (j : b.In N.next) (d : a.val γ ≠ b.val γ) :
    Keeps cx γ N (N.differ a b) := by
  have d' : (a.val γ).toNat ≠ (b.val γ).toNat := fun e => d (BitVec.eq_of_toNat_eq e)
  unfold Names.differ
  split
  · rename_i e; exact avoid_keeps h i (by rw [← h.exact e]; exact d')
  · rename_i e; exact avoid_keeps h j (by rw [← h.exact e]; exact d'.symm)
  · exact keeps_self h

theorem back_keeps (h : N.Ok cx γ) (o : Off) : Keeps cx γ N (N.back o) := by
  have f := h.fact o
  simp only [Names.back]
  split
  · rename_i x c e
    obtain ⟨i, v⟩ := f.plus x c e
    have := f.lo; have := f.hi
    split
    · have : (x.val γ).toNat = (o.val γ).toNat + c.toNat := by rw [v, BitVec.toNat_add]; omega
      exact narrow_keeps h i (by omega) (by omega)
    · exact keeps_self h
  · exact keeps_self h

theorem assume_keeps (h : N.Ok cx γ) {c : Cond} (i : c.In N.next) (t : c.Holds γ) : Keeps cx γ N (N.assume c) := by
  cases c with
  | z a =>
    have t : a.val γ = 0 := t
    refine (narrow_keeps h i (by omega) (by simp [t])).bind fun N' h' e => ?_
    split
    · rename_i x y z
      obtain ⟨i1, i2, k⟩ := (h'.fact a).zeq x y z
      have k := k.1 t
      refine (narrow_keeps h' i1 (k ▸ (h'.fact y).lo) (k ▸ (h'.fact y).hi)).bind fun N'' h'' e' => ?_
      exact narrow_keeps h'' (e' ▸ i2) (k ▸ (h''.fact x).lo) (k ▸ (h''.fact x).hi)
    · exact keeps_self h'
  | nz a =>
    have t : a.val γ ≠ 0 := t
    refine (avoid_keeps h i fun e => t (BitVec.eq_of_toNat_eq e)).bind fun N' h' e => ?_
    split
    · rename_i x y z
      obtain ⟨i1, i2, k⟩ := (h'.fact a).zeq x y z
      exact differ_keeps h' i1 i2 fun e => t (k.2 e)
    · exact keeps_self h'
  | lt a b =>
    have t : (a.val γ).toNat < (b.val γ).toNat := t
    have := (h.fact b).hi
    simp only [Names.assume]
    rw [ite_eq_right (by omega)]
    refine Keeps.bind ((narrow_keeps h i.1 (by omega) (by omega)).bind fun N' h' e => ?_) fun N' h' _ => back_keeps h' a
    have := (h'.fact a).lo
    have := (b.val γ).isLt
    exact narrow_keeps h' (e ▸ i.2) (by omega) (by omega)
  | ge a b =>
    have t : (b.val γ).toNat ≤ (a.val γ).toNat := t
    have := (h.fact b).lo
    have := (a.val γ).isLt
    refine Keeps.bind ((narrow_keeps h i.1 (by omega) (by omega)).bind fun N' h' e => ?_) fun N' h' _ => back_keeps h' b
    have := (h'.fact a).hi
    exact narrow_keeps h' (e ▸ i.2) (by omega) (by omega)

theorem Cond.not_in {c : Cond} (h : c.In n) : c.not.In n := by cases c <;> exact h

theorem Cond.not_holds {c : Cond} : c.not.Holds γ ↔ ¬ c.Holds γ := by
  cases c <;> simp [Cond.not, Cond.Holds]

theorem test_spec {v : AV} {x : W} {c : Cond} (h : v.Is cx γ n x) (t : v.test = some c) :
    c.In n ∧ (c.Holds γ ↔ x ≠ 0) := by
  cases v <;> simp only [AV.test, Option.some.injEq, reduceCtorEq] at t
  · subst t; exact ⟨h.1, by rw [h.2]; rfl⟩
  · subst t
    exact ⟨h.1, fun k => by rw [h.2.1 k]; decide, fun k => Classical.byContradiction fun d => k (h.2.2 d)⟩

end Isa.Safe
