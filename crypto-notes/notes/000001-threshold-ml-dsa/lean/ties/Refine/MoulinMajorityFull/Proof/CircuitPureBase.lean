import Refine.MoulinMajorityFull.Proof.CircuitRoundM
import Refine.MoulinMajorityFull.Proof.SlotsBase
import Rust.MoulinMajorityFull.Funs.Circuit
open Moulin MoulinMajority
open moulin_majority_full.circuit
namespace Refine.MoulinMajorityFull.Circ
open Aeneas Aeneas.Std Result Aeneas.Std.WP ControlFlow moulin_majority_full Moulin.Proof Classical

def twos {ty : UScalarTy} (l : List (UScalar ty × UScalar ty)) : List (ℕ × ℕ) := l.map fun z => (z.1.val, z.2.val)
def segsOf (c : circuit.Comparisons) : List (List (ℕ × ℕ)) := c.lists.val.map fun l => twos l.val
def onForm (a : Array I64 4#usize) (high low pair : Fp) : Fp :=
  (a.val[0]!).val * 1 + (a.val[1]!).val * high + (a.val[2]!).val * low + (a.val[3]!).val * pair
def roundsLeft (L : List (List (ℕ × ℕ))) : ℕ := (L.map fun l => Nat.clog 2 l.length).foldl max 0
def setWire (a : Array U32 128#usize) (x : ℕ) : ℕ := (a.val[x]!).val

theorem span_bare {β : Type} (body : Span → Result (ControlFlow Span β)) (I : ℕ → Prop) (post : β → Prop)
    (a b : Usize) (hab : a.val ≤ b.val) (h0 : I a.val)
    (hs : ∀ (i : Usize) it it', i.val < b.val → nextOf it = ok (some i, it') → I i.val →
      body it ⦃ r => (r = cont it' ∧ I (i.val + 1)) ∨ ∃ y, r = done y ∧ post y ⦄)
    (hd : ∀ it it', nextOf it = ok (none, it') → I b.val → body it ⦃ r => ∃ y, r = done y ∧ post y ⦄) :
    loop body ⟨a, b⟩ ⦃ post ⦄ := by
  refine loop.spec_decr_nat (fun x => b.val - x.start.val)
    (fun x => x.end = b ∧ x.start.val ≤ b.val ∧ I x.start.val) _ _ _ ?_ ⟨rfl, hab, h0⟩
  rintro it ⟨h1, h3, h4⟩
  obtain ⟨⟨o, it'⟩, e, e1, e2⟩ := spec_imp_exists (core.iter.range.IteratorRange.next_Usize_spec it)
  rw [h1] at e1 e2
  split at e1
  · obtain ⟨rfl, e1⟩ := e1
    refine spec_mono (hs _ it it' ‹_› e h4) ?_
    rintro _ (⟨rfl, h⟩ | ⟨y, rfl, h⟩)
    · exact ⟨⟨e2, by omega, e1 ▸ h⟩, by omega⟩
    · exact h
  · obtain ⟨rfl, -⟩ := e1
    refine spec_mono (hd it it' e (by rwa [show b.val = it.start.val by omega])) ?_
    rintro _ ⟨y, rfl, h⟩; exact h

theorem deref_val {α : Type} (v : alloc.vec.Vec α) : (alloc.vec.Vec.deref v).val = v.val := by simp [alloc.vec.Vec.deref]
theorem missing_val : circuit.MISSING.val = Prog.missing := by unfold circuit.MISSING; rfl
@[step] theorem made_spec (w : U32) (h : w.val < 2 ^ 32 - 1) : circuit.made w ⦃ r => r = w ⦄ := by
  have m := missing_val
  unfold Prog.missing at m
  unfold circuit.made
  have : w ≠ circuit.MISSING := fun e => by rw [e] at h; omega
  simp [massert, this]
theorem four (x : U64) (h : x.val < 4) : x = 0#u64 ∨ x = 1#u64 ∨ x = 2#u64 ∨ x = 3#u64 := by
  simp only [UScalar.eq_equiv]; simp; omega
@[step] theorem digit_spec (x : U64) (h : x.val < 4) : circuit.digit x ⦃ r =>
    ∀ high low pair, onForm r high low pair = onDigit (fun d => if d = x.val then 1 else 0) low high pair ⦄ := by
  rcases four x h with rfl | rfl | rfl | rfl <;> exact (spec_ok _).2 fun _ _ _ => by simp [onForm, onDigit, Array.make] <;> ring
@[step] theorem below_spec (x : U64) (h : x.val < 4) : circuit.below x ⦃ r =>
    ∀ high low pair, onForm r high low pair = onDigit (fun d => if d < x.val then 1 else 0) low high pair ⦄ := by
  rcases four x h with rfl | rfl | rfl | rfl <;> exact (spec_ok _).2 fun _ _ _ => by simp [onForm, onDigit, Array.make] <;> ring
@[step] theorem half_const_spec : program.HALF ⦃ r => Fp1 r 2⁻¹ ⦄ := by
  unfold program.HALF
  step as ⟨p, hp⟩
  step as ⟨a, ha⟩
  have ha : a.val = 16476570255361 := by
    rw [ha, show p = 16476570255361#u64 from UScalar.eq_of_val_eq hp]; decide
  step as ⟨b, hb⟩
  step as ⟨c, hc⟩
  step as ⟨r, hr⟩
  have : c.val = 8238285127681 := by rw [hc, hb, ha]; decide
  rw [this] at hr
  have e : ((8238285127681 : ℤ) : Fp) = 2⁻¹ := eq_inv_of_mul_eq_one_left (by decide +kernel)
  exact e ▸ hr
@[step] theorem half_spec (x : I64) : circuit.half x ⦃ r => Fp1 r ((x.val : Fp) * 2⁻¹) ⦄ := by
  unfold circuit.half
  step as ⟨a, ha⟩
  step as ⟨b, hb⟩
  exact mul_spec _ _ _ _ ha hb
@[step] theorem power_spec (e : Usize) (h : e.val < 63) : circuit.power e ⦃ r => Fp1 r (2 ^ e.val) ⦄ := by
  unfold circuit.power
  step as ⟨a, ha⟩
  step as ⟨r, hr⟩
  have : a.val = 2 ^ e.val := by
    have l : (2 : ℤ) ^ e.val < 2 ^ 63 := pow_lt_pow_right₀ (by norm_num) h
    have p : (0 : ℤ) < 2 ^ e.val := by positivity
    have s : I64.size = 2 ^ 64 := by simp [I64.size, I64.numBits]
    rw [ha, s, Int.shiftLeft_eq, one_mul]
    exact Int.bmod_eq_of_le (by push_cast; omega) (by push_cast; omega)
  rw [this] at hr
  simpa using hr
@[step] theorem t7_spec (b : Bool) : check_bits b ⦃ r => r = if b then .Ok () else .Err (.Failed .SquareOrBit) ⦄ := by
  unfold check_bits check holds; cases b <;> simp
theorem ne_spec {x y : U64} {a b : Fp} (hx : Fp1 x a) (hy : Fp1 y b) :
    core.cmp.PartialEq.ne.trait_default field.Fp.Insts.CoreCmpPartialEqFp x y ⦃ r => r = true ↔ a ≠ b ⦄ := by
  simp [core.cmp.PartialEq.ne.trait_default, core.cmp.PartialEq.ne.default, field.Fp.Insts.CoreCmpPartialEqFp.eq, hx.inj hy]
@[step] theorem are_bits_spec (v : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps v.val n f) :
    circuit.are_bits v ⦃ r => r = true ↔ ∀ i < n, f i = 0 ∨ f i = 1 ⦄ := by
  unfold circuit.are_bits circuit.are_bits_loop
  have hn : v.len.val = n := by simpa using h.1
  refine span_bare _ (fun k => ∀ i < k, f i = 0 ∨ f i = 1) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' hi e hs
    have hl : i.val < v.val.length := by simpa using hi
    have more (c : f i.val = 0 ∨ f i.val = 1) (j) (hj : j < i.val + 1) : f j = 0 ∨ f j = 1 :=
      if q : j = i.val then q ▸ c else hs j (by omega)
    unfold circuit.are_bits_loop.body
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    have fu : Fp1 u (f i.val) := hu ▸ h.get hl
    step with ne_spec fu zero_fp as ⟨b, hb⟩
    split
    · next c =>
      step as ⟨u', hu'⟩
      step with ne_spec (hu' ▸ h.get hl) one_fp as ⟨b', hb'⟩
      split
      · next c' => exact (spec_ok _).2 (.inr ⟨_, rfl, iff_of_false (by simp) fun a => (a i.val (by omega)).elim (hb.1 c) (hb'.1 c')⟩)
      · next c' => exact (spec_ok _).2 (.inl ⟨rfl, more (.inr (by_contra fun a => c' (hb'.2 a)))⟩)
    · next c => exact (spec_ok _).2 (.inl ⟨rfl, more (.inl (by_contra fun a => c (hb.2 a)))⟩)
  · intro it it' e hs
    unfold circuit.are_bits_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, iff_of_true rfl (hn ▸ hs)⟩
@[step] theorem first_one_spec (v : Slice U64) (n : ℕ) (f : ℕ → Fp) (h : Fps v.val n f) :
    circuit.first_one v ⦃ r => r.map (·.val) = (List.range n).find? (f · = 1) ⦄ := by
  unfold circuit.first_one circuit.first_one_loop
  have hn : v.len.val = n := by simpa using h.1
  refine span_bare _ (fun k => ∀ i < k, f i ≠ 1) _ _ _ (by simp) (by simp) ?_ ?_
  · intro i it it' hi e hs
    have hl : i.val < v.val.length := by simpa using hi
    unfold circuit.first_one_loop.body field.Fp.Insts.CoreCmpPartialEqFp.eq
    simp only [e, bind_tc_ok]
    step as ⟨u, hu⟩
    have fu := (hu ▸ h.get hl : Fp1 u (f i.val)).inj one_fp
    split
    · next c =>
      refine (spec_ok _).2 (.inr ⟨_, rfl, (List.find?_range_eq_some.2 ⟨by simpa [fu] using c, by simp; omega, fun j hj => ?_⟩).symm⟩)
      simpa using hs j hj
    · next c => exact (spec_ok _).2 (.inl ⟨rfl, fun j hj => if q : j = i.val then q ▸ by simpa [fu] using c else hs j (by omega)⟩)
  · intro it it' e hs
    unfold circuit.first_one_loop.body
    simp only [e, bind_tc_ok]
    exact (spec_ok _).2 ⟨_, rfl, (List.find?_eq_none.2 fun j hj => by simpa using hs j (by simpa [hn] using hj)).symm⟩
@[step] theorem default_spec : circuit.Comparisons.Insts.CoreDefaultDefault.default ⦃ r => segsOf r = [] ⦄ := by
  unfold circuit.Comparisons.Insts.CoreDefaultDefault.default alloc.vec.Vec.Insts.CoreDefaultDefault.default
  simp [segsOf]
end Refine.MoulinMajorityFull.Circ
