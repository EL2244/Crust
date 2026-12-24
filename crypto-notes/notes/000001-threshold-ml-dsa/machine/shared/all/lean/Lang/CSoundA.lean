import Lang.CTo
import Lang.Words
/-! Values of C expressions, operator by operator. -/
namespace Threshold.Lang.C
variable {s : St} {a b c e : E} {t u : Ty} {x y z v : Nat}

/-- One more than the largest value of the type. -/
def Ty.top : Ty → Nat | .int => 2 ^ 31 | t => 2 ^ t.bits
/-- e has the promoted type t and the value v. -/
structure U (s : St) (e : E) (t : Ty) (v : Nat) : Prop where
  ev : e.eval s = some (v : Int)
  ty : e.ty.up = t
  fit : v < t.top

theorem up_up (t : Ty) : t.up.up = t.up := by cases t <;> rfl
theorem join_up (t u : Ty) : (t.join u).up = t.join u := by cases t <;> cases u <;> rfl
theorem U.up (h : U s e t v) : t.up = t := by rw [← h.ty, up_up]
theorem top_left (h : t.up = t) : t.top ≤ (t.join u).top := by cases t <;> cases u <;> first | decide | cases h
theorem top_right (h : u.up = u) : u.top ≤ (t.join u).top := by cases t <;> cases u <;> first | decide | cases h
theorem top_pow (t : Ty) : ∃ k, t.top = 2 ^ k := by cases t <;> exact ⟨_, rfl⟩
theorem top_bits (h : t ≠ .int) : t.top = 2 ^ t.bits := by cases t <;> first | rfl | exact absurd rfl h
theorem conv_keep (h : v < t.top) : t.conv v = some (v : Int) := by
  cases t <;> simp only [Ty.conv, Ty.top, Ty.bits, reduceCtorEq, if_false, if_true, Option.some.injEq] at h ⊢ <;>
    first | omega | rw [if_pos (by omega)]
theorem conv_mod {r : Int} (h : t ≠ .int) (e : r % (2 ^ t.bits : Nat) = v) : t.conv r = some (v : Int) := by
  rw [Ty.conv, if_neg h, ← e]; rfl
theorem U.cast' (h : U s e t v) (k : t = u) (l : v = x) : U s e u x := k ▸ l ▸ h

theorem U.lit (h : v < 2 ^ 64) : U s (.lit v) (E.lit v).ty v := by
  refine ⟨by simp only [E.eval, test, if_pos h], ?_, ?_⟩ <;> simp only [E.ty] <;> (repeat' split) <;> first | rfl | assumption
theorem U.small (h : v < 2 ^ 31) : U s (.lit v) .int v := (U.lit (by omega)).cast' (by simp only [E.ty, if_pos h]) rfl
theorem load_ok (ht : t ≠ .int) (h : v < 2 ^ t.bits) : load t v = some (v : Int) := by simp only [load, test, if_pos (And.intro ht h)]
theorem up_fit (ht : t ≠ .int) (h : v < 2 ^ t.bits) : v < t.up.top := by
  cases t <;> simp only [Ty.up, Ty.top, Ty.bits] at h ⊢ <;> first | omega | exact absurd rfl ht
theorem U.var {n : String} {k : Nat} (ht : t ≠ .int) (e : s.var k = v) (h : v < 2 ^ t.bits) : U s (.var n t k) t.up v :=
  ⟨by simp only [E.eval, e, load_ok ht h], rfl, up_fit ht h⟩
theorem U.cut {r : Int} (ht : t ≠ .int) (h : e.eval s = some r) (k : r % (2 ^ t.bits : Nat) = v) : U s (.cast t e) t.up v := by
  refine ⟨by simp only [E.eval, h, Option.bind_eq_bind, Option.bind_some, conv_mod ht k], rfl, up_fit ht ?_⟩
  have := Int.emod_lt_of_pos r (b := (2 ^ t.bits : Nat)) (Int.natCast_pos.2 (Nat.two_pow_pos _)); omega
theorem U.cast (ht : u ≠ .int) (h : U s e t v) : U s (.cast u e) u.up (v % 2 ^ u.bits) := U.cut ht h.ev (Int.natCast_emod ..).symm
theorem U.keep (ht : u ≠ .int) (h : U s e t v) (k : v < 2 ^ u.bits) : U s (.cast u e) u.up v := (U.cast ht h).cast' rfl (Nat.mod_eq_of_lt k)

theorem bin_eval {o : B} (ha : U s a t x) (hb : U s b u y) (h1 : o ≠ .land) (h2 : o ≠ .lor) : (E.bin o a b).eval s = o.eval t u x y := by
  simp only [E.eval, ha.ev, hb.ev, ha.ty, hb.ty, Option.bind_eq_bind, Option.bind_some, h1, h2, false_and, if_false]
theorem left_keep (ha : U s a t x) : (t.join u).conv x = some (x : Int) := conv_keep (Nat.lt_of_lt_of_le ha.fit (top_left ha.up))
theorem right_keep (hb : U s b u y) : (t.join u).conv y = some (y : Int) := conv_keep (Nat.lt_of_lt_of_le hb.fit (top_right hb.up))

section
variable (ha : U s a t x) (hb : U s b u y)
include ha hb
theorem add_eval : (E.bin .add a b).eval s = (t.join u).conv (x + y) := by
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some]
theorem sub_eval : (E.bin .sub a b).eval s = (t.join u).conv (x - y) := by
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some]
theorem mul_eval : (E.bin .mul a b).eval s = (t.join u).conv (x * y : Nat) := by
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some, Int.natCast_mul]
theorem shl_eval (h : y < t.bits) : (E.bin .shl a b).eval s = t.conv (x * 2 ^ y : Nat) := by
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast]
  rw [if_pos (by omega)]; rfl
theorem join_ty {o : B} (h : (E.bin o a b).ty = a.ty.up.join b.ty.up) : (E.bin o a b).ty.up = t.join u := by rw [h, ha.ty, hb.ty, join_up]
theorem mod_top (h : t.join u ≠ .int) (z : Nat) : z % 2 ^ (t.join u).bits < (t.join u).top := by
  rw [top_bits h]; exact Nat.mod_lt _ (Nat.two_pow_pos _)
theorem U.mul (h : t.join u ≠ .int) : U s (.bin .mul a b) (t.join u) (x * y % 2 ^ (t.join u).bits) :=
  ⟨(mul_eval ha hb).trans (conv_mod h (Int.natCast_emod ..).symm), join_ty ha hb rfl, mod_top ha hb h _⟩
theorem U.sub (h : t.join u ≠ .int) : U s (.bin .sub a b) (t.join u) ((x + 2 ^ (t.join u).bits - y) % 2 ^ (t.join u).bits) := by
  refine ⟨(sub_eval ha hb).trans (conv_mod h ?_), join_ty ha hb rfl, mod_top ha hb h _⟩
  have := Nat.lt_of_lt_of_le hb.fit (top_right (t := t) hb.up)
  rw [top_bits h] at this
  rw [Int.natCast_emod, Int.natCast_sub (by omega), Int.natCast_add, show (x : Int) + _ - y = x - y + (2 ^ (t.join u).bits : Nat) by omega,
    Int.add_emod_right]
theorem U.shl (h : y < t.bits) (k : t ≠ .int) : U s (.bin .shl a b) t (x * 2 ^ y % 2 ^ t.bits) :=
  ⟨(shl_eval ha hb h).trans (conv_mod k (Int.natCast_emod ..).symm), (up_up _).trans ha.ty, by rw [top_bits k]; exact Nat.mod_lt _ (Nat.two_pow_pos _)⟩
theorem U.shr (h : y < t.bits) : U s (.bin .shr a b) t (x / 2 ^ y) := by
  refine ⟨?_, (up_up _).trans ha.ty, Nat.lt_of_le_of_lt (Nat.div_le_self ..) ha.fit⟩
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast, test]
  rw [if_pos (by omega)]; rfl
theorem bits_fit {f : Nat → Nat → Nat} (hf : ∀ {k}, x < 2 ^ k → y < 2 ^ k → f x y < 2 ^ k) : f x y < (t.join u).top := by
  obtain ⟨k, e⟩ := top_pow (t.join u)
  exact e ▸ hf (e ▸ Nat.lt_of_lt_of_le ha.fit (top_left ha.up)) (e ▸ Nat.lt_of_lt_of_le hb.fit (top_right hb.up))
theorem U.and : U s (.bin .and a b) (t.join u) (x &&& y) := by
  refine ⟨?_, join_ty ha hb rfl, bits_fit ha hb fun h _ => and_lt_left h⟩
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast, test]
  rw [if_pos (by omega)]
theorem U.xor : U s (.bin .xor a b) (t.join u) (x ^^^ y) := by
  refine ⟨?_, join_ty ha hb rfl, bits_fit ha hb Nat.xor_lt_two_pow⟩
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast, test]
  rw [if_pos (by omega)]
theorem U.or : U s (.bin .or a b) (t.join u) (x ||| y) := by
  refine ⟨?_, join_ty ha hb rfl, bits_fit ha hb Nat.or_lt_two_pow⟩
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast, test]
  rw [if_pos (by omega)]
theorem U.div (h : y ≠ 0) : U s (.bin .div a b) (t.join u) (x / y) := by
  have k := Nat.lt_of_le_of_lt (Nat.div_le_self x y) (Nat.lt_of_lt_of_le ha.fit (top_left (u := u) ha.up))
  refine ⟨?_, join_ty ha hb rfl, k⟩
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some]
  rw [if_neg (by omega), ← Int.ofNat_tdiv, conv_keep k]
theorem U.mod (h : y ≠ 0) : U s (.bin .mod a b) (t.join u) (x % y) := by
  have k := Nat.lt_of_lt_of_le ha.fit (top_left (u := u) ha.up)
  refine ⟨?_, join_ty ha hb rfl, Nat.lt_of_le_of_lt (Nat.mod_le ..) k⟩
  rw [bin_eval ha hb (by decide) (by decide)]
  simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some]
  rw [if_neg (by omega), ← Int.ofNat_tdiv, conv_keep (Nat.lt_of_le_of_lt (Nat.div_le_self x y) k), ← Int.ofNat_tmod]; rfl
end

theorem truth_bit {p q : Prop} [Decidable p] [Decidable q] (h : p ↔ q) : truth p = some ((bit q : Nat) : Int) := by
  by_cases k : q <;> simp [truth, bit, h, k]
theorem U.cmp {o : B} {p : Prop} [Decidable p] (ha : U s a t x) (hb : U s b u y)
    (h : o = .lt ∧ (p ↔ x < y) ∨ o = .le ∧ (p ↔ x ≤ y) ∨ o = .eq ∧ (p ↔ x = y) ∨ o = .ne ∧ (p ↔ x ≠ y)) : U s (.bin o a b) .int (bit p) := by
  have k : bit p < Ty.int.top := Nat.lt_of_le_of_lt bit_le (by decide)
  rcases h with ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ | ⟨rfl, h⟩ <;> refine ⟨?_, rfl, k⟩ <;>
    rw [bin_eval ha hb (by decide) (by decide)] <;> simp only [B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some] <;>
    exact truth_bit (by rw [h]; omega)
theorem U.land (ha : U s a t x) (hb : U s b u y) (hx : x ≤ 1) (hy : y ≤ 1) : U s (.bin .land a b) .int (x &&& y) := by
  refine ⟨?_, rfl, Nat.lt_of_le_of_lt (Nat.le_trans Nat.and_le_left hx) (by decide)⟩
  simp only [E.eval, ha.ev, hb.ev, ha.ty, hb.ty, B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hy with rfl | rfl <;> rfl
theorem U.lor (ha : U s a t x) (hb : U s b u y) (hx : x ≤ 1) (hy : y ≤ 1) : U s (.bin .lor a b) .int (x ||| y) := by
  refine ⟨?_, rfl, Nat.lt_of_lt_of_le (Nat.or_lt_two_pow (n := 1) (by omega) (by omega)) (by decide)⟩
  simp only [E.eval, ha.ev, hb.ev, ha.ty, hb.ty, B.eval, left_keep ha, right_keep hb, Option.bind_eq_bind, Option.bind_some]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hx with rfl | rfl <;> rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hy with rfl | rfl <;> rfl
theorem U.cond {t' : Ty} (hc : U s c t' z) (ha : U s a t x) (hb : U s b u y) (hz : z ≤ 1) :
    U s (.cond c a b) (t.join u) (if z = 1 then x else y) := by
  refine ⟨?_, by simp only [E.ty, ha.ty, hb.ty, join_up], ?_⟩
  · simp only [E.eval, hc.ev, ha.ty, hb.ty, Option.bind_eq_bind, Option.bind_some]
    rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hz with rfl | rfl
    · simpa [hb.ev] using right_keep hb
    · simpa [ha.ev] using left_keep ha
  · split
    · exact Nat.lt_of_lt_of_le ha.fit (top_left ha.up)
    · exact Nat.lt_of_lt_of_le hb.fit (top_right hb.up)
theorem not_eval (ha : U s a t x) : (E.not a).eval s = t.conv (-x - 1) := by
  simp only [E.eval, ha.ev, ha.ty, Option.bind_eq_bind, Option.bind_some]
theorem U.not (ha : U s a t x) (k : t ≠ .int) : U s (.not a) t (2 ^ t.bits - 1 - x) := by
  have := ha.fit; rw [top_bits k] at this
  refine ⟨(not_eval ha).trans (conv_mod k ?_), (up_up _).trans ha.ty, by rw [top_bits k]; omega⟩
  rw [show -(x : Int) - 1 = (2 ^ t.bits - 1 - x : Nat) - (2 ^ t.bits : Nat) by omega, Int.sub_emod_right, ← Int.natCast_emod, Nat.mod_eq_of_lt (by omega)]

/-- The arguments hold vs and fit the parameters. -/
inductive Args (s : St) : List Ty → List E → List Nat → Prop
  | nil : Args s [] [] []
  | cons {p e t v ps es vs} : p ≠ .int → U s e t v → v < 2 ^ p.bits → Args s ps es vs → Args s (p :: ps) (e :: es) (v :: vs)
theorem Args.pass {ps es vs} (h : Args s ps es vs) : E.pass s ps es = some vs := by
  induction h with
  | nil => simp only [E.pass]
  | cons hp he hv _ ih =>
    simp only [E.pass, he.ev, ih, conv_keep (top_bits hp ▸ hv), Option.bind_eq_bind, Option.bind_some, Int.toNat_natCast]; rfl
theorem U.app {f : Fn} {es vs} (h : Args s (f.ps.map (·.2)) es vs) (hr : f.ret ≠ .int) (hb : U ⟨vs.toArray, #[]⟩ f.body t v)
    (hv : v < 2 ^ f.ret.bits) : U s (f.app es) f.ret.up v :=
  ⟨by simp only [Fn.app, E.eval, h.pass, hb.ev, conv_keep (top_bits hr ▸ hv), Option.bind_eq_bind, Option.bind_some], rfl, up_fit hr hv⟩

end Threshold.Lang.C
