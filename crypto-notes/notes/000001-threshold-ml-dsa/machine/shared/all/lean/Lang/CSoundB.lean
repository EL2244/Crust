import Lang.CSoundA
import Lang.LogicVal
/-! The helper functions of the prelude compute their operators. -/
namespace Threshold.Lang.C
variable {s : St} {a b c e : E} {t u t' : Ty} {x y z v : Nat}

theorem U.two {n : String} {r p : Ty} {f : E → E → E} (hp : p ≠ .int) (hr : r ≠ .int) (ha : U s a t x) (hb : U s b u y) (hx : x < 2 ^ p.bits)
    (hy : y < 2 ^ p.bits) (k : ∀ {s a b}, U s a p.up x → U s b p.up y → U s (f a b) t' v) (hv : v < 2 ^ r.bits) :
    U s ((two n r p f).app [a, b]) r.up v :=
  U.app (f := C.two n r p f) (.cons hp ha hx (.cons hp hb hy .nil)) hr (k (.var hp rfl hx) (.var hp rfl hy)) hv
theorem U.hide32 (h : U s e t v) (k : v < 2 ^ 32) : U s (hide32 e) .u32 v :=
  U.app (f := fn _ .u32 [(_, .u32)] _) (.cons (by decide) h k .nil) (by decide) (.var (t := .u32) (by decide) rfl k) k
theorem U.hide64 (h : U s e t v) (k : v < 2 ^ 64) : U s (hide64 e) .u64 v :=
  U.app (f := fn _ .u64 [(_, .u64)] _) (.cons (by decide) h k .nil) (by decide) (.var (t := .u64) (by decide) rfl k) k
theorem U.top (h : U s e .u64 v) (k : v / 2 ^ 63 = z) : U s (top e) .u32 z := by
  have := h.fit
  have hz : z < 2 ^ 32 := by simp only [Ty.top, Ty.bits] at this; omega
  exact .hide32 (.keep (u := .u32) (by decide) (k ▸ (h.hide64 this).shr (.small (by decide)) (by decide)) hz) hz
theorem bit_lt {p : Prop} [Decidable p] : bit p < 2 ^ 32 := Nat.lt_of_le_of_lt bit_le (by decide)
theorem bit_not {p q : Prop} [Decidable p] [Decidable q] (h : q ↔ ¬p) : bit p ^^^ 1 = bit q := by by_cases k : p <;> simp [bit, h, k]

section
variable (ha : U s a t x) (hb : U s b u y)
include ha hb
theorem U.lt32 (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : U s (ctLt32.app [a, b]) .u32 (bit (x < y)) :=
  U.two (p := .u32) (r := .u32) (by decide) (by decide) ha hb hx hy (fun ha hb =>
    ((ha.keep (u := .u64) (by decide) (by simp only [Ty.bits]; omega)).sub hb (by decide)).top (by
      simp only [Ty.up, Ty.join, Ty.bits, bit]; split <;> omega)) bit_lt
theorem U.eq32 (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : U s (ctEq32.app [a, b]) .u32 (bit (x = y)) := by
  have k := Nat.xor_lt_two_pow hx hy
  refine U.two (p := .u32) (r := .u32) (by decide) (by decide) ha hb hx hy (fun ha hb =>
    (((ha.xor hb).keep (u := .u64) (by decide) (by simp only [Ty.bits]; omega)).sub (.small (v := 1) (by decide)) (by decide)).top ?_) bit_lt
  rw [← bit_congr xor_eq_zero]
  simp only [Ty.up, Ty.join, Ty.bits, bit]; split <;> omega
theorem U.lt64 (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : U s (ctLt64.app [a, b]) .u32 (bit (x < y)) := by
  refine U.two (p := .u64) (r := .u32) (by decide) (by decide) ha hb hx hy (fun ha hb =>
    (ha.xor ((ha.xor hb).or ((ha.sub hb (by decide)).xor ha))).top ?_) bit_lt
  simp only [Ty.up, Ty.join, Ty.bits, Nat.xor_div_two_pow, Nat.or_div_two_pow]
  generalize hd : (x + 2 ^ 64 - y) % 2 ^ 64 / 2 ^ 63 = d
  generalize hp : x / 2 ^ 63 = p
  generalize hq : y / 2 ^ 63 = q
  have : (p = 0 ∨ p = 1) ∧ (q = 0 ∨ q = 1) ∧ (d = 0 ∨ d = 1) := by omega
  unfold bit
  rcases this with ⟨rfl | rfl, rfl | rfl, rfl | rfl⟩ <;> split <;> first | rfl | omega
theorem U.eq64 (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : U s (ctEq64.app [a, b]) .u32 (bit (x = y)) := by
  have k := Nat.xor_lt_two_pow hx hy
  refine U.two (p := .u64) (r := .u32) (by decide) (by decide) ha hb hx hy (fun ha hb =>
    (((ha.xor hb).not (by decide)).and ((ha.xor hb).sub (.small (v := 1) (by decide)) (by decide))).top ?_) bit_lt
  rw [← bit_congr xor_eq_zero]
  simp only [Ty.up, Ty.join, Ty.bits, Nat.and_div_two_pow]
  generalize x ^^^ y = z at k
  generalize hp : (2 ^ 64 - 1 - z) / 2 ^ 63 = p
  generalize hq : (z + 2 ^ 64 - 1) % 2 ^ 64 / 2 ^ 63 = q
  have : (p = 0 ∨ p = 1) ∧ (q = 0 ∨ q = 1) := by omega
  unfold bit
  rcases this with ⟨rfl | rfl, rfl | rfl⟩ <;> split <;> first | rfl | omega
theorem U.le32 (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : U s (ctLe32.app [a, b]) .u32 (bit (x ≤ y)) :=
  U.two (p := .u32) (r := .u32) (by decide) (by decide) ha hb hx hy (fun ha hb =>
    .hide32 (((hb.lt32 ha hy hx).xor (.small (v := 1) (by decide))).cast' rfl (bit_not Nat.not_lt.symm)) bit_lt) bit_lt
theorem U.ne32 (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) : U s (ctNe32.app [a, b]) .u32 (bit (x ≠ y)) :=
  U.two (p := .u32) (r := .u32) (by decide) (by decide) ha hb hx hy (fun ha hb =>
    .hide32 (((ha.eq32 hb hx hy).xor (.small (v := 1) (by decide))).cast' rfl (bit_not Iff.rfl)) bit_lt) bit_lt
theorem U.le64 (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : U s (ctLe64.app [a, b]) .u32 (bit (x ≤ y)) :=
  U.two (p := .u64) (r := .u32) (by decide) (by decide) ha hb hx hy (fun ha hb =>
    .hide32 (((hb.lt64 ha hy hx).xor (.small (v := 1) (by decide))).cast' rfl (bit_not Nat.not_lt.symm)) bit_lt) bit_lt
theorem U.ne64 (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) : U s (ctNe64.app [a, b]) .u32 (bit (x ≠ y)) :=
  U.two (p := .u64) (r := .u32) (by decide) (by decide) ha hb hx hy (fun ha hb =>
    .hide32 (((ha.eq64 hb hx hy).xor (.small (v := 1) (by decide))).cast' rfl (bit_not Iff.rfl)) bit_lt) bit_lt
end

theorem pick {k m : Nat} (hz : z ≤ 1) (hx : x < 2 ^ k) (hy : y < 2 ^ k) (hm : m = (0 + 2 ^ k - z) % 2 ^ k) (hk : 1 < 2 ^ k) :
    y ^^^ (m &&& (x ^^^ y)) = if z = 1 then x else y := by
  rcases Nat.le_one_iff_eq_zero_or_eq_one.1 hz with rfl | rfl
  · simp [hm]
  · rw [hm, Nat.zero_add, Nat.mod_eq_of_lt (by omega), Nat.and_comm, and_ones rfl (Nat.xor_lt_two_pow hx hy), if_pos rfl, Nat.xor_comm x,
      ← Nat.xor_assoc, Nat.xor_self, Nat.zero_xor]
theorem ite_lt {k : Nat} (hx : x < k) (hy : y < k) : (if z = 1 then x else y) < k := by split <;> assumption
theorem U.sel32 (hc : U s c t' z) (ha : U s a t x) (hb : U s b u y) (hz : z ≤ 1) (hx : x < 2 ^ 32) (hy : y < 2 ^ 32) :
    U s (ctSel32.app [c, a, b]) .u32 (if z = 1 then x else y) := by
  have h64 : z < 2 ^ Ty.u64.bits := by simp only [Ty.bits]; omega
  refine U.app (f := ctSel32) (.cons (by decide) hc h64 (.cons (by decide) ha hx (.cons (by decide) hb hy .nil))) (by decide) (t := .u32) ?_
    (ite_lt hx hy)
  have a := U.var (s := ⟨[z, x, y].toArray, #[]⟩) (n := "a") (k := 1) (v := x) (t := .u32) (by decide) rfl hx
  have b := U.var (s := ⟨[z, x, y].toArray, #[]⟩) (n := "b") (k := 2) (v := y) (t := .u32) (by decide) rfl hy
  have c := (U.var (s := ⟨[z, x, y].toArray, #[]⟩) (n := "c") (k := 0) (v := z) (t := .u64) (by decide) rfl h64).keep (u := .u32) (by decide)
    (by simp only [Ty.bits]; omega)
  exact (b.xor ((((U.small (v := 0) (by decide)).sub c (by decide)).hide32 (Nat.mod_lt _ (by decide))).and (a.xor b))).cast' rfl
    (pick hz hx hy rfl (by decide))
theorem U.sel64 (hc : U s c t' z) (ha : U s a t x) (hb : U s b u y) (hz : z ≤ 1) (hx : x < 2 ^ 64) (hy : y < 2 ^ 64) :
    U s (ctSel64.app [c, a, b]) .u64 (if z = 1 then x else y) := by
  have h64 : z < 2 ^ Ty.u64.bits := by simp only [Ty.bits]; omega
  refine U.app (f := ctSel64) (.cons (by decide) hc h64 (.cons (by decide) ha hx (.cons (by decide) hb hy .nil))) (by decide) (t := .u64) ?_
    (ite_lt hx hy)
  have a := U.var (s := ⟨[z, x, y].toArray, #[]⟩) (n := "a") (k := 1) (v := x) (t := .u64) (by decide) rfl hx
  have b := U.var (s := ⟨[z, x, y].toArray, #[]⟩) (n := "b") (k := 2) (v := y) (t := .u64) (by decide) rfl hy
  have c := U.var (s := ⟨[z, x, y].toArray, #[]⟩) (n := "c") (k := 0) (v := z) (t := .u64) (by decide) rfl h64
  exact (b.xor ((((U.small (v := 0) (by decide)).sub c (by decide)).hide64 (Nat.mod_lt _ (by decide))).and (a.xor b))).cast' rfl
    (pick hz hx hy rfl (by decide))

variable {w : W}
theorem of_ne (w : W) : Ty.of w ≠ .int := by cases w <;> decide
theorem of_bits (w : W) : (Ty.of w).bits = w.bits := by cases w <;> rfl
theorem of_lim (w : W) : 2 ^ (Ty.of w).bits = w.lim := by cases w <;> rfl
theorem U.mulhi (ha : U s a t x) (hb : U s b u y) (hx : x < w.lim) (hy : y < w.lim) : U s ((mulhi w).app [a, b]) (Ty.of w).up (x * y / w.lim) := by
  have hp : x * y < w.lim * w.lim := Nat.mul_lt_mul'' hx hy
  have hv : x * y / w.lim < 2 ^ (Ty.of w).bits := by rw [of_lim]; exact Nat.div_lt_of_lt_mul hp
  refine U.two (of_ne w) (of_ne w) ha hb (of_lim w ▸ hx) (of_lim w ▸ hy) (t' := (Ty.of w).up) (fun ha hb => U.keep (of_ne w) (t := ?_) ?_ hv) hv
  · exact (match w with | .u64 => .u128 | .u32 => .u64 | _ => .u32)
  · cases w <;> simp only [W.lim, W.bits] at hx hy hp ⊢ <;>
      refine (((ha.keep (by decide) (by simp only [Ty.bits]; omega)).mul hb (by decide)).shr (.small (by decide)) (by decide)).cast' rfl ?_ <;>
      simp only [Ty.of, Ty.up, Ty.join, Ty.bits] <;> rw [Nat.mod_eq_of_lt (by omega)]
theorem U.rotl (ha : U s a t x) (hb : U s b u y) (hx : x < w.lim) (hy : y < w.bits) :
    U s ((rotl w).app [a, b]) (Ty.of w).up (Lang.rotl w x y) := by
  have h64 : y < 2 ^ Ty.u64.bits := by cases w <;> simp only [W.bits, Ty.bits] at * <;> omega
  have hv : Lang.rotl w x y < 2 ^ (Ty.of w).bits := of_lim w ▸ rotl_lt hx
  refine U.app (f := C.rotl w) (.cons (of_ne w) ha (of_lim w ▸ hx) (.cons (by decide) hb h64 .nil)) (of_ne w) (t := (Ty.of w).up) ?_ hv
  have a := U.var (s := ⟨[x, y].toArray, #[]⟩) (n := "x") (k := 0) (v := x) (of_ne w) rfl (of_lim w ▸ hx)
  have b := U.var (s := ⟨[x, y].toArray, #[]⟩) (n := "n") (k := 1) (v := y) (t := .u64) (by decide) rfl h64
  have d := (U.small (s := ⟨[x, y].toArray, #[]⟩) (v := w.bits) (by cases w <;> decide)).sub b (by decide)
  have e : (w.bits + 2 ^ (Ty.int.join Ty.u64.up).bits - y) % 2 ^ (Ty.int.join Ty.u64.up).bits = w.bits - y := by
    cases w <;> simp only [Ty.up, Ty.join, Ty.bits, W.bits] at * <;> omega
  rw [e] at d
  have small : w.bits ≤ 16 → U ⟨[x, y].toArray, #[]⟩ (.cast (.of w) (.bin .or (.bin .shl (.cast .u32 (.var "x" (.of w) 0)) (.var "n" .u64 1))
      (.bin .shr (.cast .u32 (.var "x" (.of w) 0)) (.bin .sub (.lit w.bits) (.var "n" .u64 1))))) (Ty.of w).up (Lang.rotl w x y) := fun hw => by
    have a' := a.keep (u := .u32) (by decide) (by cases w <;> simp only [W.lim, W.bits, Ty.bits] at * <;> omega)
    refine (((a'.shl b (by simp only [Ty.up, Ty.bits]; omega) (by decide)).or (a'.shr d (by simp only [Ty.up, Ty.bits]; omega))).cast (of_ne w)).cast' rfl ?_
    rw [Nat.or_mod_two_pow, Lang.rotl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, of_lim,
      Nat.mod_eq_of_lt (Nat.lt_of_le_of_lt (Nat.div_le_self ..) hx), Nat.mod_mod_of_dvd _ (by cases w <;> first | decide | exact absurd hw (by decide))]
  have large : ¬w.bits ≤ 16 → U ⟨[x, y].toArray, #[]⟩ (.bin .or (.bin .shl (.var "x" (.of w) 0) (.var "n" .u64 1)) (.bin .shr (.var "x" (.of w) 0)
      (.bin .and (.bin .sub (.lit w.bits) (.var "n" .u64 1)) (.lit (w.bits - 1))))) (Ty.of w).up (Lang.rotl w x y) := fun hw => by
    have hu : (Ty.of w).up = Ty.of w := by cases w <;> first | rfl | exact absurd (by decide) hw
    have m : (w.bits - y) &&& (w.bits - 1) = (w.bits - y) % w.bits := by
      cases w <;> first | exact absurd (by decide) hw | exact Nat.and_two_pow_sub_one_eq_mod _ 5 | exact Nat.and_two_pow_sub_one_eq_mod _ 6
    have d' := (d.and (U.small (v := w.bits - 1) (by cases w <;> decide))).cast' rfl m
    rw [hu] at a ⊢
    refine ((a.shl b (of_bits w ▸ hy) (of_ne w)).or (a.shr d' (by rw [of_bits]; exact Nat.mod_lt _ (by omega)))).cast' (by cases w <;> first | rfl | exact absurd (by decide) hw) ?_
    rw [Lang.rotl, Nat.shiftLeft_eq, Nat.shiftRight_eq_div_pow, of_lim]
    rcases Nat.eq_zero_or_pos y with rfl | h0
    · simp [Nat.mod_eq_of_lt hx, ← lim_eq, Nat.div_eq_of_lt hx]
    · rw [Nat.mod_eq_of_lt (a := w.bits - y) (by omega)]
  show U _ (if w.bits ≤ 16 then _ else _) _ _
  split
  · exact small ‹_›
  · exact large ‹_›

end Threshold.Lang.C
