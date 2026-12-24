import Lean
import Proof.Model.Memory

/-!
# Loads through stores

`load_store` rewrites a load of 2, 4, 8, 16, 32 or 64 bytes of a memory that is a store of one
of those sizes. It gives the value written when address and width are the same, a field of it
when both are numeral offsets of one address and the load is inside the store, and the read of
the memory under the write when numeral offsets, or a context hypothesis
`no_overlap (b, n) (b', n')` with numerals `n` and `n'`, keep them apart. It then repeats
on the read it has left. A load that overlaps a store in part is left as it is.

Terms are compared as written. A memory is a store only if its term applies one of `store16` to
`store512`, so a definition of a chain of stores must be named in the simp set. An address is `a` or `a + i`
with `i` a numeral, and `a + i + j` is not an offset of `a`. A hypothesis must stand on its own
in the context, not inside a conjunction or a structure.
-/

namespace FrodoAsm

/-! ## The lemmas the procedure applies -/

/-- A load of 4 bytes at the address of a store of 4 bytes reads the word stored. -/
theorem load_store32 (a : BitVec 64) (v : BitVec 32) (s : Memory) :
    load32 a (store32 a v s) = v :=
  -- The two side conditions are `8 * (32 / 8) = 32` and `32 / 8 ≤ 2 ^ 64`.
  load_store_bits (n := 32) a v s (by decide) (by decide)

/-- A load of 8 bytes at the address of a store of 8 bytes reads the word stored. -/
theorem load_store64 (a : BitVec 64) (v : BitVec 64) (s : Memory) :
    load64 a (store64 a v s) = v :=
  -- The two side conditions are `8 * (64 / 8) = 64` and `64 / 8 ≤ 2 ^ 64`.
  load_store_bits (n := 64) a v s (by decide) (by decide)

/-- A read of a word is unchanged by a write of a word to bytes that it does not read. -/
theorem load_word_of_no_overlap {n m : Nat} (a b : BitVec 64) (k l : Nat) (v : BitVec m)
    (s : Memory) (h : no_overlap (a, k) (b, l)) :
    BitVec.ofNat n (load_nat a k (store_nat b l v.toNat s)) = BitVec.ofNat n (load_nat a k s) := by
  rw [load_store_nat_of_no_overlap a b k l _ s h]

/-- Two runs of bytes at offsets of one address do not overlap when the one ends before the
other starts. The later run ends within `2 ^ 64` bytes of the address, so that it does not wrap
onto the earlier one. The hypothesis is a `Bool`, which evaluates where the offsets and the
lengths are numerals, and `no_overlap_of_offsets_le` is the lemma of any offsets. -/
theorem no_overlap_of_offsets {a a1 a2 : BitVec 64} {i j k l : Nat}
    (h1 : a1 = a + BitVec.ofNat 64 i) (h2 : a2 = a + BitVec.ofNat 64 j)
    (h : ((Nat.ble (i + k) j && Nat.ble (j + l) 18446744073709551616) ||
      (Nat.ble (j + l) i && Nat.ble (i + k) 18446744073709551616)) = true) :
    no_overlap (a1, k) (a2, l) := by
  subst h1 h2
  simp only [Bool.or_eq_true, Bool.and_eq_true, Nat.ble_eq] at h
  -- h : i + k ≤ j ∧ j + l ≤ 2 ^ 64 ∨ j + l ≤ i ∧ i + k ≤ 2 ^ 64
  rcases h with ⟨hle, hend⟩ | ⟨hle, hend⟩
  · exact no_overlap_of_offsets_le hle hend
  · exact no_overlap_symm (no_overlap_of_offsets_le hle hend)

/-- A part of one region and a part of another do not overlap when the regions do not. -/
theorem no_overlap_of_regions {a b a1 b1 : BitVec 64} {na nb i j k l : Nat}
    (h : no_overlap (a, na) (b, nb)) (h1 : a1 = a + BitVec.ofNat 64 i)
    (h2 : b1 = b + BitVec.ofNat 64 j) (hi : i + k ≤ na) (hj : j + l ≤ nb) :
    no_overlap (a1, k) (b1, l) := by
  subst h1 h2
  intro x (hx : x < k) y (hy : y < l) heq
  refine h (i + x) (show i + x < na by omega) (j + y) (show j + y < nb by omega) ?_
  simpa only [Arm.add_ofNat_add_ofNat] using heq

/-- A read of bytes inside a run of bytes that was written reads the digits of the number
written that are at its offset. -/
theorem load_store_nat_of_inside (a : BitVec 64) (off k l n : Nat) (s : Memory)
    (h : off + k ≤ l) (hl : l ≤ 2 ^ 64) :
    load_nat (a + BitVec.ofNat 64 off) k (store_nat a l n s) =
      n / 2 ^ (8 * off) % 2 ^ (8 * k) := by
  refine load_nat_of_limbs _ k _ _ fun i hi => ?_
  have hlt : off + i < l := by omega
  rw [BitVec.add_assoc, ← BitVec.ofNat_add, store_nat_apply_of_lt a l n s (off + i) hlt hl]
  simp only [byte_digit, Nat.shiftRight_eq_div_pow]
  rw [Nat.mul_add, Nat.pow_add, Nat.div_div_eq_div_mul]

/-- A load of a word inside a word that was stored reads a field of it. The two addresses are
offsets `i` and `j` of one address. -/
theorem load_word_of_inside {p q : Nat} {c a b : BitVec 64} {i j : Nat}
    (k l : Nat) (v : BitVec q) (s : Memory) (h1 : a = c + BitVec.ofNat 64 i)
    (h2 : b = c + BitVec.ofNat 64 j) (hp : p = 8 * k)
    (h : (Nat.ble j i && Nat.ble (i + k) (j + l) && Nat.ble l 18446744073709551616) = true) :
    BitVec.ofNat p (load_nat a k (store_nat b l v.toNat s)) =
      BitVec.extractLsb' (8 * (i - j)) p v := by
  subst h1 h2 hp
  simp only [Bool.and_eq_true, Nat.ble_eq] at h
  -- h : (j ≤ i ∧ i + k ≤ j + l) ∧ l ≤ 2 ^ 64
  obtain ⟨⟨hji, hik⟩, hl⟩ := h
  have ha : c + BitVec.ofNat 64 i = c + BitVec.ofNat 64 j + BitVec.ofNat 64 (i - j) := by
    rw [BitVec.add_assoc, ← BitVec.ofNat_add, Nat.add_sub_cancel' hji]
  have hin : i - j + k ≤ l := by omega
  rw [ha, load_store_nat_of_inside _ (i - j) k l _ s hin hl]
  apply BitVec.eq_of_toNat_eq
  rw [BitVec.toNat_ofNat, Nat.mod_mod_of_dvd _ (Nat.dvd_refl _), BitVec.extractLsb'_toNat,
    Nat.shiftRight_eq_div_pow]

/-! ## Loads at the address of a store -/

/-- A load of 2 bytes at the address of a store of 2 bytes. -/
theorem load_store16 (a : BitVec 64) (v : BitVec 16) (s : Memory) :
    load16 a (store16 a v s) = v :=
  load_store_bits (n := 16) a v s (by decide) (by decide)

/-- A load of 32 bytes at the address of a store of 32 bytes. -/
theorem load_store256 (a : BitVec 64) (v : BitVec 256) (s : Memory) :
    load256 a (store256 a v s) = v :=
  load_store_bits (n := 256) a v s (by decide) (by decide)

/-- A load of 64 bytes at the address of a store of 64 bytes. -/
theorem load_store512 (a : BitVec 64) (v : BitVec 512) (s : Memory) :
    load512 a (store512 a v s) = v :=
  load_store_bits (n := 512) a v s (by decide) (by decide)

/-! ## The procedure -/

namespace LoadStore

open Lean Meta

/-- The number of bytes, the address and the memory of one of `load16` to `load512`. -/
def load? (e : Expr) : Option (Nat × Expr × Expr) :=
  match_expr e with
  | load16 a m => some (2, a, m)
  | load32 a m => some (4, a, m)
  | load64 a m => some (8, a, m)
  | load128 a m => some (16, a, m)
  | load256 a m => some (32, a, m)
  | load512 a m => some (64, a, m)
  | _ => none

/-- The number of bytes, the address, the word and the memory of one of `store16` to
`store512`. -/
def store? (e : Expr) : Option (Nat × Expr × Expr × Expr) :=
  match_expr e with
  | store16 a v m => some (2, a, v, m)
  | store32 a v m => some (4, a, v, m)
  | store64 a v m => some (8, a, v, m)
  | store128 a v m => some (16, a, v, m)
  | store256 a v m => some (32, a, v, m)
  | store512 a v m => some (64, a, v, m)
  | _ => none

/-- The lemma of a load of `k` bytes at the address of a store of `k` bytes, for each number
of bytes that `load?` gives. -/
def sameAddress? : Nat → Option Name
  | 2 => some ``load_store16
  | 4 => some ``load_store32
  | 8 => some ``load_store64
  | 16 => some ``load_store128
  | 32 => some ``load_store256
  | 64 => some ``load_store512
  | _ => none

/-- An address as another and an offset from it that is a numeral, with the proof that it is
that: `a + i` is `a` and `i`, and any other address is itself and zero. -/
def splitAddress (a : Expr) : MetaM (Expr × Nat × Expr) := do
  let zero : MetaM (Expr × Nat × Expr) := do
    return (a, 0, ← mkEqSymm (mkApp2 (mkConst ``BitVec.add_zero) (mkNatLit 64) a))
  match_expr a with
  | HAdd.hAdd _ _ _ _ base off =>
    let some ⟨64, i⟩ ← getBitVecValue? off | zero
    return (base, i.toNat, ← mkEqRefl a)
  | _ => zero

/-- `i + k ≤ n`, for numerals, by evaluation. -/
def leProof? (i k : Nat) (n : Expr) : MetaM (Option Expr) := do
  let some v ← getNatValue? n | return none
  if i + k ≤ v then
    let lhs ← mkAdd (mkNatLit i) (mkNatLit k)
    return some (mkApp3 (mkConst ``Nat.le_of_ble_eq_true) lhs n (← mkEqRefl (mkConst ``true)))
  else
    return none

/-- A proof that `k` bytes at `a` and `l` bytes at `b` do not overlap, from the numerals or
from a hypothesis of the context. -/
def no_overlap? (a : Expr) (k : Nat) (b : Expr) (l : Nat) : MetaM (Option Expr) := do
  let (ba, i, ha) ← splitAddress a
  let (bb, j, hb) ← splitAddress b
  let two64 := 18446744073709551616
  if ba == bb then
    if (i + k ≤ j ∧ j + l ≤ two64) ∨ (j + l ≤ i ∧ i + k ≤ two64) then
      return some (mkAppN (mkConst ``no_overlap_of_offsets)
        #[ba, a, b, mkNatLit i, mkNatLit j, mkNatLit k, mkNatLit l, ha, hb,
          ← mkEqRefl (mkConst ``true)])
    return none
  for decl in ← getLCtx do
    if decl.isImplementationDetail then continue
    let_expr no_overlap r1 r2 := ← instantiateMVars decl.type | continue
    let_expr Prod.mk _ _ a1 n1 := r1 | continue
    let_expr Prod.mk _ _ a2 n2 := r2 | continue
    if a1 == ba && a2 == bb then
      let some hi ← leProof? i k n1 | continue
      let some hj ← leProof? j l n2 | continue
      return some (mkAppN (mkConst ``no_overlap_of_regions)
        #[ba, bb, a, b, n1, n2, mkNatLit i, mkNatLit j, mkNatLit k, mkNatLit l,
          decl.toExpr, ha, hb, hi, hj])
    if a1 == bb && a2 == ba then
      let some hi ← leProof? i k n2 | continue
      let some hj ← leProof? j l n1 | continue
      let h ← mkAppM ``no_overlap_symm #[decl.toExpr]
      return some (mkAppN (mkConst ``no_overlap_of_regions)
        #[ba, bb, a, b, n2, n1, mkNatLit i, mkNatLit j, mkNatLit k, mkNatLit l,
          h, ha, hb, hi, hj])
  return none

/-- The read of `k` bytes at `a` of a memory under a store of the `l` bytes `v` at `b`, as a
field of `v`, where `a` and `b` are offsets of one address and the read is inside the store. -/
def inside? (e a : Expr) (k : Nat) (b : Expr) (l : Nat) (v m : Expr) :
    MetaM (Option (Expr × Expr)) := do
  let (ba, i, ha) ← splitAddress a
  let (bb, j, hb) ← splitAddress b
  unless ba == bb && j ≤ i && i + k ≤ j + l && l ≤ 18446744073709551616 do return none
  let p := mkNatLit (8 * k)
  let e' := mkApp4 (mkConst ``BitVec.extractLsb') (mkNatLit (8 * l)) (mkNatLit (8 * (i - j))) p v
  let proof := mkAppN (mkConst ``load_word_of_inside)
    #[p, mkNatLit (8 * l), ba, a, b, mkNatLit i, mkNatLit j, mkNatLit k, mkNatLit l, v, m, ha,
      hb, ← mkEqRefl p, ← mkEqRefl (mkConst ``true)]
  return some (e', ← mkExpectedTypeHint proof (← mkEq e e'))

/-- One store: a load of a memory that is a store of `v` over `m`, as the value `v`, as a field
of `v` or as the load of `m`, with the proof of the equation. -/
def step? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let some (k, a, mem) := load? e | return none
  let some (l, b, v, m) := store? mem | return none
  if k == l && a == b then
    let some thm := sameAddress? k | return none
    return some (v, mkApp3 (mkConst thm) a v m)
  if let some r ← inside? e a k b l v m then return some r
  let some h ← no_overlap? a k b l | return none
  let e' := mkApp2 e.getAppFn a m
  let proof := mkAppN (mkConst ``load_word_of_no_overlap)
    #[mkNatLit (8 * k), mkNatLit (8 * l), a, b, mkNatLit k, mkNatLit l, v, m, h]
  return some (e', ← mkExpectedTypeHint proof (← mkEq e e'))

/-- The stores that the read passes or is answered by, `fuel` of them at most, with the proof
`acc` of the steps taken so far. -/
def steps : (fuel : Nat) → Expr → (acc : Option Expr := none) → MetaM (Expr × Option Expr)
  | 0, e, acc => return (e, acc)
  | fuel + 1, e, acc => do
    let some (e', h) ← step? e | return (e, acc)
    let acc ← match acc with
      | none => pure h
      | some h0 => mkEqTrans h0 h
    steps fuel e' (some acc)

end LoadStore

/-- A load through the stores before it: see the module header. The procedure looks at
every term and leaves those that are not loads. It is in no simp set, so a call of the simplifier names it. One call passes 256 stores at most, and the
simplifier visits what the call leaves, so a read under more stores is answered in more calls. -/
simproc_decl load_store (_) := fun e => do
  let (e', some h) ← LoadStore.steps 256 e | return .continue
  return .visit { expr := e', proof? := some h }

end FrodoAsm
