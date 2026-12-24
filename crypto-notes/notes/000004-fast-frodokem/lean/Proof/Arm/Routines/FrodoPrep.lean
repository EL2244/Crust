import Proof.Arm.Regions
import Proof.Arm.TermBytes
import Proof.Frodo.Contracts
import Proof.Frodo.Sums

/-!
# What the two routines that lay out FrodoKEM's table share

Both routines load two round keys and then write 256 bytes of the table in each pass: the terms of
eight indices and eight columns of the operand. The routine of the layout `.Dot` also sums each row
and stores the sums last. The head, the pass and the loop are proved here for either layout.
-/

namespace FrodoAsm.Arm

open Term FrodoAsm.Frodo

namespace Prep

/-- The public arguments of a call. -/
structure Args where
  table : BitVec 64
  s : BitVec 64
  rk : BitVec 64
  n : Nat
  ra : BitVec 64

/-- The regions as a list. -/
def Args.ts (a : Args) : List Top :=
  [⟨a.table, 32 * a.n + 256, true⟩, ⟨a.s, 16 * a.n, false⟩, ⟨a.rk, 176, false⟩]

/-- The registers at the entry. -/
structure Entry (a : Args) (s0 : St) : Prop where
  sp : aligned 16 (s0.regs 31#5)
  ra : s0.regs 30#5 = a.ra
  x0 : s0.regs 0#5 = a.table
  x1 : s0.regs 1#5 = a.s
  x2 : s0.regs 2#5 = a.rk
  x3 : s0.regs 3#5 = BitVec.ofNat 64 a.n

/-- Round key `r` at the entry. -/
def key (a : Args) (s0 : St) (r : Nat) : BitVec 128 :=
  load128 (a.rk + BitVec.ofNat 64 (16 * r)) s0.mem

/-- Byte `b` of entry `[k,i]` of the operand. -/
def opByte (a : Args) (s0 : St) (k i b : Nat) : BitVec 8 :=
  s0.mem (a.s + BitVec.ofNat 64 (2 * (k * a.n + i) + b))

/-- Where the table has that byte. -/
def opAt : Layout → Nat → Nat → Nat → Nat
  | .Mla, k, i, b => 32 * i + 16 + 2 * k + b
  | .Dot, k, i, _ => 128 * (i / 4) + 64 + 4 * k + i % 4

/-- The bytes of an entry that the table has. -/
def opLen : Layout → Nat
  | .Mla => 2
  | .Dot => 1

/-- The sum of the first `c` low bytes of row `k`, each a signed number. -/
def rowSum (a : Args) (s0 : St) (k c : Nat) : BitVec 16 :=
  bsum c fun i => (opByte a s0 k i 0).signExtend 16

/-- The table has the first `c` indices. -/
structure Table (lay : Layout) (a : Args) (c : Nat) (s0 : St) (m : Memory) : Prop where
  terms : ∀ i, i < c → load128 (a.table + BitVec.ofNat 64 (term_at lay i)) m =
    aes_pre (key a s0) ((BitVec.ofNat 64 i * s0.regs 4#5).setWidth 128) ^^^ aes_pre (key a s0) 0#128
  ops : ∀ k i b, k < 8 → i < c → b < opLen lay →
    m (a.table + BitVec.ofNat 64 (opAt lay k i b)) = opByte a s0 k i b

/-- The state after `u` passes. -/
structure Inv (lay : Layout) (a : Args) (u : Nat) (s0 s : St) : Prop where
  entry : Entry a s0
  kept : Kept s0 s
  x0 : s.regs 0#5 = a.table + BitVec.ofNat 64 (256 * u)
  x3 : s.regs 3#5 = BitVec.ofNat 64 (a.n - 8 * u)
  x4 : s.regs 4#5 = s0.regs 4#5
  x5 : s.regs 5#5 = BitVec.ofNat 64 (8 * u) * s0.regs 4#5
  row : ∀ k, k < 8 → s.regs (BitVec.ofNat 5 (6 + k)) = a.s + BitVec.ofNat 64 (2 * (k * a.n + 8 * u))
  q16 : s.simd 16#5 = key a s0 0
  q17 : s.simd 17#5 = key a s0 1
  q18 : s.simd 18#5 = aes_pre (key a s0) 0#128
  table : Table lay a (8 * u) s0 s.mem
  sums : lay = .Dot → s.simd 30#5 = 0x01010101010101010101010101010101#128 ∧ ∀ h l, h < 2 → l < 4 →
    (laneS (s.simd (BitVec.ofNat 5 (28 + h))) l).setWidth 16 = rowSum a s0 (4 * h + l) (8 * u)

/-! ## Terms -/

/-- An operation of two vector operands. -/
def op (f : FQ) (x y : T) : T := .opq f 0 x y (.c 0)

/-- A constant in both halves of a vector. -/
def movi (c : Nat) : T := op .movi (.c c) (.c 0)

/-- Two rounds without the last key. -/
def preT (x k0 k1 : T) : T := op .aesmc (op .aese (op .aesmc (op .aese x k0) (.c 0)) k1) (.c 0)

/-- `x` with `d` added `t` times. -/
def stepT (x d : T) : Nat → T
  | 0 => x
  | t + 1 => .opx .add 0 (stepT x d t) d

/-- The term of index `t` of a pass. -/
def termT (t : Nat) : T :=
  op .eor (preT (op .insd (movi 0) (stepT (.x 5) (.x 4) t)) (.q 16) (.q 17)) (.q 18)

/-- The low bytes of four entries of each of the rows `4 h` to `4 h + 3`. -/
def lowT (f : FQ) (h : Nat) : T :=
  op f (op .uzp1b (.ld true (4 * h + 1) 0) (.ld true (4 * h + 2) 0))
    (op .uzp1b (.ld true (4 * h + 3) 0) (.ld true (4 * h + 4) 0))

/-- The region of the head: the first two round keys. -/
def headL : List Region := [⟨.x 2, 0, 32, false⟩]

/-- What the head leaves. -/
def headW (lay : Layout) : Want where
  xs := keptX ++ ([(0, .x 0), (3, .x 3), (4, .x 4), (5, .c 0)] ++
    (List.range 8).map fun k => (6 + k, stepT (.x 1) (.opx .lsl 1 (.x 3) (.c 0)) k))
  qs := keptQ ++ ([(16, .ld true 0 0), (17, .ld true 0 16),
      (18, preT (movi 0) (.ld true 0 0) (.ld true 0 16))] ++
    match lay with
    | .Mla => []
    | .Dot => (30, movi 0x0101010101010101) :: (List.range 2).map fun h => (28 + h, movi 0))

/-- The regions of a pass: a part of the table and eight entries of each row. -/
def passL : List Region :=
  ⟨.x 0, 0, 256, true⟩ :: (List.range 8).map fun k => ⟨.x (6 + k), 0, 16, false⟩

/-- What a pass leaves in registers and as terms. -/
def passW (lay : Layout) : Want where
  xs := keptX ++ ([(0, .addc (.x 0) 256), (3, .addc (.x 3) (W - 8)), (4, .x 4),
      (5, stepT (.x 5) (.x 4) 8)] ++ (List.range 8).map fun k => (6 + k, .addc (.x (6 + k)) 16))
  qs := keptQ ++ ([(16, .q 16), (17, .q 17), (18, .q 18)] ++
    match lay with
    | .Mla => []
    | .Dot => (30, .q 30) :: (List.range 2).map fun h => (28 + h,
      .opq .sdot 0 (.opq .sdot 0 (.q (28 + h)) (lowT .uzp1s h) (.q 30)) (lowT .uzp2s h) (.q 30)))
  cq := (List.range 8).map fun t => (0, term_at lay t, termT t)
  zf := [(.x 3, .c 8)]

/-- The check of a pass: those terms, and the copies of the bytes of the operand. -/
def passOk (lay : Layout) (σ : Sym) : Bool :=
  (passW lay).ok passL σ && (List.range 8).all fun k => (List.range 8).all fun t =>
    (List.range (opLen lay)).all fun b => σ.copies passL 0 (opAt lay k t b) (k + 1) (2 * t + b)

/-- The parts of pass `u`. -/
def passP (n u : Nat) : List (Nat × Nat) :=
  (0, 256 * u) :: (List.range 8).map fun k => (1, 2 * (k * n + 8 * u))

private theorem eval_stepT (e : Env) (x d : T) (t : Nat) :
    ((stepT x d t).eval e).x = (x.eval e).x + BitVec.ofNat 64 t * (d.eval e).x := by
  induction t with
  | zero => simp [stepT]
  | succ t ih =>
    simp only [stepT, T.eval, FX.eval, ih, BitVec.shiftLeft_zero, BitVec.ofNat_add, BitVec.add_mul,
      BitVec.one_mul, BitVec.add_assoc]

private theorem insert_zero (x : BitVec 64) :
    (put_bits (glue 0#64 0#64 : BitVec 128) 0 64 x : BitVec 128) = x.setWidth 128 := by
  apply BitVec.eq_of_toNat_eq
  simp [put_bits, glue]

private theorem join_zero : (glue 0#64 0#64 : BitVec 128) = 0#128 := by decide

private theorem eval_movi (e : Env) (c : Nat) :
    ((movi c).eval e).q = glue (BitVec.ofNat 64 c) (BitVec.ofNat 64 c) := rfl

private theorem eval_preT (e : Env) (x k0 k1 : T) : ((preT x k0 k1).eval e).q =
    aesmc (aese (aesmc (aese (x.eval e).q (k0.eval e).q)) (k1.eval e).q) := by
  simp only [preT, op, T.eval, FQ.eval]

private theorem eval_termT (e : Env) (t : Nat) : ((termT t).eval e).q =
    aesmc (aese (aesmc (aese (((stepT (.x 5) (.x 4) t).eval e).x.setWidth 128) (e.simd 16#5)))
      (e.simd 17#5)) ^^^ e.simd 18#5 := by
  simp only [termT, preT, movi, op, T.eval, FQ.eval, insert_zero]

private theorem lane_sdot (e : Env) (x y z : T) {l : Nat} (hl : l < 4) :
    laneS ((T.opq .sdot 0 x y z).eval e).q l =
      laneS (x.eval e).q l + dot4 (laneS (y.eval e).q l) (laneS (z.eval e).q 0) :=
  FQ.laneS_sdot _ _ _ _ _ hl

private theorem row_le {k n c : Nat} (hk : k < 8) (hc : c ≤ n) : k * n + c ≤ 8 * n := by
  have := Nat.mul_le_mul_right n (show k + 1 ≤ 8 from hk)
  rw [Nat.add_mul] at this
  omega

private theorem zip_pass (n u : Nat) : (passP n u).zip passL =
    ((0, 256 * u), ⟨.x 0, 0, 256, true⟩) :: (List.range 8).map fun k =>
      ((1, 2 * (k * n + 8 * u)), ⟨.x (6 + k), 0, 16, false⟩) := by rfl

variable {lay : Layout} {a : Args} {pc : BitVec 64} {prog : List (BitVec 32)}

private theorem parts {u : Nat} (hu : 8 * u + 8 ≤ a.n) : Parts a.ts (passP a.n u) passL := by
  refine ⟨rfl, ?_, ?_⟩
  · simp only [zip_pass, List.forall_mem_cons, List.forall_mem_map, List.mem_range]
    refine ⟨⟨Nat.zero_lt_succ _, ?_, fun _ => rfl⟩, fun k hk => ⟨Nat.one_lt_succ_succ _, ?_, nofun⟩⟩
    · show 256 * u + 256 ≤ 32 * a.n + 256
      omega
    · have := row_le hk hu
      show 2 * (k * a.n + 8 * u) + 16 ≤ 16 * a.n
      omega
  · simp only [zip_pass, List.pairwise_cons, List.forall_mem_map, List.pairwise_map]
    exact ⟨fun _ _ _ => nofun, List.pairwise_of_forall fun _ _ => nofun⟩

private theorem place_row (u : Nat) {k : Nat} (hk : k < 8) (o : Nat) :
    Term.place (addrs_of a.ts (passP a.n u)) (k + 1) o =
      a.s + BitVec.ofNat 64 (2 * (k * a.n + 8 * u) + o) := by
  simp [Term.place, addrs_of, passP, hk, top, Args.ts, add_ofNat_add_ofNat]

private theorem place_table (u o : Nat) :
    Term.place (addrs_of a.ts (passP a.n u)) 0 o = a.table + BitVec.ofNat 64 (256 * u + o) :=
  add_ofNat_add_ofNat _ _ _

/-- A block that writes the table from byte `32 c` on keeps the first `c` indices. -/
theorem Table.kept {len c : Nat} (ha : Apart a.ts pc len) {L : List Region}
    {ps : List (Nat × Nat)} (hps : Parts a.ts ps L) {s0 s s' : St} {σ : Sym}
    (h : After (s.env a.ts ps) L σ s') (hc : c ≤ a.n) (h4 : c % 4 = 0)
    (hno : ∀ p, p ∈ ps.zip L → p.2.w = true → 32 * c ≤ p.1.2) (ht : Table lay a c s0 s.mem) :
    Table lay a c s0 s'.mem := by
  have hk : ∀ off k, off + k ≤ 32 * c → load_nat (a.table + BitVec.ofNat 64 off) k s'.mem =
      load_nat (a.table + BitVec.ofNat 64 off) k s.mem := fun off k hle =>
    h.kept ha hps (i := 0) (Nat.zero_lt_succ _) (show off + k ≤ 32 * a.n + 256 by omega)
      fun p hp hw _ => .inl (Nat.le_trans hle (hno p hp hw))
  refine ⟨fun i hi => ?_, fun k i b hk8 hi hb => ?_⟩
  · rw [← ht.terms i hi, load128_def, load128_def,
      hk _ _ (by cases lay <;> simp only [term_at] <;> omega)]
  · rw [← ht.ops k i b hk8 hi hb]
    exact byte_of_read (hk _ _ (by cases lay <;> simp only [opAt, opLen] at hb ⊢ <;> omega))

private theorem lo_sdot_ones (x : BitVec 128) (l : Nat) :
    (dot4 (laneS x l) (laneS 0x01010101010101010101010101010101#128 0)).setWidth 16 =
      bsum 4 fun m => (laneB x (4 * l + m)).signExtend 16 := by
  have h1 : ∀ m, m < 4 → (laneB 0x01010101010101010101010101010101#128 (4 * 0 + m)).toInt = 1 := by
    decide
  rw [dot4_lanes, h1 0 (by decide), h1 1 (by decide), h1 2 (by decide), h1 3 (by decide),
    lo_ofInt, bsum_four]
  simp only [Int.mul_one, BitVec.ofInt_add]
  rfl

private theorem low_bytes : ∀ h, h < 2 → ∀ l, l < 4 → ∀ m, m < 4 →
    (lowT .uzp1s h).byteOf (4 * l + m) = some (4 * h + l + 1, 2 * m) ∧
      (lowT .uzp2s h).byteOf (4 * l + m) = some (4 * h + l + 1, 2 * (4 + m)) := by
  decide +kernel

private theorem head (ha : Apart a.ts pc (4 * prog.length)) {top : Nat}
    (hok : passes (block dec headL prog 0 top) ((headW lay).ok headL) = true) :
    Seg a.ts pc prog (ins pc 0) (fun (_ : Unit) s0 s => s = s0 ∧ Entry a s0) (ins pc top)
      fun _ => Inv lay a 0 := by
  refine Seg.block ha hok [(2, 0)] ⟨rfl, ?_, List.pairwise_singleton _ _⟩ ?_ ?_
  · exact List.forall_mem_singleton.2 ⟨Nat.lt_succ_self 2, (by decide : 0 + 32 ≤ 176), nofun⟩
  · rintro _ s0 _ _ ⟨rfl, he⟩
    exact ⟨he.sp, List.forall_mem_singleton.2 (congrArg (· + 0#64) he.x2.symm)⟩
  · rintro _ s0 s σ s' _ ⟨rfl, he⟩ hchk haft
    obtain ⟨hx, hq, -, -, -⟩ := haft.got hchk
    simp only [headW, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_range] at hx hq
    obtain ⟨kx, ⟨x0, x3, x4, x5, -⟩, row⟩ := hx
    obtain ⟨kq, ⟨q16, q17, q18, -⟩, sums⟩ := hq
    have hkey : ∀ r, ((T.ld true 0 (16 * r)).eval (s.env a.ts [(2, 0)])).q = key a s r := fun r =>
      congrArg (fun x => load128 (x + BitVec.ofNat 64 (16 * r)) s.mem)
        (BitVec.add_zero a.rk)
    refine ⟨he, kept_of_got ⟨fun _ _ => rfl, fun _ _ _ => rfl⟩ kx kq,
      x0.trans (he.x0.trans (BitVec.add_zero _).symm), x3.trans he.x3, x4,
      x5.trans BitVec.zero_mul.symm, fun k hk => ?_, q16.trans (hkey 0), q17.trans (hkey 1), ?_,
      ⟨nofun, fun _ _ _ _ => nofun⟩, ?_⟩
    · rw [row k hk, eval_stepT]
      show s.regs 1#5 + BitVec.ofNat 64 k * s.regs 3#5 <<< 1 = _
      rw [he.x1, he.x3, BitVec.shiftLeft_eq_mul_twoPow, ← BitVec.mul_assoc, ← BitVec.ofNat_mul,
        Nat.mul_comm 2, BitVec.ofNat_mul (_ + _)]
      rfl
    · rw [q18, eval_preT, eval_movi, join_zero, aes_pre, ← hkey 0, ← hkey 1]
    · rintro rfl
      simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range] at sums
      refine ⟨sums.1.trans ((eval_movi _ _).trans (by decide)), fun h l hh _ => ?_⟩
      rw [sums.2 h hh, eval_movi, join_zero]
      show (laneS 0#128 l).setWidth 16 = 0#16
      simp [laneS, bits_at]

private theorem pass (ha : Apart a.ts pc (4 * prog.length)) (hn : valid_n a.n) {top br u : Nat}
    (hok : passes (block dec passL prog top br) (passOk lay) = true) (hu : u < a.n / 8) :
    Seg a.ts pc prog (ins pc top) (fun (_ : Unit) => Inv lay a u) (ins pc br)
      fun _ s0 s => (s.fl = false ↔ u + 1 < a.n / 8) ∧ Inv lay a (u + 1) s0 s := by
  have hu8 : 8 * u + 8 ≤ a.n := by omega
  have hn' : a.n ≤ 1344 ∧ a.n % 8 = 0 := by unfold valid_n at hn; omega
  refine Seg.block ha hok (passP a.n u) (parts hu8) ?_ ?_
  · intro _ s0 s _ h
    refine ⟨h.kept.1 31#5 (by decide) ▸ h.entry.sp, ?_⟩
    simp only [zip_pass, List.forall_mem_cons, List.forall_mem_map, List.mem_range]
    exact ⟨h.x0.symm.trans (BitVec.add_zero _).symm,
      fun k hk => (h.row k hk).symm.trans (BitVec.add_zero _).symm⟩
  · intro _ s0 s σ s' hm h hchk haft
    simp only [passOk, Bool.and_eq_true, List.all_eq_true, List.mem_range] at hchk
    obtain ⟨hx, hq, -, hc, hz⟩ := haft.got hchk.1
    simp only [passW, List.forall_mem_append, List.forall_mem_cons, List.forall_mem_map,
      List.mem_range] at hx hq hc hz
    obtain ⟨kx, ⟨x0, x3, x4, x5, -⟩, row⟩ := hx
    obtain ⟨kq, ⟨q16, q17, q18, -⟩, sums⟩ := hq
    -- The bytes of the operand are those of the entry.
    have hop : ∀ k t b, k < 8 → t < 8 → b < 2 →
        s.mem (Term.place (addrs_of a.ts (passP a.n u)) (k + 1) (2 * t + b)) =
          opByte a s0 k (8 * u + t) b := by
      intro k t b hk ht hb
      have := row_le hk hu8
      rw [place_row u hk, opByte, show 2 * (k * a.n + 8 * u) + (2 * t + b) =
        2 * (k * a.n + (8 * u + t)) + b by omega]
      exact byte_of_read (ha.unwritten hm (i := 1) (Nat.one_lt_succ_succ _) rfl
        (show _ + 1 ≤ 16 * a.n by omega))
    have hidx : ∀ t, ((stepT (.x 5) (.x 4) t).eval (s.env a.ts (passP a.n u))).x =
        BitVec.ofNat 64 (8 * u + t) * s0.regs 4#5 := by
      intro t
      rw [eval_stepT, BitVec.ofNat_add, BitVec.add_mul, ← h.x5, ← h.x4]
      rfl
    have hold := h.table.kept ha (parts hu8) haft (by omega) (by omega) (by
      simp only [zip_pass, List.forall_mem_cons, List.forall_mem_map]
      exact ⟨fun _ => by omega, fun _ _ => nofun⟩)
    refine ⟨hz.1.trans ?_, h.entry, kept_of_got h.kept kx kq, x0.trans ?_, x3.trans ?_,
      x4.trans h.x4, x5.trans (hidx 8), fun k hk => (row k hk).trans ?_, q16.trans h.q16,
      q17.trans h.q17, q18.trans h.q18, ⟨fun i hi => ?_, fun k i b hk hi hb => ?_⟩, ?_⟩
    · show s.regs 3#5 ≠ 8#64 ↔ _
      rw [h.x3, Ne, ← BitVec.toNat_inj]
      simp only [BitVec.toNat_ofNat]
      omega
    · show s.regs 0#5 + 256#64 = _
      rw [h.x0, add_ofNat_add_ofNat, Nat.mul_succ]
    · show s.regs 3#5 + BitVec.ofNat 64 (W - 8) = _
      rw [h.x3, show a.n - 8 * u = a.n - 8 * (u + 1) + 8 by omega, BitVec.ofNat_add,
        BitVec.add_assoc, show 8#64 + BitVec.ofNat 64 (W - 8) = 0#64 by decide, BitVec.add_zero]
    · show s.regs (BitVec.ofNat 5 (6 + k)) + 16#64 = _
      rw [h.row k hk, add_ofNat_add_ofNat]
      exact congrArg (fun o => a.s + BitVec.ofNat 64 o) (by omega)
    · by_cases hlt : i < 8 * u
      · exact hold.terms i hlt
      · obtain ⟨t, rfl⟩ : ∃ t, i = 8 * u + t := ⟨i - 8 * u, by omega⟩
        have h1 := (hc t (by omega)).trans (eval_termT _ t)
        rw [hidx] at h1
        simp only [St.env, place_table, h.q16, h.q17, h.q18] at h1
        rw [show term_at lay (8 * u + t) = 256 * u + term_at lay t by
          cases lay <;> simp only [term_at] <;> omega, h1, ← aes_pre]
    · by_cases hlt : i < 8 * u
      · exact hold.ops k i b hk hlt hb
      · obtain ⟨t, rfl⟩ : ∃ t, i = 8 * u + t := ⟨i - 8 * u, by omega⟩
        rw [show opAt lay k (8 * u + t) b = 256 * u + opAt lay k t b by
          cases lay <;> simp only [opAt] <;> omega, ← place_table,
          ← hop k t b hk (by omega) (by cases lay <;> simp only [opLen] at hb <;> omega)]
        exact haft.copied (hchk.2 k hk t (by omega) b hb)
    · rintro rfl
      simp only [List.forall_mem_cons, List.forall_mem_map, List.mem_range] at sums
      obtain ⟨q30, acc⟩ := h.sums rfl
      refine ⟨sums.1.trans q30, fun g l hg hl => ?_⟩
      have e30 : ((T.q 30).eval (s.env a.ts (passP a.n u))).q = _ := q30
      have hacc : (laneS ((T.q (28 + g)).eval (s.env a.ts (passP a.n u))).q l).setWidth 16 = _ :=
        acc g l hg hl
      rw [sums.2 g hg, lane_sdot _ _ _ _ hl, lane_sdot _ _ _ _ hl, e30,
        lo_add, lo_add, lo_sdot_ones, lo_sdot_ones, hacc, rowSum, rowSum, bsum_block_succ',
        bsum_add 4 4, BitVec.add_assoc]
      refine congrArg _ (congr (congrArg _ ?_) ?_) <;> refine bsum_congr fun m hm4 => ?_
      · rw [T.byteOf_sound _ _ (by omega) (low_bytes g hg l hl m hm4).1,
          ← hop _ m 0 (by omega) (by omega) (by decide)]
        rfl
      · rw [T.byteOf_sound _ _ (by omega) (low_bytes g hg l hl m hm4).2,
          ← hop _ (4 + m) 0 (by omega) (by omega) (by decide)]
        rfl

/-- From the entry to the end of the loop. -/
theorem loop (ha : Apart a.ts pc (4 * prog.length)) (hn : valid_n a.n) {top br : Nat}
    (h1 : passes (block dec headL prog 0 top) ((headW lay).ok headL) = true)
    (h2 : passes (block dec passL prog top br) (passOk lay) = true)
    (h3 : branch_at prog br 0x54000001#32 top = true) :
    Seg a.ts pc prog (ins pc 0) (fun (_ : Unit) s0 s => s = s0 ∧ Entry a s0) (ins pc (br + 1))
      fun _ => Inv lay a (a.n / 8) :=
  (head ha h1).trans (Seg.loop (I := fun u _ => Inv lay a u) (by unfold valid_n at hn; omega)
    fun _ hu => (pass ha hn h2 hu).trans (Seg.bne ha h3 _))

/-- What a call leaves: the table, and in the layout `.Dot` the sums of the rows. -/
structure Done (lay : Layout) (a : Args) (s0 s : St) : Prop where
  table : Table lay a a.n s0 s.mem
  sums : lay = .Dot → ∀ k, k < 8 →
    load16 (a.table + BitVec.ofNat 64 (2 * (16 * a.n + 120 + k))) s.mem =
      128#16 * rowSum a s0 k a.n

/-- A whole call. -/
def Call (lay : Layout) (prog : List (BitVec 32)) : Prop :=
  ∀ (a : Args) (pc : BitVec 64), Apart a.ts pc (4 * prog.length) → valid_n a.n →
    Seg (fin := true) a.ts pc prog (ins pc 0) (fun (_ : Unit) s0 s => s = s0 ∧ Entry a s0) a.ra
      fun _ s0 s => Kept s0 s ∧ Done lay a s0 s

private theorem apart {pc : Nat}
    (h : frodo_prep_regions a.table a.s a.rk a.n pc (bytes_of_words prog).length) :
    Apart a.ts (BitVec.ofNat 64 pc) (4 * prog.length) := by
  have hn := h.size
  unfold valid_n at hn
  rw [length_bytes_of_words] at h
  refine ⟨?_, ?_, List.forall_mem_singleton.2 h.code_table⟩
  · simp only [Args.ts, List.forall_mem_cons]
    exact ⟨by omega, by omega, by decide, nofun⟩
  · simp only [Args.ts, List.pairwise_cons, List.forall_mem_cons]
    exact ⟨⟨fun _ => h.table_s, fun _ => h.table_rk, nofun⟩, ⟨nofun, nofun⟩, nofun, .nil⟩

private theorem contract {s0 s : St} (hn : valid_n a.n) (h : Done lay a s0 s) (by_column : Bool)
    (h4 : s0.regs 4#5 = if by_column then 65536#64 else 1#64)
    (hs : all_small (load_list a.s (16 * a.n) s0.mem)) :
    holds_operand lay (load_list a.table (32 * a.n + 256) s.mem)
        (load_list a.s (16 * a.n) s0.mem) a.n ∧
      holds_terms lay (load_list a.table (32 * a.n + 256) s.mem)
        (load_list a.rk 176 s0.mem) by_column a.n := by
  unfold valid_n at hn
  have hop : ∀ k i b, k < 8 → i < a.n → b < 2 →
      nth (2 * (k * a.n + i) + b) (load_list a.s (16 * a.n) s0.mem) = opByte a s0 k i b :=
    fun k i b hk hi hb => nth_load_list _ _ (by have := row_le hk hi; omega)
  refine ⟨?_, (holds_terms_read _ _ _ _ (by omega)).2 fun i hi => ?_⟩
  · cases lay
    · refine holds_operand_mla.2 fun k i hk hi => ?_
      rw [w16, w16, hop k i 1 hk hi (by decide), ← h.table.ops k i 1 hk hi (by decide),
        ← Nat.add_zero (2 * (k * a.n + i)), hop k i 0 hk hi (by decide),
        ← h.table.ops k i 0 hk hi (by decide), nth_load_list _ _ (by omega),
        nth_load_list _ _ (by omega), opAt, opAt,
        show 2 * (16 * i + 8 + k) = 32 * i + 16 + 2 * k by omega]
      rfl
    · refine holds_operand_dot.2 ⟨fun k i hk hi => ?_, fun k hk => ?_⟩
      · rw [lo8_w16, nth_load_list _ _ (by omega)]
        exact (h.table.ops k i 0 hk hi (by decide)).trans (hop k i 0 hk hi (by decide)).symm
      · rw [w16_load_list _ _ (by omega), h.sums rfl k hk]
        refine congrArg _ (bsum_congr fun i hi => ?_)
        have := row_le hk hi
        rw [← hop k i 0 hk hi (by decide), Nat.add_zero, ← lo8_w16]
        exact fits8_of_all_small hs (by rw [length_load_list]; omega)
  · have hx : (BitVec.ofNat 64 i * s0.regs 4#5).setWidth 128 =
        BitVec.ofNat 128 (if by_column then 65536 * i else i) := by
      rw [h4, ← BitVec.toNat_inj]
      cases by_column <;>
        simp only [BitVec.toNat_setWidth, BitVec.toNat_mul, BitVec.toNat_ofNat, ite_true,
          Bool.false_eq_true, ite_false] <;> omega
    rw [h.table.terms i hi, hx]
    simp only [term128, aes_pre, key, rkey_read _ _ (Nat.zero_le 10),
      rkey_read _ _ (show 1 ≤ 10 by decide)]

theorem correct (hc : Call lay prog) (table s rk : BitVec 64) (n : Nat) (by_column : Bool)
    (S RK : List (BitVec 8)) (pc : Nat) (sp ra : BitVec 64) (hal : aligned 16 sp)
    (hr : frodo_prep_regions table s rk n pc (bytes_of_words prog).length) (hs : all_small S) :
    calls arm Model.Arm.at_ret
      (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) (bytes_of_words prog) ∧
        st.PC = BitVec.ofNat 64 pc ∧ (st.registers 31#5) = sp ∧ (st.registers 30#5) = ra ∧
        passes_args [table, s, rk, BitVec.ofNat 64 n, if by_column then 65536#64 else 1#64] st ∧
        load_list s (16 * n) (st.memory) = S ∧
        load_list rk 176 (st.memory) = RK)
      (fun st => st.PC = ra ∧
        holds_operand lay (load_list table (32 * n + 256) (st.memory)) S n ∧
        holds_terms lay (load_list table (32 * n + 256) (st.memory)) RK by_column n)
      (frame [(table, 32 * n + 256)]) := by
  rintro ⟨pc0, regs, simd, fl, mem, ev⟩ ⟨hcode, hpc, hsp, h30, hargs, rfl, rfl⟩
  subst hsp
  simp only [arm_sim, passes_args] at hargs
  obtain ⟨h0, h1, h2, h3, h4⟩ := hargs
  have ha := apart (a := ⟨table, s, rk, n, ra⟩) hr
  obtain ⟨E, hE⟩ := Seg.call ha (hc _ _ ha hr.size)
  exact returns_with_mono (fun s' h => ⟨⟨h.1, contract hr.size h.2.2.2.2 by_column h4 hs⟩, h.2.2.2.1⟩)
    (hE () _ hcode hpc ⟨hal, h30, h0, h1, h2, h3⟩)

theorem safe (hc : Call lay prog) :
    ∃ trace_of : BitVec 64 → BitVec 64 → BitVec 64 → Nat → Nat → BitVec 64 → List trace_event,
      ∀ (e : List trace_event) (table s rk step : BitVec 64) (n pc : Nat) (sp ra : BitVec 64),
        aligned 16 sp → frodo_prep_regions table s rk n pc (bytes_of_words prog).length →
        calls arm Model.Arm.at_ret
          (fun st => aligned_holds_code st (BitVec.ofNat 64 pc) (bytes_of_words prog) ∧
            st.PC = BitVec.ofNat 64 pc ∧ (st.registers 31#5) = sp ∧ (st.registers 30#5) = ra ∧
            passes_args [table, s, rk, BitVec.ofNat 64 n, step] st ∧ st.events = e)
          (fun st => st.PC = ra ∧
            ∃ e2, st.events = e2 ++ e ∧ e2 = trace_of table s rk n pc ra ∧
              trace_within e2 [(table, 32 * n + 256), (s, 16 * n), (rk, 176)]
                [(table, 32 * n + 256)])
          (frame [(table, 32 * n + 256)]) := by
  have hE := fun table s rk n pc ra
      (hr : frodo_prep_regions table s rk n pc (bytes_of_words prog).length) =>
    Seg.call (apart (a := ⟨table, s, rk, n, ra⟩) hr) (hc _ _ (apart hr) hr.size)
  classical
  refine ⟨fun table s rk n pc ra =>
    if hr : frodo_prep_regions table s rk n pc (bytes_of_words prog).length then
      Classical.choose (hE table s rk n pc ra hr) else [], ?_⟩
  intro e table s rk step n pc sp ra hal hr
  rintro ⟨pc0, regs, simd, fl, mem, ev⟩ ⟨hcode, hpc, hsp, h30, hargs, rfl⟩
  subst hsp
  simp only [arm_sim, passes_args] at hargs
  obtain ⟨h0, h1, h2, h3, -⟩ := hargs
  exact returns_with_mono
    (fun s' h => ⟨⟨h.1, _, h.2.1, by simp only [dite_eq_left hr], h.2.2.1⟩, h.2.2.2.1⟩)
    (Classical.choose_spec (hE table s rk n pc ra hr) () _ hcode hpc
      ⟨hal, h30, h0, h1, h2, h3⟩)

end Prep

end FrodoAsm.Arm
